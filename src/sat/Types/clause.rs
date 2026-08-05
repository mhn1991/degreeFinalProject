use std::{fmt, ptr, slice};
use super::Lit;


#[derive(Clone, Copy)]
struct HDClause {
    hdc_flag: u32,
    hdc_learnt: bool,
    hdc_has_ext: bool,
    hdc_org_dt: f32,
    hdc_dt_abs: u32,
    reloced: Option<RefToClause>,
}

pub struct Clause {
    header: HDClause,
    len: usize,
    cl_dt: Box<[Lit]>,
}

impl Clause {
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn cl_is_del(&self) -> bool {
        (self.header.hdc_flag & 1) != 0
    }

    #[inline]
    pub fn cl_is_learnt(&self) -> bool {
        self.header.hdc_learnt
    }


    #[inline]
    pub fn cl_get_org_dt(&self) -> f64 {
        assert!(self.header.hdc_has_ext);
        self.header.hdc_org_dt as f64
    }

    #[inline]
    pub fn cl_set_org_dt(&mut self, act: f64) {
        assert!(self.header.hdc_has_ext);
        self.header.hdc_org_dt = act as f32;
    }


    #[inline]
    pub fn cl_is_changed(&self) -> bool {
        (self.header.hdc_flag & 2) != 0
    }

    #[inline]
    pub fn cl_set_changed(&mut self, b: bool) {
        if b {
            self.header.hdc_flag |= 2;
        } else {
            self.header.hdc_flag &= !2;
        }
    }


    #[inline]
    pub fn head(&self) -> Lit {
        unsafe { *self.cl_dt.get_unchecked(0) }
    }

    #[inline]
    pub fn cl_get_hd_touple(&self) -> (Lit, Lit) {
        assert!(self.len > 1);
        (self.cl_dt[0], self.cl_dt[1])
    }

    #[inline]
    pub fn cl_get_dt_list<'c>(&'c self) -> &'c [Lit] {
        unsafe { slice::from_raw_parts(self.cl_dt.as_ptr(), self.len) }
    }

    #[inline]
    pub fn cl_get_dt_list_from<'c>(&'c self, start: usize) -> &'c [Lit] {
        &self.cl_get_dt_list()[start..]
    }


    #[inline]
    pub fn swap(&mut self, i: usize, j: usize) {
        self.cl_dt.swap(i, j);
    }

    #[inline]
    pub fn cl_keep_suffix<F: Fn(&Lit) -> bool>(&mut self, base: usize, f: F) {
        let mut i = base;
        while i < self.len {
            if f(&self.cl_dt[i]) {
                i += 1
            } else {
                self.len -= 1;
                self.cl_dt[i] = self.cl_dt[self.len];
            }
        }
    }

    #[inline]
    pub fn cl_pop_lit<F: FnMut(Lit) -> bool>(&mut self, place: usize, mut f: F) -> Option<Lit> {
        unsafe {
            let p = self.cl_dt.as_mut_ptr();
            let src = p.offset(place as isize);
            let end = p.offset(self.len as isize);

            let mut ptr = src.offset(1);
            while ptr < end {
                if f(*ptr) {
                    ptr::swap(ptr, src);
                    return Some(*src);
                }
                ptr = ptr.offset(1);
            }

            None
        }
    }


    pub fn cl_strngth(&mut self, p: Lit) {
        for i in 0..self.len {
            if self.cl_dt[i] == p {
                for j in i + 1..self.len {
                    self.cl_dt[j - 1] = self.cl_dt[j];
                }
                self.len -= 1;
                self.cl_clc_abs();
                return;
            }
        }
    }

    fn cl_get_abs_dt(&self) -> u32 {
        assert!(self.header.hdc_has_ext);
        self.header.hdc_dt_abs
    }

    fn cl_clc_abs(&mut self) {
        assert!(self.header.hdc_has_ext);
        let mut cl_get_abs_dt: u32 = 0;
        for var_lit in self.cl_get_dt_list() {
            cl_get_abs_dt |= var_lit.cl_get_abs_dt();
        }
        self.header.hdc_dt_abs = cl_get_abs_dt; //cl_dt[header.size].abs = cl_get_abs_dt;
    }
}

impl fmt::Debug for Clause {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.cl_is_del() {
            write!(f, "<deleted>")?;
        }
        write!(f, "(")?;
        let mut first = true;
        for var_lit in self.cl_get_dt_list() {
            if !first {
                write!(f, " ∨ ")?;
            }
            first = false;
            write!(f, "{:?}", var_lit)?;
        }
        write!(f, ")")
    }
}


pub enum Subsums {
    Diff,
    Ext,
    LitS(Lit),
}

pub fn Subsums(this: &Clause, other: &Clause) -> Subsums {
    assert!(!this.cl_is_learnt());
    assert!(!other.cl_is_learnt());

    if other.len() < this.len() || (this.cl_get_abs_dt() & !other.cl_get_abs_dt()) != 0 {
        return Subsums::Diff;
    }

    let mut ret = Subsums::Ext;
    for &var_lit in this.cl_get_dt_list() {
        let mut found = false;
        for &cur in other.cl_get_dt_list() {
            if var_lit == cur {
                found = true;
                break;
            } else if var_lit == !cur {
                if let Subsums::Ext = ret {
                    ret = Subsums::LitS(var_lit);
                    found = true;
                    break;
                } else {
                    return Subsums::Diff;
                }
            }
        }
        if !found {
            return Subsums::Diff;
        }
    }

    return ret;
}

pub fn subs_unit(unit: Lit, c: &Clause) -> Subsums {
    assert!(!c.cl_is_learnt());

    if unit.cl_get_abs_dt() & !c.cl_get_abs_dt() != 0 {
        return Subsums::Diff;
    }

    for &cur in c.cl_get_dt_list() {
        if unit == cur {
            return Subsums::Ext;
        } else if unit == !cur {
            return Subsums::LitS(unit);
        }
    }

    return Subsums::Diff;
}


#[derive(PartialEq, Eq, Copy, Clone, Debug)]
pub struct RefToClause(usize);


pub struct ClauseConstructor {
    clauses_list: Vec<Clause>,
    lc: LCounter,
    extra_clause_field: bool,
}

impl ClauseConstructor {
    pub fn new_empty() -> ClauseConstructor {
        ClauseConstructor {
            clauses_list: Vec::new(),
            lc: LCounter::new(),
            extra_clause_field: false,
        }
    }

    pub fn cc_new(old: &ClauseConstructor) -> ClauseConstructor {
        ClauseConstructor {
            clauses_list: Vec::new(),
            lc: LCounter::new(),
            extra_clause_field: old.extra_clause_field,
        }
    }

    pub fn cc_aloc(&mut self, ps: Box<[Lit]>, hdc_learnt: bool) -> (&Clause, RefToClause) {
        assert!(ps.len() > 1);
        let mut c = Clause {
            header: HDClause {
                hdc_flag: 0,
                hdc_learnt,
                hdc_has_ext: hdc_learnt | self.extra_clause_field,
                hdc_org_dt: 0.0,
                hdc_dt_abs: 0,
                reloced: None,
            },
            len: ps.len(),
            cl_dt: ps,
        };

        if c.header.hdc_has_ext {
            if c.header.hdc_learnt {
                c.header.hdc_org_dt = 0.0;
            } else {
                c.cl_clc_abs();
            };
        }

        self.lc.add(&c);

        let index = self.clauses_list.len();
        self.clauses_list.push(c);
        (&self.clauses_list[index], RefToClause(index))
    }

    fn cc_ref_cl(&mut self, src: &Clause) -> RefToClause {
        let mut c = Clause {
            header: src.header,
            len: src.len,
            cl_dt: src.cl_dt.clone(),
        };
        c.header.hdc_has_ext |= self.extra_clause_field;
        self.lc.add(&c);

        let index = self.clauses_list.len();
        self.clauses_list.push(c);
        RefToClause(index)
    }

    pub fn cc_clear(&mut self, RefToClause(cr): RefToClause) {
        let ref mut c = self.clauses_list[cr];
        assert!(!c.cl_is_del());
        c.header.hdc_flag |= 1;
        self.lc.sub(c);
    }

    #[inline]
    pub fn cl_is_del(&self, RefToClause(index): RefToClause) -> bool {
        self.clauses_list[index].cl_is_del()
    }

    pub fn cc_ref_to(&mut self, to: &mut ClauseConstructor, src: RefToClause) -> Option<RefToClause> {
        let c = self.cc_edit(src);
        if c.cl_is_del() {
            None
        } else {
            if let None = c.header.reloced {
                c.header.reloced = Some(to.cc_ref_cl(c));
            }
            c.header.reloced
        }
    }

    pub fn size(&self) -> usize {
        self.lc.size
    }

    pub fn cc_chk_garbg(&mut self, gf: f64) -> bool {
        (self.lc.wasted as f64) > (self.lc.size as f64) * gf
    }

    pub fn set_extra_clause_field(&mut self, new_value: bool) {
        self.extra_clause_field = new_value;
    }

    #[inline]
    pub fn cc_show<'a>(&'a self, RefToClause(index): RefToClause) -> &'a Clause {
        assert!(index < self.clauses_list.len());
        &self.clauses_list[index]
    }

    #[inline]
    pub fn cc_edit<'a>(&'a mut self, RefToClause(index): RefToClause) -> &'a mut Clause {
        assert!(index < self.clauses_list.len());
        &mut self.clauses_list[index]
    }
}


struct LCounter {
    size: usize,
    wasted: usize,
}

impl LCounter {
    fn get_cl_size(size: usize, hdc_has_ext: bool) -> usize {
        4 * (1 + size + (hdc_has_ext as usize))
    }

    pub fn new() -> LCounter {
        LCounter { size: 0, wasted: 0 }
    }

    pub fn add(&mut self, c: &Clause) {
        self.size += Self::get_cl_size(c.len, c.header.hdc_has_ext);
    }

    pub fn sub(&mut self, c: &Clause) {
        self.wasted += Self::get_cl_size(c.len, c.header.hdc_has_ext);
    }
}
