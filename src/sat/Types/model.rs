use std::{cmp, fmt};
use super::{Lit, Var};
use super::clause;


#[derive(PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Debug)]
pub struct DecLvl(usize);

pub const FIRST_LEVEL: DecLvl = DecLvl(0);

impl DecLvl {
    pub fn offset(&self) -> usize {
        self.0
    }
}


#[derive(PartialEq, Eq, Clone, Copy, Debug)]
#[repr(u8)]
pub enum LitStatus {
    NS,
    False,
    True,
}

impl LitStatus {
    #[inline]
    fn is_notSet(&self) -> bool {
        match *self {
            LitStatus::NS => true,
            _ => false,
        }
    }
}


pub struct VarVal {
    pub cause: Option<clause::RefToClause>,
    pub lvl: DecLvl,
}


struct DecVarM {
    vm_ass: [LitStatus; 2],
    vv: VarVal,
}


pub struct Model {
    model: Vec<DecVarM>,
    model_freeVars: Vec<usize>,
    tail_r: Vec<Lit>,
    model_vec_size: Vec<usize>,
    model_q_head: usize,
}

impl Model {
    pub fn new() -> Model {
        Model {
            model: Vec::new(),
            model_freeVars: Vec::new(),
            tail_r: Vec::new(),
            model_vec_size: Vec::new(),
            model_q_head: 0,
        }
    }


    #[inline]
    pub fn get_var_num(&self) -> usize {
        self.model.len()
    }

    #[inline]
    pub fn get_num_assign_var(&self) -> usize {
        self.tail_r.len()
    }

    #[inline]
    pub fn get_first_lvl_ass_num(&self) -> usize {
        match self.model_vec_size.first() {
            Some(&model_vec_size) => model_vec_size,
            None => self.tail_r.len(),
        }
    }


    pub fn make_var(&mut self) -> Var {
        let line = DecVarM {
            vm_ass: [LitStatus::NS, LitStatus::NS],
            vv: VarVal {
                cause: None,
                lvl: FIRST_LEVEL,
            },
        };
        let vid = match self.model_freeVars.pop() {
            Some(v) => {
                self.model[v] = line;
                v
            }

            None => {
                self.model.push(line);
                self.model.len() - 1
            }
        };

        Var(vid)
    }

    pub fn clean_var(&mut self, Var(v): Var) {
        self.model_freeVars.push(v);
    }


    #[inline]
    pub fn get_dec_lvl(&self) -> DecLvl {
        DecLvl(self.model_vec_size.len())
    }

    #[inline]
    pub fn model_is_first_lvl(&self) -> bool {
        self.model_vec_size.is_empty()
    }

    #[inline]
    pub fn make_dec_lvl(&mut self) {
        self.model_vec_size.push(self.tail_r.len());
    }


    #[inline]
    pub fn model_ass_literal(&mut self, Lit(p): Lit, cause: Option<clause::RefToClause>) {
        let line = unsafe { self.model.get_unchecked_mut(p >> 1) };

        assert!(line.vm_ass[0].is_notSet());
        line.vm_ass[p & 1] = LitStatus::True;
        line.vm_ass[(p & 1) ^ 1] = LitStatus::False;
        line.vv.lvl = DecLvl(self.model_vec_size.len());
        line.vv.cause = cause;
        self.tail_r.push(Lit(p));
    }

    #[inline]
    pub fn model_change_literal(&mut self, Lit(p): Lit) {
        let ref mut line = self.model[p >> 1];
        line.vm_ass[p & 1] = LitStatus::True;
        line.vm_ass[(p & 1) ^ 1] = LitStatus::False;
    }

    #[inline]
    pub fn model_rewind_until<F: FnMut(DecLvl, Lit) -> ()>(
        &mut self,
        DecLvl(target_level): DecLvl,
        mut f: F,
    ) {
        while self.model_vec_size.len() > target_level {
            let lvl = self.tail_r.len();
            let bottom = self.model_vec_size.pop().unwrap();
            while self.tail_r.len() > bottom {
                let var_lit = self.tail_r.pop().unwrap();

                f(DecLvl(lvl), var_lit);

                let Var(v) = var_lit.var_map();
                let ref mut line = self.model[v];
                line.vm_ass = [LitStatus::NS, LitStatus::NS];
                line.vv.cause = None;
            }
        }

        self.model_q_head = cmp::min(self.model_q_head, self.tail_r.len());
    }

    #[inline]
    pub fn model_insp_until<F: FnMut(Lit) -> ()>(
        &self,
        DecLvl(target_level): DecLvl,
        mut f: F,
    ) {
        if self.model_vec_size.len() > target_level {
            for &var_lit in self.tail_r[self.model_vec_size[target_level]..].iter().rev() {
                f(var_lit);
            }
        }
    }

    #[inline]
    pub fn model_rt_ass<F: Fn(&Lit) -> bool>(&mut self, f: F) {
        assert!(self.model_is_first_lvl());
        self.tail_r.retain(f);
        self.model_q_head = self.tail_r.len();
    }


    #[inline]
    pub fn model_deq_al(&mut self) {
        self.model_q_head = self.tail_r.len()
    }

    #[inline]
    pub fn dequeue(&mut self) -> Option<Lit> {
        if self.model_q_head < self.tail_r.len() {
            let p = self.tail_r[self.model_q_head];
            self.model_q_head += 1;
            Some(p)
        } else {
            None
        }
    }

    #[inline]
    pub fn model_ass_index(&self, index: usize) -> Lit {
        self.tail_r[index]
    }


    #[inline]
    pub fn is_notSet(&self, Var(v): Var) -> bool {
        let ref line = self.model[v];
        line.vm_ass[0].is_notSet()
    }

    #[inline]
    pub fn is_assigned_pos(&self, p: Lit) -> bool {
        match self.model_lit_status(p) {
            LitStatus::True => true,
            _ => false,
        }
    }

    #[inline]
    pub fn is_assigned_neg(&self, p: Lit) -> bool {
        match self.model_lit_status(p) {
            LitStatus::False => true,
            _ => false,
        }
    }

    #[inline]
    pub fn model_lit_status(&self, Lit(p): Lit) -> LitStatus {
        unsafe {
            *self.model
                .get_unchecked(p >> 1)
                .vm_ass
                .get_unchecked(p & 1)
        }
    }

    #[inline]
    pub fn vardata(&self, Lit(p): Lit) -> &VarVal {
        let ref line = unsafe { self.model.get_unchecked(p >> 1) };
        assert_eq!(line.vm_ass[p & 1], LitStatus::False);
        &line.vv
    }


    pub fn model_relocate_firstlvl(
        &mut self,
        from: &mut clause::ClauseConstructor,
        to: &mut clause::ClauseConstructor,
    ) {
        for &Lit(p) in self.tail_r.iter() {
            let ref mut cause = self.model[p >> 1].vv.cause;
            *cause = cause.and_then(|cr| from.cc_ref_to(to, cr));
        }
    }

    pub fn model_clause_is_locked(&self, cc: &clause::ClauseConstructor, cr: clause::RefToClause) -> bool {
        let Lit(p) = cc.cc_show(cr).head();
        let ref line = unsafe { self.model.get_unchecked(p >> 1) };

        if let LitStatus::True = line.vm_ass[p & 1] {
            line.vv.cause == Some(cr)
        } else {
            false
        }
    }
}

impl fmt::Debug for Model {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        for lvl in 0..1 + self.model_vec_size.len() {
            let l = if lvl > 0 { self.model_vec_size[lvl - 1] } else { 0 };
            let r = if lvl < self.model_vec_size.len() {
                self.model_vec_size[lvl]
            } else {
                self.tail_r.len()
            };

            if r > l {
                write!(f, "[{}:", lvl)?;
                for var_lit in self.tail_r[l..r].iter() {
                    write!(f, " {:?}", var_lit)?;
                }
                write!(f, " ]")?;
            }
        }

        Ok(())
    }
}


pub fn model_clc_prog(model: &Model) -> f64 {
    let f = 1.0 / (model.get_var_num() as f64);
    let mut prog = 0.0;

    let cl = model.model_vec_size.len();
    for lvl in 0..cl + 1 {
        let l = if lvl == 0 {
            0
        } else {
            model.model_vec_size[lvl - 1]
        };
        let r = if lvl == cl {
            model.tail_r.len()
        } else {
            model.model_vec_size[lvl]
        };
        prog += f.powi(lvl as i32) * ((r - l) as f64);
    }
    prog * f
}


pub fn get_model(assigns: &Model) -> Vec<Lit> {
    let mut model = Vec::new();
    for i in 0..assigns.model.len() {
        let v = Var(i);
        match assigns.model[i].vm_ass[0] {
            LitStatus::NS => {}
            LitStatus::False => {
                model.push(v.var_set_neg());
            }
            LitStatus::True => {
                model.push(v.var_set_pos());
            }
        }
    }
    model
}


pub fn model_tray_ass(model: &mut Model, p: Lit, from: Option<clause::RefToClause>) -> bool {
    match model.model_lit_status(p) {
        LitStatus::True => true,
        LitStatus::False => false,
        LitStatus::NS => {
            model.model_ass_literal(p, from);
            true
        }
    }
}
