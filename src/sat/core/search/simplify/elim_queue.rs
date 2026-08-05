use sat::Types::{Lit, LitMap, Var, VarHeap, VarMap};
use sat::Types::model::Model;
use sat::Types::clause::*;


#[derive(Debug)]
pub struct VarStatus {
    pub freezed: i8,
    pub var_status_elim: i8,
}


pub struct ElimBoundedQueue {
    heap: VarHeap,
    number_accour: LitMap<isize>,
}

impl ElimBoundedQueue {
    pub fn new() -> ElimBoundedQueue {
        ElimBoundedQueue {
            heap: VarHeap::new(),
            number_accour: LitMap::new(),
        }
    }

    pub fn simp_ini_var(&mut self, v: Var) {
        self.number_accour.insert(&v.var_set_pos(), 0);
        self.number_accour.insert(&v.var_set_neg(), 0);

        let ref number_accour = self.number_accour;
        self.heap.insert(v, move |a, b| Self::before(number_accour, a, b));
    }

    #[inline]
    fn before(number_accour: &LitMap<isize>, a: &Var, b: &Var) -> bool {
        let cost_a = (number_accour[&a.var_set_pos()] as u64) * (number_accour[&a.var_set_neg()] as u64);
        let cost_b = (number_accour[&b.var_set_pos()] as u64) * (number_accour[&b.var_set_neg()] as u64);
        cost_a < cost_b
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.heap.len()
    }

    pub fn re_equip_elim_heap(
        &mut self,
        v: Var,
        simp_variable_status: &VarMap<VarStatus>,
        model: &Model,
    ) {
        let ref number_accour = self.number_accour;
        if self.heap.contains(&v) {
            self.heap.update(&v, move |a, b| Self::before(number_accour, a, b));
        } else if simp_variable_status[&v].freezed == 0 && simp_variable_status[&v].var_status_elim == 0
            && model.is_notSet(v)
        {
            self.heap.insert(v, move |a, b| Self::before(number_accour, a, b));
        }
    }

    pub fn clear(&mut self) {
        self.heap.clear();
    }

    pub fn update_lit_acc(&mut self, var_lit: &Lit, delta: isize) {
        self.number_accour[var_lit] += delta;

        let ref number_accour = self.number_accour;
        self.heap
            .update(&var_lit.var_map(), move |a, b| Self::before(number_accour, a, b));
    }

    pub fn pop(&mut self) -> Option<Var> {
        let ref number_accour = self.number_accour;
        self.heap.pop(move |a, b| Self::before(number_accour, a, b))
    }
}


#[derive(Debug)]
struct Occlvl {
    occ_list: Vec<RefToClause>,
    impure: bool,
}

pub struct OccLists {
    occ_list: VarMap<Occlvl>,
}

impl OccLists {
    pub fn new() -> OccLists {
        OccLists {
            occ_list: VarMap::new(),
        }
    }

    pub fn simp_ini_var(&mut self, v: &Var) {
        self.occ_list.insert(
            v,
            Occlvl {
                occ_list: Vec::new(),
                impure: false,
            },
        );
    }

    pub fn clear_var(&mut self, v: &Var) {
        self.occ_list.remove(v);
    }

    pub fn push_occ(&mut self, v: &Var, x: RefToClause) {
        self.occ_list[v].occ_list.push(x);
    }

    pub fn remove_occ(&mut self, v: &Var, x: RefToClause) {
        self.occ_list[v].occ_list.retain(|&y| y != x)
    }

    pub fn searching(&mut self, v: &Var, cc: &ClauseConstructor) -> &Vec<RefToClause> {
        let ol = &mut self.occ_list[v];
        if ol.impure {
            ol.occ_list.retain(|&cr| !cc.cl_is_del(cr));
            ol.impure = false;
        }
        &ol.occ_list
    }

    pub fn num_occ_impure(&self, v: Var) -> usize {
        self.occ_list[&v].occ_list.len()
    }

    pub fn occ_impure(&mut self, v: &Var) {
        let ol = &mut self.occ_list[v];
        if !ol.impure {
            ol.impure = true;
        }
    }

    pub fn model_relocate_firstlvl(&mut self, from: &mut ClauseConstructor, to: &mut ClauseConstructor) {
        for (_, ol) in self.occ_list.iter_mut() {
            if ol.impure {
                ol.occ_list.retain(|&cr| !from.cl_is_del(cr));
                ol.impure = false;
            }

            for occ in ol.occ_list.iter_mut() {
                *occ = from.cc_ref_to(to, *occ).unwrap();
            }
        }
    }
}
