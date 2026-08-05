use std::mem;
use sat::Types::{Lit, Var};
use sat::Types::model::*;
use sat::Types::clause::Clause;


pub struct ClauseElimination {
    cl_elim_model: bool,
    cl_litral_list: Vec<Lit>,
    sizes: Vec<usize>,
}

impl ClauseElimination {
    pub fn new(cl_elim_model: bool) -> ClauseElimination {
        ClauseElimination {
            cl_elim_model,
            cl_litral_list: Vec::new(),
            sizes: Vec::new(),
        }
    }

    pub fn make_elimination_unit(&mut self, x: Lit) {
        self.cl_litral_list.push(x);
        self.sizes.push(1);
    }

    pub fn mk_elim_clause(&mut self, v: Var, c: &Clause) {
        let first = self.cl_litral_list.len();
        let mut v_pos = first;
        let mut v_found = false;
        for &var_lit in c.cl_get_dt_list() {
            self.cl_litral_list.push(var_lit);
            if var_lit.var_map() == v {
                v_found = true;
            } else if !v_found {
                v_pos += 1;
            }
        }
        assert!(v_found);
        self.cl_litral_list.swap(first, v_pos);
        self.sizes.push(c.len());
    }

    pub fn clause_elimination_expand(&self, model: &mut Model) {
        if !self.cl_elim_model {
            return;
        }
        let mut i = self.cl_litral_list.len();
        let mut cl = self.sizes.len();
        while cl > 0 && i > 0 {
            cl -= 1;
            let mut j = self.sizes[cl];
            assert!(j > 0);

            i -= 1;
            let mut skip = false;
            while j > 1 {
                if model.is_assigned_pos(self.cl_litral_list[i]) {
                    skip = true;
                    break;
                }

                j -= 1;
                i -= 1;
            }

            if !skip {
                model.model_change_literal(self.cl_litral_list[i]);
            }

            if i > j - 1 {
                i -= j - 1;
            } else {
                i = 0
            }
        }
    }

    pub fn log_size(&self) {
        let sz = self.cl_litral_list.len() + self.sizes.len();
        if sz > 0 {
            info!(
                "|  Eliminated clauses_list:     {:10.2} Mb                                      |",
                ((sz * mem::size_of::<u32>()) as f64) / (1024.0 * 1024.0)
            );
        }
    }
}
