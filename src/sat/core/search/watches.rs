use std::mem;
use sat::Types::{Lit, LitVec, Var};
use sat::Types::model::Model;
use sat::Types::clause::*;


#[derive(Clone, Copy, Debug)]
struct Watch {
    pub clause_reference: RefToClause,
    pub blk: Lit,
}


#[derive(Default, Debug)]
struct WLine {
    watcher_list: Vec<Watch>,
    impure: bool,
}


pub struct WatchList {
    se_w_list: LitVec<WLine>,
    pub wl_unit_prop: u64,
}

impl WatchList {
    pub fn new() -> Self {
        WatchList {
            se_w_list: LitVec::new(),
            wl_unit_prop: 0,
        }
    }

    pub fn simp_ini_var(&mut self, v: Var) {
        self.se_w_list.init(v.var_set_pos());
        self.se_w_list.init(v.var_set_neg());
    }

    pub fn watches_clear_var(&mut self, _: Var) {}

    pub fn add_to_watch_list(&mut self, c: &Clause, cr: RefToClause) {
        let (c0, c1) = c.cl_get_hd_touple();
        self.se_w_list[!c0].watcher_list.push(Watch {
            clause_reference: cr,
            blk: c1,
        });
        self.se_w_list[!c1].watcher_list.push(Watch {
            clause_reference: cr,
            blk: c0,
        });
    }

    pub fn clear_watch_list_reference(&mut self, c: &Clause, cr: RefToClause) {
        let (c0, c1) = c.cl_get_hd_touple();
        self.se_w_list[!c0].watcher_list.retain(|w| w.clause_reference != cr);
        self.se_w_list[!c1].watcher_list.retain(|w| w.clause_reference != cr);
    }

    pub fn clear_watch_list_reference_lazy(&mut self, c: &Clause) {
        let (c0, c1) = c.cl_get_hd_touple();
        self.se_w_list[!c0].impure = true;
        self.se_w_list[!c1].impure = true;
    }
	
    pub fn two_watch_literal_propagate(
        &mut self,
        cc: &mut ClauseConstructor,
        model: &mut Model,
    ) -> Option<RefToClause> {
        let mut confl = None;
        while let Some(p) = model.dequeue() {
            self.wl_unit_prop += 1;
            let false_lit = !p;

            {
                let ref mut line = self.se_w_list[p];
                if line.impure {
                    line.watcher_list.retain(|w| !cc.cl_is_del(w.clause_reference));
                    line.impure = false;
                }
            }

            unsafe {
                let p_watches = &mut self.se_w_list[p].watcher_list as *mut Vec<Watch>;

                let begin = (*p_watches).as_mut_ptr();
                let end = begin.offset((*p_watches).len() as isize);

                let mut head = begin;
                let mut tail = begin;
                while head < end {
                    let pwi = *head;
                    head = head.offset(1);

                    if model.is_assigned_pos(pwi.blk) {
                        *tail = pwi;
                        tail = tail.offset(1);
                        continue;
                    }

                    let c = cc.cc_edit(pwi.clause_reference);
                    if c.head() == false_lit {
                        c.swap(0, 1);
                    }
                    let cw = Watch {
                        clause_reference: pwi.clause_reference,
                        blk: c.head(),
                    };
                    if cw.blk != pwi.blk && model.is_assigned_pos(cw.blk) {
                        *tail = cw;
                        tail = tail.offset(1);
                        continue;
                    }
                    match c.cl_pop_lit(1, |var_lit| !model.is_assigned_neg(var_lit)) {
                        Some(var_lit) => {
                            self.se_w_list[!var_lit].watcher_list.push(cw);
                        }
                        None => {
                            *tail = cw;
                            tail = tail.offset(1);

                            if model.is_assigned_neg(cw.blk) {
                                model.model_deq_al();
                                while head < end {
                                    *tail = *head;
                                    head = head.offset(1);
                                    tail = tail.offset(1);
                                }

                                confl = Some(cw.clause_reference);
                            } else {
                                model.model_ass_literal(cw.blk, Some(cw.clause_reference));
                            }
                        }
                    }
                }

                (*p_watches)
                    .truncate(((tail as usize) - (begin as usize)) / mem::size_of::<Watch>());
            }
        }

        confl
    }

    pub fn model_relocate_firstlvl(&mut self, from: &mut ClauseConstructor, to: &mut ClauseConstructor) {
        for line in self.se_w_list.iter_mut() {
            line.impure = false;
            line.watcher_list.retain(|w| !from.cl_is_del(w.clause_reference));
            for w in line.watcher_list.iter_mut() {
                w.clause_reference = from.cc_ref_to(to, w.clause_reference).unwrap();
            }
        }
    }
}
