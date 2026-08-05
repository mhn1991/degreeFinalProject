use std::cmp::Ordering;
use sat::Types::Lit;
use sat::Types::model::Model;
use sat::Types::clause::*;
use sat::Types::util::*;


pub struct ClauseListPlan {
    pub del_sat: bool, 
    pub clause_decay: f64,
}

impl Default for ClauseListPlan {
    fn default() -> ClauseListPlan {
        ClauseListPlan {
            del_sat: true,
            clause_decay: 0.999,
        }
    }
}


#[derive(Clone, Copy, Debug, Default)]
pub struct Statistics {
    pub num_clauses: usize,
    pub num_learnts: usize,
    pub statistics_clause_lits: u64,
    pub statistics_learnt__literals: u64,
}

impl Statistics {
    fn add(&mut self, c: &Clause) {
        if c.cl_is_learnt() {
            self.num_learnts += 1;
            self.statistics_learnt__literals += c.len() as u64;
        } else {
            self.num_clauses += 1;
            self.statistics_clause_lits += c.len() as u64;
        }
    }

    fn del(&mut self, c: &Clause) {
        if c.cl_is_learnt() {
            self.num_learnts -= 1;
            self.statistics_learnt__literals -= c.len() as u64;
        } else {
            self.num_clauses -= 1;
            self.statistics_clause_lits -= c.len() as u64;
        }
    }
}


pub struct ClauseList {
    pub settings: ClauseListPlan,
    cla_inc: f64,            // Amount to bump next clause with.
    clauses_list: Vec<RefToClause>, // List of problem clauses_list.
    learnts_list: Vec<RefToClause>, // List of hdc_learnt clauses_list.
    pub statistics: Statistics,
}

impl ClauseList {
    pub fn new(settings: ClauseListPlan) -> ClauseList {
        ClauseList {
            settings,
            cla_inc: 1.0,
            clauses_list: Vec::new(),
            learnts_list: Vec::new(),
            statistics: Statistics::default(),
        }
    }

    pub fn simp_add_cl<'c>(
        &mut self,
        cc: &'c mut ClauseConstructor,
        ps: Box<[Lit]>,
    ) -> (&'c Clause, RefToClause) {
        let (c, cr) = cc.cc_aloc(ps, false);
        self.statistics.add(c);
        self.clauses_list.push(cr);
        (c, cr)
    }

    pub fn pupolate_clause_const<'c>(
        &mut self,
        cc: &'c mut ClauseConstructor,
        ps: Box<[Lit]>,
    ) -> (&'c Clause, RefToClause) {
        let cr = {
            let (c, cr) = cc.cc_aloc(ps, true);
            self.statistics.add(c);
            cr
        };

        self.learnts_list.push(cr);
        self.clear_activity(cc, cr);
        (cc.cc_show(cr), cr)
    }

    pub fn del_clause(&mut self, cc: &mut ClauseConstructor, cr: RefToClause) {
        self.statistics.del(cc.cc_show(cr));
        cc.cc_clear(cr);
    }

    pub fn edit_clause<F: FnOnce(&mut Clause) -> ()>(
        &mut self,
        cc: &mut ClauseConstructor,
        cr: RefToClause,
        f: F,
    ) {
        let c = cc.cc_edit(cr);
        self.statistics.del(c);
        f(c);
        self.statistics.add(c);
    }

    pub fn clear_activity(&mut self, cc: &mut ClauseConstructor, cr: RefToClause) {
        let new = {
            let c = cc.cc_edit(cr);
            if !c.cl_is_learnt() {
                return;
            }

            let new = c.cl_get_org_dt() + self.cla_inc;
            c.cl_set_org_dt(new);
            new
        };

        if new > 1e20 {
            self.cla_inc *= 1e-20;
            for &cri in self.learnts_list.iter() {
                let c = cc.cc_edit(cri);
                let scaled = c.cl_get_org_dt() * 1e-20;
                c.cl_set_org_dt(scaled);
            }
        }
    }

    pub fn calc_dec(&mut self) {
        self.cla_inc *= 1.0 / self.settings.clause_decay;
    }

    pub fn learnts_list(&self) -> usize {
        self.learnts_list.len()
    }

    pub fn decrease<F: FnMut(&Clause) -> ()>(
        &mut self,
        cc: &mut ClauseConstructor,
        model: &mut Model,
        mut notify: F,
    ) {
        self.learnts_list.sort_by(|&rx, &ry| {
            let x = cc.cc_show(rx);
            let y = cc.cc_show(ry);

            if x.len() == 2 && y.len() == 2 {
                Ordering::Equal
            } else if x.len() == 2 {
                Ordering::Greater
            } else if y.len() == 2 {
                Ordering::Less
            } else {
                x.cl_get_org_dt().partial_cmp(&y.cl_get_org_dt()).unwrap()
            }
        });
        {
            let index_lim = self.learnts_list.len() / 2;
            let extra_lim = self.cla_inc / self.learnts_list.len() as f64; 
            let statistics = &mut self.statistics;

            let mut i = 0;
            self.learnts_list.retain(move |&cr| {
                if cc.cl_is_del(cr) {
                    i += 1;
                    return false;
                }

                let remove = {
                    let c = cc.cc_show(cr);
                    let remove = c.len() > 2 && !model.model_clause_is_locked(cc, cr)
                        && (i < index_lim || c.cl_get_org_dt() < extra_lim);

                    if remove {
                        notify(c);
                        statistics.del(c);
                    }

                    remove
                };

                i += 1;
                if remove {
                    cc.cc_clear(cr);
                    false
                } else {
                    true
                }
            });
        }
    }

    fn change_clause_ref<F: FnMut(&Clause) -> ()>(
        statistics: &mut Statistics,
        cc: &mut ClauseConstructor,
        model: &mut Model,
        notify: &mut F,
        cr: RefToClause,
    ) -> bool {
        if cc.cl_is_del(cr) {
            false
        } else if chk_model(cc.cc_show(cr), model) {
            notify(cc.cc_show(cr));
            statistics.del(cc.cc_show(cr));
            cc.cc_clear(cr);
            false
        } else {
            let c = cc.cc_edit(cr);
            assert!({
                let (c0, c1) = c.cl_get_hd_touple();
                model.is_notSet(c0.var_map()) && model.is_notSet(c1.var_map())
            });
            c.cl_keep_suffix(2, |&var_lit| !model.is_assigned_neg(var_lit));
            true
        }
    }

    pub fn del_sat<F: FnMut(&Clause) -> ()>(
        &mut self,
        cc: &mut ClauseConstructor,
        model: &mut Model,
        mut notify: F,
    ) {
        let statistics = &mut self.statistics;
        self.learnts_list.retain(|&cr| {
            Self::change_clause_ref(statistics, cc, model, &mut notify, cr)
        });
        if self.settings.del_sat {
            self.clauses_list.retain(|&cr| {
                Self::change_clause_ref(statistics, cc, model, &mut notify, cr)
            });
        }
    }

    pub fn model_relocate_firstlvl(&mut self, from: &mut ClauseConstructor, to: &mut ClauseConstructor) {
        {
            let mut j = 0;
            for i in 0..self.learnts_list.len() {
                if let Some(cr) = from.cc_ref_to(to, self.learnts_list[i]) {
                    self.learnts_list[j] = cr;
                    j += 1;
                }
            }
            self.learnts_list.truncate(j);
        }
        {
            let mut j = 0;
            for i in 0..self.clauses_list.len() {
                if let Some(cr) = from.cc_ref_to(to, self.clauses_list[i]) {
                    self.clauses_list[j] = cr;
                    j += 1;
                }
            }
            self.clauses_list.truncate(j);
        }
    }
}
