use sat::Types::{Lit, Var, VarMap};
use sat::Types::model::*;
use sat::Types::clause::*;
use sat::Types::util::*;
use super::{RestartSearchEnum, SearchSettings, SearchEngine};
use super::super::budget::Budget;
use self::subsumption_queue::*;

pub mod elim_clauses;
mod elim_queue;
mod subsumption_queue;


pub struct SimpSetting {
    pub roshd: usize, 
    pub cl_limit: i32, 
    pub subsum_limit: i32, 
    pub collect_garbage_frequency: f64, 
    pub is_asymm: bool,        
    pub is_elim: bool,         
}

impl Default for SimpSetting {
    fn default() -> Self {
        SimpSetting {
            roshd: 0,
            cl_limit: 20,
            subsum_limit: 1000,
            collect_garbage_frequency: 0.5,
            is_asymm: true,
            is_elim: true,
        }
    }
}


#[derive(Default)]
struct Statistics {
    combine: u64,
    asymm_number: u64,
    elim_number: u64,
}


pub struct Simp {
    settings: SimpSetting,
    statistics: Statistics,
    simp_variable_status: VarMap<elim_queue::VarStatus>,
    simp_variable_occurs: elim_queue::OccLists,
    simp_elimination: elim_queue::ElimBoundedQueue,
    cl_is_changed: VarMap<i8>,
    simp_changed_num: usize,
    simp_subsumqueue: SubsumQueue,
}

impl Simp {
    pub fn new(settings: SimpSetting) -> Self {
        Simp {
            settings,
            statistics: Statistics::default(),
            simp_variable_status: VarMap::new(),
            simp_variable_occurs: elim_queue::OccLists::new(),
            simp_elimination: elim_queue::ElimBoundedQueue::new(),
            cl_is_changed: VarMap::new(),
            simp_changed_num: 0,
            simp_subsumqueue: SubsumQueue::new(),
        }
    }

    pub fn simp_ini_var(&mut self, v: Var) {
        self.simp_variable_status.insert(
            &v,
            elim_queue::VarStatus {
                freezed: 0,
                var_status_elim: 0,
            },
        );
        self.simp_variable_occurs.simp_ini_var(&v);
        self.cl_is_changed.insert(&v, 0);
        self.simp_elimination.simp_ini_var(v);
    }

    pub fn simp_add_cl(&mut self, operation: &mut SearchEngine, ps: &[Lit]) -> bool {
        for l in ps.iter() {
            assert_eq!(self.simp_variable_status[&l.var_map()].var_status_elim, 0);
        }
        match operation.simp_add_cl(ps) {
            super::ClauseRestartEnum::UNSAT => false,
            super::ClauseRestartEnum::CONSUMED => true,
            super::ClauseRestartEnum::ADDED(c, cr) => {
                self.simp_subsumqueue.push(cr);

                for &var_lit in c.cl_get_dt_list() {
                    self.simp_variable_occurs.push_occ(&var_lit.var_map(), cr);
                    self.cl_is_changed[&var_lit.var_map()] = 1;
                    self.simp_changed_num += 1;
                    self.simp_elimination.update_lit_acc(&var_lit, 1);
                }

                true
            }
        }
    }

    pub fn simp_solve_lim(
        &mut self,
        mut operation: SearchEngine,
        ss: &SearchSettings,
        budget: &Budget,
        elimclauses: &mut elim_clauses::ClauseElimination,
        assump_list: &[Lit],
    ) -> RestartSearchEnum {
        let mut extra_frozen: Vec<Var> = Vec::new();
        for var_lit in assump_list.iter() {
            let ref mut st = self.simp_variable_status[&var_lit.var_map()];
            assert_eq!(st.var_status_elim, 0);
            if st.freezed == 0 {
                st.freezed = 1;
                extra_frozen.push(var_lit.var_map());
            }
        }
        if operation.se_procedure() && self.elim_function(&mut operation, budget, elimclauses) {
            match operation.search(ss, budget, assump_list) {
                RestartSearchEnum::BROKEN(prog, ns) => {
                    for &v in extra_frozen.iter() {
                        self.simp_variable_status[&v].freezed = 0;
                        self.simp_elimination.re_equip_elim_heap(v, &self.simp_variable_status, &ns.model);
                    }

                    RestartSearchEnum::BROKEN(prog, ns)
                }

                other => other,
            }
        } else {
            RestartSearchEnum::UNSAT(operation.statistics())
        }
    }

    pub fn elim_function(
        &mut self,
        operation: &mut SearchEngine,
        budget: &Budget,
        elimclauses: &mut elim_clauses::ClauseElimination,
    ) -> bool {
        while self.simp_changed_num > 0 || self.simp_subsumqueue.ss_ass_left(&operation.model) > 0
            || self.simp_elimination.len() > 0
        {
            self.collect_changed_cl(&mut operation.cc);

            if !self.back_subsums_resolution(operation, budget, true) {
                return false;
            }
            if budget.canceled() {
                assert_eq!(self.simp_subsumqueue.ss_ass_left(&operation.model), 0);
                assert!(self.simp_subsumqueue.is_empty());
                assert_eq!(self.simp_changed_num, 0);
                self.simp_elimination.clear();
                return true;
            }

           
            let mut cnt = 0;
            while let Some(var_map) = self.simp_elimination.pop() {
                if budget.canceled() {
                    break;
                }
                if self.simp_variable_status[&var_map].var_status_elim == 0 && operation.model.is_notSet(var_map) {
                    

                    if self.settings.is_asymm {
                        let was_frozen = self.simp_variable_status[&var_map].freezed;
                        self.simp_variable_status[&var_map].freezed = 1;
                        if !self.is_asymetric_var(operation, budget, var_map) {
                            return false;
                        }
                        self.simp_variable_status[&var_map].freezed = was_frozen;
                    }
                    if self.settings.is_elim && operation.model.is_notSet(var_map)
                        && self.simp_variable_status[&var_map].freezed == 0
                        && !self.eliminate_var(operation, budget, elimclauses, var_map)
                    {
                        return false;
                    }

                    if operation.cc.cc_chk_garbg(self.settings.collect_garbage_frequency) {
                        self.garbage_collector(operation);
                    }
                }

                cnt += 1;
            }

            assert!(self.simp_subsumqueue.is_empty());
        }

        true
    }

    fn is_asymetric_var(&mut self, operation: &mut SearchEngine, budget: &Budget, v: Var) -> bool {
        let cls = {
            let cls = self.simp_variable_occurs.searching(&v, &operation.cc);
            if !operation.model.is_notSet(v) || cls.len() == 0 {
                return true;
            }
            cls.clone()
        };

        let mut bug = false;
        for &cr in cls.iter() {
            if bug {
                bug = false;
                continue;
            }

            if let Some(l) = asymm_function(operation, v, cr) {
                if operation.cc.cc_show(cr).len() > 2 {
                    bug = true;
                }

                self.statistics.asymm_number += 1;
                if !self.strng_clause(operation, cr, l) {
                    return false;
                }
            }
        }

        self.back_subsums_resolution(operation, budget, false)
    }

    fn del_clause(&mut self, operation: &mut SearchEngine, cr: RefToClause) {
        for &var_lit in operation.cc.cc_show(cr).cl_get_dt_list() {
            self.simp_elimination.update_lit_acc(&var_lit, -1);
            self.simp_elimination
                .re_equip_elim_heap(var_lit.var_map(), &self.simp_variable_status, &operation.model);
            self.simp_variable_occurs.occ_impure(&var_lit.var_map());
        }

        operation.se_w_list.clear_watch_list_reference_lazy(operation.cc.cc_show(cr));
        operation.search_engine_clause_list.del_clause(&mut operation.cc, cr);
    }

    fn strng_clause(&mut self, operation: &mut SearchEngine, cr: RefToClause, l: Lit) -> bool {
        assert!(operation.model.model_is_first_lvl());
        self.simp_subsumqueue.push(cr);
        let len = operation.cc.cc_show(cr).len();
        if len == 2 {
            self.del_clause(operation, cr);
            let unit = {
                let c = operation.cc.cc_edit(cr);
                c.cl_strngth(l);
                c.head()
            }; 
            model_tray_ass(&mut operation.model, unit, None)
                && operation
                    .se_w_list
                    .two_watch_literal_propagate(&mut operation.cc, &mut operation.model)
                    .is_none()
        } else {
            operation.se_w_list.clear_watch_list_reference(operation.cc.cc_show(cr), cr);
            operation.search_engine_clause_list.edit_clause(&mut operation.cc, cr, |c| {
                c.cl_strngth(l);
                assert_eq!(c.len(), len - 1);
            });
            operation.se_w_list.add_to_watch_list(operation.cc.cc_show(cr), cr);

            self.simp_variable_occurs.remove_occ(&l.var_map(), cr);
            self.simp_elimination.update_lit_acc(&l, -1);
            self.simp_elimination
                .re_equip_elim_heap(l.var_map(), &self.simp_variable_status, &operation.model);
            true
        }
    }

    fn eliminate_var(
        &mut self,
        operation: &mut SearchEngine,
        budget: &Budget,
        elimclauses: &mut elim_clauses::ClauseElimination,
        v: Var,
    ) -> bool {
        assert!({
            let ref st = self.simp_variable_status[&v];
            st.freezed == 0 && st.var_status_elim == 0
        });
        assert!(operation.model.is_notSet(v));
        let cls = self.simp_variable_occurs.searching(&v, &operation.cc).clone();
        let mut pos = Vec::new();
        let mut neg = Vec::new();
        for &cr in cls.iter() {
            for l in operation.cc.cc_show(cr).cl_get_dt_list() {
                if l.var_map() == v {
                    if l.sign() {
                        neg.push(cr);
                    } else {
                        pos.push(cr);
                    }
                    break;
                }
            }
        }
        let mut cnt = 0;
        for &pr in pos.iter() {
            for &nr in neg.iter() {
                self.statistics.combine += 1;
                if let Some(resolvent) = combine(v, operation.cc.cc_show(pr), operation.cc.cc_show(nr)) {
                    cnt += 1;
                    if cnt > cls.len() + self.settings.roshd
                        || (self.settings.cl_limit != -1
                            && (resolvent.len() as i32) > self.settings.cl_limit)
                    {
                        return true;
                    }
                }
            }
        }
        self.simp_variable_status[&v].var_status_elim = 1;
        operation.se_decision_heur.set_dec_var(v, false);
        self.statistics.elim_number += 1;

        if pos.len() > neg.len() {
            for &cr in neg.iter() {
                elimclauses.mk_elim_clause(v, operation.cc.cc_show(cr));
            }
            elimclauses.make_elimination_unit(v.var_set_pos());
        } else {
            for &cr in pos.iter() {
                elimclauses.mk_elim_clause(v, operation.cc.cc_show(cr));
            }
            elimclauses.make_elimination_unit(v.var_set_neg());
        }

        for &cr in cls.iter() {
            self.del_clause(operation, cr);
        }
        for &pr in pos.iter() {
            for &nr in neg.iter() {
                self.statistics.combine += 1;
                if let Some(resolvent) = combine(v, operation.cc.cc_show(pr), operation.cc.cc_show(nr)) {
                    if !self.simp_add_cl(operation, &resolvent[..]) {
                        return false;
                    }
                }
            }
        }
        self.simp_variable_occurs.clear_var(&v);
        operation.se_w_list.watches_clear_var(v);

        self.back_subsums_resolution(operation, budget, false)
    }
    fn back_subsums_resolution(
        &mut self,
        operation: &mut SearchEngine,
        budget: &Budget,
        verbose: bool,
    ) -> bool {
        assert!(operation.model.model_is_first_lvl());

        let mut cnt = 0u64;
        let mut subsumed = 0u64;
        let mut deleted_literals = 0u64;

        while let Some(job) = self.simp_subsumqueue.pop(&operation.cc, &operation.model) {
            if budget.canceled() {
                self.simp_subsumqueue.clear(&operation.model);
                break;
            }
            cnt += 1;
            match job {
                SubsumpTask::Assign(unit) => {
                    for &cj in self.simp_variable_occurs.searching(&unit.var_map(), &operation.cc).clone().iter() {
                        if {
                            let c = operation.cc.cc_show(cj);
                            !c.cl_is_del()
                                && (self.settings.subsum_limit == -1
                                    || (c.len() as i32) < self.settings.subsum_limit)
                        } {
                            match subs_unit(unit, operation.cc.cc_show(cj)) {
                                Subsums::Diff => {}

                                Subsums::Ext => {
                                    subsumed += 1;
                                    self.del_clause(operation, cj);
                                }

                                Subsums::LitS(l) => {
                                    deleted_literals += 1;
                                    if !self.strng_clause(operation, cj, !l) {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                }

                SubsumpTask::Clause(cr) => {
                    let best = {
                        let c = operation.cc.cc_show(cr);
                        let mut best = c.head().var_map();
                        for &var_lit in c.cl_get_dt_list_from(1) {
                            if self.simp_variable_occurs.num_occ_impure(var_lit.var_map()) < self.simp_variable_occurs.num_occ_impure(best) {
                                best = var_lit.var_map();
                            }
                        }
                        best
                    };

                    for &cj in self.simp_variable_occurs.searching(&best, &operation.cc).clone().iter() {
                        if operation.cc.cl_is_del(cr) {
                            break;
                        }

                        if cj != cr && {
                            let c = operation.cc.cc_show(cj);
                            !c.cl_is_del()
                                && (self.settings.subsum_limit == -1
                                    || (c.len() as i32) < self.settings.subsum_limit)
                        } {
                            match Subsums(operation.cc.cc_show(cr), operation.cc.cc_show(cj)) {
                                Subsums::Diff => {}

                                Subsums::Ext => {
                                    subsumed += 1;
                                    self.del_clause(operation, cj);
                                }

                                Subsums::LitS(l) => {
                                    deleted_literals += 1;
                                    if !self.strng_clause(operation, cj, !l) {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        true
    }

    fn collect_changed_cl(&mut self, cc: &mut ClauseConstructor) {
        if self.simp_changed_num == 0 {
            return;
        }

        self.simp_subsumqueue.reflag_changed(cc, false);

        for (v, cl_is_changed) in self.cl_is_changed.iter_mut() {
            if *cl_is_changed != 0 && self.simp_variable_status[&v].var_status_elim == 0 {
                for &cr in self.simp_variable_occurs.searching(&v, cc) {
                    let c = cc.cc_edit(cr);
                    if !c.cl_is_changed() {
                        self.simp_subsumqueue.push(cr);
                        c.cl_set_changed(true);
                    }
                }
                *cl_is_changed = 0;
            }
        }

        self.simp_subsumqueue.reflag_changed(cc, true);
        self.simp_changed_num = 0;
    }

    fn garbage_collector(&mut self, operation: &mut SearchEngine) {
        let mut to = ClauseConstructor::cc_new(&operation.cc);
        self.model_relocate_firstlvl(&mut operation.cc, &mut to);
        operation.model_relocate_firstlvl(to);
    }

    fn model_relocate_firstlvl(&mut self, from: &mut ClauseConstructor, to: &mut ClauseConstructor) {
        self.simp_variable_occurs.model_relocate_firstlvl(from, to);
        self.simp_subsumqueue.model_relocate_firstlvl(from, to);
    }

    pub fn off(operation: &mut SearchEngine) {
        operation.search_engine_clause_list.settings.del_sat = true;
        operation.cc.set_extra_clause_field(false);
        operation.se_decision_heur.reconstruct_heap_ord(&operation.model);
        operation.garbage_collector();
    }

    pub fn on(operation: &mut SearchEngine) {
        operation.cc.set_extra_clause_field(true);
        operation.search_engine_clause_list.settings.del_sat = false;
    }
}


fn asymm_function(operation: &mut SearchEngine, v: Var, cr: RefToClause) -> Option<Lit> {
    assert!(operation.model.model_is_first_lvl());

    let l = {
        let c = operation.cc.cc_show(cr);
        if c.cl_is_del() || chk_model(c, &operation.model) {
            return None;
        }

        operation.model.make_dec_lvl();

        let mut vl = None;
        for &var_lit in c.cl_get_dt_list() {
            if v == var_lit.var_map() {
                vl = Some(var_lit);
            } else if operation.model.is_notSet(var_lit.var_map()) {
                operation.model.model_ass_literal(!var_lit, None);
            }
        }

        vl.unwrap()
    };

    let res = operation
        .se_w_list
        .two_watch_literal_propagate(&mut operation.cc, &mut operation.model);
    operation.comback_to_given_decision_lvl(FIRST_LEVEL);
    res.map(|_| l)
}
