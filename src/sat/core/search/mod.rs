use sat;
use sat::Types::{Lit, LitMap, Var};
use sat::Types::clause::*;
use sat::Types::model::*;
use self::conflict::{ContextAnalyze, ConflictCMM, Conflict};
use self::decision_heuristic::{DecisionHeuristic, DecisionSetting};
use super::budget;

pub mod conflict;
pub mod clause_db;
pub mod decision_heuristic;
pub mod simplify;
mod util;
mod watches;


#[derive(Clone, Copy, Debug)]
pub struct RestartSetting {
    pub restart_setting_luby: bool,
    pub restart_limit: f64, 
    pub restart_setting_increment: f64,
}

impl Default for RestartSetting {
    fn default() -> Self {
        RestartSetting {
            restart_setting_luby: true,
            restart_limit: 100.0,
            restart_setting_increment: 2.0,
        }
    }
}

impl RestartSetting {
    pub fn restart_conflict(&self, restarts: u32) -> u64 {
        let rest_base = if self.restart_setting_luby {
            util::luby(self.restart_setting_increment, restarts)
        } else {
            self.restart_setting_increment.powi(restarts as i32)
        };

        (rest_base * self.restart_limit) as u64
    }
}


#[derive(Clone, Copy, Debug)]
pub struct LearningSetting {
    pub learning_setting_min_learn: i32, 
    pub hdc_learnt_size_fc: f64, 
    pub hdc_learnt_size_inc: f64,
    pub adj_size_start_conflict: i32,
    pub adj_size_conflict_inc: f64,
}

impl Default for LearningSetting {
    fn default() -> Self {
        LearningSetting {
            learning_setting_min_learn: 0,
            hdc_learnt_size_fc: 1.0 / 3.0,
            hdc_learnt_size_inc: 1.1,
            adj_size_start_conflict: 100,
            adj_size_conflict_inc: 1.5,
        }
    }
}


struct LearningLimitor {
    settings: LearningSetting,
    limit_max_learnt_clause: f64,
    limit_size_adjust_clause_conflict: f64,
    limit_size_adjust_cond: i32,
}

impl LearningLimitor {
    pub fn new(settings: LearningSetting) -> Self {
        LearningLimitor {
            settings,
            limit_max_learnt_clause: 0.0,
            limit_size_adjust_clause_conflict: 0.0,
            limit_size_adjust_cond: 0,
        }
    }

    pub fn reset(&mut self, clauses_list: usize) {
        self.limit_max_learnt_clause = ((clauses_list as f64) * self.settings.hdc_learnt_size_fc)
            .max(self.settings.learning_setting_min_learn as f64);
        self.limit_size_adjust_clause_conflict = self.settings.adj_size_start_conflict as f64;
        self.limit_size_adjust_cond = self.settings.adj_size_start_conflict;
    }

    pub fn bump(&mut self) -> bool {
        self.limit_size_adjust_cond -= 1;
        if self.limit_size_adjust_cond == 0 {
            self.limit_size_adjust_clause_conflict *= self.settings.adj_size_conflict_inc;
            self.limit_size_adjust_cond = self.limit_size_adjust_clause_conflict as i32;
            self.limit_max_learnt_clause *= self.settings.hdc_learnt_size_inc;
            true
        } else {
            false
        }
    }

    pub fn get_limit_max_learnt_clause(&self) -> f64 {
        self.limit_max_learnt_clause
    }
}


struct SimpLimits {
    simp_list_top_lvl: Option<usize>, 
    simp_list_propositions: u64,
}

impl SimpLimits {
    pub fn new() -> Self {
        SimpLimits {
            simp_list_top_lvl: None,
            simp_list_propositions: 0,
        }
    }

    pub fn skip(&self, model: usize, wl_unit_prop: u64) -> bool {
        Some(model) == self.simp_list_top_lvl || wl_unit_prop < self.simp_list_propositions
    }

    pub fn simp_set_coming(&mut self, model: usize, wl_unit_prop: u64, prop_limit: u64) {
        self.simp_list_top_lvl = Some(model);
        self.simp_list_propositions = wl_unit_prop + prop_limit;
    }
}


#[derive(Default)]
struct Statistics {
    slv: u64,
    starts: u64,
    decs: u64,
    conf: u64,
}


#[derive(Clone, Copy, Default, Debug)]
pub struct SearchSettings {
    pub restart: RestartSetting,
    pub learn: LearningSetting,
}


pub enum ClauseRestartEnum<'c> {
    UNSAT,
    CONSUMED,
    ADDED(&'c Clause, RefToClause),
}


pub enum RestartSearchEnum {
    UNSAT(sat::Statistics),
    SAT(Model, sat::Statistics),
    BROKEN(f64, SearchEngine),
}


pub struct SearchingPlan {
    pub garb_freq: f64, 
    pub chk_clause_implied: bool, 
}

impl Default for SearchingPlan {
    fn default() -> Self {
        SearchingPlan {
            garb_freq: 0.20,
            chk_clause_implied: false,
        }
    }
}


enum RestartLEnum {
    Restart,
    UNSAT,
    SAT,
    BROKEN(f64),
    AssumpConf(LitMap<()>),
}


pub struct SearchEngine {
    settings: SearchingPlan,
    statistics: Statistics,
    cc: ClauseConstructor,
    search_engine_clause_list: clause_db::ClauseList,
    model: Model,      
    se_w_list: watches::WatchList, 
    se_decision_heur: DecisionHeuristic,
    se_context_anl: ContextAnalyze,
    se_simp_limit: SimpLimits,
}

impl SearchEngine {
    pub fn new(
        settings: SearchingPlan,
        db_set: clause_db::ClauseListPlan,
        heur_set: DecisionSetting,
        ConflictCMM: ConflictCMM,
    ) -> Self {
        SearchEngine {
            settings,
            statistics: Statistics::default(),
            cc: ClauseConstructor::new_empty(),
            search_engine_clause_list: clause_db::ClauseList::new(db_set),
            model: Model::new(),
            se_w_list: watches::WatchList::new(),
            se_decision_heur: DecisionHeuristic::new(heur_set),
            se_context_anl: ContextAnalyze::new(ConflictCMM),
            se_simp_limit: SimpLimits::new(),
        }
    }

    pub fn get_var_num(&self) -> usize {
        self.model.get_var_num()
    }

    pub fn get_num_clauses(&self) -> usize {
        self.search_engine_clause_list.statistics.num_clauses
    }

    pub fn make_var(&mut self, upol: Option<bool>, dvar: bool) -> Var {
        let v = self.model.make_var();
        self.se_w_list.simp_ini_var(v);
        self.se_decision_heur.simp_ini_var(v, upol, dvar);
        self.se_context_anl.simp_ini_var(v);
        v
    }

    pub fn simp_add_cl(&mut self, clause: &[Lit]) -> ClauseRestartEnum {
        if self.settings.chk_clause_implied && search_is_applied(self, &clause) {
            return ClauseRestartEnum::CONSUMED;
        }

        let ps = {
            let mut ps = clause.to_vec();
            ps.sort();
            ps.dedup();
            ps.retain(|&var_lit| !self.model.is_assigned_neg(var_lit));

            {
                let mut prev = None;
                for &var_lit in ps.iter() {
                    if self.model.is_assigned_pos(var_lit) || prev == Some(!var_lit) {
                        return ClauseRestartEnum::CONSUMED;
                    }
                    prev = Some(var_lit);
                }
            }

            ps.into_boxed_slice()
        };

        match ps.len() {
            0 => ClauseRestartEnum::UNSAT,

            1 => {
                self.model.model_ass_literal(ps[0], None);
                match self.se_w_list.two_watch_literal_propagate(&mut self.cc, &mut self.model) {
                    None => ClauseRestartEnum::CONSUMED,
                    Some(_) => ClauseRestartEnum::UNSAT,
                }
            }

            _ => {
                let (c, cr) = self.search_engine_clause_list.simp_add_cl(&mut self.cc, ps);
                self.se_w_list.add_to_watch_list(c, cr);
                ClauseRestartEnum::ADDED(c, cr)
            }
        }
    }

    pub fn se_procedure(&mut self) -> bool {
        if let None = self.se_w_list.two_watch_literal_propagate(&mut self.cc, &mut self.model) {
            self.simplify();
            true
        } else {
            false
        }
    }

    pub fn search(
        mut self,
        ss: &SearchSettings,
        budget: &budget::Budget,
        assump_list: &[Lit],
    ) -> RestartSearchEnum {
        info!("============================[ Search Statistics ]==============================");
        info!("| Conflicts |          ORIGINAL         |          hdc_learnt      | Progress |");
        info!("|           |    Vars  Clauses Literals |    Limit  Clauses Lit/Cl |          |");
        info!("===============================================================================");

        self.statistics.slv += 1;
        let mut hdc_learnt = LearningLimitor::new(ss.learn);
        hdc_learnt.reset(self.search_engine_clause_list.statistics.num_clauses);

        let mut curr_restarts = 0;
        loop {
            let restart_conflict = ss.restart.restart_conflict(curr_restarts);
            match self.lookup_recursion(restart_conflict, budget, &mut hdc_learnt, assump_list) {
                RestartLEnum::Restart => {
                    curr_restarts += 1;
                }

                RestartLEnum::SAT => {
                    info!("===============================================================================");
                    let statistics = self.statistics();
                    return RestartSearchEnum::SAT(self.model, statistics);
                }

                RestartLEnum::UNSAT => {
                    info!("===============================================================================");
                    return RestartSearchEnum::UNSAT(self.statistics());
                }

                RestartLEnum::AssumpConf(_) => {
                    // TODO: implement properly
                    self.comback_to_given_decision_lvl(FIRST_LEVEL);
                    info!("===============================================================================");
                    return RestartSearchEnum::UNSAT(self.statistics());
                }

                RestartLEnum::BROKEN(c) => {
                    self.comback_to_given_decision_lvl(FIRST_LEVEL);
                    info!("===============================================================================");
                    return RestartSearchEnum::BROKEN(c, self);
                }
            }
        }
    }

    fn lookup_recursion(
        &mut self,
        nof_conflicts: u64,
        budget: &budget::Budget,
        hdc_learnt: &mut LearningLimitor,
        assump_list: &[Lit],
    ) -> RestartLEnum {
        self.statistics.starts += 1;
        let confl_limit = self.statistics.conf + nof_conflicts;
        loop {
            if !self.propagate_learn_backtrack(hdc_learnt) {
                return RestartLEnum::UNSAT;
            }
            if !budget.inside(self.statistics.conf, self.se_w_list.wl_unit_prop) {
                let model_clc_prog = model_clc_prog(&self.model);
                self.comback_to_given_decision_lvl(FIRST_LEVEL);
                return RestartLEnum::BROKEN(model_clc_prog);
            }

            if self.statistics.conf >= confl_limit {
                self.comback_to_given_decision_lvl(FIRST_LEVEL);
                return RestartLEnum::Restart;
            }
            self.simplify();

            if (self.search_engine_clause_list.learnts_list() as f64)
                >= hdc_learnt.get_limit_max_learnt_clause() + (self.model.get_num_assign_var() as f64)
            {
                {
                    let se_w_list = &mut self.se_w_list;
                    self.search_engine_clause_list.decrease(&mut self.cc, &mut self.model, move |c| {
                        se_w_list.clear_watch_list_reference_lazy(c);
                    });
                }
                if self.cc.cc_chk_garbg(self.settings.garb_freq) {
                    self.garbage_collector();
                }
            }

            let next = {
                let mut next = None;
                while self.model.get_dec_lvl().offset() < assump_list.len() {
                    let p = assump_list[self.model.get_dec_lvl().offset()];
                    match self.model.model_lit_status(p) {
                        LitStatus::True => {
                            self.model.make_dec_lvl();
                        }
                        LitStatus::False => {
                            let conflict = self.se_context_anl.conflict_final_chk(&self.cc, &self.model, !p);
                            return RestartLEnum::AssumpConf(conflict);
                        }
                        LitStatus::NS => {
                            next = Some(p);
                            break;
                        }
                    }
                }

                if let None = next {
                    self.statistics.decs += 1;
                    match self.se_decision_heur.choose_beanch_by_lit(&self.model) {
                        Some(n) => next = Some(n),
                        None => {
                            return RestartLEnum::SAT;
                        } 
                    };
                }

                next.unwrap()
            };
            self.model.make_dec_lvl();
            self.model.model_ass_literal(next, None);
        }
    }

    fn propagate_learn_backtrack(&mut self, hdc_learnt: &mut LearningLimitor) -> bool {
        while let Some(confl) = self.se_w_list.two_watch_literal_propagate(&mut self.cc, &mut self.model) {
            self.statistics.conf += 1;

            match self.se_context_anl.se_context_anl(
                &self.model,
                &mut self.cc,
                confl,
                {
                    let se_decision_heur = &mut self.se_decision_heur;
                    move |v| se_decision_heur.clear_activity(&v)
                },
                {
                    let search_engine_clause_list = &mut self.search_engine_clause_list;
                    move |cc, c| search_engine_clause_list.clear_activity(cc, c)
                },
            ) {
                Conflict::FirstUIP => {
                    return false;
                }

                Conflict::Unit(lvl, unit) => {
                    self.comback_to_given_decision_lvl(lvl);
                    self.model.model_ass_literal(unit, None);
                }

                Conflict::Learned(lvl, var_lit, clause) => {
                    self.comback_to_given_decision_lvl(lvl);
                    let (c, cr) = self.search_engine_clause_list.pupolate_clause_const(&mut self.cc, clause);
                    self.se_w_list.add_to_watch_list(c, cr);
                    self.model.model_ass_literal(var_lit, Some(cr));
                }
            }

            self.se_decision_heur.calc_dec();
            self.search_engine_clause_list.calc_dec();

            if hdc_learnt.bump() {
                info!(
                    "| {:9} | {:7} {:8} {:8} | {:8} {:8} {:6.0} | {:6.3} % |",
                    self.statistics.conf,
                    self.se_decision_heur.dec_vars - self.model.get_first_lvl_ass_num(),
                    self.search_engine_clause_list.statistics.num_clauses,
                    self.search_engine_clause_list.statistics.statistics_clause_lits,
                    hdc_learnt.get_limit_max_learnt_clause() as u64,
                    self.search_engine_clause_list.statistics.num_learnts,
                    (self.search_engine_clause_list.statistics.statistics_learnt__literals as f64) / (self.search_engine_clause_list.statistics.num_learnts as f64),
                    model_clc_prog(&self.model) * 100.0
                );
            }
        }

        true
    }

    fn simplify(&mut self) {
        if !self.model.model_is_first_lvl()
            || self.se_simp_limit
                .skip(self.model.get_num_assign_var(), self.se_w_list.wl_unit_prop)
        {
            return;
        }

        {
            let se_w_list = &mut self.se_w_list;
            self.search_engine_clause_list
                .del_sat(&mut self.cc, &mut self.model, move |c| {
                    se_w_list.clear_watch_list_reference_lazy(c);
                });
        }
        if self.cc.cc_chk_garbg(self.settings.garb_freq) {
            self.garbage_collector();
        }

        self.se_decision_heur.reconstruct_heap_ord(&self.model);
        self.se_simp_limit.simp_set_coming(
            self.model.get_num_assign_var(),
            self.se_w_list.wl_unit_prop,
            self.search_engine_clause_list.statistics.statistics_clause_lits + self.search_engine_clause_list.statistics.statistics_learnt__literals,
        ); 
    }

    
    fn comback_to_given_decision_lvl(&mut self, target_level: DecLvl) {
        let ref mut se_decision_heur = self.se_decision_heur;
        let top_level = self.model.get_dec_lvl();
        self.model.model_rewind_until(target_level, |lvl, var_lit| {
            se_decision_heur.cancel(var_lit, lvl == top_level);
        });
    }

    fn garbage_collector(&mut self) {
        
        let to = ClauseConstructor::cc_new(&self.cc);
        self.model_relocate_firstlvl(to);
    }

    fn model_relocate_firstlvl(&mut self, mut to: ClauseConstructor) {
        self.se_w_list.model_relocate_firstlvl(&mut self.cc, &mut to);
        self.model.model_relocate_firstlvl(&mut self.cc, &mut to);
        self.search_engine_clause_list.model_relocate_firstlvl(&mut self.cc, &mut to);

        debug!(
            "|  Garbage collection:   {:12} bytes => {:12} bytes             |",
            self.cc.size(),
            to.size()
        );
        self.cc = to;
    }

    pub fn statistics(&self) -> sat::Statistics {
        sat::Statistics {
            slv: self.statistics.slv,
            restarts: self.statistics.starts,
            decs: self.statistics.decs,
            rnd_decisions: self.se_decision_heur.rnd_decisions,
            conf: self.statistics.conf,
            wl_unit_prop: self.se_w_list.wl_unit_prop,
            tot_literals: self.se_context_anl.tot_literals,
            del_literals: self.se_context_anl.max_literals - self.se_context_anl.tot_literals,
        }
    }
}


fn search_is_applied(search: &mut SearchEngine, c: &[Lit]) -> bool {
    assert!(search.model.model_is_first_lvl());

    search.model.make_dec_lvl();
    for &var_lit in c.iter() {
        match search.model.model_lit_status(var_lit) {
            LitStatus::True => {
                search.comback_to_given_decision_lvl(FIRST_LEVEL);
                return true;
            }
            LitStatus::NS => {
                search.model.model_ass_literal(!var_lit, None);
            }
            LitStatus::False => {}
        }
    }

    let result = search
        .se_w_list
        .two_watch_literal_propagate(&mut search.cc, &mut search.model)
        .is_some();
    search.comback_to_given_decision_lvl(FIRST_LEVEL);
    return result;
}
