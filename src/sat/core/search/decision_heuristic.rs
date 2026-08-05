use sat::Types::{Lit, Var, VarHeap, VarMap};
use sat::Types::model::Model;
use super::util;


#[derive(PartialEq, Eq)]
pub enum PhaseSaving {
    None,
    Limited,
    Full,
}


pub struct DecisionSetting {
    pub dc_var_dc: f64,
    pub random_seed: f64,
    pub random_var_freq: f64,
    pub phase_saving: PhaseSaving, 
    pub dc_rnd_polarities: bool,            
    pub rnd_init_act: bool,
}

impl Default for DecisionSetting {
    fn default() -> Self {
        DecisionSetting {
            dc_var_dc: 0.98,
            random_seed: 10000.0,
            random_var_freq: 0.0,
            phase_saving: PhaseSaving::Full,
            dc_rnd_polarities: false,
            rnd_init_act: false,
        }
    }
}


#[derive(Debug)]
struct DecVarM {
    polarity: bool,         
    self_def_pol: Option<bool>, 
    decision: bool, 
}

pub struct DecisionHeuristic {
    settings: DecisionSetting,
    var_inc: f64, 
    rnd: util::Rnd,
    var_map: VarMap<DecVarM>,
    cl_get_org_dt: VarMap<f64>,
    queue: VarHeap, 
    pub dec_vars: usize,
    pub rnd_decisions: u64,
}

impl DecisionHeuristic {
    pub fn new(settings: DecisionSetting) -> DecisionHeuristic {
        let seed = settings.random_seed;
        DecisionHeuristic {
            settings,
            var_inc: 1.0,
            rnd: util::Rnd::new(seed),
            var_map: VarMap::new(),
            cl_get_org_dt: VarMap::new(),
            queue: VarHeap::new(),
            dec_vars: 0,
            rnd_decisions: 0,
        }
    }

    pub fn simp_ini_var(&mut self, v: Var, upol: Option<bool>, dvar: bool) {
        self.cl_get_org_dt.insert(
            &v,
            if self.settings.rnd_init_act {
                self.rnd.frnd() * 0.00001
            } else {
                0.0
            },
        );
        self.var_map.insert(
            &v,
            DecVarM {
                polarity: true,
                self_def_pol: upol,
                decision: false,
            },
        );
        self.set_dec_var(v, dvar);
    }

    pub fn set_dec_var(&mut self, v: Var, b: bool) {
        let ref mut ln = self.var_map[&v];
        if b != ln.decision {
            if b {
                self.dec_vars += 1;
                let ref act = self.cl_get_org_dt;
                self.queue.insert(v, |a, b| act[a] > act[b]);
            } else {
                self.dec_vars -= 1;
            }
            ln.decision = b;
        }
    }

    pub fn cancel(&mut self, var_lit: Lit, top_level: bool) {
        let ref mut ln = self.var_map[&var_lit.var_map()];
        match self.settings.phase_saving {
            PhaseSaving::Full => {
                ln.polarity = var_lit.sign();
            }
            PhaseSaving::Limited if top_level => {
                ln.polarity = var_lit.sign();
            }
            _ => {}
        }
        if ln.decision {
            let ref act = self.cl_get_org_dt;
            self.queue.insert(var_lit.var_map(), |a, b| act[a] > act[b]);
        }
    }

    pub fn clear_activity(&mut self, v: &Var) {
        let new = self.cl_get_org_dt[v] + self.var_inc;
        if new > 1e100 {
            self.var_inc *= 1e-100;
            for (_, act) in self.cl_get_org_dt.iter_mut() {
                *act *= 1e-100;
            }
            self.cl_get_org_dt[v] = new * 1e-100;
        } else {
            self.cl_get_org_dt[v] = new;
        }

        let ref act = self.cl_get_org_dt;
        self.queue.update(v, |a, b| act[a] > act[b]);
    }

    pub fn calc_dec(&mut self) {
        self.var_inc *= 1.0 / self.settings.dc_var_dc;
    }

    pub fn reconstruct_heap_ord(&mut self, model: &Model) {
        let mut tmp = Vec::with_capacity(self.queue.len());
        for (v, vl) in self.var_map.iter() {
            if vl.decision && model.is_notSet(v) {
                tmp.push(v);
            }
        }

        let ref act = self.cl_get_org_dt;
        self.queue.make_heap_from(tmp, |a, b| act[a] > act[b]);
    }

    fn choose_beanch_by_var(&mut self, model: &Model) -> Option<Var> {
        if self.rnd.probability(self.settings.random_var_freq) && !self.queue.is_empty() {
            let v = self.queue[self.rnd.int_rnd(self.queue.len())];
            if model.is_notSet(v) && self.var_map[&v].decision {
                self.rnd_decisions += 1;
                return Some(v);
            }
        }
        while let Some(v) = {
            let ref act = self.cl_get_org_dt;
            self.queue.pop(|a, b| act[a] > act[b])
        } {
            if model.is_notSet(v) && self.var_map[&v].decision {
                return Some(v);
            }
        }

        None
    }

    pub fn choose_beanch_by_lit(&mut self, model: &Model) -> Option<Lit> {
        self.choose_beanch_by_var(model).map(|v| {
            let ref ln = self.var_map[&v];
            let s = match ln.self_def_pol {
                Some(s) => s,
                None if self.settings.dc_rnd_polarities => self.rnd.probability(0.5),
                None => ln.polarity,
            };
            v.var_lit(s)
        })
    }
}
