use sat::Types::{Lit, LitMap, Var, VarMap};
use sat::Types::clause::*;
use sat::Types::model::*;


#[derive(PartialEq, Eq)]
pub enum ConflictCMM {
    None,
    Basic,
    Deep,
}

impl Default for ConflictCMM {
    fn default() -> Self {
        ConflictCMM::Deep
    }
}


#[derive(PartialEq, Eq, Clone, Copy, Debug)]
#[repr(u8)]
enum Visited {
    NS = 0,
    S = 1,
    R = 2,
    F = 3,
}


pub enum Conflict {
    FirstUIP,
    Unit(DecLvl, Lit),
    Learned(DecLvl, Lit, Box<[Lit]>),
}


pub struct ContextAnalyze {
    ConflictCMM: ConflictCMM,
    seen: VarMap<Visited>,
    analyze_toclear: Vec<Lit>,
    pub max_literals: u64,
    pub tot_literals: u64,
}

impl ContextAnalyze {
    pub fn new(ConflictCMM: ConflictCMM) -> ContextAnalyze {
        ContextAnalyze {
            ConflictCMM,
            seen: VarMap::new(),
            analyze_toclear: Vec::new(),
            max_literals: 0,
            tot_literals: 0,
        }
    }

    pub fn simp_ini_var(&mut self, v: Var) {
        self.seen.insert(&v, Visited::NS);
    }

    pub fn se_context_anl<BV, BC>(
        &mut self,
        model: &Model,
        cc: &mut ClauseConstructor,
        confl0: RefToClause,
        mut bump_var: BV,
        mut bump_cla: BC,
    ) -> Conflict
    where
        BV: FnMut(Var) -> (),
        BC: FnMut(&mut ClauseConstructor, RefToClause) -> (),
    {
        if model.model_is_first_lvl() {
            return Conflict::FirstUIP;
        }

        
        let mut out_learnt = Vec::new();

        {
            let mut confl = confl0;
            let mut path_c = 0;
            let mut index = model.get_num_assign_var();
            loop {
                bump_cla(cc, confl);

                for &q in cc.cc_show(confl)
                    .cl_get_dt_list_from(if confl == confl0 { 0 } else { 1 })
                {
                    let v = q.var_map();
                    if self.seen[&v] == Visited::NS {
                        let lvl = model.vardata(q).lvl;
                        if lvl > FIRST_LEVEL {
                            self.seen[&v] = Visited::S;
                            bump_var(v);
                            if lvl >= model.get_dec_lvl() {
                                path_c += 1;
                            } else {
                                out_learnt.push(q);
                            }
                        }
                    }
                }
                let pl = {
                    loop {
                        index -= 1;
                        if self.seen[&model.model_ass_index(index).var_map()] != Visited::NS {
                            break;
                        }
                    }
                    model.model_ass_index(index)
                };

                self.seen[&pl.var_map()] = Visited::NS;

                path_c -= 1;
                if path_c <= 0 {
                    out_learnt.insert(0, !pl);
                    break;
                }

                confl = model.vardata(!pl).cause.unwrap();
            }
        }
        self.analyze_toclear = out_learnt.clone();
        self.max_literals += out_learnt.len() as u64;
        match self.ConflictCMM {
            ConflictCMM::Deep => {
                out_learnt.retain(|&l| !self.conflict_del_lit_redund(cc, model, l));
            }
            ConflictCMM::Basic => {
                out_learnt.retain(|&l| !self.conflict_del_lit_redund_bs(cc, model, l));
            }
            ConflictCMM::None => {}
        }
        self.tot_literals += out_learnt.len() as u64;

        for l in self.analyze_toclear.iter() {
            self.seen[&l.var_map()] = Visited::NS;
        }
        if out_learnt.len() == 1 {
            Conflict::Unit(FIRST_LEVEL, out_learnt[0])
        } else {
            let mut max_i = 1;
            let mut max_level = model.vardata(out_learnt[1]).lvl;
            for i in 2..out_learnt.len() {
                let lvl = model.vardata(out_learnt[i]).lvl;
                if lvl > max_level {
                    max_i = i;
                    max_level = lvl;
                }
            }
            out_learnt.swap(1, max_i);
            Conflict::Learned(max_level, out_learnt[0], out_learnt.into_boxed_slice())
        }
    }

    fn conflict_del_lit_redund_bs(
        &self,
        cc: &ClauseConstructor,
        model: &Model,
        literal: Lit,
    ) -> bool {
        match model.vardata(literal).cause {
            None => false,
            Some(cr) => {
                for &var_lit in cc.cc_show(cr).cl_get_dt_list_from(1) {
                    if self.seen[&var_lit.var_map()] == Visited::NS
                        && model.vardata(var_lit).lvl > FIRST_LEVEL
                    {
                        return false;
                    }
                }
                true
            }
        }
    }
	
    fn conflict_del_lit_redund(&mut self, cc: &ClauseConstructor, model: &Model, literal: Lit) -> bool {
        assert!({
            let s = self.seen[&literal.var_map()];
            s == Visited::NS || s == Visited::S
        });

        let mut analyze_stack = match model.vardata(literal).cause {
            None => {
                return false;
            }
            Some(cr) => vec![(literal, cc.cc_show(cr).cl_get_dt_list_from(1))],
        };

        while let Some((p, cl_get_dt_list)) = analyze_stack.pop() {
            match cl_get_dt_list.split_first() {
                Some((&l, tail)) => {
                    analyze_stack.push((p, tail));
                    let ref vv = model.vardata(l);
                    let seen = self.seen[&l.var_map()];
                    if vv.lvl == FIRST_LEVEL || seen == Visited::S || seen == Visited::R {
                        continue;
                    }

                    match vv.cause {
                        Some(cr) if seen == Visited::NS => {
                            analyze_stack.push((l, cc.cc_show(cr).cl_get_dt_list_from(1)));
                        }

                        _ => {
                            for &(l, _) in analyze_stack.iter() {
                                if self.seen[&l.var_map()] == Visited::NS {
                                    self.seen[&l.var_map()] = Visited::F;
                                    self.analyze_toclear.push(l);
                                }
                            }
                            return false;
                        }
                    }
                }

                None => {
                    if self.seen[&p.var_map()] == Visited::NS {
                        self.seen[&p.var_map()] = Visited::R;
                        self.analyze_toclear.push(p);
                    }
                }
            }
        }

        true
    }

    pub fn conflict_final_chk(
        &mut self,
        cc: &ClauseConstructor,
        model: &Model,
        p: Lit,
    ) -> LitMap<()> {
        let mut out_conflict = LitMap::new();
        out_conflict.insert(&p, ());
        model.model_insp_until(FIRST_LEVEL, |var_lit| {
            if self.seen[&var_lit.var_map()] != Visited::NS {
                match model.vardata(var_lit).cause {
                    None => {
                        assert!(model.vardata(var_lit).lvl > FIRST_LEVEL);
                        out_conflict.insert(&!var_lit, ());
                    }

                    Some(cr) => for &var_lit in cc.cc_show(cr).cl_get_dt_list_from(1) {
                        if model.vardata(var_lit).lvl > FIRST_LEVEL {
                            self.seen[&var_lit.var_map()] = Visited::S;
                        }
                    },
                }
            }
        });

        out_conflict
    }
}
