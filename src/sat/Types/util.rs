use super::{Lit, Var};
use super::model::*;
use super::clause::*;


pub fn chk_model(c: &Clause, s: &Model) -> bool {
    for &var_lit in c.cl_get_dt_list() {
        if s.is_assigned_pos(var_lit) {
            return true;
        }
    }
    false
}


pub fn combine(v: Var, _ps: &Clause, _qs: &Clause) -> Option<Vec<Lit>> {
    let (ps, qs) = if _ps.len() < _qs.len() {
        (_qs, _ps)
    } else {
        (_ps, _qs)
    };

    let mut res = Vec::new();
    for &qsi in qs.cl_get_dt_list() {
        if qsi.var_map() != v {
            let mut ok = true;

            for &psj in ps.cl_get_dt_list() {
                if psj.var_map() == qsi.var_map() {
                    if psj == !qsi {
                        return None;
                    } else {
                        ok = false;
                        break;
                    }
                }
            }

            if ok {
                res.push(qsi);
            }
        }
    }

    for &psi in ps.cl_get_dt_list() {
        if psi.var_map() != v {
            res.push(psi);
        }
    }

    Some(res)
}
