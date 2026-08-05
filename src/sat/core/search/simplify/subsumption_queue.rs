use std::collections::vec_deque::VecDeque;
use sat::Types::Lit;
use sat::Types::model::Model;
use sat::Types::clause::*;


pub struct SubsumQueue {
    simp_subsumqueue: VecDeque<RefToClause>,
    bwdsub_assigns: usize,
}

pub enum SubsumpTask {
    Clause(RefToClause),
    Assign(Lit),
}

impl SubsumQueue {
    pub fn new() -> Self {
        SubsumQueue {
            simp_subsumqueue: VecDeque::new(),
            bwdsub_assigns: 0,
        }
    }

    pub fn pop(&mut self, cc: &ClauseConstructor, model: &Model) -> Option<SubsumpTask> {
        loop {
            match self.simp_subsumqueue.pop_front() {
                Some(cr) => if !cc.cl_is_del(cr) {
                    return Some(SubsumpTask::Clause(cr));
                },

                None if self.bwdsub_assigns < model.get_first_lvl_ass_num() => {
                    let var_lit = model.model_ass_index(self.bwdsub_assigns);
                    self.bwdsub_assigns += 1;
                    return Some(SubsumpTask::Assign(var_lit));
                }

                None => {
                    return None;
                }
            }
        }
    }

    pub fn push(&mut self, cr: RefToClause) {
        self.simp_subsumqueue.push_back(cr);
    }

    pub fn len(&self) -> usize {
        self.simp_subsumqueue.len()
    }

    pub fn is_empty(&self) -> bool {
        self.simp_subsumqueue.is_empty()
    }

    pub fn ss_ass_left(&self, model: &Model) -> usize {
        model.get_first_lvl_ass_num() - self.bwdsub_assigns
    }

    pub fn clear(&mut self, model: &Model) {
        self.simp_subsumqueue.clear();
        self.bwdsub_assigns = model.get_first_lvl_ass_num();
    }

    pub fn reflag_changed(&mut self, cc: &mut ClauseConstructor, src: bool) {
        for &cr in self.simp_subsumqueue.iter() {
            let c = cc.cc_edit(cr);
            if c.cl_is_changed() == src {
                c.cl_set_changed(!src);
            }
        }
    }

    pub fn model_relocate_firstlvl(&mut self, from: &mut ClauseConstructor, to: &mut ClauseConstructor) {
        self.simp_subsumqueue.retain(|&cr| !from.cl_is_del(cr));
        for cr in self.simp_subsumqueue.iter_mut() {
            *cr = from.cc_ref_to(to, *cr).unwrap();
        }
    }
}
