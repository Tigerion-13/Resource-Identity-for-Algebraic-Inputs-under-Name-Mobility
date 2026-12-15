theory RI_Completion_Record_Phases
  imports RI_Completion_Selected_Path
begin

text \<open>A generic finite-path phase split. Both the selected edge and the
suffix belong to the supplied record list. Invariants may hold only up to
SC; the caller supplies the actual single-edge reflection, not a path
existence hypothesis. No semantic relation is changed.\<close>
lemma ri_rc_b_record_first_event:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
    and I :: "'d ri_proc \<Rightarrow> bool"
    and D :: "'d ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_red_record \<Rightarrow> bool"
  assumes initial: "I P"
    and step: "\<And>Q W r. I Q \<Longrightarrow> ri_red_cert k G T Q W r \<Longrightarrow> I W \<or> D Q W r"
    and run: "ri_rc_b_record_path k G T P rs V"
  shows "I V \<or> (\<exists>pre r post Q W.
    rs = pre @ [r] @ post \<and> ri_rc_b_record_path k G T P pre Q \<and>
    I Q \<and> ri_red_cert k G T Q W r \<and> D Q W r \<and>
    ri_rc_b_record_path k G T W post V)"
  using run
proof (induction rule: ri_rc_b_record_path.induct)
  case PathNil
  show ?case by (rule disjI1, fact initial)
next
  case (PathSnoc rs Q V r)
  from PathSnoc.IH show ?case
  proof (elim disjE)
    assume old: "I Q"
    from step[OF old PathSnoc.hyps(2)] show ?thesis
    proof (elim disjE)
      assume pending: "I V"
      show ?thesis by (rule disjI1, fact pending)
    next
      assume selected: "D Q V r"
      show ?thesis
        by (rule disjI2, rule exI[where x=rs], rule exI[where x=r], rule exI[where x="[]"],
            rule exI[where x=Q], rule exI[where x=V], rule conjI, simp,
            rule conjI, fact PathSnoc.hyps(1), rule conjI, fact old,
            rule conjI, fact PathSnoc.hyps(2), rule conjI, fact selected, rule ri_rc_b_record_path.PathNil)
    qed
  next
    assume old: "\<exists>pre s post A B. rs = pre @ [s] @ post \<and>
      ri_rc_b_record_path k G T P pre A \<and> I A \<and>
      ri_red_cert k G T A B s \<and> D A B s \<and> ri_rc_b_record_path k G T B post Q"
    from old obtain pre s post A B where split_at: "rs = pre @ [s] @ post"
      and prefix_path: "ri_rc_b_record_path k G T P pre A" and pending: "I A"
      and selected_edge: "ri_red_cert k G T A B s" and selected: "D A B s"
      and suffix: "ri_rc_b_record_path k G T B post Q" by (elim exE conjE)
    have suffix_more: "ri_rc_b_record_path k G T B (post @ [r]) V"
      by (rule ri_rc_b_record_path.PathSnoc, fact suffix, fact PathSnoc.hyps(2))
    have split_more: "rs @ [r] = pre @ [s] @ (post @ [r])" by (simp only: split_at append_assoc)
    show ?thesis
      by (rule disjI2, rule exI[where x=pre], rule exI[where x=s], rule exI[where x="post @ [r]"],
          rule exI[where x=A], rule exI[where x=B], rule conjI, fact split_more,
          rule conjI, fact prefix_path, rule conjI, fact pending, rule conjI, fact selected_edge,
          rule conjI, fact selected, fact suffix_more)
  qed
qed

end
