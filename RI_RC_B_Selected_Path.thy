theory RI_RC_B_Selected_Path
  imports RI_RC_B_Selected_Name
begin

text \<open>A finite reduction record is a list of original certified edges.
  This is only a proof witness for the existing reduction star. It adds
  no reduction, transition, or observational equivalence rule.\<close>
inductive ri_rc_b_record_path ::
  "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_red_record list \<Rightarrow> 'd ri_proc \<Rightarrow> bool"
  for k G T P where
  PathNil: "ri_rc_b_record_path k G T P [] P"
| PathSnoc: "ri_rc_b_record_path k G T P rs Q \<Longrightarrow>
    ri_red_cert k G T Q V r \<Longrightarrow> ri_rc_b_record_path k G T P (rs @ [r]) V"

lemma ri_rc_b_record_path_forget:
  assumes run: "ri_rc_b_record_path k G T P rs V"
  shows "ri_red_star k G T P V"
  using run by (induction rule: ri_rc_b_record_path.induct)
    (auto intro: rtranclp.rtrancl_refl rtranclp.rtrancl_into_rtrancl ri_red_cert_forget)

lemma ri_rc_b_record_path_total:
  assumes run: "ri_red_star k G T P V"
  shows "\<exists>rs. ri_rc_b_record_path k G T P rs V"
  using run
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x="[]"], rule ri_rc_b_record_path.PathNil)
next
  case (step Q V)
  from step.IH obtain rs where old: "ri_rc_b_record_path k G T P rs Q" by (elim exE)
  from ri_red_cert_iff[THEN iffD1, OF step.hyps(2)] obtain r where edge: "ri_red_cert k G T Q V r" by (elim exE)
  show ?case by (rule exI[where x="rs @ [r]"], rule ri_rc_b_record_path.PathSnoc, fact old, fact edge)
qed

text \<open>The chosen communication occurs at a specific edge of the
  input record list. The source presentation may be changed by SC,
  but the selected record is a RecCong wrapper around that very edge.
  Prefix and suffix are sublists of the original record path.\<close>
theorem ri_rc_b_first_name_path:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPPar P (RIPNIn a b K Body))"
    and run: "ri_rc_b_record_path k G T (RIPPar P (RIPNIn a b K Body)) rs V"
  shows "(\<exists>A. ri_red_star k G T P A \<and> ri_sc G T (RIPPar A (RIPNIn a b K Body)) V) \<or>
    (\<exists>A U W pre r post c M d N.
      rs = pre @ [r] @ post \<and>
      ri_rc_b_record_path k G T (RIPPar P (RIPNIn a b K Body)) pre U \<and>
      ri_red_cert k G T U W r \<and> ri_rc_b_record_path k G T W post V \<and>
      ri_red_star k G T P A \<and> ri_sc G T (RIPPar A (RIPNIn a b K Body)) U \<and>
      ri_rc_b_selected_name k G T A a b K Body W (RIBRCong c M r d N))"
  using run
proof (induction rule: ri_rc_b_record_path.induct)
  case PathNil
  show ?case by (rule disjI1, rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, rule ri_sc.SCRef, fact wf)
next
  case (PathSnoc rs Q V r)
  from PathSnoc.IH show ?case
  proof (elim disjE)
    assume pending: "\<exists>A. ri_red_star k G T P A \<and> ri_sc G T (RIPPar A (RIPNIn a b K Body)) Q"
    from pending obtain A where body: "ri_red_star k G T P A"
      and sc: "ri_sc G T (RIPPar A (RIPNIn a b K Body)) Q" by (elim exE conjE)
    from ri_rc_b_record_pre_sc[OF sc PathSnoc.hyps(2)] obtain c M d N where
      edge: "ri_red_cert k G T (RIPPar A (RIPNIn a b K Body)) V (RIBRCong c M r d N)" by (elim exE)
    from ri_rc_b_pending_name_step[OF edge] show ?thesis
    proof (elim disjE)
      assume internal: "\<exists>A'. ri_red k G T A A' \<and> ri_sc G T (RIPPar A' (RIPNIn a b K Body)) V"
      from internal obtain A' where raw: "ri_red k G T A A'"
        and terminal_sc: "ri_sc G T (RIPPar A' (RIPNIn a b K Body)) V" by (elim exE conjE)
      have body': "ri_red_star k G T P A'" by (rule rtranclp.rtrancl_into_rtrancl, fact body, fact raw)
      show ?thesis by (rule disjI1, rule exI[where x=A'], rule conjI, fact body', fact terminal_sc)
    next
      assume selected: "ri_rc_b_selected_name k G T A a b K Body V (RIBRCong c M r d N)"
      show ?thesis
        by (rule disjI2, rule exI[where x=A], rule exI[where x=Q], rule exI[where x=V],
            rule exI[where x=rs], rule exI[where x=r], rule exI[where x="[]"],
            rule exI[where x=c], rule exI[where x=M], rule exI[where x=d], rule exI[where x=N],
            rule conjI, simp, rule conjI, fact PathSnoc.hyps(1), rule conjI, fact PathSnoc.hyps(2),
            rule conjI, rule ri_rc_b_record_path.PathNil, rule conjI, fact body, rule conjI, fact sc, fact selected)
    qed
  next
    assume already: "\<exists>A U W pre s post c M d N.
      rs = pre @ [s] @ post \<and>
      ri_rc_b_record_path k G T (RIPPar P (RIPNIn a b K Body)) pre U \<and>
      ri_red_cert k G T U W s \<and> ri_rc_b_record_path k G T W post Q \<and>
      ri_red_star k G T P A \<and> ri_sc G T (RIPPar A (RIPNIn a b K Body)) U \<and>
      ri_rc_b_selected_name k G T A a b K Body W (RIBRCong c M s d N)"
    from already obtain A U W pre s post c M d N where split_at: "rs = pre @ [s] @ post"
      and trace_prefix: "ri_rc_b_record_path k G T (RIPPar P (RIPNIn a b K Body)) pre U"
      and old: "ri_red_cert k G T U W s" and suffix: "ri_rc_b_record_path k G T W post Q"
      and body: "ri_red_star k G T P A" and sc: "ri_sc G T (RIPPar A (RIPNIn a b K Body)) U"
      and selected: "ri_rc_b_selected_name k G T A a b K Body W (RIBRCong c M s d N)" by (elim exE conjE)
    have tail: "ri_rc_b_record_path k G T W (post @ [r]) V"
      by (rule ri_rc_b_record_path.PathSnoc, fact suffix, fact PathSnoc.hyps(2))
    have split_new: "rs @ [r] = pre @ [s] @ (post @ [r])" by (simp only: split_at append_assoc)
    show ?thesis
      by (rule disjI2, rule exI[where x=A], rule exI[where x=U], rule exI[where x=W],
          rule exI[where x=pre], rule exI[where x=s], rule exI[where x="post @ [r]"],
          rule exI[where x=c], rule exI[where x=M], rule exI[where x=d], rule exI[where x=N],
          rule conjI, fact split_new, rule conjI, fact trace_prefix, rule conjI, fact old, rule conjI, fact tail,
          rule conjI, fact body, rule conjI, fact sc, fact selected)
  qed
qed

text \<open>Applied to the very defender path chosen by EWBC. The
  result still has a pending alternative: the lock/control argument
  which eliminates it belongs to the subsequent output test.\<close>
lemma ri_rc_b_first_name_ewbc_path:
  fixes G :: "'d::fs ri_nctx"
  assumes ew: "ri_ewbc k G T S (RIPPar P (RIPNIn a b K Body))"
    and source: "ri_red_star k G T S U"
  shows "\<exists>V rs. ri_ewbc k G T U V \<and>
    ri_rc_b_record_path k G T (RIPPar P (RIPNIn a b K Body)) rs V"
proof -
  from ri_weak_equiv_star[OF ew source] obtain V where path: "ri_red_star k G T (RIPPar P (RIPNIn a b K Body)) V"
    and end_ew: "ri_ewbc k G T U V" by (elim exE conjE)
  from ri_rc_b_record_path_total[OF path] obtain rs where records: "ri_rc_b_record_path k G T (RIPPar P (RIPNIn a b K Body)) rs V" by (elim exE)
  show ?thesis by (rule exI[where x=V], rule exI[where x=rs], rule conjI, fact end_ew, fact records)
qed

end
