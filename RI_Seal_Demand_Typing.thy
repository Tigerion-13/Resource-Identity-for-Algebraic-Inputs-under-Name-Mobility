theory RI_Seal_Demand_Typing
  imports RI_NWSS_Seal_Tau_Field
begin

text \<open>Only the surviving demand is assumed to be typed in the small
world. Intermediate LVFill labels can mention the opened owner.\<close>
lemma ri_seal_demand_row_kind:
  assumes ok: "ri_sem_demand_ok G H T d" and hf: "h \<notin> dom H" and row: "d z = Some u"
  shows "ri_ref_kind G (H(h := Some K)) u = ri_ref_kind G H u"
  by (rule ri_seal_ref_kind_preserved, rule ri_sem_demand_ref, fact ok, fact row, fact hf)

lemma ri_seal_demand_ok:
  assumes ok: "ri_sem_demand_ok G H T d" and hf: "h \<notin> dom H"
  shows "ri_sem_demand_ok G (H(h := Some K)) T d"
proof -
  have typed: "\<forall>z u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D))"
  proof (intro allI impI)
    fix z u assume row: "d z = Some u"
    from ri_sem_demand_decl[OF ok row] obtain D where kind_at: "ri_ref_kind G H u = Some (RIValueKind D)" by (elim exE)
    have eq_at: "ri_ref_kind G (H(h := Some K)) u = ri_ref_kind G H u"
      by (rule ri_seal_demand_row_kind, fact ok, fact hf, fact row)
    show "\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D)"
      by (rule exI[where x=D], rule trans, fact eq_at, fact kind_at)
  qed
  show ?thesis unfolding ri_sem_demand_ok_def
    by (rule conjI, fact ok[unfolded ri_sem_demand_ok_def, THEN conjunct1],
        rule conjI, fact ok[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct1],
        rule conjI, fact ok[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct2, THEN conjunct1], fact typed)
qed

lemma ri_seal_demand_target:
  assumes ok: "ri_sem_demand_ok G H T d" and hf: "h \<notin> dom H"
  shows "ri_sem_demand_target G (H(h := Some K)) T d = ri_sem_demand_target G H T d"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_sem_demand_target G (H(h := Some K)) T d z = ri_sem_demand_target G H T d z"
  proof (cases "d z")
    case None
    show ?thesis unfolding ri_sem_demand_target_def None by simp
  next
    case (Some u)
    have eq_at: "ri_ref_kind G (H(h := Some K)) u = ri_ref_kind G H u"
      by (rule ri_seal_demand_row_kind, fact ok, fact hf, fact Some)
    have dim_eq: "ri_ref_dimension G (H(h := Some K)) u = ri_ref_dimension G H u"
      unfolding ri_ref_dimension_def by (simp only: eq_at)
    show ?thesis by (simp only: ri_sem_demand_target_def Some option.case dim_eq)
  qed
qed

lemma ri_seal_supply_iff:
  assumes ok: "ri_sem_demand_ok G H T d" and hf: "h \<notin> dom H"
  shows "ri_sem_supply_ok G (H(h := Some K)) T d v \<longleftrightarrow> ri_sem_supply_ok G H T d v"
proof (rule iffI)
  assume pay: "ri_sem_supply_ok G (H(h := Some K)) T d v"
  show "ri_sem_supply_ok G H T d v" unfolding ri_sem_supply_ok_def
  proof (intro allI impI)
    fix z u assume row: "d z = Some u"
    have eq_at: "ri_ref_kind G (H(h := Some K)) u = ri_ref_kind G H u"
      by (rule ri_seal_demand_row_kind, fact ok, fact hf, fact row)
    have ex_at: "\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      by (rule ri_sem_supply_row, fact pay, fact row)
    show "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      by (fact ex_at[unfolded eq_at])
  qed
next
  assume pay: "ri_sem_supply_ok G H T d v"
  show "ri_sem_supply_ok G (H(h := Some K)) T d v" unfolding ri_sem_supply_ok_def
  proof (intro allI impI)
    fix z u assume row: "d z = Some u"
    have eq_at: "ri_ref_kind G (H(h := Some K)) u = ri_ref_kind G H u"
      by (rule ri_seal_demand_row_kind, fact ok, fact hf, fact row)
    show "\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      unfolding eq_at by (rule ri_sem_supply_row, fact pay, fact row)
  qed
qed

lemma ri_seal_demand_avoids:
  assumes ok: "ri_sem_demand_ok G H T d" and chart: "ri_chart_ok G H c"
    and nf: "n \<notin> dom (ri_chart_env G H c)"
  shows "n \<notin> ri_demand_subjects (ri_realize_demand c d)"
proof
  assume hit: "n \<in> ri_demand_subjects (ri_realize_demand c d)"
  from hit obtain z where at: "ri_realize_demand c d z = Some n" unfolding ri_demand_subjects_def by (elim CollectE exE)
  obtain u where row: "d z = Some u" and eq_at: "n = ri_realize_ref c u"
    using at unfolding ri_realize_demand_def by (cases "d z") auto
  have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact row)
  have neq: "n \<noteq> ri_realize_ref c u" by (rule ri_seal_realize_ref_avoids, fact chart, fact mem, fact nf)
  from neq eq_at show False by (rule notE)
qed

lemma ri_demand_target_name_update_avoids:
  assumes avoid: "n \<notin> ri_demand_subjects d"
  shows "ri_demand_target (G(n := Some K)) T d = ri_demand_target G T d"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_demand_target (G(n := Some K)) T d z = ri_demand_target G T d z"
  proof (cases "d z")
    case None
    show ?thesis unfolding ri_demand_target_def None by simp
  next
    case (Some a)
    have neq: "a \<noteq> n" using Some avoid unfolding ri_demand_subjects_def by blast
    show ?thesis unfolding ri_demand_target_def Some ri_value_dim_at_def by (simp add: neq)
  qed
qed

lemma ri_seal_raw_demand_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G" and avoid: "n \<notin> ri_demand_subjects d"
    and small_ok: "ri_demand_ok G T d" and st: "ri_lts k (G(n := Some K)) T P (RIADemand d) Q"
  shows "ri_lts k G T (RIPNew n K P) (RIADemand d) (RIPNew n K Q)"
proof -
  have tgt_eq: "ri_demand_target (G(n := Some K)) T d = ri_demand_target G T d"
    by (rule ri_demand_target_name_update_avoids, fact avoid)
  have pw: "ri_proc_wf (G(n := Some K)) T P" by (rule ri_lts_source, fact st)
  have qw: "ri_proc_wf (G(n := Some K)) (ri_demand_target G T d) Q"
    by (fact ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps tgt_eq])
  note fin_at = ri_proc_wf_finite[OF pw]
  have fg: "finite (dom G)" using fin_at[THEN conjunct1] unfolding ri_scope_dom_update by simp
  have ft: "finite (dom T)" by (fact fin_at[THEN conjunct2])
  have src: "ri_proc_wf G T (RIPNew n K P)" by (rule ri_owner_close_wf, fact nf, fact pw)
  have tgt: "ri_proc_wf G (ri_demand_target G T d) (RIPNew n K Q)" by (rule ri_owner_close_wf, fact nf, fact qw)
  have ne: "dom d \<noteq> {}" by (fact ri_lts_label[OF st, unfolded ri_action_wf.simps, THEN conjunct2])
  have form_at: "ri_lts_ok G T (RIPNew n K P) (RIADemand d) (RIPNew n K Q)"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact src, rule conjI, rule conjI, fact small_ok, fact ne, fact tgt)
  have avoid_at: "n \<notin> ri_action_names (RIADemand d :: 'd ri_action)" unfolding ri_action_names.simps by (fact avoid)
  show ?thesis by (rule ri_lts.LRes, fact fg, fact ft, fact nf, fact st, fact avoid_at, fact form_at)
qed

end
