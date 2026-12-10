theory RI_Demand_LTS_Weakening
  imports RI_NWSS_Seal_Tau_Field
begin

section \<open>Seal Demand Typing\<close>

(* Source theory: RI_Seal_Demand_Typing (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Seal Demand Forward\<close>

(* Source theory: RI_Seal_Demand_Forward (v1.1.0). Original body follows. *)

lemma ri_seal_demand_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U" and ok: "ri_sem_demand_ok G H T d"
    and st: "ri_sem_demand_class_step k G (H(h := Some K)) T X d A"
  shows "\<exists>M. ri_sem_demand_class_step k G H T U d M \<and>
    ri_handle_seal G H (ri_sem_demand_target G H T d) h K A M"
proof -
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  let ?D = "ri_sem_demand_target G H T d"
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have chart: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have chart_small: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, fact chart)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have big_ok: "ri_sem_demand_ok G (H(h := Some K)) T d" by (rule ri_seal_demand_ok, fact ok, fact hf)
  have tgt_eq: "ri_sem_demand_target G (H(h := Some K)) T d = ?D" by (rule ri_seal_demand_target, fact ok, fact hf)
  have ex_at: "\<exists>Q. ri_lts k ?J T P (RIADemand (ri_realize_demand c d)) Q \<and>
      A = ri_config_class G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T d) c Q"
    by (rule ri_sem_demand_class_step_rep[THEN iffD1], fact cp, fact big_ok, fact st[unfolded xx])
  from ex_at obtain Q where raw_at: "ri_lts k ?J T P (RIADemand (ri_realize_demand c d)) Q"
    and aa: "A = ri_config_class G (H(h := Some K)) ?D c Q" unfolding tgt_eq by (elim exE conjE)
  have avoid: "c h \<notin> ri_demand_subjects (ri_realize_demand c d)"
    by (rule ri_seal_demand_avoids, fact ok, fact chart_small, fact nf)
  have raw_ok: "ri_demand_ok ?E T (ri_realize_demand c d)" by (rule ri_sem_demand_realize_ok, fact chart_small, fact ok)
  have raw_new: "ri_lts k ?E T (RIPNew (c h) K P) (RIADemand (ri_realize_demand c d)) (RIPNew (c h) K Q)"
    by (rule ri_seal_raw_demand_forward, fact nf, fact avoid, fact raw_ok, fact raw_at[unfolded env_eq])
  let ?M = "ri_config_class G H ?D c (RIPNew (c h) K Q)"
  have new_step: "ri_sem_demand_class_step k G H T U d ?M" unfolding uu
    by (rule ri_sem_demand_class_step_rep[THEN iffD2], fact small_at, fact ok,
        rule exI[where x="RIPNew (c h) K Q"], rule conjI, fact raw_new, rule refl)
  have cq_mid: "ri_config_rep G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T d) c Q"
    by (rule ri_sem_demand_endpoint, fact cp, fact big_ok, fact raw_at)
  have cq: "ri_config_rep G (H(h := Some K)) ?D c Q" by (fact cq_mid[unfolded tgt_eq])
  have seal_at: "ri_handle_seal G H ?D h K A ?M" unfolding aa by (rule ri_handle_sealI, fact hf, fact cq)
  show ?thesis by (rule exI[where x="?M"], rule conjI, fact new_step, fact seal_at)
qed

text \<open>A value-only substitution can cross a restriction without
changing its owner. This applies to both full discharge and partial fill.\<close>
lemma ri_seal_value_graph_new:
  assumes nf: "n \<notin> dom G"
    and graph: "ri_proc_subst (G(n := Some K)) T (G(n := Some K)) U id s P Q"
  shows "ri_proc_subst G T G U id s (RIPNew n K P) (RIPNew n K Q)"
proof -
  have pair_big: "ri_subst_pair (G(n := Some K)) T (G(n := Some K)) U id s"
    by (rule ri_proc_subst_pair, fact graph)
  have fg: "finite (dom G)" using ri_subst_pair_finite(1)[OF pair_big] unfolding ri_scope_dom_update by simp
  have val_at: "ri_typed_vsubst T U s" by (rule ri_subst_pair_value, fact pair_big)
  have pair_small: "ri_subst_pair G T G U id s" unfolding ri_subst_pair_def
    by (rule conjI, rule ri_typed_map_id, fact fg, fact val_at)
  have id_at: "id(n := n) = id" by (rule ri_id_update_self)
  have graph_at: "ri_proc_subst (G(n := Some K)) T (G(n := Some K)) U (id(n := n)) s P Q"
    unfolding id_at by (fact graph)
  show ?thesis by (rule ri_proc_subst.PSNew, fact pair_small, fact nf, fact nf, fact graph_at)
qed


section \<open>Seal Demand Discharge\<close>

(* Source theory: RI_Seal_Demand_Discharge (v1.1.0). Original body follows. *)

text \<open>The same assignment is used on both sides. The raw graph is
closed using PSNew, not by a claim of extensional substitution equality.\<close>
lemma ri_seal_demand_discharge_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sx: "ri_handle_seal G H (ri_sem_demand_target G H T d) h K X U"
    and ok: "ri_sem_demand_ok G H T d"
    and dis_at: "ri_sem_discharge G (H(h := Some K)) T d v X Y"
  shows "\<exists>V. ri_sem_discharge G H T d v U V \<and> ri_handle_seal G H T h K Y V"
proof -
  let ?D = "ri_sem_demand_target G H T d"
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) ?D c P"
    and xx: "X = ri_config_class G (H(h := Some K)) ?D c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have chart: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have tgt_eq: "ri_sem_demand_target G (H(h := Some K)) T d = ?D" by (rule ri_seal_demand_target, fact ok, fact hf)
  have big_ok: "ri_sem_demand_ok G (H(h := Some K)) T d" by (rule ri_seal_demand_ok, fact ok, fact hf)
  have big_rep: "ri_dres_rep G (H(h := Some K)) T d c P"
    unfolding ri_dres_rep_def tgt_eq by (rule conjI, fact big_ok, fact cp)
  have x_at: "X = ri_config_class G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T d) c P"
    unfolding tgt_eq by (fact xx)
  from ri_sem_discharge_rep[OF dis_at big_rep x_at] obtain Q where graph: "ri_sem_discharge_raw G (H(h := Some K)) T d v c P Q"
    and yy: "Y = ri_config_class G (H(h := Some K)) T c Q" by (elim exE conjE)
  have world_big: "ri_world_wf G (H(h := Some K)) T" by (fact dis_at[unfolded ri_sem_discharge_def, THEN conjunct1])
  have pay_big: "ri_sem_supply_ok G (H(h := Some K)) T d v" by (fact dis_at[unfolded ri_sem_discharge_def, THEN conjunct2, THEN conjunct1])
  have pay: "ri_sem_supply_ok G H T d v" by (rule ri_seal_supply_iff[THEN iffD1], fact ok, fact hf, fact pay_big)
  have cq: "ri_config_rep G (H(h := Some K)) T c Q" by (rule ri_sem_discharge_raw_endpoint, fact world_big, fact big_rep, fact graph)
  have small_q: "ri_config_rep G H T c (RIPNew (c h) K Q)" by (rule ri_config_seal_rep, fact cq, fact hf)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact small_q)
  have small_p: "ri_config_rep G H ?D c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have small_rep: "ri_dres_rep G H T d c (RIPNew (c h) K P)" unfolding ri_dres_rep_def
    by (rule conjI, fact ok, fact small_p)
  have uu: "U = ri_config_class G H ?D c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have raw_big: "ri_proc_subst (?E(c h := Some K)) ?D (?E(c h := Some K)) T id (ri_demand_subst (dom d) v) P Q"
    by (fact graph[unfolded ri_sem_discharge_raw_def tgt_eq env_eq])
  have raw_small: "ri_sem_discharge_raw G H T d v c (RIPNew (c h) K P) (RIPNew (c h) K Q)"
    unfolding ri_sem_discharge_raw_def by (rule ri_seal_value_graph_new, fact nf, fact raw_big)
  let ?V = "ri_config_class G H T c (RIPNew (c h) K Q)"
  have new_dis: "ri_sem_discharge G H T d v U ?V" unfolding uu
    by (rule ri_sem_dischargeI, fact world, fact pay, fact small_rep, fact raw_small)
  have seal_at: "ri_handle_seal G H T h K Y ?V" unfolding yy by (rule ri_handle_sealI, fact hf, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_dis, fact seal_at)
qed

lemma ri_seal_demand_challenge_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U" and ok: "ri_sem_demand_ok G H T d"
    and ch_at: "ri_demand_challenge G (H(h := Some K)) T d v X Y"
  shows "\<exists>V. ri_demand_challenge G H T d v U V \<and> ri_handle_seal G H T h K Y V"
proof -
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  from ch_at obtain zs where big_ok: "ri_sem_demand_ok G (H(h := Some K)) T d"
    and big_pay: "ri_sem_supply_ok G (H(h := Some K)) T d v" and enum_at: "distinct zs" "set zs = dom d"
    unfolding ri_demand_challenge_def by (elim exE conjE)
  let ?B = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  let ?Q = "RIPPar ?B P"
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have yy: "Y = ri_config_class G (H(h := Some K)) T c ?Q"
    by (rule ri_demand_challenge_rep, fact ch_at, fact cp, fact xx, fact enum_at(1), fact enum_at(2))
  have cq: "ri_config_rep G (H(h := Some K)) T c ?Q"
    by (rule ri_demand_challenge_rep_wf, fact cp, fact big_ok, fact big_pay, fact enum_at(2))
  have small_p: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have pay: "ri_sem_supply_ok G H T d v" by (rule ri_seal_supply_iff[THEN iffD1], fact ok, fact hf, fact big_pay)
  have chart: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have cb: "ri_config_rep G H T c ?B" by (rule ri_sem_provider_rep, rule ri_config_rep_world, fact small_p,
      rule ri_config_rep_chart, fact small_p, fact ok, fact pay, fact enum_at(2))
  have bw: "ri_proc_wf ?E T ?B" by (rule ri_config_rep_proc, fact cb)
  note names_sub = ri_proc_wf_names[OF bw]
  have avoid: "c h \<notin> ri_proc_names ?B"
  proof
    assume hit: "c h \<in> ri_proc_names ?B"
    have hit_env: "c h \<in> dom ?E"
      by (rule subsetD[OF names_sub hit])
    show False by (fact notE[OF nf hit_env])
  qed
  have bw_big: "ri_proc_wf (?E(c h := Some K)) T ?B" by (rule ri_owner_weaken_one, fact bw, fact nf)
  have pw: "ri_proc_wf (?E(c h := Some K)) T P" by (fact ri_config_rep_proc[OF cp, unfolded env_eq])
  have sc_at: "ri_sc ?E T (RIPNew (c h) K ?Q) (RIPPar ?B (RIPNew (c h) K P))"
    by (rule ri_sc_extrusion, fact nf, fact avoid, fact bw_big, fact pw)
  have new_rep: "ri_config_rep G H T c (RIPNew (c h) K ?Q)" by (rule ri_config_seal_rep, fact cq, fact hf)
  have orb: "ri_config_orbit G H T c (RIPNew (c h) K ?Q) c (RIPPar ?B (RIPNew (c h) K P))"
    by (rule ri_config_orbit_sc, fact new_rep, fact sc_at)
  have eq_at: "ri_config_class G H T c (RIPNew (c h) K ?Q) = ri_config_class G H T c (RIPPar ?B (RIPNew (c h) K P))"
    by (rule ri_config_class_eq[THEN iffD2], fact new_rep, rule ri_config_orbit_rep(2), fact orb, fact orb)
  let ?V = "ri_config_class G H T c (RIPPar ?B (RIPNew (c h) K P))"
  have new_ch: "ri_demand_challenge G H T d v U ?V" unfolding uu
    by (rule ri_demand_challengeI, fact small_p, fact ok, fact pay, fact enum_at(1), fact enum_at(2))
  have mid_seal: "ri_handle_seal G H T h K Y (ri_config_class G H T c (RIPNew (c h) K ?Q))" unfolding yy
    by (rule ri_handle_sealI, fact hf, fact cq)
  have seal_at: "ri_handle_seal G H T h K Y ?V" by (fact mid_seal[unfolded eq_at])
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_ch, fact seal_at)
qed


section \<open>Seal Fill Provider Factor\<close>

(* Source theory: RI_Seal_Fill_Provider_Factor (v1.1.0). Original body follows. *)

text \<open>LVFill's concrete finite provider packet has no active
restriction. Its enumeration and values are kept literally fixed.\<close>
lemma ri_owner_demand_provider_no_extract:
  "\<not> ri_owner_extract G T n K (ri_demand_providers d v zs) A"
  unfolding ri_demand_providers_def
proof (induction zs arbitrary: A)
  case Nil
  show ?case unfolding ri_test_list.simps by (rule ri_owner_extract_zero_impossible)
next
  case (Cons z zs)
  show ?case
  proof
    assume at: "ri_owner_extract G T n K (ri_test_list (\<lambda>z. RIPVOut (the (d z)) (v z)) (z # zs)) A"
    from ri_owner_extract_par_inv[OF at[unfolded ri_test_list.simps]] Cons.IH
    show False using ri_owner_extract_vout_impossible by blast
  qed
qed

text \<open>Factor the actual provider leg of LVFill, when the selected
owner occurs in its provider-side source. The proof does not select new
rows or change the original supply. The residue can become vacuous.\<close>
lemma ri_owner_fill_provider_factor:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ext_at: "ri_owner_extract G T n K Q A"
    and sc_at: "ri_sc G T Q (RIPPar (ri_demand_providers d v zs) Q')"
  shows "\<exists>S. ri_sc (G(n := Some K)) T A (RIPPar (ri_demand_providers d v zs) S) \<and>
    ri_sc G T Q' (RIPNew n K S)"
proof -
  let ?B = "ri_demand_providers d v zs"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  have parw: "ri_proc_wf G T (RIPPar ?B Q')" by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF parw]
  note fin_at = ri_proc_wf_finite[OF parw]
  show ?thesis
  proof (cases "n \<in> ri_proc_names A")
    case True
    from ri_owner_extract_sc_transport[OF sc_at ext_at True] obtain D where
      ed: "ri_owner_extract G T n K (RIPPar ?B Q') D"
      and ad: "ri_sc (G(n := Some K)) T A D" by (elim exE conjE)
    from ri_owner_extract_par_inv[OF ed] show ?thesis
    proof (rule disjE)
      assume bad_at: "\<exists>S. D = RIPPar S Q' \<and> ri_owner_extract G T n K ?B S"
      from bad_at obtain S where bad: "ri_owner_extract G T n K ?B S" by (elim exE conjE)
      from ri_owner_demand_provider_no_extract bad show ?thesis by (rule notE)
    next
      assume right_at: "\<exists>S. D = RIPPar ?B S \<and> ri_owner_extract G T n K Q' S"
      from right_at obtain S where eq_at: "D = RIPPar ?B S"
        and ext_s: "ri_owner_extract G T n K Q' S" by (elim exE conjE)
      have post_at: "ri_sc G T Q' (RIPNew n K S)" by (rule ri_owner_extract_reclose, fact ext_s)
      show ?thesis by (rule exI[where x=S], rule conjI, fact ad[unfolded eq_at], fact post_at)
    qed
  next
    case False
    have vac_at: "ri_sc G T Q A" by (rule ri_owner_extract_vacuous(2), fact ext_at, fact False)
    have lower: "ri_sc G T A (RIPPar ?B Q')"
      by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact vac_at, fact sc_at)
    have big_at: "ri_sc (G(n := Some K)) T A (RIPPar ?B Q')"
      by (rule ri_sc_weaken, fact lower, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1],
          fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
    have post_at: "ri_sc G T Q' (RIPNew n K Q')"
      by (rule ri_sc.SCSym, rule ri_sc_vacuous_new, fact parts_at[THEN conjunct2], fact nf)
    show ?thesis by (rule exI[where x=Q'], rule conjI, fact big_at, fact post_at)
  qed
qed


section \<open>Demand Name Extension\<close>

(* Source theory: RI_Demand_Name_Extension (v1.1.0). Original body follows. *)

text \<open>Extending the name environment keeps the indexed demand, both
value contexts, and the actual value-substitution graph unchanged. No
condition is imposed on a partial fill's intermediate demand beyond its
original formation in the current environment.\<close>
lemma ri_demand_subjects_declared:
  assumes ok: "ri_demand_ok G T d"
  shows "ri_demand_subjects d \<subseteq> dom G"
proof (rule subsetI)
  fix a assume mem: "a \<in> ri_demand_subjects d"
  from mem obtain z where row: "d z = Some a" unfolding ri_demand_subjects_def by (elim CollectE exE)
  from ok row obtain D where dec: "G a = Some (RIValueKind D)" unfolding ri_demand_ok_def by blast
  show "a \<in> dom G" by (rule domI, fact dec)
qed

lemma ri_demand_fresh_subject:
  assumes ok: "ri_demand_ok G T d" and nf: "n \<notin> dom G"
  shows "n \<notin> ri_demand_subjects d"
proof
  assume mem: "n \<in> ri_demand_subjects d"
  have hit: "n \<in> dom G" by (rule subsetD[OF ri_demand_subjects_declared[OF ok] mem])
  show False by (fact notE[OF nf hit])
qed

lemma ri_demand_ok_name_extend:
  assumes ok: "ri_demand_ok G T d" and nf: "n \<notin> dom G"
  shows "ri_demand_ok (G(n := Some K)) T d"
proof -
  note old = ok[unfolded ri_demand_ok_def]
  have rows: "\<forall>z a. d z = Some a \<longrightarrow> (\<exists>D. (G(n := Some K)) a = Some (RIValueKind D))"
  proof (intro allI impI)
    fix z a assume row: "d z = Some a"
    from old row obtain D where dec: "G a = Some (RIValueKind D)" by blast
    have dec_big: "(G(n := Some K)) a = Some (RIValueKind D)"
      by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, fact nf, fact dec)
    show "\<exists>D. (G(n := Some K)) a = Some (RIValueKind D)" by (rule exI[where x=D], fact dec_big)
  qed
  show ?thesis unfolding ri_demand_ok_def
    by (rule conjI, fact old[THEN conjunct1], rule conjI, fact old[THEN conjunct2, THEN conjunct1], fact rows)
qed

lemma ri_demand_target_extend_name:
  assumes ok: "ri_demand_ok G T d" and nf: "n \<notin> dom G"
  shows "ri_demand_target (G(n := Some K)) T d = ri_demand_target G T d"
  by (rule ri_demand_target_name_update_avoids, rule ri_demand_fresh_subject, fact ok, fact nf)

lemma ri_value_graph_extend_name:
  assumes graph: "ri_proc_subst G T G U id s P Q" and nf: "n \<notin> dom G"
  shows "ri_proc_subst (G(n := Some K)) T (G(n := Some K)) U id s P Q"
proof -
  note pair_at = ri_proc_subst_pair[OF graph]
  note fin_at = ri_subst_pair_finite[OF pair_at]
  have pair_big: "ri_subst_pair (G(n := Some K)) T (G(n := Some K)) U id s"
    unfolding ri_subst_pair_def
    by (rule conjI, rule ri_typed_map_id, rule ri_ctx_update_finite, fact fin_at(1), fact ri_subst_pair_value[OF pair_at])
  have ext_at: "ri_ctx_extends G (G(n := Some K))" by (rule ri_ctx_fresh_extend, fact nf)
  show ?thesis by (rule ri_proc_subst_context_extension, fact graph, fact pair_big, fact ext_at,
      simp add: ri_ctx_extends_def, fact ext_at, simp add: ri_ctx_extends_def, simp add: ri_maps_agree_def)
qed

lemma ri_demand_sc_extend_name:
  assumes sc_at: "ri_sc G T P Q" and nf: "n \<notin> dom G"
  shows "ri_sc (G(n := Some K)) T P Q"
proof -
  note fin_at = ri_sc_finite[OF sc_at]
  show ?thesis by (rule ri_sc_weaken, fact sc_at, rule ri_ctx_update_finite,
      fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
qed

lemma ri_demand_formationI:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pw: "ri_proc_wf G T P" and ok: "ri_demand_ok G T d" and ne: "dom d \<noteq> {}"
    and qw: "ri_proc_wf G (ri_demand_target G T d) Q"
  shows "ri_lts_ok G T P (RIADemand d) Q"
  unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
  by (rule conjI, fact pw, rule conjI, rule conjI, fact ok, fact ne, fact qw)

lemma ri_demand_formation_extend_name:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes form: "ri_lts_ok G T P (RIADemand d) Q" and nf: "n \<notin> dom G"
  shows "ri_lts_ok (G(n := Some K)) T P (RIADemand d) Q"
proof -
  note label_at = ri_lts_ok_label[OF form, unfolded ri_action_wf.simps]
  note ok = label_at[THEN conjunct1]
  have tgt_eq: "ri_demand_target (G(n := Some K)) T d = ri_demand_target G T d"
    by (rule ri_demand_target_extend_name, fact ok, fact nf)
  note qw = ri_lts_ok_target[OF form, unfolded ri_action_nctx.simps ri_action_vctx.simps]
  show ?thesis by (rule ri_demand_formationI, rule ri_owner_weaken_one, fact ri_lts_ok_source[OF form], fact nf,
      rule ri_demand_ok_name_extend, fact ok, fact nf, fact label_at[THEN conjunct2],
      unfold tgt_eq, rule ri_owner_weaken_one, fact qw, fact nf)
qed

lemma ri_demand_extend_vin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dim: "ri_input_dim G e D" and xf: "x \<notin> dom T" and inj: "inj_on z (ri_resources k e)"
    and fresh: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and graph: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
    and form: "ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q"
    and nf: "n \<notin> dom G"
  shows "ri_lts k (G(n := Some K)) T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q"
proof -
  let ?d = "ri_canonical_demand k e z"
  have tgt_eq: "ri_demand_target (G(n := Some K)) T ?d = ri_demand_target G T ?d"
    by (rule ri_demand_target_extend_name, rule ri_lts_ok_demand_ok, fact form, fact nf)
  have graph_big: "ri_proc_subst (G(n := Some K)) (T(x := Some D)) (G(n := Some K))
      (ri_demand_target (G(n := Some K)) T ?d) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
    unfolding tgt_eq by (rule ri_value_graph_extend_name, fact graph, fact nf)
  show ?thesis by (rule ri_lts.LVIn, rule ri_input_dim_weaken, fact dim, rule ri_ctx_fresh_extend, fact nf,
      fact xf, fact inj, fact fresh, fact graph_big, rule ri_demand_formation_extend_name, fact form, fact nf)
qed

lemma ri_demand_extend_fill:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes st: "ri_lts k G T P (RIADemand d) A"
    and child: "ri_lts k (G(n := Some K)) T P (RIADemand d) A"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc_at: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) A R"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
    and nf: "n \<notin> dom G"
  shows "ri_lts k (G(n := Some K)) T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
proof -
  let ?r = "ri_demand_restrict d (dom d - set js)"
  note ok = ri_lts_demand_ok[OF st]
  have eq_d: "ri_demand_target (G(n := Some K)) T d = ri_demand_target G T d"
    by (rule ri_demand_target_extend_name, fact ok, fact nf)
  have eq_r: "ri_demand_target (G(n := Some K)) T ?r = ri_demand_target G T ?r"
    by (rule ri_demand_target_extend_name, rule ri_demand_ok_restrict, fact ok, fact nf)
  have graph_big: "ri_proc_subst (G(n := Some K)) (ri_demand_target (G(n := Some K)) T d) (G(n := Some K))
      (ri_demand_target (G(n := Some K)) T ?r) id (ri_demand_subst (set js) u) A R"
    unfolding eq_d eq_r by (rule ri_value_graph_extend_name, fact graph, fact nf)
  show ?thesis by (rule ri_lts.LVFill, fact child, fact dist, fact ne, fact proper,
      rule ri_demand_assignment_name_extend, fact pay, fact nf, rule ri_demand_sc_extend_name, fact sc_at, fact nf,
      fact graph_big, rule ri_demand_formation_extend_name, fact form, fact nf)
qed


section \<open>Demand LTS Weakening\<close>

(* Source theory: RI_Demand_LTS_Weakening (v1.1.0). Original body follows. *)

text \<open>A finite derivation admits extension outside a finite set of
restriction representatives. The final theorem removes this avoidance
set by a name-only swap fixing the entire demand and both endpoints.\<close>
definition ri_demand_finite_extension :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_demand \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_demand_finite_extension k G T P d Q \<longleftrightarrow>
    (\<exists>F. finite F \<and> dom G \<subseteq> F \<and>
      (\<forall>n K. n \<notin> F \<longrightarrow> ri_lts k (G(n := Some K)) T P (RIADemand d) Q))"

lemma ri_demand_finite_extensionI:
  assumes fin: "finite F" and sub: "dom G \<subseteq> F"
    and at: "\<And>n K. n \<notin> F \<Longrightarrow> ri_lts k (G(n := Some K)) T P (RIADemand d) Q"
  shows "ri_demand_finite_extension k G T P d Q"
  unfolding ri_demand_finite_extension_def
  by (rule exI[where x=F], rule conjI, fact fin, rule conjI, fact sub, intro allI impI, rule at, assumption)

lemma ri_demand_finite_extension_vin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dim: "ri_input_dim G e D" and xf: "x \<notin> dom T" and inj: "inj_on z (ri_resources k e)"
    and fresh: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and graph: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
    and form: "ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q"
  shows "ri_demand_finite_extension k G T (RIPVIn e x P) (ri_canonical_demand k e z) Q"
proof (rule ri_demand_finite_extensionI[where F="dom G"])
  show "finite (dom G)" by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_lts_ok_source, fact form)
  show "dom G \<subseteq> dom G" by (rule subset_refl)
  fix n K assume nf: "n \<notin> dom G"
  show "ri_lts k (G(n := Some K)) T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q"
    by (rule ri_demand_extend_vin, fact dim, fact xf, fact inj, fact fresh, fact graph, fact form, fact nf)
qed

lemma ri_demand_finite_extension_par:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes child: "ri_demand_finite_extension k G T P d A" and qw: "ri_proc_wf G T Q"
    and bn: "ri_action_bn (RIADemand d :: 'd ri_action) \<inter> ri_proc_names Q = {}"
    and bv: "ri_action_bv (RIADemand d :: 'd ri_action) \<inter> ri_proc_vars Q = {}"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand d) (RIPPar A Q)"
  shows "ri_demand_finite_extension k G T (RIPPar P Q) d (RIPPar A Q)"
proof -
  from child obtain F where fin: "finite F" and sub: "dom G \<subseteq> F"
    and all_at: "\<forall>n K. n \<notin> F \<longrightarrow> ri_lts k (G(n := Some K)) T P (RIADemand d) A"
    unfolding ri_demand_finite_extension_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_demand_finite_extensionI[OF fin sub])
    fix n K assume out_at: "n \<notin> F"
    have nf: "n \<notin> dom G" using sub out_at by blast
    have st: "ri_lts k (G(n := Some K)) T P (RIADemand d) A" using all_at out_at by blast
    show "ri_lts k (G(n := Some K)) T (RIPPar P Q) (RIADemand d) (RIPPar A Q)"
      by (rule ri_lts.LPar, fact st, rule ri_owner_weaken_one, fact qw, fact nf,
          fact bn, fact bv, rule ri_demand_formation_extend_name, fact form, fact nf)
  qed
qed

lemma ri_demand_finite_extension_res:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes child: "ri_demand_finite_extension k (G(m := Some L)) T P d A"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and mf: "m \<notin> dom G"
    and no: "m \<notin> ri_action_names (RIADemand d :: 'd ri_action)"
    and form: "ri_lts_ok G T (RIPNew m L P) (RIADemand d) (RIPNew m L A)"
  shows "ri_demand_finite_extension k G T (RIPNew m L P) d (RIPNew m L A)"
proof -
  from child obtain F where fin: "finite F" and sub: "dom (G(m := Some L)) \<subseteq> F"
    and all_at: "\<forall>n K. n \<notin> F \<longrightarrow> ri_lts k ((G(m := Some L))(n := Some K)) T P (RIADemand d) A"
    unfolding ri_demand_finite_extension_def by (elim exE conjE)
  have sub_small: "dom G \<subseteq> F" using sub unfolding ri_scope_dom_update by blast
  have mF: "m \<in> F" by (rule subsetD[OF sub], unfold ri_scope_dom_update, rule insertI1)
  show ?thesis
  proof (rule ri_demand_finite_extensionI[OF fin sub_small])
    fix n K assume out_at: "n \<notin> F"
    have nf: "n \<notin> dom G" using sub_small out_at by blast
    have mn: "m \<noteq> n" using mF out_at by auto
    have mf_big: "m \<notin> dom (G(n := Some K))" using mf mn unfolding ri_scope_dom_update by simp
    have comm_at: "(G(m := Some L))(n := Some K) = (G(n := Some K))(m := Some L)"
      by (rule ri_sc_update_comm, fact mn)
    have st: "ri_lts k ((G(m := Some L))(n := Some K)) T P (RIADemand d) A" using all_at out_at by blast
    show "ri_lts k (G(n := Some K)) T (RIPNew m L P) (RIADemand d) (RIPNew m L A)"
      by (rule ri_lts.LRes, rule ri_ctx_update_finite, fact fg, fact ft, fact mf_big, fact st[unfolded comm_at],
          fact no, rule ri_demand_formation_extend_name, fact form, fact nf)
  qed
qed

lemma ri_demand_finite_extension_cong:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes child: "ri_demand_finite_extension k G T P0 d Q0"
    and pre: "ri_sc G T P P0" and post: "ri_sc G (ri_demand_target G T d) Q0 Q"
    and form: "ri_lts_ok G T P (RIADemand d) Q"
  shows "ri_demand_finite_extension k G T P d Q"
proof -
  from child obtain F where fin: "finite F" and sub: "dom G \<subseteq> F"
    and all_at: "\<forall>n K. n \<notin> F \<longrightarrow> ri_lts k (G(n := Some K)) T P0 (RIADemand d) Q0"
    unfolding ri_demand_finite_extension_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_demand_finite_extensionI[OF fin sub])
    fix n K assume out_at: "n \<notin> F"
    have nf: "n \<notin> dom G" using sub out_at by blast
    have st: "ri_lts k (G(n := Some K)) T P0 (RIADemand d) Q0" using all_at out_at by blast
    have tgt_eq: "ri_demand_target (G(n := Some K)) T d = ri_demand_target G T d"
      by (rule ri_demand_target_extend_name, rule ri_lts_ok_demand_ok, fact form, fact nf)
    have post_big: "ri_sc (G(n := Some K)) (ri_demand_target (G(n := Some K)) T d) Q0 Q"
      unfolding tgt_eq by (rule ri_demand_sc_extend_name, fact post, fact nf)
    show "ri_lts k (G(n := Some K)) T P (RIADemand d) Q"
      by (rule ri_lts.LCong, rule ri_demand_sc_extend_name, fact pre, fact nf, fact st,
          unfold ri_action_nctx.simps ri_action_vctx.simps, fact post_big,
          rule ri_demand_formation_extend_name, fact form, fact nf)
  qed
qed

lemma ri_demand_finite_extension_fill:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes child: "ri_demand_finite_extension k G T P d A"
    and st: "ri_lts k G T P (RIADemand d) A"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc_at: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) A R"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
  shows "ri_demand_finite_extension k G T (RIPPar P Q) (ri_demand_restrict d (dom d - set js)) (RIPPar R Q')"
proof -
  from child obtain F where fin: "finite F" and sub: "dom G \<subseteq> F"
    and all_at: "\<forall>n K. n \<notin> F \<longrightarrow> ri_lts k (G(n := Some K)) T P (RIADemand d) A"
    unfolding ri_demand_finite_extension_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_demand_finite_extensionI[OF fin sub])
    fix n K assume out_at: "n \<notin> F"
    have nf: "n \<notin> dom G" using sub out_at by blast
    have child_big: "ri_lts k (G(n := Some K)) T P (RIADemand d) A" using all_at out_at by blast
    show "ri_lts k (G(n := Some K)) T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
      by (rule ri_demand_extend_fill, fact st, fact child_big, fact dist, fact ne, fact proper,
          fact pay, fact sc_at, fact graph, fact form, fact nf)
  qed
qed

lemma ri_lts_demand_finite_extension_aux:
  assumes st: "ri_lts k G T P l Q" and eq_at: "l = RIADemand d"
  shows "ri_demand_finite_extension k G T P d Q"
  using st eq_at
proof (induction arbitrary: d rule: ri_lts.induct)
  case LNIn then show ?case by simp
next
  case LVIn
  note child = ri_demand_finite_extension_vin[OF LVIn.hyps]
  note deq = LVIn.prems[unfolded ri_action.inject]
  show ?case by (fact child[unfolded deq])
next
  case LVOut then show ?case by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  show ?case by (rule ri_demand_finite_extension_par, rule LPar.IH, fact LPar.prems,
      fact LPar.hyps(2), fact LPar.hyps(3)[unfolded LPar.prems], fact LPar.hyps(4)[unfolded LPar.prems], fact LPar.hyps(5)[unfolded LPar.prems])
next
  case LRes
  show ?case by (rule ri_demand_finite_extension_res, rule LRes.IH, fact LRes.prems,
      fact LRes.hyps(1), fact LRes.hyps(2), fact LRes.hyps(3), fact LRes.hyps(5)[unfolded LRes.prems], fact LRes.hyps(6)[unfolded LRes.prems])
next
  case LOpen then show ?case by simp
next
  case LCong
  show ?case by (rule ri_demand_finite_extension_cong, rule LCong.IH, fact LCong.prems,
      fact LCong.hyps(1), fact LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps], fact LCong.hyps(4)[unfolded LCong.prems])
next
  case LTau then show ?case by simp
next
  case LVFill
  note child = ri_demand_finite_extension_fill[OF LVFill.IH[OF refl] LVFill.hyps]
  note deq = LVFill.prems[unfolded ri_action.inject]
  show ?case by (fact child[unfolded deq])
qed

lemma ri_demand_swap_fixed:
  assumes ok: "ri_demand_ok G T d" and af: "a \<notin> dom G" and bf: "b \<notin> dom G"
  shows "ri_demand_move (atom a \<rightleftharpoons> atom b) d = d"
proof (rule ext)
  fix z :: ri_vvar
  let ?p = "(atom a \<rightleftharpoons> atom b)"
  have pz: "?p \<bullet> z = z" using ri_name_only_swap[where a=a and b=b] unfolding ri_name_only_perm_def by blast
  have eq_at: "ri_demand_move ?p d z = map_option (\<lambda>c. ?p \<bullet> c) (d z)"
    by (fact ri_demand_move_at[where p="?p" and d=d and z=z, unfolded pz])
  show "ri_demand_move ?p d z = d z"
  proof (cases "d z")
    case None
    show ?thesis by (simp add: eq_at None)
  next
    case (Some c)
    have mem: "c \<in> ri_demand_subjects d" unfolding ri_demand_subjects_def
      by (rule CollectI, rule exI[where x=z], fact Some)
    have hit: "c \<in> dom G" by (rule subsetD[OF ri_demand_subjects_declared[OF ok] mem])
    have ca: "c \<noteq> a" using hit af by auto
    have cb: "c \<noteq> b" using hit bf by auto
    have pc: "?p \<bullet> c = c" by (rule ri_public_name_swap_fixed, fact ca, fact cb)
    show ?thesis by (simp add: eq_at Some pc)
  qed
qed

lemma ri_lts_demand_weaken_one:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes st: "ri_lts k G T P (RIADemand d) Q" and nf: "n \<notin> dom G"
  shows "ri_lts k (G(n := Some K)) T P (RIADemand d) Q"
proof -
  have ext_at: "ri_demand_finite_extension k G T P d Q" by (rule ri_lts_demand_finite_extension_aux, fact st, rule refl)
  from ext_at obtain F where fin: "finite F" and sub: "dom G \<subseteq> F"
    and all_at: "\<forall>e L. e \<notin> F \<longrightarrow> ri_lts k (G(e := Some L)) T P (RIADemand d) Q"
    unfolding ri_demand_finite_extension_def by (elim exE conjE)
  have fin_atoms: "finite (atom ` (insert n F))" using fin by simp
  obtain e :: ri_name where outside_at: "atom e \<notin> atom ` (insert n F)" by (rule obtain_at_base[OF fin_atoms])
  have eF: "e \<notin> F" using outside_at by auto
  have ef: "e \<notin> dom G" using sub eF by blast
  have child: "ri_lts k (G(e := Some K)) T P (RIADemand d) Q" using all_at eF by blast
  let ?p = "(atom e \<rightleftharpoons> atom n)"
  note pw = ri_lts_source[OF st]
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps]
  note fin_at = ri_proc_wf_finite[OF pw]
  note fixed_at = ri_name_swap_outer[OF fin_at[THEN conjunct1] fin_at[THEN conjunct2] ef nf]
  have pe: "?p \<bullet> e = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env_eq: "?p \<bullet> (G(e := Some K)) = G(n := Some K)" by (simp only: ri_ctx_update_perm fixed_at(1) pe)
  have pfix: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, fact pw, fact ef, fact nf)
  have qfix: "?p \<bullet> Q = Q" by (rule ri_name_swap_proc_fixed, fact qw, fact ef, fact nf)
  have dfix: "ri_demand_move ?p d = d" by (rule ri_demand_swap_fixed, rule ri_lts_demand_ok, fact st, fact ef, fact nf)
  have moved: "ri_lts k (?p \<bullet> (G(e := Some K))) (?p \<bullet> T) (?p \<bullet> P)
      (ri_action_move ?p (RIADemand d)) (?p \<bullet> Q)"
    by (rule ri_lts_move_forward, fact child)
  show ?thesis by (fact moved[unfolded env_eq fixed_at(2) pfix qfix ri_action_move.simps dfix])
qed

end
