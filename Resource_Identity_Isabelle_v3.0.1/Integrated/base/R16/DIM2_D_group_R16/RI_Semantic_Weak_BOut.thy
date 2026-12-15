theory RI_Semantic_Weak_BOut
  imports RI_Promotion_Binding_Lifting
    RI_Weak_Contextual_Equivalence
begin

section \<open>Semantic Barbs\<close>

(* Source theory: RI_Semantic_Barbs (v1.1.0). Original body follows. *)

text \<open>FV157 Semantic-Barb: observations are on declared semantic
references, including handles. Concrete representatives are not fixed.\<close>
definition ri_sem_barb :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> bool" where
  "ri_sem_barb G H T X u \<longleftrightarrow> u \<in> ri_refs G H \<and>
    (\<exists>c P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P \<and>
      ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u))"

lemma ri_sem_barb_orbit_forward:
  assumes orb_at: "ri_config_orbit G H T c P d Q" and ref_at: "u \<in> ri_refs G H"
    and hit_at: "ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
  shows "ri_barb (ri_chart_env G H d) T Q (ri_realize_ref d u)"
proof -
  from orb_at obtain p where refresh_at: "ri_chart_refresh G H T c d p"
    and sc_at: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have env_eq: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d"
    by (rule ri_chart_refresh_env, fact refresh_at,
        rule ri_config_rep_chart, rule ri_config_orbit_rep(1), fact orb_at,
        rule ri_config_rep_chart, rule ri_config_orbit_rep(2), fact orb_at)
  have val_eq: "p \<bullet> T = T"
    by (rule ri_base_contexts_fixed(2), fact refresh_at[unfolded ri_chart_refresh_def, THEN conjunct1])
  have ref_eq: "p \<bullet> ri_realize_ref c u = ri_realize_ref d u"
    by (rule ri_chart_refresh_ref, fact refresh_at, fact ref_at)
  have moved_at: "ri_barb (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P) (p \<bullet> ri_realize_ref c u)"
    by (rule ri_barb_perm_forward, fact hit_at)
  show ?thesis by (rule ri_barb_sc, fact sc_at, fact moved_at[unfolded env_eq val_eq ref_eq])
qed

lemma ri_sem_barb_rep:
  assumes rep_at: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H"
  shows "ri_sem_barb G H T (ri_config_class G H T c P) u \<longleftrightarrow>
    ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
proof (rule iffI)
  assume hit_at: "ri_sem_barb G H T (ri_config_class G H T c P) u"
  from hit_at obtain d Q where rep_other: "ri_config_rep G H T d Q"
    and cls_eq: "ri_config_class G H T c P = ri_config_class G H T d Q"
    and raw_at: "ri_barb (ri_chart_env G H d) T Q (ri_realize_ref d u)"
    unfolding ri_sem_barb_def by (elim conjE exE)
  have orb_at: "ri_config_orbit G H T c P d Q"
    by (rule ri_config_class_eq[THEN iffD1], fact rep_at, fact rep_other, fact cls_eq)
  show "ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
    by (rule ri_sem_barb_orbit_forward, rule ri_config_orbit_sym, fact orb_at, fact ref_at, fact raw_at)
next
  assume raw_at: "ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
  show "ri_sem_barb G H T (ri_config_class G H T c P) u"
    unfolding ri_sem_barb_def
    by (rule conjI, fact ref_at, rule exI[where x=c], rule exI[where x=P],
        rule conjI, fact rep_at, rule conjI, rule refl, fact raw_at)
qed

lemma ri_sem_barb_world_iff:
  assumes act_at: "ri_world_action G H T J L f g X Y" and ref_at: "u \<in> ri_refs G H"
  shows "ri_sem_barb G H T X u \<longleftrightarrow> ri_sem_barb J L T Y (ri_iso_ref f g u)"
proof -
  from act_at obtain c P d p where iso_at: "ri_world_iso G H J L f g"
    and rep_at: "ri_config_rep G H T c P" and chart_at: "ri_chart_ok J L d"
    and realizes_at: "ri_iso_realizes G H f g c d p"
    and x_eq: "X = ri_config_class G H T c P"
    and y_eq: "Y = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have target_rep: "ri_config_rep J L T d (p \<bullet> P)"
    by (rule ri_iso_config_rep, fact iso_at, fact rep_at, fact chart_at, fact realizes_at)
  have target_ref: "ri_iso_ref f g u \<in> ri_refs J L" by (rule ri_iso_ref_mem, fact iso_at, fact ref_at)
  have env_eq: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d"
    by (rule ri_iso_realizes_env, fact iso_at, fact realizes_at, rule ri_config_rep_chart, fact rep_at, fact chart_at)
  have val_eq: "p \<bullet> T = T" by (rule ri_name_only_values, rule ri_iso_realizes_only, fact realizes_at)
  have ref_eq: "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u)"
    by (rule ri_iso_realizes_at, fact realizes_at, fact ref_at)
  have left_eq: "ri_sem_barb G H T X u \<longleftrightarrow> ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
    unfolding x_eq by (rule ri_sem_barb_rep, fact rep_at, fact ref_at)
  have right_eq: "ri_sem_barb J L T Y (ri_iso_ref f g u) \<longleftrightarrow>
    ri_barb (ri_chart_env J L d) T (p \<bullet> P) (ri_realize_ref d (ri_iso_ref f g u))"
    unfolding y_eq by (rule ri_sem_barb_rep, fact target_rep, fact target_ref)
  have concrete_eq: "ri_barb (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P) (p \<bullet> ri_realize_ref c u)
    \<longleftrightarrow> ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
    by (rule ri_barb_perm_iff)
  show ?thesis unfolding left_eq right_eq by (rule sym, fact concrete_eq[unfolded env_eq val_eq ref_eq])
qed

lemma ri_sem_barb_promote_iff:
  assumes prom_at: "ri_promotion G H T n h K X Y"
    and ref_at: "u \<in> ri_refs (G(n := Some K)) H"
  shows "ri_sem_barb (G(n := Some K)) H T X u \<longleftrightarrow>
    ri_sem_barb G (H(h := Some K)) T Y (ri_prom_ref n h u)"
proof -
  from prom_at obtain c P where fresh_n: "n \<notin> dom G" and fresh_h: "h \<notin> dom H"
    and norm_at: "c h = n" and rep_at: "ri_config_rep (G(n := Some K)) H T c P"
    and x_eq: "X = ri_config_class (G(n := Some K)) H T c P"
    and y_eq: "Y = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have target_rep: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact fresh_n, fact fresh_h, fact norm_at, fact rep_at)
  have target_ref: "ri_prom_ref n h u \<in> ri_refs G (H(h := Some K))"
    by (rule ri_prom_ref_mem[THEN iffD2], fact fresh_n, fact fresh_h, fact ref_at)
  have env_eq: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact fresh_n, fact fresh_h, fact norm_at, rule ri_config_rep_chart, fact rep_at)
  have ref_eq: "ri_realize_ref c (ri_prom_ref n h u) = ri_realize_ref c u"
    by (rule ri_prom_ref_realize, fact norm_at)
  have left_eq: "ri_sem_barb (G(n := Some K)) H T X u \<longleftrightarrow>
    ri_barb (ri_chart_env (G(n := Some K)) H c) T P (ri_realize_ref c u)"
    unfolding x_eq by (rule ri_sem_barb_rep, fact rep_at, fact ref_at)
  have right_eq: "ri_sem_barb G (H(h := Some K)) T Y (ri_prom_ref n h u) \<longleftrightarrow>
    ri_barb (ri_chart_env G (H(h := Some K)) c) T P (ri_realize_ref c (ri_prom_ref n h u))"
    unfolding y_eq by (rule ri_sem_barb_rep, fact target_rep, fact target_ref)
  show ?thesis unfolding left_eq right_eq env_eq ref_eq by (rule refl)
qed


section \<open>Semantic Tau\<close>

(* Source theory: RI_Semantic_Tau (v1.1.0). Original body follows. *)

text \<open>The reflexive transitive closure is restricted to configurations
of the indexed world. On that carrier this is exactly FV157 Weak-Actions.\<close>
abbreviation ri_sem_tau where
  "ri_sem_tau k G H T \<equiv> (\<lambda>X Y. ri_nb_class_step k G H T X RISNTau Y)"

definition ri_sem_tau_star :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_sem_tau_star k G H T X Y \<longleftrightarrow> X \<in> ri_config_carrier G H T \<and> rtranclp (ri_sem_tau k G H T) X Y"

lemma ri_nb_class_carriers:
  assumes step_at: "ri_nb_class_step k G H T X l Y"
  shows "X \<in> ri_config_carrier G H T" "Y \<in> ri_config_carrier G H (ri_nb_target G H T l)"
proof -
  from step_at obtain c P Q where ok_at: "ri_nb_ok G H T l" and rep_at: "ri_config_rep G H T c P"
    and x_eq: "X = ri_config_class G H T c P"
    and raw_at: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q"
    and y_eq: "Y = ri_config_class G H (ri_nb_target G H T l) c Q"
    unfolding ri_nb_class_step_def by (elim conjE exE)
  show "X \<in> ri_config_carrier G H T" unfolding x_eq by (rule ri_config_class_member, fact rep_at)
  show "Y \<in> ri_config_carrier G H (ri_nb_target G H T l)"
    unfolding y_eq by (rule ri_config_class_member, rule ri_nb_endpoint, fact rep_at, fact ok_at, fact raw_at)
qed

lemma ri_sem_tau_star_refl:
  "X \<in> ri_config_carrier G H T \<Longrightarrow> ri_sem_tau_star k G H T X X"
  unfolding ri_sem_tau_star_def by (rule conjI, assumption, rule rtranclp.rtrancl_refl)

lemma ri_sem_tau_star_one:
  assumes step_at: "ri_sem_tau k G H T X Y"
  shows "ri_sem_tau_star k G H T X Y"
  unfolding ri_sem_tau_star_def
  by (rule conjI, rule ri_nb_class_carriers(1), fact step_at,
      rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, fact step_at)

lemma ri_sem_tau_star_trans:
  assumes first_at: "ri_sem_tau_star k G H T X Y" and second_at: "ri_sem_tau_star k G H T Y Z"
  shows "ri_sem_tau_star k G H T X Z"
  unfolding ri_sem_tau_star_def
  by (rule conjI, fact first_at[unfolded ri_sem_tau_star_def, THEN conjunct1],
      rule rtranclp_trans, fact first_at[unfolded ri_sem_tau_star_def, THEN conjunct2],
      fact second_at[unfolded ri_sem_tau_star_def, THEN conjunct2])

lemma ri_sem_tau_star_carriers:
  assumes path_at: "ri_sem_tau_star k G H T X Y"
  shows "X \<in> ri_config_carrier G H T" "Y \<in> ri_config_carrier G H T"
proof -
  show src_at: "X \<in> ri_config_carrier G H T" by (fact path_at[unfolded ri_sem_tau_star_def, THEN conjunct1])
  have run_at: "rtranclp (ri_sem_tau k G H T) X Y" by (fact path_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
  from run_at show "Y \<in> ri_config_carrier G H T"
  proof (induction rule: rtranclp_induct)
    case base
    show ?case by (fact src_at)
  next
    case (step A B)
    have endpoint_at: "B \<in> ri_config_carrier G H (ri_nb_target G H T RISNTau)"
      by (rule ri_nb_class_carriers(2), fact step.hyps(2))
    show ?case by (fact endpoint_at[unfolded ri_nb_target.simps])
  qed
qed

lemma ri_sem_tau_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P"
  shows "ri_sem_tau k G H T (ri_config_class G H T c P) Y \<longleftrightarrow>
    (\<exists>Q. ri_red k (ri_chart_env G H c) T P Q \<and> Y = ri_config_class G H T c Q)"
proof -
  have ok_at: "ri_nb_ok G H T RISNTau" unfolding ri_nb_ok.simps by (rule TrueI)
  have eq_at: "ri_sem_tau k G H T (ri_config_class G H T c P) Y \<longleftrightarrow>
    (\<exists>Q. ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c RISNTau) Q \<and>
      Y = ri_config_class G H (ri_nb_target G H T RISNTau) c Q)"
    by (rule ri_nb_class_step_rep, fact rep_at, fact ok_at)
  show ?thesis by (fact eq_at[unfolded ri_nb_realize.simps ri_nb_target.simps ri_lts_tau_iff])
qed

lemma ri_sem_tau_star_raw_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P" and run_at: "rtranclp (ri_sem_tau k G H T) (ri_config_class G H T c P) Y"
  shows "\<exists>Q. ri_red_star k (ri_chart_env G H c) T P Q \<and> ri_config_rep G H T c Q \<and> Y = ri_config_class G H T c Q"
  using run_at
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, rule conjI, fact rep_at, rule refl)
next
  case (step U V)
  from step.IH obtain Q where prefix_at: "ri_red_star k (ri_chart_env G H c) T P Q"
    and rep_mid: "ri_config_rep G H T c Q" and mid_eq: "U = ri_config_class G H T c Q" by (elim exE conjE)
  have ex_at: "\<exists>R. ri_red k (ri_chart_env G H c) T Q R \<and> V = ri_config_class G H T c R"
    by (rule ri_sem_tau_rep[THEN iffD1], fact rep_mid, fact step.hyps(2)[unfolded mid_eq])
  from ex_at obtain R where edge_at: "ri_red k (ri_chart_env G H c) T Q R"
    and end_eq: "V = ri_config_class G H T c R" by (elim exE conjE)
  have rep_end: "ri_config_rep G H T c R" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact rep_mid, rule conjI, rule ri_config_rep_chart, fact rep_mid, rule ri_red_subject, fact edge_at)
  show ?case by (rule exI[where x=R], rule conjI, rule rtranclp.rtrancl_into_rtrancl, fact prefix_at, fact edge_at,
      rule conjI, fact rep_end, fact end_eq)
qed

lemma ri_sem_tau_star_raw_reverse:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P" and run_at: "ri_red_star k (ri_chart_env G H c) T P Q"
  shows "ri_sem_tau_star k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  using run_at
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule ri_sem_tau_star_refl, rule ri_config_class_member, fact rep_at)
next
  case (step U V)
  have rep_mid: "ri_config_rep G H T c U" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact rep_at, rule conjI, rule ri_config_rep_chart, fact rep_at,
        rule ri_red_star_subject, rule ri_config_rep_proc, fact rep_at, fact step.hyps(1))
  have edge_at: "ri_sem_tau k G H T (ri_config_class G H T c U) (ri_config_class G H T c V)"
    by (rule ri_sem_tau_rep[THEN iffD2], fact rep_mid, rule exI[where x=V], rule conjI, fact step.hyps(2), rule refl)
  show ?case by (rule ri_sem_tau_star_trans, fact step.IH, rule ri_sem_tau_star_one, fact edge_at)
qed

lemma ri_sem_tau_star_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P"
  shows "ri_sem_tau_star k G H T (ri_config_class G H T c P) Y \<longleftrightarrow>
    (\<exists>Q. ri_red_star k (ri_chart_env G H c) T P Q \<and> Y = ri_config_class G H T c Q)"
proof (rule iffI)
  assume path_at: "ri_sem_tau_star k G H T (ri_config_class G H T c P) Y"
  have ex_at: "\<exists>Q. ri_red_star k (ri_chart_env G H c) T P Q \<and> ri_config_rep G H T c Q \<and> Y = ri_config_class G H T c Q"
    by (rule ri_sem_tau_star_raw_forward, fact rep_at, fact path_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
  from ex_at obtain Q where run_at: "ri_red_star k (ri_chart_env G H c) T P Q"
    and end_eq: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  show "\<exists>Q. ri_red_star k (ri_chart_env G H c) T P Q \<and> Y = ri_config_class G H T c Q"
    by (rule exI[where x=Q], rule conjI, fact run_at, fact end_eq)
next
  assume ex_at: "\<exists>Q. ri_red_star k (ri_chart_env G H c) T P Q \<and> Y = ri_config_class G H T c Q"
  from ex_at obtain Q where run_at: "ri_red_star k (ri_chart_env G H c) T P Q" and end_eq: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  show "ri_sem_tau_star k G H T (ri_config_class G H T c P) Y" unfolding end_eq
    by (rule ri_sem_tau_star_raw_reverse, fact rep_at, fact run_at)
qed

text \<open>Transport actual finite tau paths, retaining the chosen source action.
The induction is on the original semantic path, not on reachability in a
new auxiliary relation.\<close>
lemma ri_sem_tau_world_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes act_at: "ri_world_action G H T J L f g X U" and path_at: "ri_sem_tau_star k G H T X Y"
  shows "\<exists>V. ri_sem_tau_star k J L T U V \<and> ri_world_action G H T J L f g Y V"
proof -
  have run_at: "rtranclp (ri_sem_tau k G H T) X Y" by (fact path_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
  from run_at show ?thesis
  proof (induction rule: rtranclp_induct)
    case base
    show ?case by (rule exI[where x=U], rule conjI, rule ri_sem_tau_star_refl, rule ri_world_action_target, fact act_at, fact act_at)
  next
    case (step A B)
    from step.IH obtain C where prefix_at: "ri_sem_tau_star k J L T U C"
      and act_mid: "ri_world_action G H T J L f g A C" by (elim exE conjE)
    have raw_ex: "\<exists>D. ri_nb_class_step k J L T C (ri_nb_move f g RISNTau) D \<and>
        ri_world_action G H (ri_nb_target G H T RISNTau) J L f g B D"
      by (rule ri_nb_class_step_world, fact act_mid, fact step.hyps(2))
    have ex_at: "\<exists>D. ri_sem_tau k J L T C D \<and> ri_world_action G H T J L f g B D"
      by (fact raw_ex[unfolded ri_nb_move.simps ri_nb_target.simps])
    from ex_at obtain D where edge_at: "ri_sem_tau k J L T C D" and act_end: "ri_world_action G H T J L f g B D" by (elim exE conjE)
    show ?case by (rule exI[where x=D], rule conjI, rule ri_sem_tau_star_trans, fact prefix_at, rule ri_sem_tau_star_one, fact edge_at, fact act_end)
  qed
qed

lemma ri_sem_tau_world_iff:
  assumes source_act: "ri_world_action G H T J L f g X U" and target_act: "ri_world_action G H T J L f g Y V"
  shows "ri_sem_tau_star k G H T X Y \<longleftrightarrow> ri_sem_tau_star k J L T U V"
proof (rule iffI)
  assume path_at: "ri_sem_tau_star k G H T X Y"
  have ex_at: "\<exists>Z. ri_sem_tau_star k J L T U Z \<and> ri_world_action G H T J L f g Y Z"
    by (rule ri_sem_tau_world_forward, fact source_act, fact path_at)
  from ex_at obtain Z where path_end: "ri_sem_tau_star k J L T U Z" and act_end: "ri_world_action G H T J L f g Y Z" by (elim exE conjE)
  have eq_at: "Z = V" by (rule ri_world_action_unique, fact act_end, fact target_act)
  show "ri_sem_tau_star k J L T U V" by (fact path_end[unfolded eq_at])
next
  assume path_at: "ri_sem_tau_star k J L T U V"
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  have source_inv: "ri_world_action J L T G H ?f ?g U X" by (rule ri_world_action_inverse, fact source_act)
  have target_inv: "ri_world_action J L T G H ?f ?g V Y" by (rule ri_world_action_inverse, fact target_act)
  have ex_at: "\<exists>Z. ri_sem_tau_star k G H T X Z \<and> ri_world_action J L T G H ?f ?g V Z"
    by (rule ri_sem_tau_world_forward, fact source_inv, fact path_at)
  from ex_at obtain Z where path_end: "ri_sem_tau_star k G H T X Z" and act_end: "ri_world_action J L T G H ?f ?g V Z" by (elim exE conjE)
  have eq_at: "Z = Y" by (rule ri_world_action_unique, fact act_end, fact target_inv)
  show "ri_sem_tau_star k G H T X Y" by (fact path_end[unfolded eq_at])
qed


section \<open>Semantic Weak Output\<close>

(* Source theory: RI_Semantic_Weak_Output (v1.1.0). Original body follows. *)

text \<open>FV157 Weak-Actions. Only value and known-name outputs are weak
nonbinding visible actions. Demand and name inputs are environmental
challenges, not weak input matching.\<close>
fun ri_sem_output_label :: "ri_sem_nb \<Rightarrow> bool" where
  "ri_sem_output_label RISNTau = False"
| "ri_sem_output_label (RISNVOut u v) = True"
| "ri_sem_output_label (RISNNOut u w) = True"
| "ri_sem_output_label (RISNDemand d) = False"

lemma ri_sem_output_target:
  assumes label_at: "ri_sem_output_label l"
  shows "ri_nb_target G H T l = T"
  using label_at by (cases l) simp_all

definition ri_sem_weak_out :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> ri_sem_nb \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_sem_weak_out k G H T X l Y \<longleftrightarrow> ri_sem_output_label l \<and>
    (\<exists>A B. ri_sem_tau_star k G H T X A \<and> ri_nb_class_step k G H T A l B \<and> ri_sem_tau_star k G H T B Y)"

lemma ri_sem_weak_out_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P" and label_at: "ri_sem_output_label l"
    and ok_at: "ri_nb_ok G H T l"
  shows "ri_sem_weak_out k G H T (ri_config_class G H T c P) l Y \<longleftrightarrow>
    (\<exists>A B Q. ri_red_star k (ri_chart_env G H c) T P A \<and>
      ri_lts k (ri_chart_env G H c) T A (ri_nb_realize c l) B \<and>
      ri_red_star k (ri_chart_env G H c) T B Q \<and> Y = ri_config_class G H T c Q)"
proof -
  have target_eq: "ri_nb_target G H T l = T" by (rule ri_sem_output_target, fact label_at)
  show ?thesis
  proof (rule iffI)
    assume weak_at: "ri_sem_weak_out k G H T (ri_config_class G H T c P) l Y"
    from weak_at obtain U V where pre_at: "ri_sem_tau_star k G H T (ri_config_class G H T c P) U"
      and visible_at: "ri_nb_class_step k G H T U l V" and post_at: "ri_sem_tau_star k G H T V Y"
      unfolding ri_sem_weak_out_def by (elim exE conjE)
    have ex_pre: "\<exists>A. ri_red_star k (ri_chart_env G H c) T P A \<and> ri_config_rep G H T c A \<and> U = ri_config_class G H T c A"
      by (rule ri_sem_tau_star_raw_forward, fact rep_at, fact pre_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
    from ex_pre obtain A where raw_pre: "ri_red_star k (ri_chart_env G H c) T P A" and rep_mid: "ri_config_rep G H T c A"
      and mid_eq: "U = ri_config_class G H T c A" by (elim exE conjE)
    have ex_vis: "\<exists>B. ri_lts k (ri_chart_env G H c) T A (ri_nb_realize c l) B \<and> V = ri_config_class G H (ri_nb_target G H T l) c B"
      by (rule ri_nb_class_step_rep[THEN iffD1], fact rep_mid, fact ok_at, fact visible_at[unfolded mid_eq])
    from ex_vis obtain B where raw_vis: "ri_lts k (ri_chart_env G H c) T A (ri_nb_realize c l) B"
      and vis_eq: "V = ri_config_class G H (ri_nb_target G H T l) c B" by (elim exE conjE)
    have rep_post_raw: "ri_config_rep G H (ri_nb_target G H T l) c B" by (rule ri_nb_endpoint, fact rep_mid, fact ok_at, fact raw_vis)
    have rep_post: "ri_config_rep G H T c B" by (fact rep_post_raw[unfolded target_eq])
    have ex_post: "\<exists>Q. ri_red_star k (ri_chart_env G H c) T B Q \<and> Y = ri_config_class G H T c Q"
      by (rule ri_sem_tau_star_rep[THEN iffD1], fact rep_post, fact post_at[unfolded vis_eq target_eq])
    from ex_post obtain Q where raw_post: "ri_red_star k (ri_chart_env G H c) T B Q"
      and end_eq: "Y = ri_config_class G H T c Q" by (elim exE conjE)
    show "\<exists>A B Q. ri_red_star k (ri_chart_env G H c) T P A \<and>
      ri_lts k (ri_chart_env G H c) T A (ri_nb_realize c l) B \<and>
      ri_red_star k (ri_chart_env G H c) T B Q \<and> Y = ri_config_class G H T c Q"
      by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Q], rule conjI, fact raw_pre,
          rule conjI, fact raw_vis, rule conjI, fact raw_post, fact end_eq)
  next
    assume ex_at: "\<exists>A B Q. ri_red_star k (ri_chart_env G H c) T P A \<and>
      ri_lts k (ri_chart_env G H c) T A (ri_nb_realize c l) B \<and>
      ri_red_star k (ri_chart_env G H c) T B Q \<and> Y = ri_config_class G H T c Q"
    from ex_at obtain A B Q where raw_pre: "ri_red_star k (ri_chart_env G H c) T P A"
      and raw_vis: "ri_lts k (ri_chart_env G H c) T A (ri_nb_realize c l) B"
      and raw_post: "ri_red_star k (ri_chart_env G H c) T B Q" and end_eq: "Y = ri_config_class G H T c Q" by (elim exE conjE)
    have rep_mid: "ri_config_rep G H T c A" unfolding ri_config_rep_def
      by (rule conjI, rule ri_config_rep_world, fact rep_at, rule conjI, rule ri_config_rep_chart, fact rep_at,
          rule ri_red_star_subject, rule ri_config_rep_proc, fact rep_at, fact raw_pre)
    have rep_post_raw: "ri_config_rep G H (ri_nb_target G H T l) c B" by (rule ri_nb_endpoint, fact rep_mid, fact ok_at, fact raw_vis)
    have rep_post: "ri_config_rep G H T c B" by (fact rep_post_raw[unfolded target_eq])
    have visible_raw: "ri_nb_class_step k G H T (ri_config_class G H T c A) l (ri_config_class G H (ri_nb_target G H T l) c B)"
      by (rule ri_nb_class_step_intro, fact rep_mid, fact ok_at, fact raw_vis)
    show "ri_sem_weak_out k G H T (ri_config_class G H T c P) l Y" unfolding ri_sem_weak_out_def end_eq
      by (rule conjI, fact label_at, rule exI[where x="ri_config_class G H T c A"], rule exI[where x="ri_config_class G H T c B"],
          rule conjI, rule ri_sem_tau_star_raw_reverse, fact rep_at, fact raw_pre,
          rule conjI, fact visible_raw[unfolded target_eq], rule ri_sem_tau_star_raw_reverse, fact rep_post, fact raw_post)
  qed
qed

definition ri_sem_weak_barb :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> bool" where
  "ri_sem_weak_barb k G H T X u \<longleftrightarrow> (\<exists>Y. ri_sem_tau_star k G H T X Y \<and> ri_sem_barb G H T Y u)"

lemma ri_sem_weak_barb_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H"
  shows "ri_sem_weak_barb k G H T (ri_config_class G H T c P) u \<longleftrightarrow> ri_weak_barb k (ri_chart_env G H c) T P (ri_realize_ref c u)"
proof (rule iffI)
  assume weak_at: "ri_sem_weak_barb k G H T (ri_config_class G H T c P) u"
  from weak_at obtain Y where path_at: "ri_sem_tau_star k G H T (ri_config_class G H T c P) Y"
    and hit_at: "ri_sem_barb G H T Y u" unfolding ri_sem_weak_barb_def by (elim exE conjE)
  have ex_at: "\<exists>Q. ri_red_star k (ri_chart_env G H c) T P Q \<and> ri_config_rep G H T c Q \<and> Y = ri_config_class G H T c Q"
    by (rule ri_sem_tau_star_raw_forward, fact rep_at, fact path_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
  from ex_at obtain Q where raw_at: "ri_red_star k (ri_chart_env G H c) T P Q" and rep_end: "ri_config_rep G H T c Q"
    and end_eq: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  have raw_hit: "ri_barb (ri_chart_env G H c) T Q (ri_realize_ref c u)"
    by (rule ri_sem_barb_rep[THEN iffD1], fact rep_end, fact ref_at, fact hit_at[unfolded end_eq])
  show "ri_weak_barb k (ri_chart_env G H c) T P (ri_realize_ref c u)" unfolding ri_weak_barb_def
    by (rule exI[where x=Q], rule conjI, fact raw_at, fact raw_hit)
next
  assume weak_at: "ri_weak_barb k (ri_chart_env G H c) T P (ri_realize_ref c u)"
  from weak_at obtain Q where raw_at: "ri_red_star k (ri_chart_env G H c) T P Q"
    and raw_hit: "ri_barb (ri_chart_env G H c) T Q (ri_realize_ref c u)" unfolding ri_weak_barb_def by (elim exE conjE)
  have rep_end: "ri_config_rep G H T c Q" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact rep_at, rule conjI, rule ri_config_rep_chart, fact rep_at,
        rule ri_red_star_subject, rule ri_config_rep_proc, fact rep_at, fact raw_at)
  show "ri_sem_weak_barb k G H T (ri_config_class G H T c P) u" unfolding ri_sem_weak_barb_def
    by (rule exI[where x="ri_config_class G H T c Q"], rule conjI, rule ri_sem_tau_star_raw_reverse, fact rep_at, fact raw_at,
        rule ri_sem_barb_rep[THEN iffD2], fact rep_end, fact ref_at, fact raw_hit)
qed


section \<open>Semantic Weak BOut\<close>

(* Source theory: RI_Semantic_Weak_BOut (v1.1.0). Original body follows. *)

text \<open>The post-tau segment runs in the extended handle world. The
binder coordinate is retained through the post-path and only then
abstracted. Alpha conversion transports that very path.\<close>
definition ri_weak_bout_at :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'd ri_kind \<Rightarrow> ri_handle \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_weak_bout_at k G H T X u K a Y \<longleftrightarrow>
    (\<exists>A B. ri_sem_tau_star k G H T X A \<and> ri_bout_class_step k G H T A u K a B \<and>
      ri_sem_tau_star k G (H(a := Some K)) T B Y)"

lemma ri_weak_bout_at_parts:
  assumes weak_at: "ri_weak_bout_at k G H T X u K a Y"
  shows "a \<notin> dom H" "Y \<in> ri_config_carrier G (H(a := Some K)) T"
proof -
  from weak_at obtain A B where visible_at: "ri_bout_class_step k G H T A u K a B"
    and post_at: "ri_sem_tau_star k G (H(a := Some K)) T B Y" unfolding ri_weak_bout_at_def by (elim exE conjE)
  show "a \<notin> dom H" by (fact visible_at[unfolded ri_bout_class_step_def, THEN conjunct2, THEN conjunct1])
  show "Y \<in> ri_config_carrier G (H(a := Some K)) T" by (rule ri_sem_tau_star_carriers(2), fact post_at)
qed

lemma ri_weak_bout_at_alpha:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes weak_at: "ri_weak_bout_at k G H T X u K a Y" and alpha_at: "ri_handle_res_alpha G H T K a Y b Z"
  shows "ri_weak_bout_at k G H T X u K b Z"
proof -
  from weak_at obtain A B where pre_at: "ri_sem_tau_star k G H T X A" and visible_at: "ri_bout_class_step k G H T A u K a B"
    and post_at: "ri_sem_tau_star k G (H(a := Some K)) T B Y" unfolding ri_weak_bout_at_def by (elim exE conjE)
  have fresh_a: "a \<notin> dom H" by (rule ri_handle_res_alpha_parts(1), fact alpha_at)
  have fresh_b: "b \<notin> dom H" by (rule ri_handle_res_alpha_parts(2), fact alpha_at)
  have act_end: "ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b) Y Z"
    by (rule ri_handle_res_alpha_parts(3), fact alpha_at)
  have ex_mid: "\<exists>V. ri_handle_res_alpha G H T K a B b V"
    by (rule ri_handle_res_alpha_total, fact fresh_a, fact fresh_b, rule ri_bout_class_target, fact visible_at)
  from ex_mid obtain V where alpha_mid: "ri_handle_res_alpha G H T K a B b V" by (elim exE)
  have act_mid: "ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b) B V"
    by (rule ri_handle_res_alpha_parts(3), fact alpha_mid)
  have visible_new: "ri_bout_class_step k G H T A u K b V" by (rule ri_bout_class_alpha, fact visible_at, fact alpha_mid)
  have post_new: "ri_sem_tau_star k G (H(b := Some K)) T V Z" by (rule ri_sem_tau_world_iff[THEN iffD1], fact act_mid, fact act_end, fact post_at)
  show ?thesis unfolding ri_weak_bout_at_def
    by (rule exI[where x=A], rule exI[where x=V], rule conjI, fact pre_at, rule conjI, fact visible_new, fact post_new)
qed

definition ri_weak_bout_res :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_handle_res_class_type \<Rightarrow> bool" where
  "ri_weak_bout_res k G H T X u K C \<longleftrightarrow>
    (\<exists>a Y. ri_weak_bout_at k G H T X u K a Y \<and> C = ri_handle_res_class G H T K a Y)"

lemma ri_weak_bout_res_target:
  assumes weak_at: "ri_weak_bout_res k G H T X u K C"
  shows "C \<in> ri_handle_res_carrier G H T K"
proof -
  from weak_at obtain a Y where raw_at: "ri_weak_bout_at k G H T X u K a Y" and cls_eq: "C = ri_handle_res_class G H T K a Y"
    unfolding ri_weak_bout_res_def by (elim exE conjE)
  show ?thesis unfolding cls_eq by (rule ri_handle_res_carrier_intro, rule ri_weak_bout_at_parts(1), fact raw_at, rule ri_weak_bout_at_parts(2), fact raw_at)
qed

lemma ri_weak_bout_res_open_iff:
  assumes carrier_at: "C \<in> ri_handle_res_carrier G H T K" and open_at: "ri_handle_res_open G H T K C b Z"
  shows "ri_weak_bout_res k G H T X u K C \<longleftrightarrow> ri_weak_bout_at k G H T X u K b Z"
proof (rule iffI)
  assume weak_at: "ri_weak_bout_res k G H T X u K C"
  from weak_at obtain a Y where raw_at: "ri_weak_bout_at k G H T X u K a Y" and cls_eq: "C = ri_handle_res_class G H T K a Y"
    unfolding ri_weak_bout_res_def by (elim exE conjE)
  have alpha_at: "ri_handle_res_alpha G H T K a Y b Z" by (fact open_at[unfolded cls_eq ri_handle_res_open_rep])
  show "ri_weak_bout_at k G H T X u K b Z" by (rule ri_weak_bout_at_alpha, fact raw_at, fact alpha_at)
next
  assume weak_at: "ri_weak_bout_at k G H T X u K b Z"
  have cls_eq: "C = ri_handle_res_class G H T K b Z" by (rule ri_handle_res_open_data(3), fact carrier_at, fact open_at)
  show "ri_weak_bout_res k G H T X u K C" unfolding ri_weak_bout_res_def cls_eq
    by (rule exI[where x=b], rule exI[where x=Z], rule conjI, fact weak_at, rule refl)
qed

lemma ri_bout_res_is_weak:
  assumes step_at: "ri_bout_res_step k G H T X u K C"
  shows "ri_weak_bout_res k G H T X u K C"
proof -
  from step_at obtain a Y where raw_at: "ri_bout_class_step k G H T X u K a Y" and cls_eq: "C = ri_handle_res_class G H T K a Y"
    unfolding ri_bout_res_step_def by (elim exE conjE)
  from raw_at obtain c P where rep_at: "ri_config_rep G H T c P" and src_eq: "X = ri_config_class G H T c P"
    unfolding ri_bout_class_step_def by (elim exE conjE)
  have src_carrier: "X \<in> ri_config_carrier G H T" unfolding src_eq by (rule ri_config_class_member, fact rep_at)
  have target_carrier: "Y \<in> ri_config_carrier G (H(a := Some K)) T" by (rule ri_bout_class_target, fact raw_at)
  have weak_at: "ri_weak_bout_at k G H T X u K a Y" unfolding ri_weak_bout_at_def
    by (rule exI[where x=X], rule exI[where x=Y], rule conjI, rule ri_sem_tau_star_refl, fact src_carrier,
        rule conjI, fact raw_at, rule ri_sem_tau_star_refl, fact target_carrier)
  show ?thesis unfolding ri_weak_bout_res_def cls_eq
    by (rule exI[where x=a], rule exI[where x=Y], rule conjI, fact weak_at, rule refl)
qed

lemma ri_weak_bout_at_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H" and fresh_at: "a \<notin> dom H"
  shows "ri_weak_bout_at k G H T (ri_config_class G H T c P) u K a Y \<longleftrightarrow>
    (\<exists>A m B Q. ri_red_star k (ri_chart_env G H c) T P A \<and>
      ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B \<and>
      ri_red_star k (ri_chart_env G (H(a := Some K)) (c(a := m))) T B Q \<and>
      Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q)"
proof (rule iffI)
  assume weak_at: "ri_weak_bout_at k G H T (ri_config_class G H T c P) u K a Y"
  from weak_at obtain U V where pre_at: "ri_sem_tau_star k G H T (ri_config_class G H T c P) U"
    and visible_at: "ri_bout_class_step k G H T U u K a V" and post_at: "ri_sem_tau_star k G (H(a := Some K)) T V Y"
    unfolding ri_weak_bout_at_def by (elim exE conjE)
  have ex_pre: "\<exists>A. ri_red_star k (ri_chart_env G H c) T P A \<and> ri_config_rep G H T c A \<and> U = ri_config_class G H T c A"
    by (rule ri_sem_tau_star_raw_forward, fact rep_at, fact pre_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
  from ex_pre obtain A where raw_pre: "ri_red_star k (ri_chart_env G H c) T P A" and rep_mid: "ri_config_rep G H T c A"
    and mid_eq: "U = ri_config_class G H T c A" by (elim exE conjE)
  have ex_vis: "\<exists>m B. ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B \<and>
    V = ri_config_class G (H(a := Some K)) T (c(a := m)) B"
    by (rule ri_bout_class_step_rep[THEN iffD1], fact rep_mid, fact ref_at, fact fresh_at, fact visible_at[unfolded mid_eq])
  from ex_vis obtain m B where raw_vis: "ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B"
    and vis_eq: "V = ri_config_class G (H(a := Some K)) T (c(a := m)) B" by (elim exE conjE)
  have rep_post: "ri_config_rep G (H(a := Some K)) T (c(a := m)) B" by (rule ri_bout_endpoint, fact rep_mid, fact fresh_at, fact raw_vis)
  have ex_post: "\<exists>Q. ri_red_star k (ri_chart_env G (H(a := Some K)) (c(a := m))) T B Q \<and>
    Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q"
    by (rule ri_sem_tau_star_rep[THEN iffD1], fact rep_post, fact post_at[unfolded vis_eq])
  from ex_post obtain Q where raw_post: "ri_red_star k (ri_chart_env G (H(a := Some K)) (c(a := m))) T B Q"
    and end_eq: "Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q" by (elim exE conjE)
  show "\<exists>A m B Q. ri_red_star k (ri_chart_env G H c) T P A \<and>
      ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B \<and>
      ri_red_star k (ri_chart_env G (H(a := Some K)) (c(a := m))) T B Q \<and>
      Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q"
    by (rule exI[where x=A], rule exI[where x=m], rule exI[where x=B], rule exI[where x=Q],
        rule conjI, fact raw_pre, rule conjI, fact raw_vis, rule conjI, fact raw_post, fact end_eq)
next
  assume ex_at: "\<exists>A m B Q. ri_red_star k (ri_chart_env G H c) T P A \<and>
      ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B \<and>
      ri_red_star k (ri_chart_env G (H(a := Some K)) (c(a := m))) T B Q \<and>
      Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q"
  from ex_at obtain A m B Q where raw_pre: "ri_red_star k (ri_chart_env G H c) T P A"
    and raw_vis: "ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B"
    and raw_post: "ri_red_star k (ri_chart_env G (H(a := Some K)) (c(a := m))) T B Q"
    and end_eq: "Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q" by (elim exE conjE)
  have rep_mid: "ri_config_rep G H T c A" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact rep_at, rule conjI, rule ri_config_rep_chart, fact rep_at,
        rule ri_red_star_subject, rule ri_config_rep_proc, fact rep_at, fact raw_pre)
  have rep_post: "ri_config_rep G (H(a := Some K)) T (c(a := m)) B" by (rule ri_bout_endpoint, fact rep_mid, fact fresh_at, fact raw_vis)
  have visible_at: "ri_bout_class_step k G H T (ri_config_class G H T c A) u K a (ri_config_class G (H(a := Some K)) T (c(a := m)) B)"
    by (rule ri_bout_class_step_rep[THEN iffD2], fact rep_mid, fact ref_at, fact fresh_at, rule exI[where x=m], rule exI[where x=B], rule conjI, fact raw_vis, rule refl)
  show "ri_weak_bout_at k G H T (ri_config_class G H T c P) u K a Y" unfolding ri_weak_bout_at_def end_eq
    by (rule exI[where x="ri_config_class G H T c A"], rule exI[where x="ri_config_class G (H(a := Some K)) T (c(a := m)) B"],
        rule conjI, rule ri_sem_tau_star_raw_reverse, fact rep_at, fact raw_pre, rule conjI, fact visible_at,
        rule ri_sem_tau_star_raw_reverse, fact rep_post, fact raw_post)
qed

end
