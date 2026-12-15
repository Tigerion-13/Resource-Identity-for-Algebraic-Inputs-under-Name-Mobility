theory RI_NWSS_Tau_Matching
  imports RI_NWSS_Greatest
begin

section \<open>NWSS Chart Interface\<close>

(* Source theory: RI_NWSS_Chart_Interface (v1.1.0). Original body follows. *)

text \<open>Every public-fresh name is concrete-fresh in some common chart
of the two configurations. This justifies the index set of the NIn fresh
challenge; it does not assert that arbitrary fixed concrete auxiliary
processes are independent of the chart.\<close>
lemma ri_nwss_config_at_chart:
  assumes xc: "X \<in> ri_config_carrier G H T" and chart_at: "ri_chart_ok G H j"
  shows "\<exists>Q. ri_config_rep G H T j Q \<and> X = ri_config_class G H T j Q"
proof -
  from xc obtain c P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have ex_at: "\<exists>Q. ri_config_orbit G H T c P j Q" by (rule ri_config_common_chart, fact cp, fact chart_at)
  from ex_at obtain Q where orb_at: "ri_config_orbit G H T c P j Q" by (elim exE)
  have jq: "ri_config_rep G H T j Q" by (rule ri_config_orbit_rep(2), fact orb_at)
  have eq_at: "ri_config_class G H T c P = ri_config_class G H T j Q"
    by (rule ri_config_class_eq[THEN iffD2], fact cp, fact jq, fact orb_at)
  show ?thesis by (rule exI[where x=Q], rule conjI, fact jq, fact xx[unfolded eq_at])
qed

lemma ri_nwss_pair_fresh_chart:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes xc: "X \<in> ri_config_carrier G H T" and yc: "Y \<in> ri_config_carrier G H T"
    and fresh_at: "d \<notin> dom G"
  shows "\<exists>c P Q. ri_config_rep G H T c P \<and> ri_config_rep G H T c Q \<and>
    X = ri_config_class G H T c P \<and> Y = ri_config_class G H T c Q \<and>
    d \<notin> dom (ri_chart_env G H c)"
proof -
  from xc obtain c0 P0 where rep_at: "ri_config_rep G H T c0 P0"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact rep_at)
  have finite_g: "finite (dom (G(d := Some RINameKind)))"
    by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), fact world_at)
  have finite_h: "finite (dom H)" by (rule ri_world_finite_parts(2), fact world_at)
  have ex_at: "\<exists>c. ri_chart_ok (G(d := Some RINameKind)) H c"
    by (rule ri_chart_exists, fact finite_g, fact finite_h)
  from ex_at obtain c where chart_big: "ri_chart_ok (G(d := Some RINameKind)) H c" by (elim exE)
  have chart_at: "ri_chart_ok G H c"
    by (rule ri_public_discharge_chart(1)[where n=d and K=RINameKind], fact fresh_at, fact chart_big)
  have concrete_fresh: "d \<notin> dom (ri_chart_env G H c)"
    by (rule ri_public_discharge_chart(2)[where K=RINameKind], fact fresh_at, fact chart_big)
  have ex_x: "\<exists>P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P"
    by (rule ri_nwss_config_at_chart, fact xc, fact chart_at)
  from ex_x obtain P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P" by (elim exE conjE)
  have ex_y: "\<exists>Q. ri_config_rep G H T c Q \<and> Y = ri_config_class G H T c Q"
    by (rule ri_nwss_config_at_chart, fact yc, fact chart_at)
  from ex_y obtain Q where cq: "ri_config_rep G H T c Q" and yy: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  show ?thesis by (rule exI[where x=c], rule exI[where x=P], rule exI[where x=Q],
      rule conjI, fact cp, rule conjI, fact cq, rule conjI, fact xx, rule conjI, fact yy, fact concrete_fresh)
qed

lemma ri_nwss_fresh_index_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes xc: "X \<in> ri_config_carrier G H T" and yc: "Y \<in> ri_config_carrier G H T"
  shows "(\<forall>d. d \<notin> dom G \<longrightarrow> F d) \<longleftrightarrow>
    (\<forall>c P Q d. ri_config_rep G H T c P \<longrightarrow> ri_config_rep G H T c Q \<longrightarrow>
      X = ri_config_class G H T c P \<longrightarrow> Y = ri_config_class G H T c Q \<longrightarrow>
      d \<notin> dom (ri_chart_env G H c) \<longrightarrow> F d)"
proof (rule iffI)
  assume all_at: "\<forall>d. d \<notin> dom G \<longrightarrow> F d"
  show "\<forall>c P Q d. ri_config_rep G H T c P \<longrightarrow> ri_config_rep G H T c Q \<longrightarrow>
      X = ri_config_class G H T c P \<longrightarrow> Y = ri_config_class G H T c Q \<longrightarrow>
      d \<notin> dom (ri_chart_env G H c) \<longrightarrow> F d"
  proof (intro allI impI)
    fix c P Q d
    assume cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
      and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
      and concrete_fresh: "d \<notin> dom (ri_chart_env G H c)"
    have fresh_at: "d \<notin> dom G"
      by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact concrete_fresh)
    have impl_at: "d \<notin> dom G \<longrightarrow> F d" by (rule all_at[THEN spec])
    show "F d" by (rule mp, fact impl_at, fact fresh_at)
  qed
next
  assume all_at: "\<forall>c P Q d. ri_config_rep G H T c P \<longrightarrow> ri_config_rep G H T c Q \<longrightarrow>
      X = ri_config_class G H T c P \<longrightarrow> Y = ri_config_class G H T c Q \<longrightarrow>
      d \<notin> dom (ri_chart_env G H c) \<longrightarrow> F d"
  show "\<forall>d. d \<notin> dom G \<longrightarrow> F d"
  proof (intro allI impI)
    fix d
    assume fresh_at: "d \<notin> dom G"
    have ex_at: "\<exists>c P Q. ri_config_rep G H T c P \<and> ri_config_rep G H T c Q \<and>
      X = ri_config_class G H T c P \<and> Y = ri_config_class G H T c Q \<and>
      d \<notin> dom (ri_chart_env G H c)" by (rule ri_nwss_pair_fresh_chart, fact xc, fact yc, fact fresh_at)
    from ex_at obtain c P Q where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
      and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
      and concrete_fresh: "d \<notin> dom (ri_chart_env G H c)" by (elim exE conjE)
    from all_at cp cq xx yy concrete_fresh show "F d" by blast
  qed
qed


section \<open>NWSS Tau Matching\<close>

(* Source theory: RI_NWSS_Tau_Matching (v1.1.0). Original body follows. *)

text \<open>Lift the Tau field of an actual NWSS family to finite paths.
No transitivity of NWSS itself and no closure under contexts is assumed.\<close>
lemma ri_nwss_tau_match:
  assumes nwss_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and step_at: "ri_sem_tau k G H T X A"
  shows "\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B"
proof -
  have obs_at: "ri_nwss_obligations k R G H T X Y"
    by (rule ri_nwss_parts(4), fact nwss_at, fact rel_at)
  have tau_at: "ri_nwss_tau_at k R G H T X Y"
    by (rule ri_nwss_obligations_parts(1), fact obs_at)
  have all_at: "\<forall>A. ri_sem_tau k G H T X A \<longrightarrow> (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B)"
    by (fact tau_at[unfolded ri_nwss_tau_at_def])
  have impl_at: "ri_sem_tau k G H T X A \<longrightarrow> (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B)"
    by (rule all_at[THEN spec])
  show ?thesis by (rule mp, fact impl_at, fact step_at)
qed

lemma ri_nwss_tau_star_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nwss_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and path_at: "ri_sem_tau_star k G H T X A"
  shows "\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B"
proof -
  have run_at: "rtranclp (ri_sem_tau k G H T) X A" by (fact path_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
  from run_at show ?thesis
  proof (induction rule: rtranclp_induct)
    case base
    have yc: "Y \<in> ri_config_carrier G H T" by (rule ri_nwss_parts(2), fact nwss_at, fact rel_at)
    show ?case by (rule exI[where x=Y], rule conjI, rule ri_sem_tau_star_refl, fact yc, fact rel_at)
  next
    case (step U V)
    from step.IH obtain B where pre_at: "ri_sem_tau_star k G H T Y B" and rel_mid: "R G H T U B"
      by (elim exE conjE)
    have ex_at: "\<exists>C. ri_sem_tau_star k G H T B C \<and> R G H T V C"
      by (rule ri_nwss_tau_match, fact nwss_at, fact rel_mid, fact step.hyps(2))
    from ex_at obtain C where post_at: "ri_sem_tau_star k G H T B C" and rel_end: "R G H T V C"
      by (elim exE conjE)
    show ?case by (rule exI[where x=C], rule conjI, rule ri_sem_tau_star_trans, fact pre_at, fact post_at, fact rel_end)
  qed
qed

lemma ri_nwss_equiv_tau_star_match:
  assumes rel_at: "ri_nwss_equiv k G H T X Y" and path_at: "ri_sem_tau_star k G H T X A"
  shows "\<exists>B. ri_sem_tau_star k G H T Y B \<and> ri_nwss_equiv k G H T A B"
  by (rule ri_nwss_tau_star_match, rule ri_nwss_equiv_is_nwss, fact rel_at, fact path_at)

end
