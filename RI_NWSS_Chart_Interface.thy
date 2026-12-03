theory RI_NWSS_Chart_Interface
  imports RI_NWSS_Greatest
begin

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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
