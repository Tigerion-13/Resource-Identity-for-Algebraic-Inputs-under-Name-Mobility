theory RI_Value_Discharge
  imports RI_Public_Name_Discharge
begin

text \<open>Value discharge is independent of the name chart. The supplied
value is admissible in the base value environment, not the extended one.\<close>
lemma ri_value_discharge_world:
  assumes fr: "x \<notin> dom T" and w: "ri_world_wf G H (T(x := Some D))"
  shows "ri_world_wf G H T"
proof -
  have ext: "ri_ctx_extends T (T(x := Some D))" by (rule ri_ctx_fresh_extend, fact fr)
  have ft: "finite (dom T)" by (rule ri_ctx_extends_finite_small, fact ext, rule ri_world_finite_parts(3), fact w)
  show ?thesis unfolding ri_world_wf_def
    by (rule conjI, rule ri_world_finite_parts(1), fact w, rule conjI, rule ri_world_finite_parts(2), fact w, fact ft)
qed

definition ri_value_discharge_raw :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_vvar \<Rightarrow> 'd ri_dim \<Rightarrow> ri_value_expression \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_value_discharge_raw G H T x D v c P R \<longleftrightarrow>
    ri_proc_subst (ri_chart_env G H c) (T(x := Some D)) (ri_chart_env G H c) T id (RI_X(x := v)) P R"

lemma ri_value_discharge_raw_endpoint:
  assumes fr: "x \<notin> dom T" and cp: "ri_config_rep G H (T(x := Some D)) c P"
    and graph: "ri_value_discharge_raw G H T x D v c P R"
  shows "ri_config_rep G H T c R"
proof -
  have world: "ri_world_wf G H T" by (rule ri_value_discharge_world, fact fr, rule ri_config_rep_world, fact cp)
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have wf: "ri_proc_wf (ri_chart_env G H c) T R" by (rule ri_proc_subst_target, fact graph[unfolded ri_value_discharge_raw_def])
  show ?thesis unfolding ri_config_rep_def by (rule conjI, fact world, rule conjI, fact chart, fact wf)
qed

lemma ri_value_discharge_raw_total:
  assumes fr: "x \<notin> dom T" and adm: "ri_value_adm T v D" and cp: "ri_config_rep G H (T(x := Some D)) c P"
  shows "\<exists>R. ri_value_discharge_raw G H T x D v c P R \<and> ri_config_rep G H T c R"
proof -
  have world: "ri_world_wf G H T" by (rule ri_value_discharge_world, fact fr, rule ri_config_rep_world, fact cp)
  have ft: "finite (dom T)" by (rule ri_world_finite_parts(3), fact world)
  have ex: "\<exists>R. ri_proc_subst (ri_chart_env G H c) (T(x := Some D)) (ri_chart_env G H c) T id (RI_X(x := v)) P R \<and>
    ri_proc_wf (ri_chart_env G H c) T R"
    by (rule ri_proc_value_receive, rule ri_config_rep_proc, fact cp, fact ft, fact fr, fact adm)
  from ex obtain R where g: "ri_value_discharge_raw G H T x D v c P R"
    unfolding ri_value_discharge_raw_def by (elim exE conjE)
  show ?thesis by (rule exI[where x=R], rule conjI, fact g, rule ri_value_discharge_raw_endpoint, fact fr, fact cp, fact g)
qed

lemma ri_value_discharge_raw_unique:
  assumes r: "ri_value_discharge_raw G H T x D v c P R" and s: "ri_value_discharge_raw G H T x D v c P S"
  shows "R = S"
  by (rule ri_proc_subst_unique, fact r[unfolded ri_value_discharge_raw_def], fact s[unfolded ri_value_discharge_raw_def])

lemma ri_value_discharge_raw_orbit:
  assumes fr: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and orb: "ri_config_orbit G H (T(x := Some D)) c P d Q"
    and graph: "ri_value_discharge_raw G H T x D v c P R"
  shows "\<exists>S. ri_value_discharge_raw G H T x D v d Q S \<and> ri_config_orbit G H T c R d S"
proof -
  from orb obtain p where cp: "ri_config_rep G H (T(x := Some D)) c P" and dq: "ri_config_rep G H (T(x := Some D)) d Q"
    and r: "ri_chart_refresh G H (T(x := Some D)) c d p"
    and sc: "ri_sc (ri_chart_env G H d) (T(x := Some D)) (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have refresh: "ri_chart_refresh G H T c d p" by (rule ri_chart_refresh_rebase_values, fact r)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d"
    by (rule ri_chart_refresh_env, fact refresh, rule ri_config_rep_chart, fact cp, rule ri_config_rep_chart, fact dq)
  have only_names: "ri_name_only_perm p" by (fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  have vals: "p \<bullet> T = T" by (rule ri_name_only_values, fact only_names)
  have px: "p \<bullet> x = x" by (rule ri_chart_refresh_value_fixed, fact r)
  have pv: "p \<bullet> v = v" by (rule ri_name_only_expr, fact only_names)
  have moved: "ri_proc_subst (ri_chart_env G H d) (T(x := Some D)) (ri_chart_env G H d) T id (RI_X(x := v)) (p \<bullet> P) (p \<bullet> R)"
  proof -
    note tr = ri_value_receive_perm[OF graph[unfolded ri_value_discharge_raw_def], where p=p]
    show ?thesis by (fact tr[unfolded env vals px pv])
  qed
  have ex: "\<exists>S. ri_value_discharge_raw G H T x D v d Q S \<and> ri_config_rep G H T d S"
    by (rule ri_value_discharge_raw_total, fact fr, fact adm, fact dq)
  from ex obtain S where gs: "ri_value_discharge_raw G H T x D v d Q S" and ds: "ri_config_rep G H T d S" by (elim exE conjE)
  have out_sc: "ri_sc (ri_chart_env G H d) T (p \<bullet> R) S"
    by (rule ri_sc_subst, fact sc, fact moved, fact gs[unfolded ri_value_discharge_raw_def])
  have cr: "ri_config_rep G H T c R" by (rule ri_value_discharge_raw_endpoint, fact fr, fact cp, fact graph)
  have out_orbit: "ri_config_orbit G H T c R d S" unfolding ri_config_orbit_def
    by (rule conjI, fact cr, rule conjI, fact ds, rule exI[where x=p], rule conjI, fact refresh, fact out_sc)
  show ?thesis by (rule exI[where x=S], rule conjI, fact gs, fact out_orbit)
qed

end
