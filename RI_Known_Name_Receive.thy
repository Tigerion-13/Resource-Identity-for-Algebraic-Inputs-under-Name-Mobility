theory RI_Known_Name_Receive
  imports RI_Semantic_Weak_BOut
begin

text \<open>Known-name challenge receive, including handle-valued names. Unlike public discharge, the supplied reference is realized in the current chart.\<close>
definition ri_known_receive_raw :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> ri_reference \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_known_receive_raw G H T n K u c P R \<longleftrightarrow>
    ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T (ri_chart_env G H c) T (id(n := ri_realize_ref c u)) RI_X P R"

lemma ri_known_receive_raw_endpoint:
  assumes fr: "n \<notin> dom G" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and graph: "ri_known_receive_raw G H T n K u c P R"
  shows "ri_config_rep G H T c R"
proof -
  have world: "ri_world_wf G H T" by (rule ri_public_discharge_world, fact fr, rule ri_config_rep_world, fact cp)
  have chart: "ri_chart_ok G H c" by (rule ri_public_discharge_chart(1)[where n=n and K=K], fact fr, rule ri_config_rep_chart, fact cp)
  have wf: "ri_proc_wf (ri_chart_env G H c) T R" by (rule ri_proc_subst_target, fact graph[unfolded ri_known_receive_raw_def])
  show ?thesis unfolding ri_config_rep_def by (rule conjI, fact world, rule conjI, fact chart, fact wf)
qed

lemma ri_known_receive_raw_total:
  assumes fr: "n \<notin> dom G" and decl: "ri_ref_kind G H u = Some K" and cp: "ri_config_rep (G(n := Some K)) H T c P"
  shows "\<exists>R. ri_known_receive_raw G H T n K u c P R \<and> ri_config_rep G H T c R"
proof -
  have world: "ri_world_wf G H T" by (rule ri_public_discharge_world, fact fr, rule ri_config_rep_world, fact cp)
  have chart: "ri_chart_ok (G(n := Some K)) H c" by (rule ri_config_rep_chart, fact cp)
  have fresh: "n \<notin> dom (ri_chart_env G H c)" by (rule ri_public_discharge_chart(2)[where K=K], fact fr, fact chart)
  have src_env: "ri_chart_env (G(n := Some K)) H c = (ri_chart_env G H c)(n := Some K)"
    by (rule ri_public_discharge_chart(3), fact fr, fact chart)
  have fg: "finite (dom (ri_chart_env G H c))"
    by (rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world, rule ri_world_finite_parts(2), fact world)
  have ref_at: "u \<in> ri_refs G H" unfolding ri_refs_declared using decl by simp
  have small_chart: "ri_chart_ok G H c" by (rule ri_public_discharge_chart(1)[where n=n and K=K], fact fr, fact chart)
  have at: "ri_chart_env G H c (ri_realize_ref c u) = Some K"
    by (rule trans, rule ri_chart_ref_at, fact small_chart, fact ref_at, fact decl)
  have wf: "ri_proc_wf ((ri_chart_env G H c)(n := Some K)) T P"
    by (fact ri_config_rep_proc[OF cp, unfolded src_env])
  have ex: "\<exists>R. ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T (ri_chart_env G H c) T (id(n := ri_realize_ref c u)) RI_X P R \<and>
    ri_proc_wf (ri_chart_env G H c) T R" by (rule ri_proc_name_receive, fact wf, fact fg, fact fresh, fact at)
  from ex obtain R where g: "ri_known_receive_raw G H T n K u c P R"
    unfolding ri_known_receive_raw_def by (elim exE conjE)
  show ?thesis by (rule exI[where x=R], rule conjI, fact g, rule ri_known_receive_raw_endpoint, fact fr, fact cp, fact g)
qed

lemma ri_known_receive_raw_unique:
  assumes r: "ri_known_receive_raw G H T n K u c P R" and s: "ri_known_receive_raw G H T n K u c P S"
  shows "R = S"
  by (rule ri_proc_subst_unique, fact r[unfolded ri_known_receive_raw_def], fact s[unfolded ri_known_receive_raw_def])

text \<open>The same permutation moves the original receive graph and the
SC witness. It can change the discharged binder n to m but moves the concrete realization of the same semantic reference.\<close>
lemma ri_known_receive_raw_move:
  assumes fr: "n \<notin> dom G" and fm: "m \<notin> dom G" and decl: "ri_ref_kind G H u = Some K"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and dq: "ri_config_rep (G(m := Some K)) H T d Q"
    and refresh: "ri_chart_refresh G H T c d p" and pn: "p \<bullet> n = m"
    and sc: "ri_sc (ri_chart_env (G(m := Some K)) H d) T (p \<bullet> P) Q"
    and graph: "ri_known_receive_raw G H T n K u c P R"
  shows "\<exists>S. ri_known_receive_raw G H T m K u d Q S \<and> ri_config_orbit G H T c R d S"
proof -
  have c_chart: "ri_chart_ok G H c"
    by (rule ri_public_discharge_chart(1)[where n=n and K=K], fact fr, rule ri_config_rep_chart, fact cp)
  have d_chart: "ri_chart_ok G H d"
    by (rule ri_public_discharge_chart(1)[where n=m and K=K], fact fm, rule ri_config_rep_chart, fact dq)
  have d_env: "ri_chart_env (G(m := Some K)) H d = (ri_chart_env G H d)(m := Some K)"
    by (rule ri_public_discharge_chart(3), fact fm, rule ri_config_rep_chart, fact dq)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d" by (rule ri_chart_refresh_env, fact refresh, fact c_chart, fact d_chart)
  have vals: "p \<bullet> T = T" by (rule ri_base_contexts_fixed(2), fact refresh[unfolded ri_chart_refresh_def, THEN conjunct1])
  have ref_at: "u \<in> ri_refs G H" unfolding ri_refs_declared using decl by simp
  have pb: "p \<bullet> ri_realize_ref c u = ri_realize_ref d u" by (rule ri_chart_refresh_ref, fact refresh, fact ref_at)
  have moved: "ri_proc_subst ((ri_chart_env G H d)(m := Some K)) T (ri_chart_env G H d) T (id(m := ri_realize_ref d u)) RI_X (p \<bullet> P) (p \<bullet> R)"
  proof -
    note tr = ri_name_receive_perm[OF graph[unfolded ri_known_receive_raw_def], where p=p]
    show ?thesis by (fact tr[unfolded env vals pn pb])
  qed
  have ex: "\<exists>S. ri_known_receive_raw G H T m K u d Q S \<and> ri_config_rep G H T d S"
    by (rule ri_known_receive_raw_total, fact fm, fact decl, fact dq)
  from ex obtain S where gs: "ri_known_receive_raw G H T m K u d Q S" and ds: "ri_config_rep G H T d S" by (elim exE conjE)
  have out_sc: "ri_sc (ri_chart_env G H d) T (p \<bullet> R) S"
    by (rule ri_sc_subst, fact sc[unfolded d_env], fact moved, fact gs[unfolded ri_known_receive_raw_def])
  have cr: "ri_config_rep G H T c R" by (rule ri_known_receive_raw_endpoint, fact fr, fact cp, fact graph)
  have orb: "ri_config_orbit G H T c R d S" unfolding ri_config_orbit_def
    by (rule conjI, fact cr, rule conjI, fact ds, rule exI[where x=p], rule conjI, fact refresh, fact out_sc)
  show ?thesis by (rule exI[where x=S], rule conjI, fact gs, fact orb)
qed

lemma ri_known_receive_raw_orbit:
  assumes fr: "n \<notin> dom G" and decl: "ri_ref_kind G H u = Some K"
    and orb: "ri_config_orbit (G(n := Some K)) H T c P d Q"
    and graph: "ri_known_receive_raw G H T n K u c P R"
  shows "\<exists>S. ri_known_receive_raw G H T n K u d Q S \<and> ri_config_orbit G H T c R d S"
proof -
  from orb obtain p where cp: "ri_config_rep (G(n := Some K)) H T c P" and dq: "ri_config_rep (G(n := Some K)) H T d Q"
    and r: "ri_chart_refresh (G(n := Some K)) H T c d p"
    and sc: "ri_sc (ri_chart_env (G(n := Some K)) H d) T (p \<bullet> P) Q" unfolding ri_config_orbit_def by (elim conjE exE)
  have ext: "ri_ctx_extends G (G(n := Some K))" by (rule ri_ctx_fresh_extend, fact fr)
  have small: "ri_chart_refresh G H T c d p" by (rule ri_chart_refresh_public_shrink, fact ext, fact r)
  have nm: "n \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
  note base = r[unfolded ri_chart_refresh_def, THEN conjunct1]
  have pn: "p \<bullet> n = n" by (rule bspec, fact base[unfolded ri_base_fixes_def, THEN conjunct1], fact nm)
  show ?thesis by (rule ri_known_receive_raw_move, fact fr, fact fr, fact decl, fact cp, fact dq, fact small, fact pn, fact sc, fact graph)
qed

end
