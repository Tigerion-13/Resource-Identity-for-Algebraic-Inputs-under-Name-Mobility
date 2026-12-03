theory RI_Public_Name_Discharge
  imports RI_Config_Graph_Lifting
begin

text \<open>Public discharge [b/n] is a typed, potentially noninjective
substitution. The supplied coordinate b is public, not a handle.
The following chart lemma prevents collision with a handle realization.\<close>
lemma ri_public_discharge_chart:
  assumes fr: "n \<notin> dom G" and ok: "ri_chart_ok (G(n := Some K)) H c"
  shows "ri_chart_ok G H c" "n \<notin> dom (ri_chart_env G H c)"
    "ri_chart_env (G(n := Some K)) H c = (ri_chart_env G H c)(n := Some K)"
proof -
  have ext: "ri_ctx_extends G (G(n := Some K))" by (rule ri_ctx_fresh_extend, fact fr)
  show "ri_chart_ok G H c" by (rule ri_chart_public_shrink, fact ext, fact ok)
  have nm: "n \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
  have dis: "c ` dom H \<inter> dom (G(n := Some K)) = {}"
    by (fact ok[unfolded ri_chart_ok_def, THEN conjunct2])
  have nh: "n \<notin> c ` dom H"
  proof
    assume h: "n \<in> c ` dom H"
    have bad: "n \<in> c ` dom H \<inter> dom (G(n := Some K))" by (rule IntI, fact h, fact nm)
    show False by (rule emptyE, fact bad[unfolded dis])
  qed
  have fresh: "n \<notin> dom (ri_chart_env G H c)" unfolding ri_chart_env_dom
  proof
    assume mem: "n \<in> dom G \<union> c ` dom H"
    from mem show False
    proof (rule UnE)
      assume h: "n \<in> dom G"
      show False using h fr by contradiction
    next
      assume h: "n \<in> c ` dom H"
      show False using h nh by contradiction
    qed
  qed
  show "n \<notin> dom (ri_chart_env G H c)" by (fact fresh)
  show "ri_chart_env (G(n := Some K)) H c = (ri_chart_env G H c)(n := Some K)"
    by (rule ri_chart_public_single_env, fact fresh)
qed

lemma ri_public_discharge_world:
  assumes fr: "n \<notin> dom G" and w: "ri_world_wf (G(n := Some K)) H T"
  shows "ri_world_wf G H T"
proof -
  have ext: "ri_ctx_extends G (G(n := Some K))" by (rule ri_ctx_fresh_extend, fact fr)
  have fg: "finite (dom G)" by (rule ri_ctx_extends_finite_small, fact ext, rule ri_world_finite_parts(1), fact w)
  show ?thesis unfolding ri_world_wf_def
    by (rule conjI, fact fg, rule conjI, rule ri_world_finite_parts(2), fact w, rule ri_world_finite_parts(3), fact w)
qed

definition ri_public_discharge_raw :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> ri_name \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_public_discharge_raw G H T n K b c P R \<longleftrightarrow>
    ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T (ri_chart_env G H c) T (id(n := b)) RI_X P R"

lemma ri_public_discharge_raw_endpoint:
  assumes fr: "n \<notin> dom G" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and graph: "ri_public_discharge_raw G H T n K b c P R"
  shows "ri_config_rep G H T c R"
proof -
  have world: "ri_world_wf G H T" by (rule ri_public_discharge_world, fact fr, rule ri_config_rep_world, fact cp)
  have chart: "ri_chart_ok G H c" by (rule ri_public_discharge_chart(1)[where n=n and K=K], fact fr, rule ri_config_rep_chart, fact cp)
  have wf: "ri_proc_wf (ri_chart_env G H c) T R" by (rule ri_proc_subst_target, fact graph[unfolded ri_public_discharge_raw_def])
  show ?thesis unfolding ri_config_rep_def by (rule conjI, fact world, rule conjI, fact chart, fact wf)
qed

lemma ri_public_discharge_raw_total:
  assumes fr: "n \<notin> dom G" and decl: "G b = Some K" and cp: "ri_config_rep (G(n := Some K)) H T c P"
  shows "\<exists>R. ri_public_discharge_raw G H T n K b c P R \<and> ri_config_rep G H T c R"
proof -
  have world: "ri_world_wf G H T" by (rule ri_public_discharge_world, fact fr, rule ri_config_rep_world, fact cp)
  have chart: "ri_chart_ok (G(n := Some K)) H c" by (rule ri_config_rep_chart, fact cp)
  have fresh: "n \<notin> dom (ri_chart_env G H c)" by (rule ri_public_discharge_chart(2)[where K=K], fact fr, fact chart)
  have src_env: "ri_chart_env (G(n := Some K)) H c = (ri_chart_env G H c)(n := Some K)"
    by (rule ri_public_discharge_chart(3), fact fr, fact chart)
  have fg: "finite (dom (ri_chart_env G H c))"
    by (rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world, rule ri_world_finite_parts(2), fact world)
  have bm: "b \<in> dom G" by (rule domI, fact decl)
  have at: "ri_chart_env G H c b = Some K" by (rule trans, rule ri_chart_public_at, fact bm, fact decl)
  have wf: "ri_proc_wf ((ri_chart_env G H c)(n := Some K)) T P"
    by (fact ri_config_rep_proc[OF cp, unfolded src_env])
  have ex: "\<exists>R. ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T (ri_chart_env G H c) T (id(n := b)) RI_X P R \<and>
    ri_proc_wf (ri_chart_env G H c) T R" by (rule ri_proc_name_receive, fact wf, fact fg, fact fresh, fact at)
  from ex obtain R where g: "ri_public_discharge_raw G H T n K b c P R"
    unfolding ri_public_discharge_raw_def by (elim exE conjE)
  show ?thesis by (rule exI[where x=R], rule conjI, fact g, rule ri_public_discharge_raw_endpoint, fact fr, fact cp, fact g)
qed

lemma ri_public_discharge_raw_unique:
  assumes r: "ri_public_discharge_raw G H T n K b c P R" and s: "ri_public_discharge_raw G H T n K b c P S"
  shows "R = S"
  by (rule ri_proc_subst_unique, fact r[unfolded ri_public_discharge_raw_def], fact s[unfolded ri_public_discharge_raw_def])

text \<open>The same permutation moves the original receive graph and the
SC witness. It can change the discharged binder n to m but must fix b.\<close>
lemma ri_public_discharge_raw_move:
  assumes fr: "n \<notin> dom G" and fm: "m \<notin> dom G" and decl: "G b = Some K"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and dq: "ri_config_rep (G(m := Some K)) H T d Q"
    and refresh: "ri_chart_refresh G H T c d p" and pn: "p \<bullet> n = m"
    and sc: "ri_sc (ri_chart_env (G(m := Some K)) H d) T (p \<bullet> P) Q"
    and graph: "ri_public_discharge_raw G H T n K b c P R"
  shows "\<exists>S. ri_public_discharge_raw G H T m K b d Q S \<and> ri_config_orbit G H T c R d S"
proof -
  have c_chart: "ri_chart_ok G H c"
    by (rule ri_public_discharge_chart(1)[where n=n and K=K], fact fr, rule ri_config_rep_chart, fact cp)
  have d_chart: "ri_chart_ok G H d"
    by (rule ri_public_discharge_chart(1)[where n=m and K=K], fact fm, rule ri_config_rep_chart, fact dq)
  have d_env: "ri_chart_env (G(m := Some K)) H d = (ri_chart_env G H d)(m := Some K)"
    by (rule ri_public_discharge_chart(3), fact fm, rule ri_config_rep_chart, fact dq)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d" by (rule ri_chart_refresh_env, fact refresh, fact c_chart, fact d_chart)
  have vals: "p \<bullet> T = T" by (rule ri_base_contexts_fixed(2), fact refresh[unfolded ri_chart_refresh_def, THEN conjunct1])
  have bm: "b \<in> dom G" by (rule domI, fact decl)
  note base = refresh[unfolded ri_chart_refresh_def, THEN conjunct1]
  have pb: "p \<bullet> b = b" by (rule bspec, fact base[unfolded ri_base_fixes_def, THEN conjunct1], fact bm)
  have moved: "ri_proc_subst ((ri_chart_env G H d)(m := Some K)) T (ri_chart_env G H d) T (id(m := b)) RI_X (p \<bullet> P) (p \<bullet> R)"
  proof -
    note tr = ri_name_receive_perm[OF graph[unfolded ri_public_discharge_raw_def], where p=p]
    show ?thesis by (fact tr[unfolded env vals pn pb])
  qed
  have ex: "\<exists>S. ri_public_discharge_raw G H T m K b d Q S \<and> ri_config_rep G H T d S"
    by (rule ri_public_discharge_raw_total, fact fm, fact decl, fact dq)
  from ex obtain S where gs: "ri_public_discharge_raw G H T m K b d Q S" and ds: "ri_config_rep G H T d S" by (elim exE conjE)
  have out_sc: "ri_sc (ri_chart_env G H d) T (p \<bullet> R) S"
    by (rule ri_sc_subst, fact sc[unfolded d_env], fact moved, fact gs[unfolded ri_public_discharge_raw_def])
  have cr: "ri_config_rep G H T c R" by (rule ri_public_discharge_raw_endpoint, fact fr, fact cp, fact graph)
  have orb: "ri_config_orbit G H T c R d S" unfolding ri_config_orbit_def
    by (rule conjI, fact cr, rule conjI, fact ds, rule exI[where x=p], rule conjI, fact refresh, fact out_sc)
  show ?thesis by (rule exI[where x=S], rule conjI, fact gs, fact orb)
qed

lemma ri_public_discharge_raw_orbit:
  assumes fr: "n \<notin> dom G" and decl: "G b = Some K"
    and orb: "ri_config_orbit (G(n := Some K)) H T c P d Q"
    and graph: "ri_public_discharge_raw G H T n K b c P R"
  shows "\<exists>S. ri_public_discharge_raw G H T n K b d Q S \<and> ri_config_orbit G H T c R d S"
proof -
  from orb obtain p where cp: "ri_config_rep (G(n := Some K)) H T c P" and dq: "ri_config_rep (G(n := Some K)) H T d Q"
    and r: "ri_chart_refresh (G(n := Some K)) H T c d p"
    and sc: "ri_sc (ri_chart_env (G(n := Some K)) H d) T (p \<bullet> P) Q" unfolding ri_config_orbit_def by (elim conjE exE)
  have ext: "ri_ctx_extends G (G(n := Some K))" by (rule ri_ctx_fresh_extend, fact fr)
  have small: "ri_chart_refresh G H T c d p" by (rule ri_chart_refresh_public_shrink, fact ext, fact r)
  have nm: "n \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
  note base = r[unfolded ri_chart_refresh_def, THEN conjunct1]
  have pn: "p \<bullet> n = n" by (rule bspec, fact base[unfolded ri_base_fixes_def, THEN conjunct1], fact nm)
  show ?thesis by (rule ri_public_discharge_raw_move, fact fr, fact fr, fact decl, fact cp, fact dq, fact small, fact pn, fact sc, fact graph)
qed

end
