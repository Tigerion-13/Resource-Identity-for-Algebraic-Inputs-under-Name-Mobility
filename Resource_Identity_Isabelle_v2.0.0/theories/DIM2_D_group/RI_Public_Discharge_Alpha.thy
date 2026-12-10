theory RI_Public_Discharge_Alpha
  imports RI_Config_Graph_Lifting
begin

section \<open>Public Name Discharge\<close>

(* Source theory: RI_Public_Name_Discharge (v1.1.0). Original body follows. *)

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

definition ri_public_discharge_raw :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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


section \<open>Value Discharge\<close>

(* Source theory: RI_Value_Discharge (v1.1.0). Original body follows. *)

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

definition ri_value_discharge_raw :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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


section \<open>Single Discharge Classes\<close>

(* Source theory: RI_Single_Discharge_Classes (v1.1.0). Original body follows. *)

text \<open>Both signatures are total and single-valued on their typed
carriers. No new substitution rule is introduced.\<close>

definition ri_public_discharge :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> ri_name \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_public_discharge G H T n K b X Y \<longleftrightarrow>
    n \<notin> dom G \<and> G b = Some K \<and> ri_config_graph (G(n := Some K)) H T G H T (ri_public_discharge_raw G H T n K b) X Y"

lemma ri_public_dischargeI:
  assumes fr: "n \<notin> dom G" and decl: "G b = Some K"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and g: "ri_public_discharge_raw G H T n K b c P R"
  shows "ri_public_discharge G H T n K b (ri_config_class (G(n := Some K)) H T c P) (ri_config_class G H T c R)"
proof -
  have cr: "ri_config_rep G H T c R" by (rule ri_public_discharge_raw_endpoint, fact fr, fact cp, fact g)
  have out: "ri_config_graph (G(n := Some K)) H T G H T (ri_public_discharge_raw G H T n K b) (ri_config_class (G(n := Some K)) H T c P) (ri_config_class G H T c R)"
    by (rule ri_config_graphI, fact cp, fact cr, fact g)
  show ?thesis unfolding ri_public_discharge_def by (rule conjI, fact fr, rule conjI, fact decl, fact out)
qed

lemma ri_public_discharge_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes h: "ri_public_discharge G H T n K b X Y" and dq: "ri_config_rep (G(n := Some K)) H T d Q"
    and xx: "X = ri_config_class (G(n := Some K)) H T d Q"
  shows "\<exists>S. ri_public_discharge_raw G H T n K b d Q S \<and> ri_config_rep G H T d S \<and> Y = ri_config_class G H T d S"
proof -
  note fr = h[unfolded ri_public_discharge_def, THEN conjunct1]
  note decl = h[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1]
  note gr = h[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_rep, fact gr, fact dq, fact xx)
    fix a j :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit (G(n := Some K)) H T a A j B" and graph: "ri_public_discharge_raw G H T n K b a A R"
    show "\<exists>S. ri_public_discharge_raw G H T n K b j B S \<and> ri_config_orbit G H T a R j S"
      by (rule ri_public_discharge_raw_orbit, fact fr, fact decl, fact orb, fact graph)
  qed
qed

lemma ri_public_discharge_target:
  assumes h: "ri_public_discharge G H T n K b X Y"
  shows "Y \<in> ri_config_carrier G H T"
  by (rule ri_config_graph_target, fact h[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct2])

lemma ri_public_discharge_total:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fr: "n \<notin> dom G" and decl: "G b = Some K"
    and X: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>Y. ri_public_discharge G H T n K b X Y"
proof -
  have ex: "\<exists>Y. ri_config_graph (G(n := Some K)) H T G H T (ri_public_discharge_raw G H T n K b) X Y"
  proof (rule ri_config_graph_total, fact X)
    fix c :: ri_chart and P :: "'d ri_proc"
    assume cp: "ri_config_rep (G(n := Some K)) H T c P"
    show "\<exists>R. ri_public_discharge_raw G H T n K b c P R \<and> ri_config_rep G H T c R"
      by (rule ri_public_discharge_raw_total, fact fr, fact decl, fact cp)
  qed
  from ex obtain Y where out: "ri_config_graph (G(n := Some K)) H T G H T (ri_public_discharge_raw G H T n K b) X Y" by (elim exE)
  show ?thesis unfolding ri_public_discharge_def by (rule exI[where x=Y], rule conjI, fact fr, rule conjI, fact decl, fact out)
qed

lemma ri_public_discharge_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes h: "ri_public_discharge G H T n K b X Y" and k: "ri_public_discharge G H T n K b X Z"
  shows "Y = Z"
proof -
  note fr = h[unfolded ri_public_discharge_def, THEN conjunct1]
  note decl = h[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1]
  note g = h[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct2]
  note j = k[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_unique, fact g, fact j)
    fix a l :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit (G(n := Some K)) H T a A l B" and graph: "ri_public_discharge_raw G H T n K b a A R"
    show "\<exists>S. ri_public_discharge_raw G H T n K b l B S \<and> ri_config_orbit G H T a R l S"
      by (rule ri_public_discharge_raw_orbit, fact fr, fact decl, fact orb, fact graph)
  next
    fix a :: ri_chart and A R S :: "'d ri_proc"
    assume r: "ri_public_discharge_raw G H T n K b a A R" and t: "ri_public_discharge_raw G H T n K b a A S"
    show "R = S" by (rule ri_public_discharge_raw_unique, fact r, fact t)
  qed
qed

lemma ri_public_discharge_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fr: "n \<notin> dom G" and decl: "G b = Some K"
    and X: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>!Y. ri_public_discharge G H T n K b X Y"
proof -
  have ex: "\<exists>Y. ri_public_discharge G H T n K b X Y" by (rule ri_public_discharge_total, fact fr, fact decl, fact X)
  from ex obtain Y where y: "ri_public_discharge G H T n K b X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y], fact y)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_public_discharge G H T n K b X Z"
    show "Z = Y" by (rule ri_public_discharge_unique, fact z, fact y)
  qed
qed

definition ri_value_discharge :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    ri_vvar \<Rightarrow> 'd ri_dim \<Rightarrow> ri_value_expression \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_value_discharge G H T x D v X Y \<longleftrightarrow>
    x \<notin> dom T \<and> ri_value_adm T v D \<and> ri_config_graph G H (T(x := Some D)) G H T (ri_value_discharge_raw G H T x D v) X Y"

lemma ri_value_dischargeI:
  assumes fr: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and cp: "ri_config_rep G H (T(x := Some D)) c P" and g: "ri_value_discharge_raw G H T x D v c P R"
  shows "ri_value_discharge G H T x D v (ri_config_class G H (T(x := Some D)) c P) (ri_config_class G H T c R)"
proof -
  have cr: "ri_config_rep G H T c R" by (rule ri_value_discharge_raw_endpoint, fact fr, fact cp, fact g)
  have out: "ri_config_graph G H (T(x := Some D)) G H T (ri_value_discharge_raw G H T x D v) (ri_config_class G H (T(x := Some D)) c P) (ri_config_class G H T c R)"
    by (rule ri_config_graphI, fact cp, fact cr, fact g)
  show ?thesis unfolding ri_value_discharge_def by (rule conjI, fact fr, rule conjI, fact adm, fact out)
qed

lemma ri_value_discharge_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes h: "ri_value_discharge G H T x D v X Y" and dq: "ri_config_rep G H (T(x := Some D)) d Q"
    and xx: "X = ri_config_class G H (T(x := Some D)) d Q"
  shows "\<exists>S. ri_value_discharge_raw G H T x D v d Q S \<and> ri_config_rep G H T d S \<and> Y = ri_config_class G H T d S"
proof -
  note fr = h[unfolded ri_value_discharge_def, THEN conjunct1]
  note adm = h[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1]
  note gr = h[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_rep, fact gr, fact dq, fact xx)
    fix a j :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit G H (T(x := Some D)) a A j B" and graph: "ri_value_discharge_raw G H T x D v a A R"
    show "\<exists>S. ri_value_discharge_raw G H T x D v j B S \<and> ri_config_orbit G H T a R j S"
      by (rule ri_value_discharge_raw_orbit, fact fr, fact adm, fact orb, fact graph)
  qed
qed

lemma ri_value_discharge_target:
  assumes h: "ri_value_discharge G H T x D v X Y"
  shows "Y \<in> ri_config_carrier G H T"
  by (rule ri_config_graph_target, fact h[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct2])

lemma ri_value_discharge_total:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fr: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and X: "X \<in> ri_config_carrier G H (T(x := Some D))"
  shows "\<exists>Y. ri_value_discharge G H T x D v X Y"
proof -
  have ex: "\<exists>Y. ri_config_graph G H (T(x := Some D)) G H T (ri_value_discharge_raw G H T x D v) X Y"
  proof (rule ri_config_graph_total, fact X)
    fix c :: ri_chart and P :: "'d ri_proc"
    assume cp: "ri_config_rep G H (T(x := Some D)) c P"
    show "\<exists>R. ri_value_discharge_raw G H T x D v c P R \<and> ri_config_rep G H T c R"
      by (rule ri_value_discharge_raw_total, fact fr, fact adm, fact cp)
  qed
  from ex obtain Y where out: "ri_config_graph G H (T(x := Some D)) G H T (ri_value_discharge_raw G H T x D v) X Y" by (elim exE)
  show ?thesis unfolding ri_value_discharge_def by (rule exI[where x=Y], rule conjI, fact fr, rule conjI, fact adm, fact out)
qed

lemma ri_value_discharge_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes h: "ri_value_discharge G H T x D v X Y" and k: "ri_value_discharge G H T x D v X Z"
  shows "Y = Z"
proof -
  note fr = h[unfolded ri_value_discharge_def, THEN conjunct1]
  note adm = h[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1]
  note g = h[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct2]
  note j = k[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_unique, fact g, fact j)
    fix a b :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit G H (T(x := Some D)) a A b B" and graph: "ri_value_discharge_raw G H T x D v a A R"
    show "\<exists>S. ri_value_discharge_raw G H T x D v b B S \<and> ri_config_orbit G H T a R b S"
      by (rule ri_value_discharge_raw_orbit, fact fr, fact adm, fact orb, fact graph)
  next
    fix a :: ri_chart and A R S :: "'d ri_proc"
    assume r: "ri_value_discharge_raw G H T x D v a A R" and t: "ri_value_discharge_raw G H T x D v a A S"
    show "R = S" by (rule ri_value_discharge_raw_unique, fact r, fact t)
  qed
qed

lemma ri_value_discharge_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fr: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and X: "X \<in> ri_config_carrier G H (T(x := Some D))"
  shows "\<exists>!Y. ri_value_discharge G H T x D v X Y"
proof -
  have ex: "\<exists>Y. ri_value_discharge G H T x D v X Y" by (rule ri_value_discharge_total, fact fr, fact adm, fact X)
  from ex obtain Y where y: "ri_value_discharge G H T x D v X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y], fact y)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_value_discharge G H T x D v X Z"
    show "Z = Y" by (rule ri_value_discharge_unique, fact z, fact y)
  qed
qed


section \<open>Public Discharge Alpha\<close>

(* Source theory: RI_Public_Discharge_Alpha (v1.1.0). Original body follows. *)

text \<open>Opening a name residual at different public binders and then
receiving the same already declared public name gives the same base
configuration. This is stronger than fixed-binder chart independence.\<close>
lemma ri_name_res_realization_base_refresh:
  assumes fr: "n \<notin> dom G"
    and real: "ri_iso_realizes (G(n := Some K)) H (ri_single_move n m) id c d p"
  shows "ri_chart_refresh G H T c d p" "p \<bullet> n = m"
proof -
  have ext: "ri_ctx_extends G (G(n := Some K))" by (rule ri_ctx_fresh_extend, fact fr)
  have sub: "dom G \<subseteq> dom (G(n := Some K))" by (rule ri_ctx_extension_domain, fact ext)
  show "ri_chart_refresh G H T c d p"
  proof (rule ri_chart_refresh_from_refs)
    show "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact real)
  next
    fix u :: ri_reference
    assume u: "u \<in> ri_refs G H"
    show "p \<bullet> ri_realize_ref c u = ri_realize_ref d u"
    proof (cases u)
      case (RIPublic a)
      have ad: "a \<in> dom G" using u unfolding RIPublic ri_refs_def by auto
      have ae: "a \<in> dom (G(n := Some K))" by (rule subsetD, fact sub, fact ad)
      have mem: "RIPublic a \<in> ri_refs (G(n := Some K)) H" unfolding ri_refs_def by (rule UnI1, rule imageI, fact ae)
      have ne: "a \<noteq> n" using ad fr by auto
      have at: "p \<bullet> ri_realize_ref c (RIPublic a) = ri_realize_ref d (ri_iso_ref (ri_single_move n m) id (RIPublic a))"
        by (rule ri_iso_realizes_at, fact real, fact mem)
      show ?thesis unfolding RIPublic by (fact at[unfolded ri_iso_ref.simps ri_single_move_other[OF ne]])
    next
      case (RIHandle h)
      have hd: "h \<in> dom H" using u unfolding RIHandle ri_refs_def by auto
      have mem: "RIHandle h \<in> ri_refs (G(n := Some K)) H" unfolding ri_refs_def by (rule UnI2, rule imageI, fact hd)
      have at: "p \<bullet> ri_realize_ref c (RIHandle h) = ri_realize_ref d (ri_iso_ref (ri_single_move n m) id (RIHandle h))"
        by (rule ri_iso_realizes_at, fact real, fact mem)
      show ?thesis unfolding RIHandle by (fact at[unfolded ri_iso_ref.simps id_apply])
    qed
  qed
  have nd: "n \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
  have mem: "RIPublic n \<in> ri_refs (G(n := Some K)) H" unfolding ri_refs_def by (rule UnI1, rule imageI, fact nd)
  have at: "p \<bullet> ri_realize_ref c (RIPublic n) = ri_realize_ref d (ri_iso_ref (ri_single_move n m) id (RIPublic n))"
    by (rule ri_iso_realizes_at, fact real, fact mem)
  show "p \<bullet> n = m" by (fact at[unfolded ri_iso_ref.simps ri_realize_ref.simps ri_single_move_at])
qed

lemma ri_public_discharge_alpha:
  assumes alpha: "ri_name_res_alpha G H T K n X m U"
    and dis: "ri_public_discharge G H T n K b X Y"
  shows "ri_public_discharge G H T m K b U Y"
proof -
  note fr = ri_name_res_alpha_parts(1)[OF alpha]
  note fm = ri_name_res_alpha_parts(2)[OF alpha]
  note act = ri_name_res_alpha_parts(3)[OF alpha]
  note decl = dis[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1]
  from act obtain c P d p where iso: "ri_world_iso (G(n := Some K)) H (G(m := Some K)) H (ri_single_move n m) id"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and d: "ri_chart_ok (G(m := Some K)) H d"
    and real: "ri_iso_realizes (G(n := Some K)) H (ri_single_move n m) id c d p"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class (G(m := Some K)) H T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have dq: "ri_config_rep (G(m := Some K)) H T d (p \<bullet> P)"
    by (rule ri_iso_config_rep, fact iso, fact cp, fact d, fact real)
  have ex: "\<exists>R. ri_public_discharge_raw G H T n K b c P R \<and> ri_config_rep G H T c R \<and> Y = ri_config_class G H T c R"
    by (rule ri_public_discharge_rep, fact dis, fact cp, fact xx)
  from ex obtain R where graph: "ri_public_discharge_raw G H T n K b c P R"
    and cr: "ri_config_rep G H T c R" and yy: "Y = ri_config_class G H T c R" by (elim exE conjE)
  have refresh: "ri_chart_refresh G H T c d p" by (rule ri_name_res_realization_base_refresh(1), fact fr, fact real)
  have pn: "p \<bullet> n = m" by (rule ri_name_res_realization_base_refresh(2), fact fr, fact real)
  have sc: "ri_sc (ri_chart_env (G(m := Some K)) H d) T (p \<bullet> P) (p \<bullet> P)"
    by (rule ri_sc.SCRef, rule ri_config_rep_proc, fact dq)
  have ex2: "\<exists>S. ri_public_discharge_raw G H T m K b d (p \<bullet> P) S \<and> ri_config_orbit G H T c R d S"
    by (rule ri_public_discharge_raw_move, fact fr, fact fm, fact decl, fact cp, fact dq, fact refresh, fact pn, fact sc, fact graph)
  from ex2 obtain S where gs: "ri_public_discharge_raw G H T m K b d (p \<bullet> P) S"
    and orb: "ri_config_orbit G H T c R d S" by (elim exE conjE)
  have same: "ri_config_class G H T c R = ri_config_class G H T d S"
    by (rule ri_config_class_eq[THEN iffD2], fact cr, rule ri_config_orbit_rep(2), fact orb, fact orb)
  have y: "Y = ri_config_class G H T d S" by (rule trans, fact yy, fact same)
  show ?thesis unfolding uu y by (rule ri_public_dischargeI, fact fm, fact decl, fact dq, fact gs)
qed

lemma ri_public_discharge_alpha_iff:
  assumes alpha: "ri_name_res_alpha G H T K n X m U"
  shows "ri_public_discharge G H T n K b X Y \<longleftrightarrow> ri_public_discharge G H T m K b U Y"
proof (rule iffI)
  assume h: "ri_public_discharge G H T n K b X Y"
  show "ri_public_discharge G H T m K b U Y" by (rule ri_public_discharge_alpha, fact alpha, fact h)
next
  assume h: "ri_public_discharge G H T m K b U Y"
  have rev_alpha: "ri_name_res_alpha G H T K m U n X" by (rule ri_name_res_alpha_sym, fact alpha)
  show "ri_public_discharge G H T n K b X Y" by (rule ri_public_discharge_alpha, fact rev_alpha, fact h)
qed

end
