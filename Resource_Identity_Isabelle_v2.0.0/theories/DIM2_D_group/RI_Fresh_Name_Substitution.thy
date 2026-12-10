theory RI_Fresh_Name_Substitution
  imports RI_Semantic_Weak_BOut
begin

section \<open>Known Name Receive\<close>

(* Source theory: RI_Known_Name_Receive (v1.1.0). Original body follows. *)

text \<open>Known-name challenge receive, including handle-valued names. Unlike public discharge, the supplied reference is realized in the current chart.\<close>
definition ri_known_receive_raw :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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


section \<open>Known Name Receive Class\<close>

(* Source theory: RI_Known_Name_Receive_Class (v1.1.0). Original body follows. *)

definition ri_known_receive :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> ri_reference \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_known_receive G H T n K b X Y \<longleftrightarrow>
    n \<notin> dom G \<and> ri_ref_kind G H b = Some K \<and> ri_config_graph (G(n := Some K)) H T G H T (ri_known_receive_raw G H T n K b) X Y"

lemma ri_known_receiveI:
  assumes fr: "n \<notin> dom G" and decl: "ri_ref_kind G H b = Some K"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and g: "ri_known_receive_raw G H T n K b c P R"
  shows "ri_known_receive G H T n K b (ri_config_class (G(n := Some K)) H T c P) (ri_config_class G H T c R)"
proof -
  have cr: "ri_config_rep G H T c R" by (rule ri_known_receive_raw_endpoint, fact fr, fact cp, fact g)
  have out: "ri_config_graph (G(n := Some K)) H T G H T (ri_known_receive_raw G H T n K b) (ri_config_class (G(n := Some K)) H T c P) (ri_config_class G H T c R)"
    by (rule ri_config_graphI, fact cp, fact cr, fact g)
  show ?thesis unfolding ri_known_receive_def by (rule conjI, fact fr, rule conjI, fact decl, fact out)
qed

lemma ri_known_receive_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes h: "ri_known_receive G H T n K b X Y" and dq: "ri_config_rep (G(n := Some K)) H T d Q"
    and xx: "X = ri_config_class (G(n := Some K)) H T d Q"
  shows "\<exists>S. ri_known_receive_raw G H T n K b d Q S \<and> ri_config_rep G H T d S \<and> Y = ri_config_class G H T d S"
proof -
  note fr = h[unfolded ri_known_receive_def, THEN conjunct1]
  note decl = h[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct1]
  note gr = h[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_rep, fact gr, fact dq, fact xx)
    fix a j :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit (G(n := Some K)) H T a A j B" and graph: "ri_known_receive_raw G H T n K b a A R"
    show "\<exists>S. ri_known_receive_raw G H T n K b j B S \<and> ri_config_orbit G H T a R j S"
      by (rule ri_known_receive_raw_orbit, fact fr, fact decl, fact orb, fact graph)
  qed
qed

lemma ri_known_receive_target:
  assumes h: "ri_known_receive G H T n K b X Y"
  shows "Y \<in> ri_config_carrier G H T"
  by (rule ri_config_graph_target, fact h[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct2])

lemma ri_known_receive_total:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fr: "n \<notin> dom G" and decl: "ri_ref_kind G H b = Some K"
    and X: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>Y. ri_known_receive G H T n K b X Y"
proof -
  have ex: "\<exists>Y. ri_config_graph (G(n := Some K)) H T G H T (ri_known_receive_raw G H T n K b) X Y"
  proof (rule ri_config_graph_total, fact X)
    fix c :: ri_chart and P :: "'d ri_proc"
    assume cp: "ri_config_rep (G(n := Some K)) H T c P"
    show "\<exists>R. ri_known_receive_raw G H T n K b c P R \<and> ri_config_rep G H T c R"
      by (rule ri_known_receive_raw_total, fact fr, fact decl, fact cp)
  qed
  from ex obtain Y where out: "ri_config_graph (G(n := Some K)) H T G H T (ri_known_receive_raw G H T n K b) X Y" by (elim exE)
  show ?thesis unfolding ri_known_receive_def by (rule exI[where x=Y], rule conjI, fact fr, rule conjI, fact decl, fact out)
qed

lemma ri_known_receive_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes h: "ri_known_receive G H T n K b X Y" and k: "ri_known_receive G H T n K b X Z"
  shows "Y = Z"
proof -
  note fr = h[unfolded ri_known_receive_def, THEN conjunct1]
  note decl = h[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct1]
  note g = h[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct2]
  note j = k[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_unique, fact g, fact j)
    fix a l :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit (G(n := Some K)) H T a A l B" and graph: "ri_known_receive_raw G H T n K b a A R"
    show "\<exists>S. ri_known_receive_raw G H T n K b l B S \<and> ri_config_orbit G H T a R l S"
      by (rule ri_known_receive_raw_orbit, fact fr, fact decl, fact orb, fact graph)
  next
    fix a :: ri_chart and A R S :: "'d ri_proc"
    assume r: "ri_known_receive_raw G H T n K b a A R" and t: "ri_known_receive_raw G H T n K b a A S"
    show "R = S" by (rule ri_known_receive_raw_unique, fact r, fact t)
  qed
qed

lemma ri_known_receive_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fr: "n \<notin> dom G" and decl: "ri_ref_kind G H b = Some K"
    and X: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>!Y. ri_known_receive G H T n K b X Y"
proof -
  have ex: "\<exists>Y. ri_known_receive G H T n K b X Y" by (rule ri_known_receive_total, fact fr, fact decl, fact X)
  from ex obtain Y where y: "ri_known_receive G H T n K b X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y], fact y)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_known_receive G H T n K b X Z"
    show "Z = Y" by (rule ri_known_receive_unique, fact z, fact y)
  qed
qed

lemma ri_known_receive_alpha:
  assumes alpha: "ri_name_res_alpha G H T K n X m U"
    and dis: "ri_known_receive G H T n K b X Y"
  shows "ri_known_receive G H T m K b U Y"
proof -
  note fr = ri_name_res_alpha_parts(1)[OF alpha]
  note fm = ri_name_res_alpha_parts(2)[OF alpha]
  note act = ri_name_res_alpha_parts(3)[OF alpha]
  note decl = dis[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct1]
  from act obtain c P d p where iso: "ri_world_iso (G(n := Some K)) H (G(m := Some K)) H (ri_single_move n m) id"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and d: "ri_chart_ok (G(m := Some K)) H d"
    and real: "ri_iso_realizes (G(n := Some K)) H (ri_single_move n m) id c d p"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class (G(m := Some K)) H T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have dq: "ri_config_rep (G(m := Some K)) H T d (p \<bullet> P)"
    by (rule ri_iso_config_rep, fact iso, fact cp, fact d, fact real)
  have ex: "\<exists>R. ri_known_receive_raw G H T n K b c P R \<and> ri_config_rep G H T c R \<and> Y = ri_config_class G H T c R"
    by (rule ri_known_receive_rep, fact dis, fact cp, fact xx)
  from ex obtain R where graph: "ri_known_receive_raw G H T n K b c P R"
    and cr: "ri_config_rep G H T c R" and yy: "Y = ri_config_class G H T c R" by (elim exE conjE)
  have refresh: "ri_chart_refresh G H T c d p" by (rule ri_name_res_realization_base_refresh(1), fact fr, fact real)
  have pn: "p \<bullet> n = m" by (rule ri_name_res_realization_base_refresh(2), fact fr, fact real)
  have sc: "ri_sc (ri_chart_env (G(m := Some K)) H d) T (p \<bullet> P) (p \<bullet> P)"
    by (rule ri_sc.SCRef, rule ri_config_rep_proc, fact dq)
  have ex2: "\<exists>S. ri_known_receive_raw G H T m K b d (p \<bullet> P) S \<and> ri_config_orbit G H T c R d S"
    by (rule ri_known_receive_raw_move, fact fr, fact fm, fact decl, fact cp, fact dq, fact refresh, fact pn, fact sc, fact graph)
  from ex2 obtain S where gs: "ri_known_receive_raw G H T m K b d (p \<bullet> P) S"
    and orb: "ri_config_orbit G H T c R d S" by (elim exE conjE)
  have same: "ri_config_class G H T c R = ri_config_class G H T d S"
    by (rule ri_config_class_eq[THEN iffD2], fact cr, rule ri_config_orbit_rep(2), fact orb, fact orb)
  have y: "Y = ri_config_class G H T d S" by (rule trans, fact yy, fact same)
  show ?thesis unfolding uu y by (rule ri_known_receiveI, fact fm, fact decl, fact dq, fact gs)
qed

lemma ri_known_receive_alpha_iff:
  assumes alpha: "ri_name_res_alpha G H T K n X m U"
  shows "ri_known_receive G H T n K b X Y \<longleftrightarrow> ri_known_receive G H T m K b U Y"
proof (rule iffI)
  assume h: "ri_known_receive G H T n K b X Y"
  show "ri_known_receive G H T m K b U Y" by (rule ri_known_receive_alpha, fact alpha, fact h)
next
  assume h: "ri_known_receive G H T m K b U Y"
  have rev_alpha: "ri_name_res_alpha G H T K m U n X" by (rule ri_name_res_alpha_sym, fact alpha)
  show "ri_known_receive G H T n K b X Y" by (rule ri_known_receive_alpha, fact rev_alpha, fact h)
qed


section \<open>Fresh Name Close\<close>

(* Source theory: RI_Fresh_Name_Close (v1.1.0). Original body follows. *)

text \<open>Fresh-name reception opens the name residual at a fresh public
coordinate and binds that same concrete name. No public discharge into an
undeclared name is used. The restriction is on the original syntax.\<close>
lemma ri_name_close_rep_wf:
  assumes fresh_at: "n \<notin> dom G" and rep_at: "ri_config_rep (G(n := Some K)) H T c P"
  shows "ri_config_rep G H T c (RIPNew n K P)"
proof -
  have world_at: "ri_world_wf G H T"
    by (rule ri_public_discharge_world, fact fresh_at, rule ri_config_rep_world, fact rep_at)
  have chart_at: "ri_chart_ok (G(n := Some K)) H c" by (rule ri_config_rep_chart, fact rep_at)
  have small_at: "ri_chart_ok G H c"
    by (rule ri_public_discharge_chart(1)[where n=n and K=K], fact fresh_at, fact chart_at)
  have absent_at: "n \<notin> dom (ri_chart_env G H c)"
    by (rule ri_public_discharge_chart(2)[where K=K], fact fresh_at, fact chart_at)
  have env_at: "ri_chart_env (G(n := Some K)) H c = (ri_chart_env G H c)(n := Some K)"
    by (rule ri_public_discharge_chart(3), fact fresh_at, fact chart_at)
  have finite_at: "finite (dom (ri_chart_env G H c))"
    by (rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world_at, rule ri_world_finite_parts(2), fact world_at)
  have proc_at: "ri_proc_wf ((ri_chart_env G H c)(n := Some K)) T P"
    by (fact ri_config_rep_proc[OF rep_at, unfolded env_at])
  have closed_at: "ri_proc_wf (ri_chart_env G H c) T (RIPNew n K P)"
    by (rule ri_proc_wf.WFNew, fact finite_at, rule ri_world_finite_parts(3), fact world_at, fact absent_at, fact proc_at)
  show ?thesis unfolding ri_config_rep_def
    by (rule conjI, fact world_at, rule conjI, fact small_at, fact closed_at)
qed

lemma ri_name_close_orbit_move:
  assumes nf: "n \<notin> dom G" and mf: "m \<notin> dom G"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and dq: "ri_config_rep (G(m := Some K)) H T d Q"
    and refresh_at: "ri_chart_refresh G H T c d p" and binder_at: "p \<bullet> n = m"
    and sc_at: "ri_sc (ri_chart_env (G(m := Some K)) H d) T (p \<bullet> P) Q"
  shows "ri_config_orbit G H T c (RIPNew n K P) d (RIPNew m K Q)"
proof -
  have cr: "ri_config_rep G H T c (RIPNew n K P)" by (rule ri_name_close_rep_wf, fact nf, fact cp)
  have ds: "ri_config_rep G H T d (RIPNew m K Q)" by (rule ri_name_close_rep_wf, fact mf, fact dq)
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact ds)
  have chart_at: "ri_chart_ok (G(m := Some K)) H d" by (rule ri_config_rep_chart, fact dq)
  have absent_at: "m \<notin> dom (ri_chart_env G H d)"
    by (rule ri_public_discharge_chart(2)[where K=K], fact mf, fact chart_at)
  have env_at: "ri_chart_env (G(m := Some K)) H d = (ri_chart_env G H d)(m := Some K)"
    by (rule ri_public_discharge_chart(3), fact mf, fact chart_at)
  have fin_at: "finite (dom (ri_chart_env G H d))"
    by (rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world_at, rule ri_world_finite_parts(2), fact world_at)
  have sc_closed: "ri_sc (ri_chart_env G H d) T (RIPNew m K (p \<bullet> P)) (RIPNew m K Q)"
    by (rule ri_sc.SCNew, fact fin_at, rule ri_world_finite_parts(3), fact world_at, fact absent_at, fact sc_at[unfolded env_at])
  have moved_at: "p \<bullet> RIPNew n K P = RIPNew m K (p \<bullet> P)"
    unfolding ri_proc.perm_simps permute_pure binder_at by (rule refl)
  have sc_moved: "ri_sc (ri_chart_env G H d) T (p \<bullet> RIPNew n K P) (RIPNew m K Q)"
    unfolding moved_at by (fact sc_closed)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, fact cr, rule conjI, fact ds, rule exI[where x=p], rule conjI, fact refresh_at, fact sc_moved)
qed

lemma ri_name_close_orbit:
  assumes fresh_at: "n \<notin> dom G" and orb: "ri_config_orbit (G(n := Some K)) H T c P d Q"
  shows "ri_config_orbit G H T c (RIPNew n K P) d (RIPNew n K Q)"
proof -
  from orb obtain p where cp: "ri_config_rep (G(n := Some K)) H T c P"
    and dq: "ri_config_rep (G(n := Some K)) H T d Q"
    and r: "ri_chart_refresh (G(n := Some K)) H T c d p"
    and sc_at: "ri_sc (ri_chart_env (G(n := Some K)) H d) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have ext_at: "ri_ctx_extends G (G(n := Some K))" by (rule ri_ctx_fresh_extend, fact fresh_at)
  have small_at: "ri_chart_refresh G H T c d p" by (rule ri_chart_refresh_public_shrink, fact ext_at, fact r)
  have nm: "n \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
  note base_at = r[unfolded ri_chart_refresh_def, THEN conjunct1]
  have pn: "p \<bullet> n = n" by (rule bspec, fact base_at[unfolded ri_base_fixes_def, THEN conjunct1], fact nm)
  show ?thesis by (rule ri_name_close_orbit_move, fact fresh_at, fact fresh_at, fact cp, fact dq, fact small_at, fact pn, fact sc_at)
qed

definition ri_name_close_at :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_name_close_at G H T n K X Y \<longleftrightarrow> n \<notin> dom G \<and>
    (\<exists>c P. ri_config_rep (G(n := Some K)) H T c P \<and>
      X = ri_config_class (G(n := Some K)) H T c P \<and> Y = ri_config_class G H T c (RIPNew n K P))"

lemma ri_name_close_atI:
  assumes fresh_at: "n \<notin> dom G" and cp: "ri_config_rep (G(n := Some K)) H T c P"
  shows "ri_name_close_at G H T n K (ri_config_class (G(n := Some K)) H T c P) (ri_config_class G H T c (RIPNew n K P))"
  unfolding ri_name_close_at_def
  by (rule conjI, fact fresh_at, rule exI[where x=c], rule exI[where x=P], rule conjI, fact cp, rule conjI, rule refl, rule refl)

lemma ri_name_close_at_total:
  assumes fresh_at: "n \<notin> dom G" and cc: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>Y. ri_name_close_at G H T n K X Y"
proof -
  from cc obtain c P where cp: "ri_config_rep (G(n := Some K)) H T c P" and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  show ?thesis unfolding xx
    by (rule exI[where x="ri_config_class G H T c (RIPNew n K P)"], rule ri_name_close_atI, fact fresh_at, fact cp)
qed

lemma ri_name_close_at_target:
  assumes close_at: "ri_name_close_at G H T n K X Y"
  shows "Y \<in> ri_config_carrier G H T"
proof -
  from close_at obtain c P where fresh_at: "n \<notin> dom G" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and yy: "Y = ri_config_class G H T c (RIPNew n K P)" unfolding ri_name_close_at_def by (elim conjE exE)
  show ?thesis unfolding yy by (rule ri_config_class_member, rule ri_name_close_rep_wf, fact fresh_at, fact cp)
qed

lemma ri_name_close_at_rep:
  assumes close_at: "ri_name_close_at G H T n K X Y"
    and dq: "ri_config_rep (G(n := Some K)) H T d Q" and xx: "X = ri_config_class (G(n := Some K)) H T d Q"
  shows "Y = ri_config_class G H T d (RIPNew n K Q)"
proof -
  from close_at obtain c P where fresh_at: "n \<notin> dom G" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xp: "X = ri_config_class (G(n := Some K)) H T c P" and yy: "Y = ri_config_class G H T c (RIPNew n K P)"
    unfolding ri_name_close_at_def by (elim conjE exE)
  have eq_at: "ri_config_class (G(n := Some K)) H T c P = ri_config_class (G(n := Some K)) H T d Q"
    by (rule trans, fact xp[symmetric], fact xx)
  have orb: "ri_config_orbit (G(n := Some K)) H T c P d Q" by (rule ri_config_class_eq[THEN iffD1], fact cp, fact dq, fact eq_at)
  have closed_orb: "ri_config_orbit G H T c (RIPNew n K P) d (RIPNew n K Q)"
    by (rule ri_name_close_orbit, fact fresh_at, fact orb)
  show ?thesis unfolding yy
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), fact closed_orb, rule ri_config_orbit_rep(2), fact closed_orb, fact closed_orb)
qed

lemma ri_name_close_alpha_equal:
  assumes alpha_at: "ri_name_res_alpha G H T K n X m U"
    and close_x: "ri_name_close_at G H T n K X Y" and close_u: "ri_name_close_at G H T m K U Z"
  shows "Y = Z"
proof -
  note nf = ri_name_res_alpha_parts(1)[OF alpha_at]
  note mf = ri_name_res_alpha_parts(2)[OF alpha_at]
  note act_at = ri_name_res_alpha_parts(3)[OF alpha_at]
  from act_at obtain c P d p where iso_at: "ri_world_iso (G(n := Some K)) H (G(m := Some K)) H (ri_single_move n m) id"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and chart_at: "ri_chart_ok (G(m := Some K)) H d"
    and real_at: "ri_iso_realizes (G(n := Some K)) H (ri_single_move n m) id c d p"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class (G(m := Some K)) H T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have dq: "ri_config_rep (G(m := Some K)) H T d (p \<bullet> P)"
    by (rule ri_iso_config_rep, fact iso_at, fact cp, fact chart_at, fact real_at)
  have refresh_at: "ri_chart_refresh G H T c d p" by (rule ri_name_res_realization_base_refresh(1), fact nf, fact real_at)
  have pn: "p \<bullet> n = m" by (rule ri_name_res_realization_base_refresh(2), fact nf, fact real_at)
  have sc_at: "ri_sc (ri_chart_env (G(m := Some K)) H d) T (p \<bullet> P) (p \<bullet> P)"
    by (rule ri_sc.SCRef, rule ri_config_rep_proc, fact dq)
  have orb: "ri_config_orbit G H T c (RIPNew n K P) d (RIPNew m K (p \<bullet> P))"
    by (rule ri_name_close_orbit_move, fact nf, fact mf, fact cp, fact dq, fact refresh_at, fact pn, fact sc_at)
  have yy: "Y = ri_config_class G H T c (RIPNew n K P)" by (rule ri_name_close_at_rep, fact close_x, fact cp, fact xx)
  have zz: "Z = ri_config_class G H T d (RIPNew m K (p \<bullet> P))" by (rule ri_name_close_at_rep, fact close_u, fact dq, fact uu)
  show ?thesis unfolding yy zz
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), fact orb, rule ri_config_orbit_rep(2), fact orb, fact orb)
qed

lemma ri_name_close_at_unique:
  assumes close_y: "ri_name_close_at G H T n K X Y" and close_z: "ri_name_close_at G H T n K X Z"
  shows "Y = Z"
proof -
  from close_y obtain c P where cp: "ri_config_rep (G(n := Some K)) H T c P" and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    unfolding ri_name_close_at_def by (elim conjE exE)
  have yy: "Y = ri_config_class G H T c (RIPNew n K P)" by (rule ri_name_close_at_rep, fact close_y, fact cp, fact xx)
  have zz: "Z = ri_config_class G H T c (RIPNew n K P)" by (rule ri_name_close_at_rep, fact close_z, fact cp, fact xx)
  show ?thesis unfolding yy zz by (rule refl)
qed


section \<open>Name Challenge Residuals\<close>

(* Source theory: RI_Name_Challenge_Residuals (v1.1.0). Original body follows. *)

lemma ri_fresh_open_equal:
  assumes C: "C \<in> ri_name_res_carrier G H T K"
    and ox: "ri_name_res_open G H T K C a X"
    and ou: "ri_name_res_open G H T K C b U"
    and sx: "ri_name_close_at G H T a K X Y"
    and su: "ri_name_close_at G H T b K U Z"
  shows "Y = Z"
proof -
  from C obtain c P where eq: "C = ri_name_res_class G H T K c P"
    unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ax: "ri_name_res_alpha G H T K c P a X" by (fact ox[unfolded eq ri_name_res_open_rep])
  have au: "ri_name_res_alpha G H T K c P b U" by (fact ou[unfolded eq ri_name_res_open_rep])
  have alpha: "ri_name_res_alpha G H T K a X b U"
    by (rule ri_name_res_alpha_trans, rule ri_name_res_alpha_sym, fact ax, fact au)
  show ?thesis by (rule ri_name_close_alpha_equal, fact alpha, fact sx, fact su)
qed

definition ri_fresh_receive :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  'd ri_kind \<Rightarrow> 'd ri_name_res_class_type \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_fresh_receive G H T K C Y \<longleftrightarrow>
    C \<in> ri_name_res_carrier G H T K \<and>
    (\<exists>a X. ri_name_res_open G H T K C a X \<and> ri_name_close_at G H T a K X Y)"

lemma ri_fresh_receive_target:
  assumes s: "ri_fresh_receive G H T K C Y"
  shows "Y \<in> ri_config_carrier G H T"
proof -
  from s obtain a X where seal: "ri_name_close_at G H T a K X Y"
    unfolding ri_fresh_receive_def by (elim conjE exE)
  show ?thesis by (rule ri_name_close_at_target, fact seal)
qed

lemma ri_fresh_receive_unique:
  assumes s: "ri_fresh_receive G H T K C Y" and t: "ri_fresh_receive G H T K C Z"
  shows "Y = Z"
proof -
  from s obtain a X where carrier: "C \<in> ri_name_res_carrier G H T K"
    and ox: "ri_name_res_open G H T K C a X" and sx: "ri_name_close_at G H T a K X Y"
    unfolding ri_fresh_receive_def by (elim conjE exE)
  from t obtain b U where ou: "ri_name_res_open G H T K C b U" and su: "ri_name_close_at G H T b K U Z"
    unfolding ri_fresh_receive_def by (elim conjE exE)
  show ?thesis by (rule ri_fresh_open_equal, fact carrier, fact ox, fact ou, fact sx, fact su)
qed

lemma ri_fresh_receive_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes carrier: "C \<in> ri_name_res_carrier G H T K"
  shows "\<exists>!Y. ri_fresh_receive G H T K C Y"
proof -
  from carrier obtain a X where a: "a \<notin> dom G" and x: "X \<in> ri_config_carrier (G(a := Some K)) H T"
    and eq: "C = ri_name_res_class G H T K a X"
    unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ox: "ri_name_res_open G H T K C a X" unfolding eq ri_name_res_open_rep
    by (rule ri_name_res_alpha_refl, fact a, fact x)
  have ex: "\<exists>Y. ri_name_close_at G H T a K X Y" by (rule ri_name_close_at_total, fact a, fact x)
  from ex obtain Y where y: "ri_name_close_at G H T a K X Y" by (elim exE)
  have s: "ri_fresh_receive G H T K C Y" unfolding ri_fresh_receive_def
    by (rule conjI, fact carrier, rule exI[where x=a], rule exI[where x=X], rule conjI, fact ox, fact y)
  show ?thesis
  proof (rule ex1I[where a=Y], fact s)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_fresh_receive G H T K C Z"
    show "Z = Y" by (rule ri_fresh_receive_unique, fact z, fact s)
  qed
qed

lemma ri_fresh_receive_open:
  assumes s: "ri_fresh_receive G H T K C Y"
    and open_at: "ri_name_res_open G H T K C a X"
  shows "ri_name_close_at G H T a K X Y"
proof -
  from s obtain b U where carrier: "C \<in> ri_name_res_carrier G H T K"
    and ou: "ri_name_res_open G H T K C b U" and su: "ri_name_close_at G H T b K U Y"
    unfolding ri_fresh_receive_def by (elim conjE exE)
  from carrier obtain c P where eq: "C = ri_name_res_class G H T K c P"
    unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have al: "ri_name_res_alpha G H T K c P a X" by (fact open_at[unfolded eq ri_name_res_open_rep])
  have a: "a \<notin> dom G" by (rule ri_name_res_alpha_parts(2), fact al)
  have x: "X \<in> ri_config_carrier (G(a := Some K)) H T" by (rule ri_name_res_alpha_target, fact al)
  have ex: "\<exists>Z. ri_name_close_at G H T a K X Z" by (rule ri_name_close_at_total, fact a, fact x)
  from ex obtain Z where z: "ri_name_close_at G H T a K X Z" by (elim exE)
  have same: "Y = Z" by (rule ri_fresh_open_equal, fact carrier, fact ou, fact open_at, fact su, fact z)
  show ?thesis by (fact z[unfolded same[symmetric]])
qed

text \<open>Known reception on the name residual quotient. The reference
may be public or a handle. It is not a public discharge operation.\<close>
definition ri_known_receive_res :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  'd ri_kind \<Rightarrow> ri_reference \<Rightarrow> 'd ri_name_res_class_type \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_known_receive_res G H T K u C Y \<longleftrightarrow>
    C \<in> ri_name_res_carrier G H T K \<and>
    (\<exists>a X. ri_name_res_open G H T K C a X \<and> ri_known_receive G H T a K u X Y)"

lemma ri_name_res_open_alpha:
  assumes carrier_at: "C \<in> ri_name_res_carrier G H T K"
    and ox: "ri_name_res_open G H T K C a X" and oy: "ri_name_res_open G H T K C b U"
  shows "ri_name_res_alpha G H T K a X b U"
proof -
  from carrier_at obtain c P where eq_at: "C = ri_name_res_class G H T K c P"
    unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ax: "ri_name_res_alpha G H T K c P a X" by (fact ox[unfolded eq_at ri_name_res_open_rep])
  have ay: "ri_name_res_alpha G H T K c P b U" by (fact oy[unfolded eq_at ri_name_res_open_rep])
  show ?thesis by (rule ri_name_res_alpha_trans, rule ri_name_res_alpha_sym, fact ax, fact ay)
qed

lemma ri_known_receive_res_open:
  assumes recv_at: "ri_known_receive_res G H T K u C Y" and open_at: "ri_name_res_open G H T K C a X"
  shows "ri_known_receive G H T a K u X Y"
proof -
  from recv_at obtain b U where carrier_at: "C \<in> ri_name_res_carrier G H T K"
    and ob: "ri_name_res_open G H T K C b U" and rb: "ri_known_receive G H T b K u U Y"
    unfolding ri_known_receive_res_def by (elim conjE exE)
  have alpha_at: "ri_name_res_alpha G H T K b U a X" by (rule ri_name_res_open_alpha, fact carrier_at, fact ob, fact open_at)
  show ?thesis by (rule ri_known_receive_alpha, fact alpha_at, fact rb)
qed

lemma ri_known_receive_res_target:
  assumes recv_at: "ri_known_receive_res G H T K u C Y"
  shows "Y \<in> ri_config_carrier G H T"
proof -
  from recv_at obtain a X where rx: "ri_known_receive G H T a K u X Y"
    unfolding ri_known_receive_res_def by (elim conjE exE)
  show ?thesis by (rule ri_known_receive_target, fact rx)
qed

lemma ri_known_receive_res_unique:
  assumes ry: "ri_known_receive_res G H T K u C Y" and rz: "ri_known_receive_res G H T K u C Z"
  shows "Y = Z"
proof -
  from ry obtain a X where ox: "ri_name_res_open G H T K C a X" and rx: "ri_known_receive G H T a K u X Y"
    unfolding ri_known_receive_res_def by (elim conjE exE)
  have rz_at: "ri_known_receive G H T a K u X Z" by (rule ri_known_receive_res_open, fact rz, fact ox)
  show ?thesis by (rule ri_known_receive_unique, fact rx, fact rz_at)
qed

lemma ri_known_receive_res_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes carrier_at: "C \<in> ri_name_res_carrier G H T K" and decl_at: "ri_ref_kind G H u = Some K"
  shows "\<exists>!Y. ri_known_receive_res G H T K u C Y"
proof -
  from carrier_at obtain a X where fresh_at: "a \<notin> dom G" and xc: "X \<in> ri_config_carrier (G(a := Some K)) H T"
    and eq_at: "C = ri_name_res_class G H T K a X" unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ox: "ri_name_res_open G H T K C a X" unfolding eq_at ri_name_res_open_rep
    by (rule ri_name_res_alpha_refl, fact fresh_at, fact xc)
  have ex_at: "\<exists>Y. ri_known_receive G H T a K u X Y"
    by (rule ri_known_receive_total, fact fresh_at, fact decl_at, fact xc)
  from ex_at obtain Y where ry: "ri_known_receive G H T a K u X Y" by (elim exE)
  have res_at: "ri_known_receive_res G H T K u C Y" unfolding ri_known_receive_res_def
    by (rule conjI, fact carrier_at, rule exI[where x=a], rule exI[where x=X], rule conjI, fact ox, fact ry)
  show ?thesis
  proof (rule ex1I[where a=Y], fact res_at)
    fix Z :: "'d ri_conf_class"
    assume rz: "ri_known_receive_res G H T K u C Z"
    show "Z = Y" by (rule ri_known_receive_res_unique, fact rz, fact res_at)
  qed
qed


section \<open>Fresh Name Substitution\<close>

(* Source theory: RI_Fresh_Name_Substitution (v1.1.0). Original body follows. *)

text \<open>Realize the paper's [d:K]P[d/n] using the actual substitution
relation at a prescribed fresh concrete name. The finite swap realizes
that substitution on the declared source domain, even when d = n.\<close>
lemma ri_fresh_receive_subst:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep (G(n := Some K)) H T c P"
    and nf: "n \<notin> dom G" and df: "d \<notin> dom (ri_chart_env G H c)"
  shows "\<exists>Q. ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T
      ((ri_chart_env G H c)(d := Some K)) T (id(n := d)) RI_X P Q \<and>
    ri_config_rep (G(d := Some K)) H T c Q \<and>
    ri_config_class G H T c (RIPNew n K P) = ri_config_class G H T c (RIPNew d K Q)"
proof -
  let ?E = "ri_chart_env G H c"
  let ?p = "(atom n \<rightleftharpoons> atom d)"
  have world_at: "ri_world_wf G H T"
    by (rule ri_public_discharge_world, fact nf, rule ri_config_rep_world, fact cp)
  have chart_at: "ri_chart_ok (G(n := Some K)) H c" by (rule ri_config_rep_chart, fact cp)
  have small_at: "ri_chart_ok G H c"
    by (rule ri_public_discharge_chart(1)[where n=n and K=K], fact nf, fact chart_at)
  have fresh_n: "n \<notin> dom ?E"
    by (rule ri_public_discharge_chart(2)[where K=K], fact nf, fact chart_at)
  have en: "ri_chart_env (G(n := Some K)) H c = ?E(n := Some K)"
    by (rule ri_chart_public_single_env, fact fresh_n)
  have ed: "ri_chart_env (G(d := Some K)) H c = ?E(d := Some K)"
    by (rule ri_chart_public_single_env, fact df)
  have fg: "finite (dom ?E)" by (rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world_at, rule ri_world_finite_parts(2), fact world_at)
  have ft: "finite (dom T)" by (rule ri_world_finite_parts(3), fact world_at)
  have src_at: "ri_proc_wf (?E(n := Some K)) T P" by (fact ri_config_rep_proc[OF cp, unfolded en])
  have pair_at: "ri_subst_pair (?E(n := Some K)) T (?E(d := Some K)) T (id(n := d)) RI_X"
    by (rule ri_subst_pair_name_lift, rule ri_subst_pair_id, fact fg, fact ft, fact fresh_n, fact df)
  have ex_at: "\<exists>Q. ri_proc_subst (?E(n := Some K)) T (?E(d := Some K)) T (id(n := d)) RI_X P Q \<and> ri_proc_wf (?E(d := Some K)) T Q"
    by (rule ri_proc_subst_total_typed, fact src_at, fact pair_at)
  from ex_at obtain Q where graph_at: "ri_proc_subst (?E(n := Some K)) T (?E(d := Some K)) T (id(n := d)) RI_X P Q"
    and wf_at: "ri_proc_wf (?E(d := Some K)) T Q" by (elim exE conjE)
  have pn: "?p \<bullet> n = d" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have only_at: "ri_name_only_perm ?p" by (rule ri_name_only_swap)
  have agree_at: "ri_maps_agree (?E(n := Some K)) T (id(n := d)) RI_X (\<lambda>a. ?p \<bullet> a) (\<lambda>x. RI_X (?p \<bullet> x))"
  unfolding ri_maps_agree_def
  proof (rule conjI)
    show "\<forall>a\<in>dom (?E(n := Some K)). (id(n := d)) a = ?p \<bullet> a"
    proof (rule ballI)
      fix a :: ri_name
      assume aa: "a \<in> dom (?E(n := Some K))"
      show "(id(n := d)) a = ?p \<bullet> a"
      proof (cases "a = n")
        case True
        show ?thesis unfolding True fun_upd_same pn by (rule refl)
      next
        case False
        have old_at: "a \<in> dom ?E" using aa False unfolding ri_scope_dom_update by simp
        have na: "atom n \<noteq> atom a" using old_at fresh_n by auto
        have da: "atom d \<noteq> atom a" using old_at df by auto
        have fixed_at: "?p \<bullet> a = a" by (rule ri_swap_fix_atom, fact na, fact da)
        show ?thesis using False by (simp only: fun_upd_apply if_False id_apply fixed_at)
      qed
    qed
  next
    show "\<forall>x\<in>dom T. RI_X x = RI_X (?p \<bullet> x)"
    proof (rule ballI)
      fix x :: ri_vvar
      assume "x \<in> dom T"
      have px: "?p \<bullet> x = x" by (rule spec, fact only_at[unfolded ri_name_only_perm_def, THEN conjunct1])
      show "RI_X x = RI_X (?p \<bullet> x)" unfolding px by (rule refl)
    qed
  qed
  have q_at: "Q = ?p \<bullet> P" by (rule ri_proc_subst_perm_result, fact graph_at, fact agree_at)
  have closed_rep: "ri_config_rep G H T c (RIPNew n K P)" by (rule ri_name_close_rep_wf, fact nf, fact cp)
  have same_proc: "?p \<bullet> RIPNew n K P = RIPNew n K P"
    by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact closed_rep, fact fresh_n, fact df)
  have moved_at: "?p \<bullet> RIPNew n K P = RIPNew d K Q"
    unfolding ri_proc.perm_simps permute_pure pn q_at by (rule refl)
  have eq_at: "RIPNew n K P = RIPNew d K Q" by (rule trans, fact same_proc[symmetric], fact moved_at)
  have world_d: "ri_world_wf (G(d := Some K)) H T"
    by (rule ri_world_ext_public, fact world_at, rule ri_ctx_update_finite, rule ri_world_finite_parts(1), fact world_at)
  have chart_d: "ri_chart_ok (G(d := Some K)) H c" by (rule ri_chart_public_single, fact small_at, fact df)
  have rep_d: "ri_config_rep (G(d := Some K)) H T c Q" unfolding ri_config_rep_def
    by (rule conjI, fact world_d, rule conjI, fact chart_d, fact wf_at[unfolded ed[symmetric]])
  show ?thesis by (rule exI[where x=Q], rule conjI, fact graph_at, rule conjI, fact rep_d, simp only: eq_at)
qed

end
