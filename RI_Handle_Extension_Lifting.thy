theory RI_Handle_Extension_Lifting
  imports RI_Public_Extension
begin

text \<open>Raw A-BOut lifting with the newly introduced semantic handle
fixed. The concrete bound name is not fixed: the source refresh moves it
along with the derivative. Quotienting the handle binder itself belongs
to the later HRes layer.\<close>

lemma ri_bout_endpoint:
  fixes G :: "'d::fs ri_nctx"
  assumes rep: "ri_config_rep G H T c P" and h: "h \<notin> dom H"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIABOut a m K) Q"
  shows "ri_config_rep G (H(h := Some K)) T (c(h := m)) Q"
proof -
  have label: "ri_action_wf (ri_chart_env G H c) T (RIABOut a m K)"
    by (rule ri_lts_label, rule step)
  have fresh: "m \<notin> dom (ri_chart_env G H c)"
    by (fact label[unfolded ri_action_wf.simps, THEN conjunct2])
  have ok: "ri_chart_ok G H c" by (rule ri_config_rep_chart, rule rep)
  have chart: "ri_chart_ok G (H(h := Some K)) (c(h := m))"
    by (rule ri_chart_handle_single, rule ok, rule h, rule fresh)
  have env: "ri_chart_env G (H(h := Some K)) (c(h := m)) = (ri_chart_env G H c)(m := Some K)"
    by (rule ri_chart_handle_single_env, rule ok, rule h, rule fresh)
  have body: "ri_proc_wf ((ri_chart_env G H c)(m := Some K)) T Q"
    using ri_lts_subject[OF step] by (simp only: ri_action_nctx.simps ri_action_vctx.simps)
  have wf: "ri_proc_wf (ri_chart_env G (H(h := Some K)) (c(h := m))) T Q"
    unfolding env by (fact body)
  show ?thesis unfolding ri_config_rep_def
    by (rule conjI, rule ri_world_ext_handle, rule ri_config_rep_world, rule rep,
        rule conjI, rule chart, rule wf)
qed

lemma ri_nin_endpoint:
  fixes G :: "'d::fs ri_nctx"
  assumes rep: "ri_config_rep G H T c P"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a m K) Q"
  shows "ri_config_rep (G(m := Some K)) H T c Q"
proof -
  have label: "ri_action_wf (ri_chart_env G H c) T (RIANIn a m K)"
    by (rule ri_lts_label, rule step)
  have fresh: "m \<notin> dom (ri_chart_env G H c)"
    by (fact label[unfolded ri_action_wf.simps, THEN conjunct2])
  have ok: "ri_chart_ok G H c" by (rule ri_config_rep_chart, rule rep)
  have chart: "ri_chart_ok (G(m := Some K)) H c"
    by (rule ri_chart_public_single, rule ok, rule fresh)
  have env: "ri_chart_env (G(m := Some K)) H c = (ri_chart_env G H c)(m := Some K)"
    by (rule ri_chart_public_single_env, rule fresh)
  have body: "ri_proc_wf ((ri_chart_env G H c)(m := Some K)) T Q"
    using ri_lts_subject[OF step] by (simp only: ri_action_nctx.simps ri_action_vctx.simps)
  have wf: "ri_proc_wf (ri_chart_env (G(m := Some K)) H c) T Q"
    unfolding env by (fact body)
  have fg: "finite (dom (G(m := Some K)))"
    by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), rule ri_config_rep_world, rule rep)
  show ?thesis unfolding ri_config_rep_def
    by (rule conjI, rule ri_world_ext_public, rule ri_config_rep_world, rule rep, rule fg,
        rule conjI, rule chart, rule wf)
qed

lemma ri_bout_step_refresh:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_chart_refresh G H T c d p" and c: "ri_chart_ok G H c" and d: "ri_chart_ok G H d"
    and u: "u \<in> ri_refs G H"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
  shows "ri_lts k (ri_chart_env G H d) T (p \<bullet> P)
    (RIABOut (ri_realize_ref d u) (p \<bullet> m) K) (p \<bullet> Q)"
proof -
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d"
    by (rule ri_chart_refresh_env, rule r, rule c, rule d)
  have vals: "p \<bullet> T = T"
    by (rule ri_base_contexts_fixed(2), fact r[unfolded ri_chart_refresh_def, THEN conjunct1])
  have ref: "p \<bullet> ri_realize_ref c u = ri_realize_ref d u"
    by (rule ri_chart_refresh_ref, rule r, rule u)
  have moved: "ri_lts k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P)
    (ri_action_move p (RIABOut (ri_realize_ref c u) m K)) (p \<bullet> Q)"
    by (rule ri_lts_move_forward, rule step)
  show ?thesis by (fact moved[unfolded env vals ri_action_move.simps ref])
qed

lemma ri_bout_orbit_step:
  fixes G :: "'d::fs ri_nctx"
  assumes orb: "ri_config_orbit G H T c P d R" and u: "u \<in> ri_refs G H"
    and h: "h \<notin> dom H"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
  shows "\<exists>n S. ri_lts k (ri_chart_env G H d) T R (RIABOut (ri_realize_ref d u) n K) S \<and>
    ri_config_orbit G (H(h := Some K)) T (c(h := m)) Q (d(h := n)) S"
proof -
  from orb obtain p where cp: "ri_config_rep G H T c P" and dr: "ri_config_rep G H T d R"
    and r: "ri_chart_refresh G H T c d p" and sc: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) R"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, rule cp)
  have d: "ri_chart_ok G H d" by (rule ri_config_rep_chart, rule dr)
  let ?E = "ri_chart_env G H d"
  let ?l = "(RIABOut (ri_realize_ref d u) (p \<bullet> m) K :: 'd ri_action)"
  have moved: "ri_lts k ?E T (p \<bullet> P) ?l (p \<bullet> Q)"
    by (rule ri_bout_step_refresh, rule r, rule c, rule d, rule u, rule step)
  have body: "ri_proc_wf (ri_action_nctx ?E ?l) (ri_action_vctx ?E T ?l) (p \<bullet> Q)"
    by (rule ri_lts_subject, rule moved)
  have post: "ri_sc (ri_action_nctx ?E ?l) (ri_action_vctx ?E T ?l) (p \<bullet> Q) (p \<bullet> Q)"
    by (rule ri_sc.SCRef, rule body)
  have form: "ri_lts_ok ?E T R ?l (p \<bullet> Q)"
    unfolding ri_lts_ok_def
    by (rule conjI, rule ri_config_rep_proc, rule dr, rule conjI, rule ri_lts_label, rule moved, rule body)
  have st: "ri_lts k ?E T R ?l (p \<bullet> Q)"
    by (rule ri_lts.LCong, rule ri_sc.SCSym, rule sc, rule moved, rule post, rule form)
  have cq: "ri_config_rep G (H(h := Some K)) T (c(h := m)) Q"
    by (rule ri_bout_endpoint, rule cp, rule h, rule step)
  have ds: "ri_config_rep G (H(h := Some K)) T (d(h := p \<bullet> m)) (p \<bullet> Q)"
    by (rule ri_bout_endpoint, rule dr, rule h, rule st)
  have refresh: "ri_chart_refresh G (H(h := Some K)) T (c(h := m)) (d(h := p \<bullet> m)) p"
    by (rule ri_chart_refresh_handle_single, rule r)
  have target: "ri_config_orbit G (H(h := Some K)) T (c(h := m)) Q (d(h := p \<bullet> m)) (p \<bullet> Q)"
    by (rule ri_config_refresh_rep, rule cq, rule ri_config_rep_chart, rule ds, rule refresh)
  show ?thesis
    by (rule exI[where x="p \<bullet> m"], rule exI[where x="p \<bullet> Q"], rule conjI, rule st, rule target)
qed

definition ri_bout_class_step :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow>
    'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'd ri_kind \<Rightarrow>
    ri_handle \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_bout_class_step k G H T X u K h Y \<longleftrightarrow>
    u \<in> ri_refs G H \<and> h \<notin> dom H \<and>
    (\<exists>c P m Q. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P \<and>
      ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
      Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q)"

lemma ri_bout_class_step_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and u: "u \<in> ri_refs G H" and h: "h \<notin> dom H"
  shows "ri_bout_class_step k G H T (ri_config_class G H T c P) u K h Y \<longleftrightarrow>
    (\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
      Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q)"
proof (rule iffI)
  assume cl: "ri_bout_class_step k G H T (ri_config_class G H T c P) u K h Y"
  from cl obtain d R n S where dr: "ri_config_rep G H T d R"
    and eq: "ri_config_class G H T c P = ri_config_class G H T d R"
    and st: "ri_lts k (ri_chart_env G H d) T R (RIABOut (ri_realize_ref d u) n K) S"
    and y: "Y = ri_config_class G (H(h := Some K)) T (d(h := n)) S"
    unfolding ri_bout_class_step_def by (elim conjE exE)
  have orb: "ri_config_orbit G H T c P d R"
    by (rule ri_config_class_eq[THEN iffD1], rule cp, rule dr, rule eq)
  have ex: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
    ri_config_orbit G (H(h := Some K)) T (d(h := n)) S (c(h := m)) Q"
    by (rule ri_bout_orbit_step, rule ri_config_orbit_sym, rule orb, rule u, rule h, rule st)
  from ex obtain m Q where step: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
    and target: "ri_config_orbit G (H(h := Some K)) T (d(h := n)) S (c(h := m)) Q"
    by (elim exE conjE)
  have equal: "ri_config_class G (H(h := Some K)) T (d(h := n)) S =
    ri_config_class G (H(h := Some K)) T (c(h := m)) Q"
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), rule target,
        rule ri_config_orbit_rep(2), rule target, rule target)
  have y': "Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q"
    by (rule trans, rule y, rule equal)
  show "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
      Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q"
    by (rule exI[where x=m], rule exI[where x=Q], rule conjI, rule step, rule y')
next
  assume ex: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
    Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q"
  from ex obtain m Q where st: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
    and y: "Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q" by (elim exE conjE)
  show "ri_bout_class_step k G H T (ri_config_class G H T c P) u K h Y"
    unfolding ri_bout_class_step_def
    by (rule conjI, rule u, rule conjI, rule h, rule exI[where x=c], rule exI[where x=P],
        rule exI[where x=m], rule exI[where x=Q], rule conjI, rule cp, rule conjI, rule refl,
        rule conjI, rule st, rule y)
qed

lemma ri_bout_class_target:
  assumes st: "ri_bout_class_step k G H T X u K h Y"
  shows "Y \<in> ri_config_carrier G (H(h := Some K)) T"
proof -
  from st obtain c P m Q where cp: "ri_config_rep G H T c P" and h: "h \<notin> dom H"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
    and y: "Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q"
    unfolding ri_bout_class_step_def by (elim conjE exE)
  have rep: "ri_config_rep G (H(h := Some K)) T (c(h := m)) Q"
    by (rule ri_bout_endpoint, rule cp, rule h, rule step)
  show ?thesis unfolding y by (rule ri_config_class_member, rule rep)
qed

end
