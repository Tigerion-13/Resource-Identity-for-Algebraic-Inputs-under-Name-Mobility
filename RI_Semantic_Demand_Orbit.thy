theory RI_Semantic_Demand_Orbit
  imports RI_Semantic_Demand
begin

text \<open>The chart refresh uses name atoms only. In particular it
fixes all demand binders, not merely the source value context. This
proves representative independence for a fixed semantic demand, before
taking the dependent alpha quotient of its residual.\<close>
lemma ri_chart_refresh_value_fixed:
  fixes x :: ri_vvar
  assumes r: "ri_chart_refresh G H T c e p"
  shows "p \<bullet> x = x"
proof -
  note n = r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2]
  show ?thesis by (rule spec[where x=x], fact n[unfolded ri_name_only_perm_def, THEN conjunct1])
qed

lemma ri_chart_refresh_rebase_values:
  fixes U :: "'d ri_vctx" and G :: "'d ri_nctx"
  assumes r: "ri_chart_refresh G H T c e p"
  shows "ri_chart_refresh G H U c e p"
proof -
  note old = r[unfolded ri_chart_refresh_def, THEN conjunct1]
  have names: "\<forall>a\<in>dom G. p \<bullet> a = a" by (fact old[unfolded ri_base_fixes_def, THEN conjunct1])
  have vars: "\<forall>x\<in>dom U. p \<bullet> x = x"
  proof (rule ballI)
    fix x assume "x \<in> dom U"
    show "p \<bullet> x = x" by (rule ri_chart_refresh_value_fixed, rule r)
  qed
  have base: "ri_base_fixes p G U" unfolding ri_base_fixes_def by (rule conjI, rule names, rule vars)
  show ?thesis unfolding ri_chart_refresh_def
    by (rule conjI, rule base, fact r[unfolded ri_chart_refresh_def, THEN conjunct2])
qed

lemma ri_realize_demand_refresh:
  assumes r: "ri_chart_refresh G H T c e p" and ok: "ri_sem_demand_ok G H T d"
  shows "ri_demand_move p (ri_realize_demand c d) = ri_realize_demand e d"
proof (rule ext)
  fix z :: ri_vvar
  have fixed: "p \<bullet> z = z" by (rule ri_chart_refresh_value_fixed, rule r)
  have raw_point: "ri_demand_move p (ri_realize_demand c d) (p \<bullet> z) =
      map_option (\<lambda>a. p \<bullet> a) (ri_realize_demand c d z)"
    by (rule ri_demand_move_at)
  have point: "ri_demand_move p (ri_realize_demand c d) z =
      map_option (\<lambda>a. p \<bullet> a) (ri_realize_demand c d z)"
    by (fact raw_point[unfolded fixed])
  show "ri_demand_move p (ri_realize_demand c d) z = ri_realize_demand e d z"
  proof (cases "d z")
    case None
    show ?thesis unfolding point ri_realize_demand_def by (simp add: None)
  next
    case (Some u)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, rule ok, rule Some)
    have at: "p \<bullet> ri_realize_ref c u = ri_realize_ref e u"
      by (rule ri_chart_refresh_ref, rule r, rule mem)
    show ?thesis unfolding point ri_realize_demand_def by (simp add: Some at)
  qed
qed

lemma ri_sem_demand_step_refresh:
  assumes r: "ri_chart_refresh G H T c e p" and c: "ri_chart_ok G H c" and e: "ri_chart_ok G H e"
    and ok: "ri_sem_demand_ok G H T d"
    and st: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
  shows "ri_lts k (ri_chart_env G H e) T (p \<bullet> P) (RIADemand (ri_realize_demand e d)) (p \<bullet> Q)"
proof -
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H e" by (rule ri_chart_refresh_env, rule r, rule c, rule e)
  have vals: "p \<bullet> T = T" by (rule ri_base_contexts_fixed(2), fact r[unfolded ri_chart_refresh_def, THEN conjunct1])
  have label: "ri_demand_move p (ri_realize_demand c d) = ri_realize_demand e d"
    by (rule ri_realize_demand_refresh, rule r, rule ok)
  have moved: "ri_lts k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P)
      (ri_action_move p (RIADemand (ri_realize_demand c d))) (p \<bullet> Q)"
    by (rule ri_lts_move_forward, rule st)
  show ?thesis by (fact moved[unfolded env vals ri_action_move.simps label])
qed

lemma ri_sem_demand_orbit_step:
  fixes G :: "'d::fs ri_nctx"
  assumes orbit: "ri_config_orbit G H T c P e R" and ok: "ri_sem_demand_ok G H T d"
    and st: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
  shows "\<exists>S. ri_lts k (ri_chart_env G H e) T R (RIADemand (ri_realize_demand e d)) S \<and>
    ri_config_orbit G H (ri_sem_demand_target G H T d) c Q e S"
proof -
  from orbit obtain p where cp: "ri_config_rep G H T c P" and er: "ri_config_rep G H T e R"
    and r: "ri_chart_refresh G H T c e p" and sc: "ri_sc (ri_chart_env G H e) T (p \<bullet> P) R"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, rule cp)
  have e: "ri_chart_ok G H e" by (rule ri_config_rep_chart, rule er)
  have moved: "ri_lts k (ri_chart_env G H e) T (p \<bullet> P) (RIADemand (ri_realize_demand e d)) (p \<bullet> Q)"
    by (rule ri_sem_demand_step_refresh, rule r, rule c, rule e, rule ok, rule st)
  let ?E = "ri_chart_env G H e"
  let ?l = "(RIADemand (ri_realize_demand e d) :: 'd ri_action)"
  have q: "ri_proc_wf (ri_action_nctx ?E ?l) (ri_action_vctx ?E T ?l) (p \<bullet> Q)"
    by (rule ri_lts_subject, rule moved)
  have post: "ri_sc (ri_action_nctx ?E ?l) (ri_action_vctx ?E T ?l) (p \<bullet> Q) (p \<bullet> Q)"
    by (rule ri_sc.SCRef, rule q)
  have form: "ri_lts_ok ?E T R ?l (p \<bullet> Q)"
    unfolding ri_lts_ok_def
    by (rule conjI, rule ri_config_rep_proc, rule er, rule conjI, rule ri_lts_label, rule moved, rule q)
  have step: "ri_lts k ?E T R ?l (p \<bullet> Q)"
    by (rule ri_lts.LCong, rule ri_sc.SCSym, rule sc, rule moved, rule post, rule form)
  have cq: "ri_config_rep G H (ri_sem_demand_target G H T d) c Q"
    by (rule ri_sem_demand_endpoint, rule cp, rule ok, rule st)
  have refresh: "ri_chart_refresh G H (ri_sem_demand_target G H T d) c e p"
    by (rule ri_chart_refresh_rebase_values, rule r)
  have target: "ri_config_orbit G H (ri_sem_demand_target G H T d) c Q e (p \<bullet> Q)"
    by (rule ri_config_refresh_rep, rule cq, rule e, rule refresh)
  show ?thesis by (rule exI[where x="p \<bullet> Q"], rule conjI, rule step, rule target)
qed

text \<open>The fixed-demand transition on configuration classes. This is
not yet the dependent demand-alpha residual carrier of FV157: here the
binder assignment d is kept fixed.\<close>
definition ri_sem_demand_class_step where
  "ri_sem_demand_class_step k G H T X d Y \<longleftrightarrow>
    ri_sem_demand_ok G H T d \<and>
    (\<exists>c P Q. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P \<and>
      ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
      Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q)"

lemma ri_sem_demand_class_step_rep:
  assumes rep: "ri_config_rep G H T c P" and ok: "ri_sem_demand_ok G H T d"
  shows "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d Y \<longleftrightarrow>
    (\<exists>Q. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
      Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q)"
proof (rule iffI)
  assume cls: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d Y"
  from cls obtain e R S where er: "ri_config_rep G H T e R"
    and eq: "ri_config_class G H T c P = ri_config_class G H T e R"
    and st: "ri_lts k (ri_chart_env G H e) T R (RIADemand (ri_realize_demand e d)) S"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T d) e S"
    unfolding ri_sem_demand_class_step_def by (elim conjE exE)
  have same: "ri_config_orbit G H T c P e R"
    by (rule ri_config_class_eq[THEN iffD1], rule rep, rule er, rule eq)
  have ex: "\<exists>Q. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
    ri_config_orbit G H (ri_sem_demand_target G H T d) e S c Q"
    by (rule ri_sem_demand_orbit_step, rule ri_config_orbit_sym, rule same, rule ok, rule st)
  from ex obtain Q where q: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
    and orb: "ri_config_orbit G H (ri_sem_demand_target G H T d) e S c Q" by (elim exE conjE)
  have target: "ri_config_class G H (ri_sem_demand_target G H T d) e S =
    ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), rule orb,
        rule ri_config_orbit_rep(2), rule orb, rule orb)
  have y': "Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    by (rule trans, rule y, rule target)
  show "\<exists>Q. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
      Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    by (rule exI[where x=Q], rule conjI, rule q, rule y')
next
  assume ex: "\<exists>Q. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
      Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
  from ex obtain Q where q: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q" by (elim exE conjE)
  show "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d Y"
    unfolding ri_sem_demand_class_step_def
    by (rule conjI, rule ok, rule exI[where x=c], rule exI[where x=P], rule exI[where x=Q],
        rule conjI, rule rep, rule conjI, rule refl, rule conjI, rule q, rule y)
qed

end
