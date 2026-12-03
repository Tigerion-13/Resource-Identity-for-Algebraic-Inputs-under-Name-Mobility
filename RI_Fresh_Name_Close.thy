theory RI_Fresh_Name_Close
  imports RI_Known_Name_Receive_Class
begin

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

definition ri_name_close_at :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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

end
