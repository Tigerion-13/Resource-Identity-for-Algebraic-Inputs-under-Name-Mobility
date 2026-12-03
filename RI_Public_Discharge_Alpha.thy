theory RI_Public_Discharge_Alpha
  imports RI_Single_Discharge_Classes
begin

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
