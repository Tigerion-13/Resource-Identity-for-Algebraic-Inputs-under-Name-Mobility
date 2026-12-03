theory RI_World_Demand_Action
  imports RI_World_Configuration_Action
begin

text \<open>World transport changes subjects, not the value-variable
indices of a semantic demand. In particular it does not perform demand
alpha-conversion. The target value context is literally unchanged.\<close>
definition ri_iso_demand :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow>
    (ri_handle \<Rightarrow> ri_handle) \<Rightarrow> ri_sem_demand \<Rightarrow> ri_sem_demand" where
  "ri_iso_demand f g delta z = map_option (ri_iso_ref f g) (delta z)"

lemma ri_iso_demand_dom:
  "dom (ri_iso_demand f g delta) = dom delta"
  unfolding ri_iso_demand_def dom_def by (auto split: option.splits)

lemma ri_iso_demand_id:
  "ri_iso_demand id id delta = delta"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_iso_demand id id delta z = delta z"
    unfolding ri_iso_demand_def by (cases "delta z") (simp_all add: ri_iso_ref_id)
qed

lemma ri_iso_demand_ok:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_sem_demand_ok G H T delta"
  shows "ri_sem_demand_ok J L T (ri_iso_demand f g delta)"
proof -
  note fin = ok[unfolded ri_sem_demand_ok_def, THEN conjunct1]
  note dis = ok[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct1]
  note ne = ok[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  have typed: "\<forall>z v. ri_iso_demand f g delta z = Some v \<longrightarrow>
      (\<exists>D. ri_ref_kind J L v = Some (RIValueKind D))"
  proof (intro allI impI)
    fix z v assume at: "ri_iso_demand f g delta z = Some v"
    obtain u where orig: "delta z = Some u" and eq: "v = ri_iso_ref f g u"
      using at unfolding ri_iso_demand_def by (cases "delta z") auto
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact orig)
    have ex: "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)"
      by (rule ri_sem_demand_decl, fact ok, fact orig)
    from ex obtain D where decl: "ri_ref_kind G H u = Some (RIValueKind D)" by (elim exE)
    have kind: "ri_ref_kind J L (ri_iso_ref f g u) = ri_ref_kind G H u"
      by (rule ri_iso_ref_kind, fact iso, fact mem)
    show "\<exists>D. ri_ref_kind J L v = Some (RIValueKind D)"
      unfolding eq kind by (rule exI[where x=D], fact decl)
  qed
  show ?thesis unfolding ri_sem_demand_ok_def ri_iso_demand_dom
    by (rule conjI, fact fin, rule conjI, fact dis, rule conjI, fact ne, fact typed)
qed

lemma ri_iso_demand_target:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_sem_demand_ok G H T delta"
  shows "ri_sem_demand_target J L T (ri_iso_demand f g delta) = ri_sem_demand_target G H T delta"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_sem_demand_target J L T (ri_iso_demand f g delta) z = ri_sem_demand_target G H T delta z"
  proof (cases "delta z")
    case None
    show ?thesis unfolding ri_sem_demand_target_def ri_iso_demand_def None by simp
  next
    case (Some u)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact Some)
    have kind: "ri_ref_kind J L (ri_iso_ref f g u) = ri_ref_kind G H u"
      by (rule ri_iso_ref_kind, fact iso, fact mem)
    show ?thesis unfolding ri_sem_demand_target_def ri_iso_demand_def Some
      by (simp add: ri_ref_dimension_def kind)
  qed
qed

lemma ri_iso_demand_inverse:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_sem_demand_ok G H T delta"
  shows "ri_iso_demand (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_demand f g delta) = delta"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_iso_demand (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_demand f g delta) z = delta z"
  proof (cases "delta z")
    case None
    show ?thesis unfolding ri_iso_demand_def None by simp
  next
    case (Some u)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact Some)
    have inv: "ri_iso_ref (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_ref f g u) = u"
      by (rule ri_iso_ref_inverse, fact iso, fact mem)
    show ?thesis unfolding ri_iso_demand_def Some by (simp add: inv)
  qed
qed

lemma ri_name_only_var:
  fixes z :: ri_vvar
  assumes names: "ri_name_only_perm p"
  shows "p \<bullet> z = z"
  by (rule spec[where x=z], fact names[unfolded ri_name_only_perm_def, THEN conjunct1])

lemma ri_name_only_expr:
  fixes v :: ri_value_expression
  assumes names: "ri_name_only_perm p"
  shows "p \<bullet> v = v"
proof -
  have value_fun: "(\<lambda>z::ri_vvar. p \<bullet> z) = id"
  proof (rule ext)
    fix z :: ri_vvar
    show "p \<bullet> z = id z" unfolding id_apply by (rule ri_name_only_var, fact names)
  qed
  show ?thesis unfolding ri_value_perm_reindex value_fun by (rule ri_reindex_id)
qed

lemma ri_iso_realize_demand:
  assumes r: "ri_iso_realizes G H f g c d p" and ok: "ri_sem_demand_ok G H T delta"
  shows "ri_demand_move p (ri_realize_demand c delta) = ri_realize_demand d (ri_iso_demand f g delta)"
proof (rule ext)
  fix z :: ri_vvar
  have fixed: "p \<bullet> z = z" by (rule ri_name_only_var, rule ri_iso_realizes_only, fact r)
  have raw: "ri_demand_move p (ri_realize_demand c delta) (p \<bullet> z) =
    map_option (\<lambda>a. p \<bullet> a) (ri_realize_demand c delta z)" by (rule ri_demand_move_at)
  have point: "ri_demand_move p (ri_realize_demand c delta) z =
    map_option (\<lambda>a. p \<bullet> a) (ri_realize_demand c delta z)" by (fact raw[unfolded fixed])
  show "ri_demand_move p (ri_realize_demand c delta) z = ri_realize_demand d (ri_iso_demand f g delta) z"
  proof (cases "delta z")
    case None
    show ?thesis unfolding point ri_realize_demand_def ri_iso_demand_def None by simp
  next
    case (Some u)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact Some)
    have eq: "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u)"
      by (rule ri_iso_realizes_at, fact r, fact mem)
    show ?thesis unfolding point ri_realize_demand_def ri_iso_demand_def Some
      by (simp add: eq)
  qed
qed

end
