theory RI_Semantic_Demand
  imports RI_Configuration_Orbits
begin

text \<open>FV157 Semantic-Demand-Realization. Distinct binders are
indices, not just a set of references. Reindexing is represented by
changing the enumeration, not by identifying occurrences. The target
value context is computed directly from semantic declarations.\<close>
type_synonym ri_sem_demand = "ri_vvar \<Rightarrow> ri_reference option"

definition ri_sem_demand_ok :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> bool" where
  "ri_sem_demand_ok G H T d \<longleftrightarrow>
    finite (dom d) \<and> dom d \<inter> dom T = {} \<and> dom d \<noteq> {} \<and>
    (\<forall>z u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)))"

definition ri_realize_demand :: "ri_chart \<Rightarrow> ri_sem_demand \<Rightarrow> ri_demand" where
  "ri_realize_demand c d z = map_option (ri_realize_ref c) (d z)"

definition ri_ref_dimension where
  "ri_ref_dimension G H u = (case ri_ref_kind G H u of Some (RIValueKind D) \<Rightarrow> Some D | _ \<Rightarrow> None)"

definition ri_sem_demand_target :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> 'd ri_vctx" where
  "ri_sem_demand_target G H T d z = (case d z of None \<Rightarrow> T z | Some u \<Rightarrow> ri_ref_dimension G H u)"

lemma ri_realize_demand_dom [simp]:
  "dom (ri_realize_demand c d) = dom d"
  unfolding ri_realize_demand_def dom_def by (auto split: option.splits)

lemma ri_sem_demand_decl:
  assumes h: "ri_sem_demand_ok G H T d" and at: "d z = Some u"
  shows "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)"
proof -
  note decls = h[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have row: "\<forall>u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D))"
    by (rule spec[where x=z], fact decls)
  have imp: "d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D))"
    by (rule spec[where x=u], fact row)
  show ?thesis by (rule mp, rule imp, rule at)
qed

lemma ri_sem_demand_ref:
  assumes ok: "ri_sem_demand_ok G H T d" and at: "d z = Some u"
  shows "u \<in> ri_refs G H"
proof -
  have ex: "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)"
    by (rule ri_sem_demand_decl, rule ok, rule at)
  from ex obtain D where D: "ri_ref_kind G H u = Some (RIValueKind D)" by (elim exE)
  show ?thesis unfolding ri_refs_declared D by simp
qed

lemma ri_sem_demand_realize_ok:
  assumes c: "ri_chart_ok G H c" and ok: "ri_sem_demand_ok G H T d"
  shows "ri_demand_ok (ri_chart_env G H c) T (ri_realize_demand c d)"
proof -
  have fin: "finite (dom d)" by (fact ok[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  have dis: "dom d \<inter> dom T = {}" by (fact ok[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have typed: "\<forall>z a. ri_realize_demand c d z = Some a \<longrightarrow>
    (\<exists>D. ri_chart_env G H c a = Some (RIValueKind D))"
  proof (intro allI impI)
    fix z a assume a: "ri_realize_demand c d z = Some a"
    obtain u where at: "d z = Some u" and eq: "a = ri_realize_ref c u"
      using a unfolding ri_realize_demand_def by (cases "d z") auto
    have ex: "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)"
      by (rule ri_sem_demand_decl, rule ok, rule at)
    from ex obtain D where D: "ri_ref_kind G H u = Some (RIValueKind D)" by (elim exE)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, rule ok, rule at)
    have dec: "ri_chart_env G H c a = Some (RIValueKind D)"
      unfolding eq by (rule trans, rule ri_chart_ref_at, rule c, rule mem, rule D)
    show "\<exists>D. ri_chart_env G H c a = Some (RIValueKind D)"
      by (rule exI[where x=D], rule dec)
  qed
  show ?thesis unfolding ri_demand_ok_def ri_realize_demand_dom
    by (rule conjI, rule fin, rule conjI, rule dis, rule typed)
qed

lemma ri_sem_demand_realize_nonempty:
  assumes ok: "ri_sem_demand_ok G H T d"
  shows "dom (ri_realize_demand c d) \<noteq> {}"
  unfolding ri_realize_demand_dom
  by (fact ok[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct2, THEN conjunct1])

lemma ri_sem_demand_target_realize:
  assumes c: "ri_chart_ok G H c" and ok: "ri_sem_demand_ok G H T d"
  shows "ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d) = ri_sem_demand_target G H T d"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d) z = ri_sem_demand_target G H T d z"
  proof (cases "d z")
    case None
    show ?thesis unfolding ri_demand_target_def ri_realize_demand_def ri_sem_demand_target_def
      by (simp add: None)
  next
    case (Some u)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, rule ok, rule Some)
    have kind: "ri_chart_env G H c (ri_realize_ref c u) = ri_ref_kind G H u"
      by (rule ri_chart_ref_at, rule c, rule mem)
    show ?thesis unfolding ri_demand_target_def ri_realize_demand_def ri_sem_demand_target_def
      by (simp add: Some ri_value_dim_at_def ri_ref_dimension_def kind)
  qed
qed

lemma ri_sem_demand_target_dom:
  assumes c: "ri_chart_ok G H c" and ok: "ri_sem_demand_ok G H T d"
  shows "dom (ri_sem_demand_target G H T d) = dom T \<union> dom d"
proof -
  have real: "ri_demand_ok (ri_chart_env G H c) T (ri_realize_demand c d)"
    by (rule ri_sem_demand_realize_ok, rule c, rule ok)
  have eq: "ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d) = ri_sem_demand_target G H T d"
    by (rule ri_sem_demand_target_realize, rule c, rule ok)
  have raw_dom: "dom (ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d)) = dom T \<union> dom (ri_realize_demand c d)"
    by (rule ri_demand_target_dom, rule real)
  show ?thesis by (fact raw_dom[unfolded eq ri_realize_demand_dom])
qed

lemma ri_sem_demand_realize_inj:
  assumes c: "ri_chart_ok G H c" and d: "ri_sem_demand_ok G H T d"
    and e: "ri_sem_demand_ok G H T e"
    and eq: "ri_realize_demand c d = ri_realize_demand c e"
  shows "d = e"
proof (rule ext)
  fix z :: ri_vvar
  have point: "ri_realize_demand c d z = ri_realize_demand c e z" by (rule fun_cong, rule eq)
  show "d z = e z"
  proof (cases "d z")
    case None
    show ?thesis using point unfolding ri_realize_demand_def None by (cases "e z") simp_all
  next
    case (Some u)
    note at = Some
    show ?thesis
    proof (cases "e z")
      case None
      show ?thesis using point unfolding ri_realize_demand_def at None by simp
    next
      case (Some v)
      have u: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, rule d, rule at)
      have v: "v \<in> ri_refs G H" by (rule ri_sem_demand_ref, rule e, rule Some)
      have r: "ri_realize_ref c u = ri_realize_ref c v"
        using point unfolding ri_realize_demand_def at Some by simp
      have uv: "u = v" by (rule inj_onD, rule ri_chart_ref_inj, rule c, rule r, rule u, rule v)
      show ?thesis unfolding at Some uv by (rule refl)
    qed
  qed
qed

text \<open>Raw A-Demand endpoint formation. The source and derivative
belong to the required configuration carriers; quotienting the transition
and its joint demand/derivative binder is a subsequent step.\<close>
lemma ri_sem_demand_endpoint:
  assumes rep: "ri_config_rep G H T c P" and ok: "ri_sem_demand_ok G H T d"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
  shows "ri_config_rep G H (ri_sem_demand_target G H T d) c Q"
proof -
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, rule rep)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, rule rep)
  have fg: "finite (dom G)" by (fact world[unfolded ri_world_wf_def, THEN conjunct1])
  have fh: "finite (dom H)" by (fact world[unfolded ri_world_wf_def, THEN conjunct2, THEN conjunct1])
  have ft: "finite (dom T)" by (fact world[unfolded ri_world_wf_def, THEN conjunct2, THEN conjunct2])
  have fd: "finite (dom d)" by (fact ok[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  have target: "finite (dom (ri_sem_demand_target G H T d))"
    unfolding ri_sem_demand_target_dom[OF c ok] using ft fd by simp
  have w: "ri_world_wf G H (ri_sem_demand_target G H T d)" unfolding ri_world_wf_def
    by (rule conjI, rule fg, rule conjI, rule fh, rule target)
  note typed = ri_lts_subject[OF step]
  have q: "ri_proc_wf (ri_chart_env G H c) (ri_sem_demand_target G H T d) Q"
    by (fact typed[unfolded ri_action_nctx.simps ri_action_vctx.simps ri_sem_demand_target_realize[OF c ok]])
  show ?thesis unfolding ri_config_rep_def by (rule conjI, rule w, rule conjI, rule c, rule q)
qed

end
