theory RI_Demand_Full_Graph
  imports RI_Canonical_Demand_Completion
begin

text \<open>Full discharge of a typed demand, with the actual substitution
  graph. Auxiliary transport lemmas below do not extend the LTS.\<close>
lemma ri_demand_full_map:
  assumes ok: "ri_demand_ok G T d" and ft: "finite (dom T)"
    and pay: "ri_demand_assignment G T d u"
  shows "ri_typed_vsubst (ri_demand_target G T d) T (ri_demand_subst (dom d) u)"
proof -
  have r: "ri_demand_assignment G T (ri_demand_restrict d (dom d)) u"
    by (rule ri_demand_assignment_restrict, rule pay)
  have m: "ri_typed_vsubst (ri_demand_target G T d)
      (ri_demand_target G T (ri_demand_restrict d (dom d - dom d))) (ri_demand_subst (dom d) u)"
    by (rule ri_demand_fill_map, rule ok, rule ft, rule subset_refl, rule r)
  have empty: "dom d - dom d = {}" by simp
  show ?thesis by (fact m[unfolded empty ri_demand_target_empty])
qed

lemma ri_demand_full_pair:
  assumes ok: "ri_demand_ok G T d" and fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_demand_assignment G T d u"
  shows "ri_subst_pair G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u)"
  unfolding ri_subst_pair_def
  by (rule conjI, rule ri_typed_map_id, rule fg, rule ri_demand_full_map, rule ok, rule ft, rule pay)

lemma ri_demand_full_total:
  assumes ok: "ri_demand_ok G T d" and pay: "ri_demand_assignment G T d u"
    and wf: "ri_proc_wf G (ri_demand_target G T d) P" and ft: "finite (dom T)"
  shows "\<exists>R. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) P R"
proof -
  have fg: "finite (dom G)" by (rule ri_proc_wf_finite[THEN conjunct1], rule wf)
  show ?thesis by (rule ri_proc_subst_total, rule wf, rule ri_demand_full_pair, rule ok, rule fg, rule ft, rule pay)
qed

lemma ri_demand_full_passive:
  assumes ok: "ri_demand_ok G T d" and pay: "ri_demand_assignment G T d u"
    and wf: "ri_proc_wf G T Q"
  shows "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q Q"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have ext: "ri_ctx_extends T (ri_demand_target G T d)" by (rule ri_demand_target_extends, rule ok)
  have gg: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have tt: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have pair: "ri_subst_pair G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u)"
    by (rule ri_demand_full_pair, rule ok, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule pay)
  have dis: "dom d \<inter> dom T = {}" by (rule ok[unfolded ri_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have ag: "ri_maps_agree G T id RI_X id (ri_demand_subst (dom d) u)"
    unfolding ri_maps_agree_def ri_demand_subst_def using dis by auto
  show ?thesis by (rule ri_proc_subst_context_extension, rule ri_proc_subst_identity, rule wf,
    rule pair, rule gg, rule ext, rule gg, rule tt, rule ag)
qed

lemma ri_demand_full_par:
  assumes graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) P R"
    and ok: "ri_demand_ok G T d" and pay: "ri_demand_assignment G T d u" and wf: "ri_proc_wf G T Q"
  shows "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar P Q) (RIPPar R Q)"
  by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, rule graph, rule graph,
      rule ri_demand_full_passive, rule ok, rule pay, rule wf)

lemma ri_demand_full_remainder:
  "dom (ri_demand_restrict d (dom d - J)) = dom d - J"
  unfolding ri_demand_restrict_dom by blast

lemma ri_demand_full_restrict_merge:
  assumes sub: "J \<subseteq> dom d"
    and p: "ri_demand_assignment G T (ri_demand_restrict d J) u"
    and q: "ri_demand_assignment G T (ri_demand_restrict d (dom d - J)) v"
  shows "ri_demand_assignment G T d (\<lambda>x. if x \<in> J then u x else v x)"
proof (unfold ri_demand_assignment_def, intro allI impI)
  fix x a assume at: "d x = Some a"
  have mem: "x \<in> dom d" using at by (auto simp: dom_def)
  show "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T (if x \<in> J then u x else v x) D"
  proof (cases "x \<in> J")
    case True
    have sel: "ri_demand_restrict d J x = Some a" by (rule trans, rule ri_demand_restrict_at, rule True, rule at)
    have adm: "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T (u x) D" using p sel unfolding ri_demand_assignment_def by blast
    show ?thesis by (simp only: True if_True, rule adm)
  next
    case False
    have rest: "x \<in> dom d - J" using mem False by blast
    have sel: "ri_demand_restrict d (dom d - J) x = Some a" by (rule trans, rule ri_demand_restrict_at, rule rest, rule at)
    have adm: "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T (v x) D" using q sel unfolding ri_demand_assignment_def by blast
    show ?thesis by (simp only: False if_False, rule adm)
  qed
qed

lemma ri_demand_subst_on_agree:
  assumes eq: "\<And>x. x \<in> J \<Longrightarrow> u x = v x"
  shows "ri_demand_subst J u = ri_demand_subst J v"
proof (rule ext)
  fix x
  show "ri_demand_subst J u x = ri_demand_subst J v x"
    by (cases "x \<in> J") (simp_all add: ri_demand_subst_def eq)
qed

lemma ri_demand_providers_on_agree:
  assumes eq: "\<And>x. x \<in> set zs \<Longrightarrow> u x = v x"
  shows "(ri_demand_providers d u zs :: 'd::fs ri_proc) = ri_demand_providers d v zs"
  using eq
proof (induction zs)
  case Nil show ?case by (simp only: ri_demand_providers_def ri_test_list.simps)
next
  case (Cons x zs)
  have hd: "u x = v x" by (rule Cons.prems, simp)
  have tl: "(ri_demand_providers d u zs :: 'd ri_proc) = ri_demand_providers d v zs"
    by (rule Cons.IH, rule Cons.prems, simp)
  show ?case by (simp only: ri_demand_providers_def ri_test_list.simps hd tl[unfolded ri_demand_providers_def])
qed

lemma ri_demand_full_merge_graph:
  assumes ok: "ri_demand_ok G T d" and sub: "J \<subseteq> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d J) u"
    and first: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - J))) id (ri_demand_subst J u) P Q"
    and rest: "ri_proc_subst G (ri_demand_target G T (ri_demand_restrict d (dom d - J))) G T id
      (ri_demand_subst (dom (ri_demand_restrict d (dom d - J))) v) Q R"
  shows "ri_proc_subst G (ri_demand_target G T d) G T id
      (ri_demand_subst (dom d) (\<lambda>x. if x \<in> J then u x else v x)) P R"
proof -
  let ?E = "dom d - J"
  let ?w = "\<lambda>x. if x \<in> J then u x else v x"
  have a: "ri_demand_subst J u = ri_demand_subst J ?w"
    by (rule ri_demand_subst_on_agree, simp)
  have b: "ri_demand_subst ?E v = ri_demand_subst ?E ?w"
    by (rule ri_demand_subst_on_agree, simp)
  have pay': "ri_demand_assignment G T (ri_demand_restrict d J) ?w"
    using pay unfolding ri_demand_assignment_def ri_demand_restrict_def by (auto split: if_splits)
  have es: "?E \<subseteq> dom d" by blast
  have union: "J \<union> ?E = dom d" using sub by blast
  have comp: "ri_vmap_comp (ri_demand_subst ?E ?w) (ri_demand_subst J ?w) = ri_demand_subst (J \<union> ?E) ?w"
    by (rule ri_demand_subst_comp, rule ok, rule sub, rule es, rule pay')
  have r: "ri_proc_subst G (ri_demand_target G T d) G T (id \<circ> id)
    (ri_vmap_comp (ri_demand_subst ?E ?w) (ri_demand_subst J ?w)) P R"
    by (rule ri_proc_subst_comp, rule first[unfolded a], rule rest[unfolded ri_demand_full_remainder b])
  have r': "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (J \<union> ?E) ?w) P R"
    by (fact r[unfolded id_comp comp])
  show ?thesis by (fact r'[unfolded union])
qed

end
