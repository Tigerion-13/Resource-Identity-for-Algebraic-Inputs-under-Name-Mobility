theory RI_Demand_Composition
  imports RI_LTS_Introduction
begin

text \<open>Repeated discharge at the same original environment. Payloads
are admissible before any action binder is introduced. Thus discharge of
another index cannot capture or alter a payload already supplied.\<close>

lemma ri_demand_restrict_twice:
  "ri_demand_restrict (ri_demand_restrict d J) E = ri_demand_restrict d (J \<inter> E)"
  unfolding ri_demand_restrict_def by (rule ext) auto

lemma ri_demand_restrict_all:
  "ri_demand_restrict d (dom d) = d"
proof (rule ext)
  fix z
  show "ri_demand_restrict d (dom d) z = d z"
    unfolding ri_demand_restrict_def dom_def by (cases "d z") auto
qed

lemma ri_demand_target_empty [simp]:
  "ri_demand_target G T (ri_demand_restrict d {}) = T"
  unfolding ri_demand_target_def ri_demand_restrict_def by (rule ext) simp

lemma ri_demand_restrict_remainder:
  assumes sub: "J \<subseteq> dom d"
  shows "dom (ri_demand_restrict d (dom d - J)) = dom d - J"
  unfolding ri_demand_restrict_dom by blast

lemma ri_demand_remainder_twice:
  "ri_demand_restrict (ri_demand_restrict d (dom d - J))
     (dom (ri_demand_restrict d (dom d - J)) - E) =
   ri_demand_restrict d (dom d - (J \<union> E))"
proof -
  have dom_eq: "dom (ri_demand_restrict d (dom d - J)) = dom d - J"
    unfolding ri_demand_restrict_dom by blast
  have meet: "(dom d - J) \<inter> ((dom d - J) - E) = dom d - (J \<union> E)"
    by blast
  show ?thesis by (subst dom_eq, subst ri_demand_restrict_twice, subst meet, rule refl)
qed

lemma ri_demand_payload_untouched:
  assumes ok: "ri_demand_ok G T d" and sub: "E \<subseteq> dom d"
    and adm: "ri_value_adm T v D"
  shows "ri_subst_expr (ri_demand_subst E u) id v = v"
proof -
  have dis: "dom d \<inter> dom T = {}"
    by (rule ok[unfolded ri_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have vars: "ri_expr_vars v \<subseteq> dom T" by (rule ri_value_vars_declared, rule adm)
  have eq: "ri_subst_expr (ri_demand_subst E u) id v = ri_subst_expr RI_X id v"
  proof (rule ri_subst_expr_agree)
    fix x assume x: "x \<in> ri_expr_vars v"
    have no: "x \<notin> E" using x vars sub dis by blast
    show "ri_demand_subst E u x = RI_X x" unfolding ri_demand_subst_def by (simp only: no if_False)
  qed
  show ?thesis by (rule trans, rule eq, rule ri_value_subst_identity)
qed

lemma ri_demand_subst_comp:
  assumes ok: "ri_demand_ok G T d" and j: "J \<subseteq> dom d" and e: "E \<subseteq> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d J) u"
  shows "ri_vmap_comp (ri_demand_subst E u) (ri_demand_subst J u) = ri_demand_subst (J \<union> E) u"
proof (rule ext)
  fix x
  show "ri_vmap_comp (ri_demand_subst E u) (ri_demand_subst J u) x = ri_demand_subst (J \<union> E) u x"
  proof (cases "x \<in> J")
    case True
    have mem: "x \<in> dom d" by (rule subsetD, rule j, rule True)
    obtain a where at: "d x = Some a" using mem unfolding dom_def by blast
    have sel: "ri_demand_restrict d J x = Some a" by (rule trans, rule ri_demand_restrict_at, rule True, rule at)
    obtain D where adm: "ri_value_adm T (u x) D"
      using pay sel unfolding ri_demand_assignment_def by blast
    have eq: "ri_subst_expr (ri_demand_subst E u) id (u x) = u x"
      by (rule ri_demand_payload_untouched, rule ok, rule e, rule adm)
    have left: "ri_demand_subst J u x = u x" unfolding ri_demand_subst_def by (simp only: True if_True)
    have right: "ri_demand_subst (J \<union> E) u x = u x" unfolding ri_demand_subst_def using True by simp
    show ?thesis unfolding ri_vmap_comp_def left right by (rule eq)
  next
    case False
    show ?thesis unfolding ri_vmap_comp_def ri_demand_subst_def using False by (cases "x \<in> E") simp_all
  qed
qed

lemma ri_demand_fill_graph_comp:
  assumes ok: "ri_demand_ok G T d" and j: "J \<subseteq> dom d" and e: "E \<subseteq> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d J) u"
    and first: "ri_proc_subst G (ri_demand_target G T d) G
       (ri_demand_target G T (ri_demand_restrict d (dom d - J))) id (ri_demand_subst J u) P Q"
    and second: "ri_proc_subst G (ri_demand_target G T (ri_demand_restrict d (dom d - J))) G
       (ri_demand_target G T (ri_demand_restrict d (dom d - (J \<union> E)))) id (ri_demand_subst E u) Q R"
  shows "ri_proc_subst G (ri_demand_target G T d) G
       (ri_demand_target G T (ri_demand_restrict d (dom d - (J \<union> E)))) id (ri_demand_subst (J \<union> E) u) P R"
proof -
  have comp: "ri_proc_subst G (ri_demand_target G T d) G
       (ri_demand_target G T (ri_demand_restrict d (dom d - (J \<union> E)))) (id \<circ> id)
       (ri_vmap_comp (ri_demand_subst E u) (ri_demand_subst J u)) P R"
    by (rule ri_proc_subst_comp, rule first, rule second)
  have eq: "ri_vmap_comp (ri_demand_subst E u) (ri_demand_subst J u) = ri_demand_subst (J \<union> E) u"
    by (rule ri_demand_subst_comp, rule ok, rule j, rule e, rule pay)
  show ?thesis by (fact comp[unfolded id_comp eq])
qed

text \<open>The second graph can be the actual graph from a second
V-Fill, whose context is indexed by the current remainder. No new
substitution witness is chosen.\<close>
lemma ri_demand_fill_nested_graph:
  assumes ok: "ri_demand_ok G T d" and j: "J \<subseteq> dom d"
    and e: "E \<subseteq> dom (ri_demand_restrict d (dom d - J))"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d J) u"
    and first: "ri_proc_subst G (ri_demand_target G T d) G
       (ri_demand_target G T (ri_demand_restrict d (dom d - J))) id (ri_demand_subst J u) P Q"
    and second: "ri_proc_subst G (ri_demand_target G T (ri_demand_restrict d (dom d - J))) G
       (ri_demand_target G T (ri_demand_restrict (ri_demand_restrict d (dom d - J))
          (dom (ri_demand_restrict d (dom d - J)) - E))) id (ri_demand_subst E u) Q R"
  shows "ri_proc_subst G (ri_demand_target G T d) G
       (ri_demand_target G T (ri_demand_restrict d (dom d - (J \<union> E)))) id (ri_demand_subst (J \<union> E) u) P R"
proof -
  have es: "E \<subseteq> dom d" using e unfolding ri_demand_restrict_dom by blast
  have eq: "ri_demand_restrict (ri_demand_restrict d (dom d - J))
          (dom (ri_demand_restrict d (dom d - J)) - E) = ri_demand_restrict d (dom d - (J \<union> E))"
    by (rule ri_demand_remainder_twice)
  show ?thesis by (rule ri_demand_fill_graph_comp, rule ok, rule j, rule es, rule pay, rule first, rule second[unfolded eq])
qed

end
