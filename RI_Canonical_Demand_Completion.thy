theory RI_Canonical_Demand_Completion
  imports RI_Process_Residual_Alpha
begin

text \<open>The full discharge of a canonical demand is the actual
primitive V-Sync, not merely an equality of polynomial evaluations.
This establishes the V-In base case for demand completion; it does not
assert completion for an arbitrary LTS derivation.\<close>
lemma ri_canonical_full_aggregate:
  "ri_subst_expr (ri_demand_subst (dom (ri_canonical_demand k e z)) u) id
      (ri_aggregate k e (RI_X \<circ> z)) = ri_aggregate k e (u \<circ> z)"
proof -
  let ?s = "ri_demand_subst (dom (ri_canonical_demand k e z)) u"
  let ?v = "ri_aggregate k e (RI_X \<circ> z)"
  have comp: "ri_subst_expr ?s id ?v =
    ri_subst_expr (\<lambda>r. ri_subst_expr ?s id ((RI_X \<circ> z) r)) (of_int :: int \<Rightarrow> real) (ri_res_expr k e)"
    unfolding ri_aggregate_polynomial by (simp only: ri_subst_comp id_comp)
  have eq: "ri_subst_expr (\<lambda>r. ri_subst_expr ?s id ((RI_X \<circ> z) r)) (of_int :: int \<Rightarrow> real) (ri_res_expr k e) =
    ri_subst_expr (u \<circ> z) (of_int :: int \<Rightarrow> real) (ri_res_expr k e)"
  proof (rule ri_subst_expr_agree)
    fix r assume mem: "r \<in> ri_expr_vars (ri_res_expr k e)"
    have r: "r \<in> ri_resources k e" by (fact mem[unfolded ri_res_vars])
    have z: "z r \<in> dom (ri_canonical_demand k e z)" unfolding ri_canonical_demand_dom by (rule imageI, rule r)
    show "ri_subst_expr ?s id ((RI_X \<circ> z) r) = (u \<circ> z) r"
      unfolding comp_apply ri_subst_expr.simps ri_demand_subst_def by (simp only: z if_True)
  qed
  show ?thesis unfolding ri_aggregate_polynomial
    by (rule trans, rule comp[unfolded ri_aggregate_polynomial], rule eq)
qed

lemma ri_canonical_assignment_payload:
  assumes inj: "inj_on z (ri_resources k e)"
    and pay: "ri_demand_assignment G T (ri_canonical_demand k e z) u"
  shows "ri_payload_resources G T k e (u \<circ> z)"
proof (unfold ri_payload_resources_def, rule ballI)
  fix r assume r: "r \<in> ri_resources k e"
  have at: "ri_canonical_demand k e z (z r) = Some (ri_rho e r)"
    by (rule ri_canonical_demand_at, rule inj, rule r)
  show "\<exists>D. G (ri_rho e r) = Some (RIValueKind D) \<and> ri_value_adm T ((u \<circ> z) r) D"
    using pay at unfolding ri_demand_assignment_def comp_apply by blast
qed

lemma ri_canonical_full_receive:
  assumes ok: "ri_demand_ok G T (ri_canonical_demand k e z)"
    and first: "ri_proc_subst G (T(x := Some D)) G
       (ri_demand_target G T (ri_canonical_demand k e z)) id
       (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
    and full: "ri_proc_subst G (ri_demand_target G T (ri_canonical_demand k e z)) G T id
        (ri_demand_subst (dom (ri_canonical_demand k e z)) u) Q R"
  shows "ri_proc_subst G (T(x := Some D)) G T id
      (RI_X(x := ri_aggregate k e (u \<circ> z))) P R"
proof -
  let ?d = "ri_canonical_demand k e z"
  let ?s = "ri_demand_subst (dom ?d) u"
  let ?v = "ri_aggregate k e (RI_X \<circ> z)"
  let ?w = "ri_aggregate k e (u \<circ> z)"
  have graph0: "ri_proc_subst G (T(x := Some D)) G T (id \<circ> id)
      (ri_vmap_comp ?s (RI_X(x := ?v))) P R"
    by (rule ri_proc_subst_comp, rule first, rule full)
  have graph: "ri_proc_subst G (T(x := Some D)) G T id (ri_vmap_comp ?s (RI_X(x := ?v))) P R"
    by (fact graph0[unfolded id_comp])
  have dis: "dom ?d \<inter> dom T = {}" by (rule ok[unfolded ri_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have ag: "ri_maps_agree G (T(x := Some D)) id (ri_vmap_comp ?s (RI_X(x := ?v))) id (RI_X(x := ?w))"
  proof (unfold ri_maps_agree_def, rule conjI)
    show "\<forall>a\<in>dom G. id a = id a" by (rule ballI, rule refl)
    show "\<forall>y\<in>dom (T(x := Some D)). ri_vmap_comp ?s (RI_X(x := ?v)) y = (RI_X(x := ?w)) y"
    proof (rule ballI)
      fix y assume mem: "y \<in> dom (T(x := Some D))"
      show "ri_vmap_comp ?s (RI_X(x := ?v)) y = (RI_X(x := ?w)) y"
      proof (cases "y = x")
        case True
        show ?thesis unfolding True ri_vmap_comp_def fun_upd_same by (rule ri_canonical_full_aggregate)
      next
        case False
        have old: "y \<in> dom T" using mem False unfolding ri_scope_dom_update by simp
        have no: "y \<notin> dom ?d" using old dis by blast
        have lhs: "(RI_X(x := ?v)) y = RI_X y" using False by simp
        have rhs: "(RI_X(x := ?w)) y = RI_X y" using False by simp
        show ?thesis unfolding ri_vmap_comp_def lhs rhs ri_subst_expr.simps ri_demand_subst_def by (simp only: no if_False)
      qed
    qed
  qed
  show ?thesis by (rule ri_proc_subst_agree, rule graph, rule ag)
qed

lemma ri_canonical_demand_full_red:
  fixes G :: "'d::fs ri_nctx"
  assumes dim: "ri_input_dim G e D" and fresh: "x \<notin> dom T"
    and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> dom T = {}"
    and pay: "ri_demand_assignment G T (ri_canonical_demand k e z) u"
    and en: "ri_provider_enum k e rs"
    and first: "ri_proc_subst G (T(x := Some D)) G
        (ri_demand_target G T (ri_canonical_demand k e z)) id
        (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
    and full: "ri_proc_subst G (ri_demand_target G T (ri_canonical_demand k e z)) G T id
        (ri_demand_subst (dom (ri_canonical_demand k e z)) u) Q R"
  shows "ri_red k G T (RIPPar (ri_demand_providers (ri_canonical_demand k e z) u (map z rs)) (RIPVIn e x P)) R"
proof -
  have ok: "ri_demand_ok G T (ri_canonical_demand k e z)" by (rule ri_canonical_demand_ok, rule dim, rule inj, rule fr)
  have r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e (u \<circ> z))) P R"
    by (rule ri_canonical_full_receive, rule ok, rule first, rule full)
  have payload: "ri_payload_resources G T k e (u \<circ> z)" by (rule ri_canonical_assignment_payload, rule inj, rule pay)
  have sub: "set rs \<subseteq> ri_resources k e" using en unfolding ri_provider_enum_def by simp
  have prov: "ri_demand_providers (ri_canonical_demand k e z) u (map z rs) = (ri_provider_list e (u \<circ> z) rs :: 'd ri_proc)"
    by (rule ri_canonical_provider_exact, rule inj, rule sub)
  show ?thesis unfolding prov by (rule ri_red.Prim, rule ri_prim.VSync,
    rule en, rule payload, rule dim, rule fresh, rule r)
qed

lemma ri_canonical_full_fill_exists:
  fixes G :: "'d::fs ri_nctx"
  assumes dim: "ri_input_dim G e D" and fresh: "x \<notin> dom T"
    and inj: "inj_on z (ri_resources k e)" and fr: "z ` ri_resources k e \<inter> dom T = {}"
    and pay: "ri_demand_assignment G T (ri_canonical_demand k e z) u" and en: "ri_provider_enum k e rs"
    and first: "ri_proc_subst G (T(x := Some D)) G
        (ri_demand_target G T (ri_canonical_demand k e z)) id
        (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
  shows "\<exists>R. ri_proc_subst G (ri_demand_target G T (ri_canonical_demand k e z)) G T id
        (ri_demand_subst (dom (ri_canonical_demand k e z)) u) Q R \<and>
      ri_red k G T (RIPPar (ri_demand_providers (ri_canonical_demand k e z) u (map z rs)) (RIPVIn e x P)) R"
proof -
  let ?d = "ri_canonical_demand k e z"
  have ok: "ri_demand_ok G T ?d" by (rule ri_canonical_demand_ok, rule dim, rule inj, rule fr)
  have src: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_proc_subst_source, rule first)
  have dst: "ri_proc_wf G (ri_demand_target G T ?d) Q" by (rule ri_proc_subst_target, rule first)
  have fg: "finite (dom G)" by (rule ri_proc_wf_finite[THEN conjunct1], rule src)
  have fin: "finite (dom (T(x := Some D)))" by (rule ri_proc_wf_finite[THEN conjunct2], rule src)
  have ft: "finite (dom T)" using fin unfolding ri_scope_dom_update by simp
  have pay': "ri_demand_assignment G T (ri_demand_restrict ?d (dom ?d)) u"
    by (rule ri_demand_assignment_restrict, rule pay)
  have ex: "\<exists>R. ri_proc_subst G (ri_demand_target G T ?d) G
      (ri_demand_target G T (ri_demand_restrict ?d (dom ?d - dom ?d))) id (ri_demand_subst (dom ?d) u) Q R"
    by (rule ri_demand_fill_total, rule ok, rule ft, rule fg, rule subset_refl, rule pay', rule dst)
  have eq: "dom ?d - dom ?d = {}" by simp
  have ex': "\<exists>R. ri_proc_subst G (ri_demand_target G T ?d) G T id (ri_demand_subst (dom ?d) u) Q R"
    by (fact ex[unfolded eq ri_demand_target_empty])
  obtain R where full: "ri_proc_subst G (ri_demand_target G T ?d) G T id (ri_demand_subst (dom ?d) u) Q R"
    using ex' by (elim exE)
  have red: "ri_red k G T (RIPPar (ri_demand_providers ?d u (map z rs)) (RIPVIn e x P)) R"
    by (rule ri_canonical_demand_full_red, rule dim, rule fresh, rule inj, rule fr, rule pay, rule en, rule first, rule full)
  show ?thesis by (rule exI[where x=R], rule conjI, rule full, rule red)
qed

end
