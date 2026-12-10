theory RI_Demand_Completion
  imports RI_Process_Residual_Alpha
begin

section \<open>Canonical Demand Completion\<close>

(* Source theory: RI_Canonical_Demand_Completion (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Demand Full Graph\<close>

(* Source theory: RI_Demand_Full_Graph (v1.1.0). Original body follows. *)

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


section \<open>Demand Completion Context\<close>

(* Source theory: RI_Demand_Completion_Context (v1.1.0). Original body follows. *)

text \<open>Completion is a proof predicate, not a transition rule. It requires
  one original reduction and the actual full substitution graph for each
  indexed assignment and each enumeration. The graph result is unique on
  the existing nominal process quotient.\<close>
definition ri_demand_completion :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_demand \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_demand_completion k G T P d Q \<longleftrightarrow>
    (\<forall>u zs. ri_demand_assignment G T d u \<longrightarrow> distinct zs \<longrightarrow> set zs = dom d \<longrightarrow>
      (\<exists>R. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q R \<and>
      ri_red k G T (RIPPar (ri_demand_providers d u zs) P) R))"

lemma ri_demand_completion_at:
  assumes c: "ri_demand_completion k G T P d Q" and p: "ri_demand_assignment G T d u"
    and dz: "distinct zs" and sz: "set zs = dom d"
  shows "\<exists>R. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q R \<and>
      ri_red k G T (RIPPar (ri_demand_providers d u zs) P) R"
  using c p dz sz unfolding ri_demand_completion_def by blast

lemma ri_demand_completion_vin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dim: "ri_input_dim G e D" and x: "x \<notin> dom T" and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and graph: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
  shows "ri_demand_completion k G T (RIPVIn e x P) (ri_canonical_demand k e z) Q"
proof (unfold ri_demand_completion_def, intro allI impI)
  let ?d = "ri_canonical_demand k e z"
  fix u zs assume pay: "ri_demand_assignment G T ?d u" and dz: "distinct zs" and sz: "set zs = dom ?d"
  have fresh: "z ` ri_resources k e \<inter> dom T = {}" using fr by blast
  have ok: "ri_demand_ok G T ?d" by (rule ri_canonical_demand_ok, rule dim, rule inj, rule fresh)
  have wf: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_proc_subst_source, rule graph)
  have fg: "finite (dom G)" by (rule ri_proc_wf_finite[THEN conjunct1], rule wf)
  have ft0: "finite (dom (T(x := Some D)))" by (rule ri_proc_wf_finite[THEN conjunct2], rule wf)
  have ft: "finite (dom T)" using ft0 unfolding ri_scope_dom_update by simp
  obtain rs where en: "ri_provider_enum k e rs" using ri_provider_enum_exists[where k=k and e=e] by blast
  have dr: "distinct rs" and sr: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by blast+
  have dm: "distinct (map z rs)" using dr inj unfolding sr[symmetric] by (simp add: distinct_map)
  have sm: "set (map z rs) = dom ?d" by (simp only: set_map sr ri_canonical_demand_dom)
  obtain R where full: "ri_proc_subst G (ri_demand_target G T ?d) G T id (ri_demand_subst (dom ?d) u) Q R"
    and red: "ri_red k G T (RIPPar (ri_demand_providers ?d u (map z rs)) (RIPVIn e x P)) R"
    using ri_canonical_full_fill_exists[OF dim x inj fresh pay en graph] by (elim exE conjE)
  have sets: "set zs = set (map z rs)" by (rule trans, rule sz, rule sym, rule sm)
  have sub: "set zs \<subseteq> dom ?d" unfolding sz by (rule subset_refl)
  have sc: "ri_sc G T (ri_demand_providers ?d u zs) (ri_demand_providers ?d u (map z rs))"
    by (rule ri_demand_providers_order, rule fg, rule ft, rule pay, rule dz, rule dm, rule sets, rule sub)
  have src: "ri_proc_wf G T (RIPVIn e x P)" by (rule ri_proc_wf.WFVIn, rule fg, rule ft, rule dim, rule x, rule wf)
  have sc': "ri_sc G T (RIPPar (ri_demand_providers ?d u zs) (RIPVIn e x P)) (RIPPar (ri_demand_providers ?d u (map z rs)) (RIPVIn e x P))"
    by (rule ri_sc_par_left, rule sc, rule src)
  have r: "ri_red k G T (RIPPar (ri_demand_providers ?d u zs) (RIPVIn e x P)) R"
    by (rule ri_red.RedCong, rule sc', rule red, rule ri_sc.SCRef, rule ri_red_subject, rule red)
  show "\<exists>R. ri_proc_subst G (ri_demand_target G T ?d) G T id (ri_demand_subst (dom ?d) u) Q R \<and>
      ri_red k G T (RIPPar (ri_demand_providers ?d u zs) (RIPVIn e x P)) R"
    by (rule exI[where x=R], rule conjI, rule full, rule r)
qed

lemma ri_completion_wf_par_components:
  assumes wf: "ri_proc_wf G T (RIPPar P Q)"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
proof -
  have i: "ri_proc_subst G T G T id RI_X (RIPPar P Q) (RIPPar P Q)"
    by (rule ri_proc_subst_identity, rule wf)
  obtain A B where shape: "RIPPar P Q = RIPPar A B"
    and l: "ri_proc_subst G T G T id RI_X P A"
    and r: "ri_proc_subst G T G T id RI_X Q B" using i by (elim ri_subst_par_inv)
  show ?thesis by (rule conjI, rule ri_proc_subst_source, rule l, rule ri_proc_subst_source, rule r)
qed

lemma ri_demand_completion_par:
  assumes c: "ri_demand_completion k G T P d A" and ok: "ri_demand_ok G T d"
    and q: "ri_proc_wf G T Q"
  shows "ri_demand_completion k G T (RIPPar P Q) d (RIPPar A Q)"
proof (unfold ri_demand_completion_def, intro allI impI)
  fix u zs assume pay: "ri_demand_assignment G T d u" and dz: "distinct zs" and sz: "set zs = dom d"
  let ?V = "ri_demand_providers d u zs"
  obtain R where g: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    and r: "ri_red k G T (RIPPar ?V P) R" using ri_demand_completion_at[OF c pay dz sz] by (elim exE conjE)
  note fin = ri_proc_wf_finite[OF q]
  have v: "ri_proc_wf G T ?V" by (rule ri_demand_providers_wf, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule pay, unfold sz, rule subset_refl)
  have p: "ri_proc_wf G T P" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_red_source, rule r)
  have sc: "ri_sc G T (RIPPar ?V (RIPPar P Q)) (RIPPar (RIPPar ?V P) Q)"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, rule v, rule p, rule q)
  have rr: "ri_red k G T (RIPPar (RIPPar ?V P) Q) (RIPPar R Q)" by (rule ri_red.ActLeft, rule r, rule q)
  have red: "ri_red k G T (RIPPar ?V (RIPPar P Q)) (RIPPar R Q)"
    by (rule ri_red.RedCong, rule sc, rule rr, rule ri_sc.SCRef, rule ri_red_subject, rule rr)
  have graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar A Q) (RIPPar R Q)"
    by (rule ri_demand_full_par, rule g, rule ok, rule pay, rule q)
  show "\<exists>S. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar A Q) S \<and>
    ri_red k G T (RIPPar ?V (RIPPar P Q)) S" by (rule exI[where x="RIPPar R Q"], rule conjI, rule graph, rule red)
qed

lemma ri_demand_completion_cong:
  assumes c: "ri_demand_completion k G T P0 d Q0" and ok: "ri_demand_ok G T d"
    and pre: "ri_sc G T P P0" and post: "ri_sc G (ri_demand_target G T d) Q0 Q"
  shows "ri_demand_completion k G T P d Q"
proof (unfold ri_demand_completion_def, intro allI impI)
  fix u zs assume pay: "ri_demand_assignment G T d u" and dz: "distinct zs" and sz: "set zs = dom d"
  let ?V = "ri_demand_providers d u zs"
  obtain R where g: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q0 R"
    and r: "ri_red k G T (RIPPar ?V P0) R" using ri_demand_completion_at[OF c pay dz sz] by (elim exE conjE)
  note fin = ri_sc_finite[OF pre]
  have ex: "\<exists>S. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q S"
    by (rule ri_demand_full_total, rule ok, rule pay, rule ri_sc_target, rule post, rule fin[THEN conjunct2])
  obtain S where h: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q S" using ex by blast
  have v: "ri_proc_wf G T ?V" by (rule ri_demand_providers_wf, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule pay, unfold sz, rule subset_refl)
  have sc: "ri_sc G T (RIPPar ?V P) (RIPPar ?V P0)" by (rule ri_sc_par_right, rule v, rule pre)
  have sc': "ri_sc G T R S" by (rule ri_sc_subst, rule post, rule g, rule h)
  have red: "ri_red k G T (RIPPar ?V P) S" by (rule ri_red.RedCong, rule sc, rule r, rule sc')
  show "\<exists>S. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q S \<and>
    ri_red k G T (RIPPar ?V P) S" by (rule exI[where x=S], rule conjI, rule h, rule red)
qed

lemma ri_demand_target_fresh_name:
  assumes no: "n \<notin> ri_demand_subjects d"
  shows "ri_demand_target (G(n := Some K)) T d = ri_demand_target G T d"
proof (rule ext)
  fix x
  show "ri_demand_target (G(n := Some K)) T d x = ri_demand_target G T d x"
  proof (cases "d x")
    case None show ?thesis by (simp only: ri_demand_target_def None option.case)
  next
    case (Some a)
    have ne: "a \<noteq> n" using no Some unfolding ri_demand_subjects_def by blast
    have at: "(G(n := Some K)) a = G a" using ne by simp
    show ?thesis by (simp only: ri_demand_target_def Some option.case ri_value_dim_at_def at)
  qed
qed

lemma ri_demand_assignment_name_extend:
  assumes pay: "ri_demand_assignment G T d u" and fr: "n \<notin> dom G"
  shows "ri_demand_assignment (G(n := Some K)) T d u"
proof (unfold ri_demand_assignment_def, intro allI impI)
  fix x a assume at: "d x = Some a"
  obtain D where dec: "G a = Some (RIValueKind D)" and adm: "ri_value_adm T (u x) D"
    using pay at unfolding ri_demand_assignment_def by blast
  have dec': "(G(n := Some K)) a = Some (RIValueKind D)"
    by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, rule fr, rule dec)
  show "\<exists>D. (G(n := Some K)) a = Some (RIValueKind D) \<and> ri_value_adm T (u x) D"
    by (rule exI[where x=D], rule conjI, rule dec', rule adm)
qed

lemma ri_demand_completion_res:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes c: "ri_demand_completion k (G(n := Some K)) T P d A" and ok: "ri_demand_ok G T d"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and no: "n \<notin> ri_demand_subjects d"
  shows "ri_demand_completion k G T (RIPNew n K P) d (RIPNew n K A)"
proof (unfold ri_demand_completion_def, intro allI impI)
  fix u zs assume pay: "ri_demand_assignment G T d u" and dz: "distinct zs" and sz: "set zs = dom d"
  let ?H = "G(n := Some K)"
  let ?V = "(ri_demand_providers d u zs :: 'd ri_proc)"
  let ?s = "ri_demand_subst (dom d) u"
  have pay': "ri_demand_assignment ?H T d u" by (rule ri_demand_assignment_name_extend, rule pay, rule fr)
  obtain R where g: "ri_proc_subst ?H (ri_demand_target ?H T d) ?H T id ?s A R"
    and r: "ri_red k ?H T (RIPPar ?V P) R" using ri_demand_completion_at[OF c pay' dz sz] by (elim exE conjE)
  have teq: "ri_demand_target ?H T d = ri_demand_target G T d" by (rule ri_demand_target_fresh_name, rule no)
  have g': "ri_proc_subst ?H (ri_demand_target G T d) ?H T id ?s A R" by (fact g[unfolded teq])
  have ideq: "(id(n := n) :: ri_name \<Rightarrow> ri_name) = id" by (rule ext, simp add: fun_upd_apply)
  have pair: "ri_subst_pair G (ri_demand_target G T d) G T id ?s" by (rule ri_demand_full_pair, rule ok, rule fg, rule ft, rule pay)
  have graph: "ri_proc_subst G (ri_demand_target G T d) G T id ?s (RIPNew n K A) (RIPNew n K R)"
    by (rule ri_proc_subst.PSNew, rule pair, rule fr, rule fr, unfold ideq, rule g')
  have fh: "finite (dom ?H)" by (rule ri_ctx_update_finite, rule fg)
  have v: "ri_proc_wf G T ?V" by (rule ri_demand_providers_wf, rule fg, rule ft, rule pay, unfold sz, rule subset_refl)
  have vb: "ri_proc_wf ?H T ?V" by (rule ri_demand_providers_wf, rule fh, rule ft, rule pay', unfold sz, rule subset_refl)
  have names: "ri_proc_names ?V \<subseteq> dom G" by (rule ri_proc_wf_names[OF v])
  have unused: "n \<notin> ri_proc_names ?V" using names fr by blast
  have p: "ri_proc_wf ?H T P" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_red_source, rule r)
  have sc: "ri_sc G T (RIPNew n K (RIPPar ?V P)) (RIPPar ?V (RIPNew n K P))"
    by (rule ri_sc_extrusion, rule fr, rule unused, rule vb, rule p)
  have rr: "ri_red k G T (RIPNew n K (RIPPar ?V P)) (RIPNew n K R)"
    by (rule ri_red.ActNew, rule fg, rule ft, rule fr, rule r)
  have red: "ri_red k G T (RIPPar ?V (RIPNew n K P)) (RIPNew n K R)"
    by (rule ri_red.RedCong, rule ri_sc.SCSym, rule sc, rule rr, rule ri_sc.SCRef, rule ri_red_subject, rule rr)
  show "\<exists>S. ri_proc_subst G (ri_demand_target G T d) G T id ?s (RIPNew n K A) S \<and>
    ri_red k G T (RIPPar ?V (RIPNew n K P)) S" by (rule exI[where x="RIPNew n K R"], rule conjI, rule graph, rule red)
qed


section \<open>Demand Completion Fill\<close>

(* Source theory: RI_Demand_Completion_Fill (v1.1.0). Original body follows. *)

text \<open>The V-Fill case uses the actual SC decomposition and the
  actual partial substitution from the last rule. The merged assignment
  is indexed by binders, not subjects or output equality.\<close>
lemma ri_completion_provider_rearrange:
  assumes p: "ri_proc_wf G T P" and v: "ri_proc_wf G T V"
    and j: "ri_proc_wf G T J" and q: "ri_proc_wf G T Q'"
    and sc: "ri_sc G T Q (RIPPar J Q')"
    and split: "ri_sc G T A (RIPPar J V)"
  shows "ri_sc G T (RIPPar V (RIPPar P Q)) (RIPPar (RIPPar A P) Q')"
proof -
  note fin = ri_proc_wf_finite[OF p]
  note par = ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2]]
  have a: "ri_proc_wf G T A" by (rule ri_sc_source, rule split)
  have pq: "ri_proc_wf G T (RIPPar P Q')" by (rule par, rule p, rule q)
  have s1: "ri_sc G T (RIPPar V (RIPPar P Q)) (RIPPar V (RIPPar P (RIPPar J Q')))"
    by (rule ri_sc_par_right, rule v, rule ri_sc_par_right, rule p, rule sc)
  have s2: "ri_sc G T (RIPPar V (RIPPar P (RIPPar J Q'))) (RIPPar V (RIPPar J (RIPPar P Q')))"
    by (rule ri_sc_par_right, rule v, rule ri_sc_par_swap_heads, rule p, rule j, rule q)
  have s3: "ri_sc G T (RIPPar V (RIPPar J (RIPPar P Q'))) (RIPPar (RIPPar V J) (RIPPar P Q'))"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, rule v, rule j, rule pq)
  have s4: "ri_sc G T (RIPPar (RIPPar V J) (RIPPar P Q')) (RIPPar (RIPPar J V) (RIPPar P Q'))"
    by (rule ri_sc_par_left, rule ri_sc_par_comm_wf, rule v, rule j, rule pq)
  have s5: "ri_sc G T (RIPPar (RIPPar J V) (RIPPar P Q')) (RIPPar A (RIPPar P Q'))"
    by (rule ri_sc_par_left, rule ri_sc.SCSym, rule split, rule pq)
  have s6: "ri_sc G T (RIPPar A (RIPPar P Q')) (RIPPar (RIPPar A P) Q')"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, rule a, rule p, rule q)
  show ?thesis by (rule ri_sc.SCTrans, rule s1, rule ri_sc.SCTrans, rule s2,
    rule ri_sc.SCTrans, rule s3, rule ri_sc.SCTrans, rule s4, rule ri_sc.SCTrans, rule s5, rule s6)
qed

lemma ri_completion_filter_selected:
  assumes sub: "set xs \<subseteq> J"
  shows "filter (\<lambda>x. x \<notin> J) xs = []"
  using sub by (induction xs) auto

lemma ri_completion_filter_remaining:
  assumes dis: "set xs \<inter> J = {}"
  shows "filter (\<lambda>x. x \<notin> J) xs = xs"
  using dis by (induction xs) auto

lemma ri_demand_completion_fill:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes c: "ri_demand_completion k G T P d A" and ok: "ri_demand_ok G T d"
    and p: "ri_proc_wf G T P" and dj: "distinct js" and sub: "set js \<subseteq> dom d"
    and pay0: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and first: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) A B"
  shows "ri_demand_completion k G T (RIPPar P Q) (ri_demand_restrict d (dom d - set js)) (RIPPar B Q')"
proof (unfold ri_demand_completion_def, intro allI impI)
  let ?J = "set js"
  let ?e = "ri_demand_restrict d (dom d - ?J)"
  let ?j = "ri_demand_restrict d ?J"
  fix v zs assume pay: "ri_demand_assignment G T ?e v" and dz: "distinct zs" and sz: "set zs = dom ?e"
  let ?w = "\<lambda>x. if x \<in> ?J then u x else v x"
  let ?V = "ri_demand_providers ?e v zs"
  let ?F = "ri_demand_providers ?j u js"
  let ?All = "ri_demand_providers d ?w (js @ zs)"
  note fin = ri_proc_wf_finite[OF p]
  have fg: "finite (dom G)" by (rule fin[THEN conjunct1])
  have ft: "finite (dom T)" by (rule fin[THEN conjunct2])
  have sz': "set zs = dom d - ?J" by (fact sz[unfolded ri_demand_full_remainder])
  have dis: "set zs \<inter> ?J = {}" unfolding sz' by blast
  have da: "distinct (js @ zs)" using dj dz dis by auto
  have sa: "set (js @ zs) = dom d" using sub by (simp only: set_append sz', blast)
  have merged: "ri_demand_assignment G T d ?w" by (rule ri_demand_full_restrict_merge, rule sub, rule pay0, rule pay)
  obtain R where g: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) ?w) A R"
    and r: "ri_red k G T (RIPPar ?All P) R"
    using ri_demand_completion_at[OF c merged da sa] by (elim exE conjE)
  have eok: "ri_demand_ok G T ?e" by (rule ri_demand_ok_restrict, rule ok)
  have bw: "ri_proc_wf G (ri_demand_target G T ?e) B" by (rule ri_proc_subst_target, rule first)
  obtain S where h: "ri_proc_subst G (ri_demand_target G T ?e) G T id (ri_demand_subst (dom ?e) v) B S"
    using ri_demand_full_total[OF eok pay bw ft] by (elim exE)
  have graph0: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) ?w) A S"
    by (rule ri_demand_full_merge_graph, rule ok, rule sub, rule pay0, rule first, rule h)
  have eq: "S = R" by (rule ri_proc_subst_unique, rule graph0, rule g)
  have h': "ri_proc_subst G (ri_demand_target G T ?e) G T id (ri_demand_subst (dom ?e) v) B R" by (fact h[unfolded eq])
  have qpair: "ri_proc_wf G T ?F \<and> ri_proc_wf G T Q'"
    by (rule ri_completion_wf_par_components, rule ri_sc_target, rule sc)
  have q: "ri_proc_wf G T Q'" by (rule qpair[THEN conjunct2])
  have f: "ri_proc_wf G T ?F" by (rule qpair[THEN conjunct1])
  have vw: "ri_proc_wf G T ?V" by (rule ri_demand_providers_wf, rule fg, rule ft, rule pay, unfold sz, rule subset_refl)
  have filj: "filter (\<lambda>x. x \<notin> ?J) js = []" by (rule ri_completion_filter_selected, rule subset_refl)
  have filz: "filter (\<lambda>x. x \<notin> ?J) zs = zs" by (rule ri_completion_filter_remaining, rule dis)
  have rem: "zs = filter (\<lambda>x. x \<notin> ?J) (js @ zs)" by (simp only: filter_append filj filz append_Nil)
  have part: "ri_sc G T ?All (RIPPar (ri_demand_providers ?j ?w js) (ri_demand_providers ?e ?w zs))"
    by (rule ri_demand_providers_partition(1), rule fg, rule ft, rule merged, rule da, rule sa, rule dj, rule sub, rule rem)
  have jeq: "(ri_demand_providers ?j ?w js :: 'd ri_proc) = ?F" by (rule ri_demand_providers_on_agree, simp)
  have veq: "(ri_demand_providers ?e ?w zs :: 'd ri_proc) = ?V"
  proof (rule ri_demand_providers_on_agree)
    fix x assume x: "x \<in> set zs"
    have no: "x \<notin> ?J" using x dis by blast
    show "?w x = v x" by (simp only: no if_False)
  qed
  have split: "ri_sc G T ?All (RIPPar ?F ?V)" by (fact part[unfolded jeq veq])
  have pre: "ri_sc G T (RIPPar ?V (RIPPar P Q)) (RIPPar (RIPPar ?All P) Q')"
    by (rule ri_completion_provider_rearrange, rule p, rule vw, rule f, rule q, rule sc, rule split)
  have rr: "ri_red k G T (RIPPar (RIPPar ?All P) Q') (RIPPar R Q')" by (rule ri_red.ActLeft, rule r, rule q)
  have red: "ri_red k G T (RIPPar ?V (RIPPar P Q)) (RIPPar R Q')"
    by (rule ri_red.RedCong, rule pre, rule rr, rule ri_sc.SCRef, rule ri_red_subject, rule rr)
  have full: "ri_proc_subst G (ri_demand_target G T ?e) G T id (ri_demand_subst (dom ?e) v) (RIPPar B Q') (RIPPar R Q')"
    by (rule ri_demand_full_par, rule h', rule eok, rule pay, rule q)
  show "\<exists>S. ri_proc_subst G (ri_demand_target G T ?e) G T id (ri_demand_subst (dom ?e) v) (RIPPar B Q') S \<and>
    ri_red k G T (RIPPar ?V (RIPPar P Q)) S" by (rule exI[where x="RIPPar R Q'"], rule conjI, rule full, rule red)
qed


section \<open>Demand Completion\<close>

(* Source theory: RI_Demand_Completion (v1.1.0). Original body follows. *)

lemma ri_lts_ok_demand_ok:
  assumes form: "ri_lts_ok G T P (RIADemand d) Q"
  shows "ri_demand_ok G T d"
proof -
  have label: "ri_action_wf G T (RIADemand d)"
    by (rule ri_lts_ok_label, rule form)
  show ?thesis by (rule label[unfolded ri_action_wf.simps, THEN conjunct1])
qed

lemma ri_lts_demand_ok:
  "ri_lts k G T P (RIADemand d) Q \<Longrightarrow> ri_demand_ok G T d"
  by (rule ri_lts_ok_demand_ok, rule ri_lts_formation, assumption)

lemma ri_completion_proper_subset:
  "A \<subset> B \<Longrightarrow> A \<subseteq> B"
  by blast

text \<open>General completion by induction on the actual raw LTS
  derivation. The five non-demand terminal rules are eliminated by
  constructor disjointness; all five possible demand-producing rules
  are handled by the preceding lemmas. No new operational rule.\<close>
lemma ri_lts_demand_completion_aux:
  assumes step: "ri_lts k G T P l Q" and eq: "l = RIADemand d"
  shows "ri_demand_completion k G T P d Q"
  using step eq
proof (induction arbitrary: d rule: ri_lts.induct)
  case LNIn then show ?case by simp
next
  case LVIn
  note c = ri_demand_completion_vin[OF LVIn.hyps(1,2,3,4,5)]
  note deq = LVIn.prems[unfolded ri_action.inject]
  show ?case by (rule c[unfolded deq])
next
  case LVOut then show ?case by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  note st = LPar.hyps(1)[unfolded LPar.prems]
  show ?case by (rule ri_demand_completion_par, rule LPar.IH, rule LPar.prems,
      rule ri_lts_demand_ok, rule st, rule LPar.hyps(2))
next
  case LRes
  note form = LRes.hyps(6)[unfolded LRes.prems]
  note no = LRes.hyps(5)[unfolded LRes.prems ri_action_names.simps]
  show ?case by (rule ri_demand_completion_res, rule LRes.IH, rule LRes.prems,
      rule ri_lts_ok_demand_ok, rule form, rule LRes.hyps(1), rule LRes.hyps(2), rule LRes.hyps(3), rule no)
next
  case LOpen then show ?case by simp
next
  case LCong
  note st = LCong.hyps(2)[unfolded LCong.prems]
  note post = LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps]
  show ?case by (rule ri_demand_completion_cong, rule LCong.IH, rule LCong.prems,
      rule ri_lts_demand_ok, rule st, rule LCong.hyps(1), rule post)
next
  case LTau then show ?case by simp
next
  case LVFill
  note ih = LVFill.IH[OF refl]
  note ok = ri_lts_demand_ok[OF LVFill.hyps(1)]
  note src = ri_lts_source[OF LVFill.hyps(1)]
  note sub = ri_completion_proper_subset[OF LVFill.hyps(4)]
  note c = ri_demand_completion_fill[OF ih ok src LVFill.hyps(2) sub LVFill.hyps(5,6,7)]
  note deq = LVFill.prems[unfolded ri_action.inject]
  show ?case by (rule c[unfolded deq])
qed

lemma ri_lts_demand_completion:
  assumes step: "ri_lts k G T P (RIADemand d) Q"
  shows "ri_demand_completion k G T P d Q"
  by (rule ri_lts_demand_completion_aux, rule step, rule refl)

text \<open>Public theorem with no auxiliary completion predicate in
  its statement: every indexed realization gives one original reduction
  to the full instantiation of the actual derivative.\<close>
theorem ri_lts_demand_full_exists:
  assumes step: "ri_lts k G T P (RIADemand d) Q"
    and pay: "ri_demand_assignment G T d u" and dz: "distinct zs" and sz: "set zs = dom d"
  shows "\<exists>R. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q R \<and>
      ri_red k G T (RIPPar (ri_demand_providers d u zs) P) R"
  by (rule ri_demand_completion_at, rule ri_lts_demand_completion, rule step, rule pay, rule dz, rule sz)

text \<open>No choice of full graph can change the conclusion. This
  version is the interface for consumers holding an actual graph.\<close>
theorem ri_lts_demand_full_red:
  assumes step: "ri_lts k G T P (RIADemand d) Q"
    and pay: "ri_demand_assignment G T d u" and dz: "distinct zs" and sz: "set zs = dom d"
    and full: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q R"
  shows "ri_red k G T (RIPPar (ri_demand_providers d u zs) P) R"
proof -
  obtain S where g: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q S"
    and r: "ri_red k G T (RIPPar (ri_demand_providers d u zs) P) S"
    using ri_lts_demand_full_exists[OF step pay dz sz] by (elim exE conjE)
  have eq: "S = R" by (rule ri_proc_subst_unique, rule g, rule full)
  show ?thesis by (fact r[unfolded eq])
qed

end
