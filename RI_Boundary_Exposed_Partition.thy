theory RI_Boundary_Exposed_Partition
  imports RI_Boundary_Leaf
begin

lemma ri_boundary_lts_cong:
  assumes step: "ri_lts k G T P l A" and pre: "ri_sc G T S P"
    and post: "ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) A B"
  shows "ri_lts k G T S l B"
proof -
  have form: "ri_lts_ok G T S l B" unfolding ri_lts_ok_def
    by (rule conjI, rule ri_sc_source, rule pre, rule conjI, rule ri_lts_label, rule step,
        rule ri_sc_target, rule post)
  show ?thesis by (rule ri_lts.LCong, rule pre, rule step, rule post, rule form)
qed

lemma ri_boundary_vin_passive:
  assumes step: "ri_lts k G T P (RIADemand d) A"
    and pay: "ri_demand_assignment G T d u"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    and sc: "ri_sc G T Q Q'"
  shows "ri_lts k G T (RIPPar P Q) (RIADemand d) (RIPPar A Q')"
    and "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar A Q') (RIPPar R Q')"
proof -
  have p: "ri_proc_wf G T P" by (rule ri_lts_source, rule step)
  have q: "ri_proc_wf G T Q'" by (rule ri_sc_target, rule sc)
  have l: "ri_lts k G T (RIPPar P Q') (RIADemand d) (RIPPar A Q')"
    by (rule ri_lts_par_intro, rule step, rule q)
  have pre: "ri_sc G T (RIPPar P Q) (RIPPar P Q')" by (rule ri_sc_par_right, rule p, rule sc)
  have post: "ri_sc G (ri_demand_target G T d) (RIPPar A Q') (RIPPar A Q')"
    by (rule ri_sc.SCRef, rule ri_lts_subject[OF l, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  show "ri_lts k G T (RIPPar P Q) (RIADemand d) (RIPPar A Q')"
    by (rule ri_boundary_lts_cong, rule l, rule pre, unfold ri_action_nctx.simps ri_action_vctx.simps, rule post)
  show "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar A Q') (RIPPar R Q')"
    by (rule ri_demand_full_par, rule graph, rule ri_lts_demand_ok, rule step, rule pay, rule q)
qed

text \<open>Local decomposition for every nonempty external part of an
  exposed primitive, including an empty internal part. The resource
  enumeration rs and actual receive graph come from the fixed leaf.
  The displayed internal enumeration is a subset of its resources.
  No condition equates provider process terms to identify indices.\<close>
theorem ri_boundary_exposed_vsync:
  fixes G :: "'d::fs ri_nctx"
  assumes en: "ri_provider_enum k e rs"
    and pay: "ri_payload_resources G T k e v"
    and dim: "ri_input_dim G e D" and fresh: "x \<notin> dom T"
    and recv: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e v)) P R"
    and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and di: "distinct is" and proper: "set is \<subset> ri_resources k e"
    and sc: "ri_sc G T Q (RIPPar (ri_provider_list e v is) Q')"
    and d_def: "d = ri_canonical_demand k e z"
    and u_def: "u = v \<circ> inv_into (ri_resources k e) z"
    and b_def: "b = ri_demand_restrict d (dom d - set (map z is))"
    and es_def: "es = filter (\<lambda>r. r \<notin> set is) rs"
  shows "\<exists>B. ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) B \<and>
      ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) B (RIPPar R Q') \<and>
      distinct (map z es) \<and> set (map z es) = dom b \<and>
      ri_demand_providers b u (map z es) = (ri_provider_list e v es :: 'd ri_proc)"
proof -
  let ?A = "ri_resources k e"
  let ?js = "map z is"
  have dr: "distinct rs" and sr: "set rs = ?A" using en unfolding ri_provider_enum_def by auto
  have sub: "set is \<subseteq> ?A" by (rule ri_completion_proper_subset, rule proper)
  have domd: "dom d = z ` ?A" unfolding d_def by (rule ri_canonical_demand_dom)
  have js: "set ?js = z ` set is" by simp
  have jsub: "set ?js \<subseteq> dom d" unfolding js domd using sub by blast
  have ji: "inj_on z (set is)" using inj sub unfolding inj_on_def by blast
  have dj: "distinct ?js" using di ji by (simp add: distinct_map)
  have jproper0: "z ` set is \<subset> z ` ?A"
  proof -
    obtain r where r: "r \<in> ?A" "r \<notin> set is" using proper by blast
    have notin: "z r \<notin> z ` set is" using inj sub r unfolding inj_on_def by blast
    have mem: "z r \<in> z ` ?A" by (rule imageI, rule r(1))
    show ?thesis using jsub[unfolded js domd] notin mem by blast
  qed
  have jproper: "set ?js \<subset> dom d" unfolding js domd by (rule jproper0)
  have se: "set es = ?A - set is" unfolding es_def using sr by auto
  have de: "distinct es" unfolding es_def using dr by simp
  have ei: "inj_on z (set es)" using inj unfolding se inj_on_def by blast
  have dz: "distinct (map z es)" using de ei by (simp add: distinct_map)
  have image_diff: "z ` (?A - set is) = z ` ?A - z ` set is"
    using inj sub unfolding inj_on_def by blast
  have dom_b: "dom b = dom d - set ?js" unfolding b_def by (rule ri_demand_full_remainder)
  have sz: "set (map z es) = dom b" by (simp only: set_map se image_diff dom_b domd js)
  have esub: "set es \<subseteq> ?A" unfolding se by blast
  have ep0: "(ri_demand_providers d u (map z es) :: 'd ri_proc) = ri_provider_list e v es"
    unfolding d_def u_def by (rule ri_boundary_provider_exact, rule inj, rule esub)
  have ep1: "(ri_demand_providers b u (map z es) :: 'd ri_proc) = ri_demand_providers d u (map z es)"
    unfolding b_def by (rule ri_demand_providers_restrict, unfold sz dom_b, rule subset_refl)
  have ep: "(ri_demand_providers b u (map z es) :: 'd ri_proc) = ri_provider_list e v es"
    by (rule trans, rule ep1, rule ep0)
  have jp0: "(ri_demand_providers d u ?js :: 'd ri_proc) = ri_provider_list e v is"
    unfolding d_def u_def by (rule ri_boundary_provider_exact, rule inj, rule sub)
  have jp1: "(ri_demand_providers (ri_demand_restrict d (set ?js)) u ?js :: 'd ri_proc) = ri_demand_providers d u ?js"
    by (rule ri_demand_providers_restrict, rule subset_refl)
  have jp: "(ri_demand_providers (ri_demand_restrict d (set ?js)) u ?js :: 'd ri_proc) = ri_provider_list e v is"
    by (rule trans, rule jp1, rule jp0)
  obtain A where step: "ri_lts k G T (RIPVIn e x P) (RIADemand d) A"
    and full: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    using ri_boundary_vin_exact[OF dim fresh inj fr pay recv d_def u_def] by (elim exE conjE)
  have du: "ri_demand_assignment G T d u" unfolding d_def u_def
    by (rule ri_boundary_payload_lift, rule inj, rule pay)
  have result: "\<exists>B. ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) B \<and>
      ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) B (RIPPar R Q')"
  proof (cases "is = []")
    case True
    have empty: "set ?js = {}" unfolding True by simp
    have rem: "dom d - set ?js = dom d" using empty by simp
    have b: "b = d" unfolding b_def rem by (rule ri_demand_restrict_all)
    have qq: "ri_proc_wf G T Q'" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, rule sc)
    have z: "ri_proc_wf G T RIPZero" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_target, rule sc[unfolded True ri_provider_list.simps])
    have l: "ri_sc G T Q (RIPPar RIPZero Q')" by (fact sc[unfolded True ri_provider_list.simps])
    have m: "ri_sc G T (RIPPar RIPZero Q') (RIPPar Q' RIPZero)" by (rule ri_sc_par_comm_wf, rule z, rule qq)
    have n: "ri_sc G T (RIPPar Q' RIPZero) Q'" by (rule ri_sc_par_unit, rule qq)
    have qq': "ri_sc G T Q Q'" by (rule ri_sc.SCTrans, rule l, rule ri_sc.SCTrans, rule m, rule n)
    note facts = ri_boundary_vin_passive[OF step du full qq']
    show ?thesis unfolding b by (rule exI[where x="RIPPar A Q'"], rule conjI, rule facts(1), rule facts(2))
  next
    case False
    have ne: "set ?js \<noteq> {}" using False by simp
    have sc': "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set ?js)) u ?js) Q')"
      unfolding jp by (rule sc)
    obtain B where out: "ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) (RIPPar B Q')"
      and g: "ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) (RIPPar B Q') (RIPPar R Q')"
      using ri_boundary_vfill_exact[OF step du full dj ne jproper sc' b_def] by (elim exE conjE)
    show ?thesis by (rule exI[where x="RIPPar B Q'"], rule conjI, rule out, rule g)
  qed
  obtain B where out: "ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) B"
    and g: "ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) B (RIPPar R Q')"
    using result by (elim exE conjE)
  show ?thesis by (rule exI[where x=B], rule conjI, rule out, rule conjI, rule g,
    rule conjI, rule dz, rule conjI, rule sz, rule ep)
qed

end
