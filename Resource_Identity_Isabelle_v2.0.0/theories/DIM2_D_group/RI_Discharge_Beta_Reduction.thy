theory RI_Discharge_Beta_Reduction
  imports RI_Root_Soundness_Complete
    RI_Pack_Actual_Discharge
begin

text \<open>Private administrative redexes. The receive graphs are the original
capture-avoiding graphs, and the auxiliary channel is outside the base
world and the input-binder coordinate. No preservation of reductions by
noninjective substitutions is used. These results are reductions, NOT
observational equivalences.\<close>

definition ri_rc_a_nbeta where
  "ri_rc_a_nbeta d b n K P = RIPNew d RINameKind (RIPPar (RIPNOut d b) (RIPNIn d n K P))"

definition ri_rc_a_vbeta where
  "ri_rc_a_vbeta d D v x P = RIPNew d (RIValueKind D) (RIPPar (RIPVOut d v) (RIPVIn (RILeaf d) x P))"

lemma ri_rc_a_leaf_aggregate:
  "ri_aggregate k (RILeaf d) (\<lambda>_. v) = v"
  unfolding ri_aggregate_def by simp

lemma ri_rc_a_leaf_rho:
  assumes r: "r \<in> ri_resources k (RILeaf d)"
  shows "ri_rho (RILeaf d) r = d"
proof -
  from r obtain p where p: "p \<in> ri_roles (RILeaf d)" and rr: "r = ri_mu k (RILeaf d) p"
    using ri_mu_image[of k "RILeaf d"] by blast
  have pp: "p = []" using p by simp
  have eq: "ri_rho (RILeaf d) (ri_mu k (RILeaf d) p) = ri_incidence (RILeaf d) p"
    by (rule ri_rho_mu, fact p)
  have lhs: "ri_rho (RILeaf d) r = ri_incidence (RILeaf d) p"
    unfolding rr by (fact eq)
  have rhs: "ri_incidence (RILeaf d) p = d"
    unfolding pp by (rule ri_incidence_Leaf)
  show ?thesis by (rule trans[OF lhs rhs])
qed

lemma ri_rc_a_leaf_resources:
  "ri_resources k (RILeaf d) = {{[]}}"
proof -
  have rp: "[] \<in> ri_roles (RILeaf d)" by simp
  have sub: "ri_mu k (RILeaf d) [] \<subseteq> {[]}"
    unfolding ri_mu_def ri_roles_Leaf by (rule role_class_subset)
  have mem: "[] \<in> ri_mu k (RILeaf d) []" by (rule ri_mu_member, fact rp)
  have mu: "ri_mu k (RILeaf d) [] = {[]}"
    using sub mem by blast
  show ?thesis by (simp only: ri_mu_image[symmetric] ri_roles_Leaf image_insert image_empty mu)
qed

lemma ri_rc_a_nbeta_red:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and df: "d \<notin> dom G" and dn: "d \<noteq> n"
    and dec: "G b = Some K"
    and graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
  shows "ri_red k G T (ri_rc_a_nbeta d b n K P) A"
proof -
  let ?J = "G(d := Some RINameKind)"
  have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
  note fin = ri_proc_wf_finite[OF aw]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact fg)
  have ext: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact df)
  have nj: "n \<notin> dom ?J" using nf dn by simp
  have bj: "?J b = Some K" by (rule ri_ctx_extends_at, fact ext, fact dec)
  have g: "ri_proc_subst (?J(n := Some K)) T ?J T (id(n := b)) RI_X P A"
    by (rule ri_name_receive_weaken, fact graph, fact fj, fact ft, fact ext,
        simp add: ri_ctx_extends_def, fact nj, fact bj)
  have r: "ri_red k ?J T (RIPPar (RIPNOut d b) (RIPNIn d n K P)) A"
    by (rule ri_red.Prim, rule ri_prim.NCom, simp, fact bj, fact nj, fact g)
  have outer: "ri_red k G T (ri_rc_a_nbeta d b n K P) (RIPNew d RINameKind A)"
    unfolding ri_rc_a_nbeta_def by (rule ri_red.ActNew, fact fg, fact ft, fact df, fact r)
  show ?thesis by (rule ri_red.RedCong, rule ri_sc.SCRef, rule ri_red_source, fact outer,
      fact outer, rule ri_sc_vacuous_new, fact aw, fact df)
qed

lemma ri_rc_a_vbeta_red:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes xf: "x \<notin> dom T" and df: "d \<notin> dom G"
    and adm: "ri_value_adm T v D"
    and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
  shows "ri_red k G T (ri_rc_a_vbeta d D v x P) A"
proof -
  let ?J = "G(d := Some (RIValueKind D))"
  let ?e = "RILeaf d"
  let ?u = "\<lambda>(_::ri_role set). v"
  let ?rs = "[{[]}] :: ri_role set list"
  have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
  note fin = ri_proc_wf_finite[OF aw]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact fg)
  have ext: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact df)
  have en: "ri_provider_enum k ?e ?rs" unfolding ri_provider_enum_def ri_rc_a_leaf_resources by simp
  have rho: "ri_rho ?e {[]} = d" by (rule ri_rc_a_leaf_rho[where k=k], simp add: ri_rc_a_leaf_resources)
  have pay: "ri_payload_resources ?J T k ?e ?u"
    unfolding ri_payload_resources_def ri_rc_a_leaf_resources
    by (intro ballI, rule exI[where x=D], simp add: rho adm)
  have dim: "ri_input_dim ?J ?e D" by (rule ri_input_dim.Leaf, simp)
  have g: "ri_proc_subst ?J (T(x := Some D)) ?J T id (RI_X(x := v)) P A"
    by (rule ri_value_receive_weaken, fact graph, fact fj, fact ft, fact ext,
        simp add: ri_ctx_extends_def, fact xf, fact adm)
  have g': "ri_proc_subst ?J (T(x := Some D)) ?J T id (RI_X(x := ri_aggregate k ?e ?u)) P A"
    by (simp only: ri_rc_a_leaf_aggregate, fact g)
  have r: "ri_red k ?J T (RIPPar (ri_provider_list ?e ?u ?rs) (RIPVIn ?e x P)) A"
    by (rule ri_red.Prim, rule ri_prim.VSync, fact en, fact pay, fact dim, fact xf,
        fact g')
  have ow: "ri_proc_wf ?J T (RIPVOut d v)" by (rule ri_proc_wf.WFVOut, fact fj, fact ft, simp, fact adm)
  have iw: "ri_proc_wf ?J T (RIPVIn ?e x P)"
    by (rule ri_proc_wf.WFVIn, fact fj, fact ft, fact dim, fact xf, rule ri_proc_subst_source, fact g)
  have pre: "ri_sc ?J T (RIPPar (RIPVOut d v) (RIPVIn ?e x P))
      (RIPPar (ri_provider_list ?e ?u ?rs) (RIPVIn ?e x P))"
    unfolding ri_provider_list.simps rho
    by (rule ri_sc_par_left, rule ri_sc.SCSym, rule ri_sc_par_unit, fact ow, fact iw)
  have edge: "ri_red k ?J T (RIPPar (RIPVOut d v) (RIPVIn ?e x P)) A"
    by (rule ri_red.RedCong, fact pre, fact r, rule ri_sc.SCRef, rule ri_red_subject, fact r)
  have outer: "ri_red k G T (ri_rc_a_vbeta d D v x P) (RIPNew d (RIValueKind D) A)"
    unfolding ri_rc_a_vbeta_def by (rule ri_red.ActNew, fact fg, fact ft, fact df, fact edge)
  show ?thesis by (rule ri_red.RedCong, rule ri_sc.SCRef, rule ri_red_source, fact outer,
      fact outer, rule ri_sc_vacuous_new, fact aw, fact df)
qed

end
