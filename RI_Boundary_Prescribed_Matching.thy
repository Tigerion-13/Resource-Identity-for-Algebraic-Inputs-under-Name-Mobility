theory RI_Boundary_Prescribed_Matching
  imports RI_Boundary_Active_Transport
begin

text \<open>A selected external coordinate is a resource index together
  with its original displayed binder, subject and payload. These
  hypotheses describe a supplied occurrence matching, not a theorem
  that such a matching exists after arbitrary source SC.\<close>
lemma ri_boundary_prescribed_indices:
  assumes sub: "E \<subseteq> ri_resources k e"
    and bi: "inj_on b E" and im: "b ` E = dom delta"
    and sel: "\<And>r. r \<in> E \<Longrightarrow> delta (b r) = Some (ri_rho e r)"
    and vp: "\<And>r. r \<in> E \<Longrightarrow> nu (b r) = v r"
    and ft: "finite (dom T)" and fresh: "dom delta \<inter> insert x (dom T) = {}"
  shows "\<exists>z. inj_on z (ri_resources k e) \<and>
    z ` ri_resources k e \<inter> insert x (dom T) = {} \<and>
    (\<forall>r\<in>E. z r = b r) \<and>
    ri_demand_restrict (ri_canonical_demand k e z) (z ` E) = delta \<and>
    (\<forall>y\<in>dom delta. (v \<circ> inv_into (ri_resources k e) z) y = nu y)"
proof -
  have fin: "finite (insert x (dom T))" using ft by simp
  have fr: "b ` E \<inter> insert x (dom T) = {}" unfolding im by (rule fresh)
  obtain z where zi: "inj_on z (ri_resources k e)"
    and zf: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and ze: "\<forall>r\<in>E. z r = b r"
    using ri_boundary_extend_indices[OF ri_resources_finite fin sub bi fr] by (elim exE conjE)
  have ziE: "z ` E = b ` E" by (rule image_cong, rule refl, rule bspec, rule ze, assumption)
  have zd: "z ` E = dom delta" by (rule trans, rule ziE, rule im)
  have eq: "ri_demand_restrict (ri_canonical_demand k e z) (z ` E) = delta"
  proof (rule ext)
    fix y
    show "ri_demand_restrict (ri_canonical_demand k e z) (z ` E) y = delta y"
    proof (cases "y \<in> z ` E")
      case True
      obtain r where r: "r \<in> E" and y: "y = z r" using True by (elim imageE) auto
      have z: "z r = b r" by (rule bspec, rule ze, rule r)
      have rr: "r \<in> ri_resources k e" using r sub by blast
      have lhs: "ri_demand_restrict (ri_canonical_demand k e z) (z ` E) y = Some (ri_rho e r)"
      proof -
        have at: "ri_demand_restrict (ri_canonical_demand k e z) (z ` E) y = ri_canonical_demand k e z y"
          by (rule ri_demand_restrict_at, rule True)
        show ?thesis by (rule trans, rule at, unfold y, rule ri_canonical_demand_at, rule zi, rule rr)
      qed
      have rhs: "delta y = Some (ri_rho e r)" unfolding y z by (rule sel, rule r)
      show ?thesis by (rule trans, rule lhs, rule sym, rule rhs)
    next
      case False
      have notin: "y \<notin> dom delta" by (fact False[unfolded zd])
      have none: "delta y = None" using notin by (cases "delta y") (simp_all add: dom_def)
      show ?thesis by (simp only: ri_demand_restrict_def False if_False none)
    qed
  qed
  have vals: "\<forall>y\<in>dom delta. (v \<circ> inv_into (ri_resources k e) z) y = nu y"
  proof (rule ballI)
    fix y assume y: "y \<in> dom delta"
    obtain r where r: "r \<in> E" and yr: "y = z r" using y[unfolded zd[symmetric]] by (elim imageE) auto
    have rr: "r \<in> ri_resources k e" using r sub by blast
    have zz: "z r = b r" by (rule bspec, rule ze, rule r)
    have lhs: "(v \<circ> inv_into (ri_resources k e) z) y = v r"
      unfolding yr by (rule ri_boundary_payload_at, rule zi, rule rr)
    have rhs: "nu y = v r" unfolding yr zz by (rule vp, rule r)
    show "(v \<circ> inv_into (ri_resources k e) z) y = nu y" by (rule trans, rule lhs, rule sym, rule rhs)
  qed
  show ?thesis by (rule exI[where x=z], rule conjI, rule zi, rule conjI, rule zf,
    rule conjI, rule ze, rule conjI, rule eq, rule vals)
qed

lemma ri_boundary_partition_coordinate:
  assumes inj: "inj_on z A" and sub: "J \<subseteq> A"
  shows "z ` A - z ` J = z ` (A - J)"
  using inj sub unfolding inj_on_def by blast

text \<open>Reconstruct the prescribed external label (not merely a
  canonical alpha-equivalent label) and instantiate it using the
  prescribed external assignment. The selected internal resource list
  is the complement of the supplied external occurrence matching.
  The freshness condition includes the local input binder; elimination
  of that extra presentation condition by alpha refresh is a later step.\<close>
theorem ri_boundary_exposed_prescribed:
  fixes G :: "'d::fs ri_nctx"
  assumes en: "ri_provider_enum k e rs"
    and pay: "ri_payload_resources G T k e v"
    and dim: "ri_input_dim G e D" and x: "x \<notin> dom T"
    and recv: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e v)) P R"
    and di: "distinct is" and proper: "set is \<subset> ri_resources k e"
    and sc: "ri_sc G T Q (RIPPar (ri_provider_list e v is) Q')"
    and bi: "inj_on b (ri_resources k e - set is)"
    and im: "b ` (ri_resources k e - set is) = dom delta"
    and sel: "\<And>r. r \<in> ri_resources k e - set is \<Longrightarrow> delta (b r) = Some (ri_rho e r)"
    and vp: "\<And>r. r \<in> ri_resources k e - set is \<Longrightarrow> nu (b r) = v r"
    and fresh: "dom delta \<inter> insert x (dom T) = {}"
  shows "\<exists>A. ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand delta) A \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A (RIPPar R Q')"
proof -
  let ?E = "ri_resources k e - set is"
  have sub: "?E \<subseteq> ri_resources k e" by blast
  have dst: "ri_proc_wf G T R" by (rule ri_proc_subst_target, rule recv)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], rule dst)
  have indices: "\<exists>z. inj_on z (ri_resources k e) \<and>
    z ` ri_resources k e \<inter> insert x (dom T) = {} \<and>
    (\<forall>r\<in>?E. z r = b r) \<and>
    ri_demand_restrict (ri_canonical_demand k e z) (z ` ?E) = delta \<and>
    (\<forall>y\<in>dom delta. (v \<circ> inv_into (ri_resources k e) z) y = nu y)"
  proof (rule ri_boundary_prescribed_indices[where b=b])
    show "?E \<subseteq> ri_resources k e" by (rule sub)
    show "inj_on b ?E" by (rule bi)
    show "b ` ?E = dom delta" by (rule im)
    fix r assume r: "r \<in> ?E"
    show "delta (b r) = Some (ri_rho e r)" by (rule sel[OF r])
  next
    fix r assume r: "r \<in> ?E"
    show "nu (b r) = v r" by (rule vp[OF r])
  next
    show "finite (dom T)" by (rule ft)
    show "dom delta \<inter> insert x (dom T) = {}" by (rule fresh)
  qed
  from indices obtain z where zi: "inj_on z (ri_resources k e)"
    and zf: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and ze: "\<forall>r\<in>?E. z r = b r"
    and eq: "ri_demand_restrict (ri_canonical_demand k e z) (z ` ?E) = delta"
    and vals: "\<forall>y\<in>dom delta. (v \<circ> inv_into (ri_resources k e) z) y = nu y"
    by (elim exE conjE)
  let ?d = "ri_canonical_demand k e z"
  let ?u = "v \<circ> inv_into (ri_resources k e) z"
  let ?b = "ri_demand_restrict ?d (dom ?d - set (map z is))"
  let ?es = "filter (\<lambda>r. r \<notin> set is) rs"
  have isub: "set is \<subseteq> ri_resources k e" by (rule ri_completion_proper_subset, rule proper)
  have idx: "dom ?d - set (map z is) = z ` ?E"
    by (simp only: ri_canonical_demand_dom set_map ri_boundary_partition_coordinate[OF zi isub])
  have label: "?b = delta" by (fact eq[folded idx])
  obtain A where step: "ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand ?b) A"
    and g: "ri_proc_subst G (ri_demand_target G T ?b) G T id (ri_demand_subst (dom ?b) ?u) A (RIPPar R Q')"
    using ri_boundary_exposed_vsync[OF en pay dim x recv zi zf di proper sc refl refl refl refl]
    by (elim exE conjE)
  have map: "ri_demand_subst (dom delta) ?u = ri_demand_subst (dom delta) nu"
    by (rule ri_demand_subst_on_agree, rule bspec, rule vals, assumption)
  have step': "ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand delta) A" by (fact step[unfolded label])
  have g': "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?u) A (RIPPar R Q')"
    by (fact g[unfolded label])
  show ?thesis by (rule exI[where x=A], rule conjI, rule step', rule g'[unfolded map])
qed


text \<open>Consumer of an exposure in which the external providers have
  already been removed from the process presentation. The source and
  target SC witnesses must be supplied for that very presentation.
  This statement intentionally does not derive the source witness from
  an unmarked reduction or equate arbitrary occurrences by their terms.\<close>
theorem ri_boundary_exposed_path:
  fixes G :: "'d::fs ri_nctx"
  assumes path: "ri_act_wf G T C H U"
    and ok: "ri_demand_ok G T delta" and assignment: "ri_demand_assignment G T delta nu"
    and en: "ri_provider_enum k e rs"
    and pay: "ri_payload_resources H U k e v"
    and dim: "ri_input_dim H e D" and x: "x \<notin> dom U"
    and recv: "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P R"
    and di: "distinct is" and proper: "set is \<subset> ri_resources k e"
    and sc: "ri_sc H U Q (RIPPar (ri_provider_list e v is) Q')"
    and bi: "inj_on b (ri_resources k e - set is)"
    and im: "b ` (ri_resources k e - set is) = dom delta"
    and sel: "\<And>r. r \<in> ri_resources k e - set is \<Longrightarrow> delta (b r) = Some (ri_rho e r)"
    and vp: "\<And>r. r \<in> ri_resources k e - set is \<Longrightarrow> nu (b r) = v r"
    and fresh: "dom delta \<inter> insert x (dom U) = {}"
    and pre: "ri_sc G T S (ri_act_plug C (RIPPar (RIPVIn e x P) Q))"
    and post: "ri_sc G T (ri_act_plug C (RIPPar R Q')) V"
  shows "\<exists>B W. ri_lts k G T S (RIADemand delta) B \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) B W \<and>
    ri_sc G T W V"
proof -
  have exposed: "\<exists>A. ri_lts k H U (RIPPar (RIPVIn e x P) Q) (RIADemand delta) A \<and>
    ri_proc_subst H (ri_demand_target H U delta) H U id (ri_demand_subst (dom delta) nu) A (RIPPar R Q')"
  proof (rule ri_boundary_exposed_prescribed[where b=b])
    show "ri_provider_enum k e rs" by (rule en)
    show "ri_payload_resources H U k e v" by (rule pay)
    show "ri_input_dim H e D" by (rule dim)
    show "x \<notin> dom U" by (rule x)
    show "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P R" by (rule recv)
    show "distinct is" by (rule di)
    show "set is \<subset> ri_resources k e" by (rule proper)
    show "ri_sc H U Q (RIPPar (ri_provider_list e v is) Q')" by (rule sc)
    show "inj_on b (ri_resources k e - set is)" by (rule bi)
    show "b ` (ri_resources k e - set is) = dom delta" by (rule im)
    fix r assume r: "r \<in> ri_resources k e - set is"
    show "delta (b r) = Some (ri_rho e r)" by (rule sel[OF r])
  next
    fix r assume r: "r \<in> ri_resources k e - set is"
    show "nu (b r) = v r" by (rule vp[OF r])
  next
    show "dom delta \<inter> insert x (dom U) = {}" by (rule fresh)
  qed
  from exposed obtain A where st: "ri_lts k H U (RIPPar (RIPVIn e x P) Q) (RIADemand delta) A"
    and graph: "ri_proc_subst H (ri_demand_target H U delta) H U id (ri_demand_subst (dom delta) nu) A (RIPPar R Q')"
    by (elim exE conjE)
  note lift = ri_boundary_active_lift[OF path ok assignment st graph]
  note facts = ri_boundary_endpoint_cong[OF lift[THEN conjunct1] lift[THEN conjunct2] pre post]
  show ?thesis by (rule exI[where x="ri_act_plug C A"], rule exI[where x="ri_act_plug C (RIPPar R Q')"], rule facts)
qed

end
