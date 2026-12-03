theory RI_Boundary_Indexed_Matching
  imports RI_Demand_Completion
begin

text \<open>Local coordinates for a fixed V-Sync leaf. A chosen resource
  is matched to a distinct external binder, never to a set of output
  terms. The actual resource payload is retained. This is not yet a
  provenance theorem for arbitrary structural-congruence derivations.\<close>

lemma ri_boundary_payload_lift:
  assumes inj: "inj_on z (ri_resources k e)"
    and pay: "ri_payload_resources G T k e v"
  shows "ri_demand_assignment G T (ri_canonical_demand k e z)
    (v \<circ> inv_into (ri_resources k e) z)"
proof (unfold ri_demand_assignment_def, intro allI impI)
  fix y a assume at: "ri_canonical_demand k e z y = Some a"
  have mem: "y \<in> dom (ri_canonical_demand k e z)" using at by (simp add: dom_def)
  have im: "y \<in> z ` ri_resources k e" by (fact mem[unfolded ri_canonical_demand_dom])
  obtain r where r: "r \<in> ri_resources k e" and y: "y = z r" using im by (elim imageE) auto
  have sel: "ri_canonical_demand k e z (z r) = Some (ri_rho e r)"
    by (rule ri_canonical_demand_at, rule inj, rule r)
  have aa: "a = ri_rho e r" using at[unfolded y] sel by simp
  have inv: "inv_into (ri_resources k e) z (z r) = r"
    by (rule inv_into_f_f, rule inj, rule r)
  obtain D where dec: "G (ri_rho e r) = Some (RIValueKind D)"
    and adm: "ri_value_adm T (v r) D" using pay r unfolding ri_payload_resources_def by blast
  show "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T ((v \<circ> inv_into (ri_resources k e) z) y) D"
    unfolding aa y comp_apply inv by (rule exI[where x=D], rule conjI, rule dec, rule adm)
qed

lemma ri_boundary_payload_at:
  assumes inj: "inj_on z A" and mem: "r \<in> A"
  shows "(v \<circ> inv_into A z) (z r) = v r"
proof -
  have inv: "inv_into A z (z r) = r" by (rule inv_into_f_f, rule inj, rule mem)
  show ?thesis by (simp only: comp_apply inv)
qed

lemma ri_boundary_payload_aggregate:
  assumes inj: "inj_on z (ri_resources k e)"
  shows "ri_aggregate k e ((v \<circ> inv_into (ri_resources k e) z) \<circ> z) = ri_aggregate k e v"
unfolding ri_aggregate_polynomial
proof (rule ri_subst_expr_agree)
  fix r assume mem: "r \<in> ri_expr_vars (ri_res_expr k e)"
  have r: "r \<in> ri_resources k e" by (fact mem[unfolded ri_res_vars])
  show "((v \<circ> inv_into (ri_resources k e) z) \<circ> z) r = v r"
    unfolding comp_apply by (simp only: inv_into_f_f[OF inj r])
qed

lemma ri_boundary_provider_exact:
  assumes inj: "inj_on z (ri_resources k e)" and sub: "set rs \<subseteq> ri_resources k e"
  shows "(ri_demand_providers (ri_canonical_demand k e z)
      (v \<circ> inv_into (ri_resources k e) z) (map z rs) :: 'd::fs ri_proc) = ri_provider_list e v rs"
  using sub
proof (induction rs)
  case Nil show ?case by (simp add: ri_demand_providers_def ri_test_list.simps ri_provider_list.simps)
next
  case (Cons r rs)
  have r: "r \<in> ri_resources k e" using Cons.prems by simp
  have sub: "set rs \<subseteq> ri_resources k e" using Cons.prems by simp
  have at: "ri_canonical_demand k e z (z r) = Some (ri_rho e r)"
    by (rule ri_canonical_demand_at, rule inj, rule r)
  have p: "(v \<circ> inv_into (ri_resources k e) z) (z r) = v r"
    by (rule ri_boundary_payload_at, rule inj, rule r)
  have ml: "map z (r # rs) = z r # map z rs" by simp
  note tail = Cons.IH[OF sub]
  have hd: "(RIPVOut (the (ri_canonical_demand k e z (z r))) ((v \<circ> inv_into (ri_resources k e) z) (z r)) :: 'd ri_proc) = RIPVOut (ri_rho e r) (v r)"
    unfolding p by (simp add: at)
  show ?case unfolding ml ri_demand_providers_def ri_test_list.simps ri_provider_list.simps
    by (simp only: hd tail[unfolded ri_demand_providers_def])
qed

text \<open>Extending an injective assignment on a selected subset to
  the complete resource carrier, without changing the selected binders.\<close>
lemma ri_boundary_extend_indices:
  fixes A E :: "'r set" and b :: "'r \<Rightarrow> ri_vvar"
  assumes fin: "finite A" and ff: "finite F" and sub: "E \<subseteq> A"
    and inj: "inj_on b E" and fr: "b ` E \<inter> F = {}"
  shows "\<exists>z. inj_on z A \<and> z ` A \<inter> F = {} \<and> (\<forall>r\<in>E. z r = b r)"
proof -
  have fe: "finite E" by (rule finite_subset, rule sub, rule fin)
  have fb: "finite (F \<union> b ` E)" using ff fe by simp
  have fc: "finite (A - E)" using fin by simp
  obtain c :: "'r \<Rightarrow> ri_vvar" where ci: "inj_on c (A - E)"
    and cf: "c ` (A - E) \<inter> (F \<union> b ` E) = {}"
    using ri_finite_fresh_binders[OF fc fb] by (elim exE conjE)
  let ?z = "\<lambda>r. if r \<in> E then b r else c r"
  have no_overlap: "b ` E \<inter> c ` (A - E) = {}"
  proof (rule equals0I)
    fix y assume hy: "y \<in> b ` E \<inter> c ` (A - E)"
    have hb: "y \<in> b ` E" by (rule IntD1[OF hy])
    have hc: "y \<in> c ` (A - E)" by (rule IntD2[OF hy])
    have hu: "y \<in> F \<union> b ` E" by (rule UnI2[OF hb])
    have both: "y \<in> c ` (A - E) \<inter> (F \<union> b ` E)"
      by (rule IntI[OF hc hu])
    have impossible: "y \<in> {}" by (fact both[unfolded cf])
    show False by (rule emptyE[OF impossible])
  qed
  have bi: "inj_on ?z A"
  proof (rule inj_onI)
    fix r s assume r: "r \<in> A" and s: "s \<in> A" and eq: "?z r = ?z s"
    show "r = s"
    proof (cases "r \<in> E")
      case True
      note re = True
      show ?thesis
      proof (cases "s \<in> E")
        case True
        have same: "b r = b s" using eq re True by simp
        show ?thesis by (rule inj_onD, rule inj, rule same, rule re, rule True)
      next
        case False
        have same: "b r = c s" using eq re False by simp
        have l: "b r \<in> b ` E" by (rule imageI, rule re)
        have ss: "s \<in> A - E" by (rule DiffI[OF s False])
        have rr: "c s \<in> c ` (A - E)" by (rule imageI, rule ss)
        have rr_at_l: "b r \<in> c ` (A - E)"
          by (subst same, rule rr)
        have both: "b r \<in> b ` E \<inter> c ` (A - E)"
          by (rule IntI[OF l rr_at_l])
        have impossible: "b r \<in> {}" by (fact both[unfolded no_overlap])
        show ?thesis by (rule emptyE[OF impossible])
      qed
    next
      case False
      note re = False
      have rr: "r \<in> A - E" by (rule DiffI[OF r re])
      show ?thesis
      proof (cases "s \<in> E")
        case True
        have same: "c r = b s" using eq re True by simp
        have l: "c r \<in> c ` (A - E)" by (rule imageI, rule rr)
        have r': "b s \<in> b ` E" by (rule imageI, rule True)
        have l_at_r: "b s \<in> c ` (A - E)"
          by (subst same[symmetric], rule l)
        have both: "b s \<in> b ` E \<inter> c ` (A - E)"
          by (rule IntI[OF r' l_at_r])
        have impossible: "b s \<in> {}" by (fact both[unfolded no_overlap])
        show ?thesis by (rule emptyE[OF impossible])
      next
        case False
        have ss: "s \<in> A - E" by (rule DiffI[OF s False])
        have same: "c r = c s" using eq re False by simp
        show ?thesis by (rule inj_onD, rule ci, rule same, rule rr, rule ss)
      qed
    qed
  qed
  have image_sub: "?z ` A \<subseteq> b ` E \<union> c ` (A - E)"
  proof (rule subsetI)
    fix y assume y: "y \<in> ?z ` A"
    obtain r where r: "r \<in> A" and yr: "y = ?z r" using y by (elim imageE) auto
    show "y \<in> b ` E \<union> c ` (A - E)"
    proof (cases "r \<in> E")
      case True
      have b: "y = b r" unfolding yr by (simp only: True if_True)
      show ?thesis unfolding b by (rule UnI1, rule imageI, rule True)
    next
      case False
      have c: "y = c r" unfolding yr by (simp only: False if_False)
      have rr: "r \<in> A - E" by (rule DiffI[OF r False])
      show ?thesis unfolding c by (rule UnI2, rule imageI, rule rr)
    qed
  qed
  have fresh: "?z ` A \<inter> F = {}"
  proof (rule equals0I)
    fix y assume hy: "y \<in> ?z ` A \<inter> F"
    have hA: "y \<in> ?z ` A" by (rule IntD1[OF hy])
    have hF: "y \<in> F" by (rule IntD2[OF hy])
    have hu: "y \<in> b ` E \<union> c ` (A - E)"
      by (rule subsetD[OF image_sub hA])
    from hu show False
    proof (rule UnE)
      assume hb: "y \<in> b ` E"
      have both: "y \<in> b ` E \<inter> F" by (rule IntI[OF hb hF])
      have impossible: "y \<in> {}" by (fact both[unfolded fr])
      show False by (rule emptyE[OF impossible])
    next
      assume hc: "y \<in> c ` (A - E)"
      have hU: "y \<in> F \<union> b ` E" by (rule UnI1[OF hF])
      have both: "y \<in> c ` (A - E) \<inter> (F \<union> b ` E)"
        by (rule IntI[OF hc hU])
      have impossible: "y \<in> {}" by (fact both[unfolded cf])
      show False by (rule emptyE[OF impossible])
    qed
  qed
  have eq: "\<forall>r\<in>E. ?z r = b r" by simp
  show ?thesis by (rule exI[where x="?z"], rule conjI, rule bi, rule conjI, rule fresh, rule eq)
qed

end
