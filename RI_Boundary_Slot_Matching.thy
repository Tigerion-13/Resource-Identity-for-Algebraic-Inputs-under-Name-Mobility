theory RI_Boundary_Slot_Matching
  imports RI_Boundary_Exposure_Cuts
begin

text \<open>Normalize the numeric enumeration once, without relying on
simp to identify an interval with a bounded comprehension.\<close>
lemma ri_boundary_nat_interval:
  "{0..<n} = {i. i < n}" for n :: nat
  by (rule set_eqI) (simp add: atLeastLessThan_iff)

lemma ri_boundary_enum_set:
  "set [0..<n] = {i. i < n}" for n :: nat
  by (simp only: set_upt ri_boundary_nat_interval)

lemma ri_boundary_nth_inj:
  assumes d: "distinct xs"
  shows "inj_on ((!) xs) {i. i < length xs}"
  using d unfolding inj_on_def distinct_conv_nth by auto

lemma ri_boundary_slot_pairs:
  assumes at: "\<forall>i<length zs. (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M"
  shows "distinct (map (\<lambda>i. (ri_boundary_slot i, ri_vsync_slot C (f i))) [0..<length zs])"
    and "set (map (\<lambda>i. (ri_boundary_slot i, ri_vsync_slot C (f i))) [0..<length zs]) \<subseteq> M"
proof -
  have inj: "inj_on (\<lambda>i. (ri_boundary_slot i, ri_vsync_slot C (f i))) (set [0..<length zs])"
  proof (rule inj_onI)
    fix i j assume i: "i \<in> set [0..<length zs]" and j: "j \<in> set [0..<length zs]"
      and eq: "(ri_boundary_slot i, ri_vsync_slot C (f i)) = (ri_boundary_slot j, ri_vsync_slot C (f j))"
    have e: "ri_boundary_slot i = ri_boundary_slot j" using eq by simp
    show "i = j" by (rule inj_onD[OF ri_boundary_slot_inj e i j])
  qed
  show "distinct (map (\<lambda>i. (ri_boundary_slot i, ri_vsync_slot C (f i))) [0..<length zs])"
    using inj by (simp add: distinct_map)
  show "set (map (\<lambda>i. (ri_boundary_slot i, ri_vsync_slot C (f i))) [0..<length zs]) \<subseteq> M" using at by auto
qed

text \<open>Decode a selected slot injection to a prescribed binder on
exactly the selected resource set.  Inverse maps are only used on images
where they have a proved inverse law.  No choice by payload equality.\<close>
lemma ri_boundary_decode_matching:
  assumes dz: "distinct zs" and sz: "set zs = dom delta" and dr: "distinct rs"
    and fi: "inj_on f {i. i < length zs}"
    and bound: "\<forall>i<length zs. f i < length rs"
    and subjects: "\<forall>i<length zs. the (delta (zs ! i)) = ri_rho e (rs ! f i)"
    and sem: "\<forall>i<length zs. \<exists>D. G (the (delta (zs ! i))) = Some (RIValueKind D) \<and> ri_value_eq T D (nu (zs ! i)) (v (rs ! f i))"
    and js_def: "js = map f [0..<length zs]"
    and E_def: "E = set (map ((!) rs) js)"
  shows "\<exists>b u. inj_on b E \<and> b ` E = dom delta \<and>
    (\<forall>r\<in>E. delta (b r) = Some (ri_rho e r) \<and> u (b r) = v r) \<and>
    (\<forall>z a D. delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)) \<and>
    ri_demand_assignment G T delta u \<and> distinct (map ((!) rs) js) \<and> (\<forall>j\<in>set js. j < length rs)"
proof -
  let ?I = "{i. i < length zs}"
  let ?g = "\<lambda>i. rs ! f i"
  let ?h = "((!) zs)"
  let ?b = "\<lambda>r. ?h (inv_into ?I ?g r)"
  let ?u = "\<lambda>z. v (?g (inv_into ?I ?h z))"
  have gi: "inj_on ?g ?I"
  proof (rule inj_onI)
    fix i j assume i: "i \<in> ?I" and j: "j \<in> ?I" and eq: "?g i = ?g j"
    have bi: "f i \<in> {i. i < length rs}" using bound i by simp
    have bj: "f j \<in> {i. i < length rs}" using bound j by simp
    have fij: "f i = f j" by (rule inj_onD[OF ri_boundary_nth_inj[OF dr] eq bi bj])
    show "i = j" by (rule inj_onD[OF fi fij i j])
  qed
  have hi: "inj_on ?h ?I" by (rule ri_boundary_nth_inj[OF dz])
  have image_g: "E = ?g ` ?I"
    unfolding E_def js_def by (simp only: set_map ri_boundary_enum_set image_image)
  have image_h: "?h ` ?I = dom delta"
  proof -
    have eq: "set (map ?h [0..<length zs]) = set zs" unfolding ri_boundary_nth_enum by (rule refl)
    have image_h0: "?h ` ?I = set zs"
      by (fact eq[unfolded set_map ri_boundary_enum_set])
    show ?thesis by (rule trans[OF image_h0 sz])
  qed
  have b_at: "\<And>i. i \<in> ?I \<Longrightarrow> ?b (?g i) = ?h i"
    by (simp only: inv_into_f_f[OF gi])
  have u_at: "\<And>i. i \<in> ?I \<Longrightarrow> ?u (?h i) = v (?g i)"
    by (simp only: inv_into_f_f[OF hi])
  have bi: "inj_on ?b E"
  proof (rule inj_onI)
    fix r s assume r: "r \<in> E" and s: "s \<in> E" and eq: "?b r = ?b s"
    obtain i where i: "i \<in> ?I" and ri: "r = ?g i" using r unfolding image_g by (elim imageE) auto
    obtain j where j: "j \<in> ?I" and sj: "s = ?g j" using s unfolding image_g by (elim imageE) auto
    have e: "?h i = ?h j" by (fact eq[unfolded ri sj b_at[OF i] b_at[OF j]])
    have ij: "i = j" by (rule inj_onD[OF hi e i j])
    show "r = s" unfolding ri sj ij by (rule refl)
  qed
  have im: "?b ` E = dom delta"
  proof -
    have eq: "(\<lambda>i. ?b (?g i)) ` ?I = ?h ` ?I" by (rule image_cong, rule refl, rule b_at, assumption)
    show ?thesis unfolding image_g image_image by (rule trans[OF eq image_h])
  qed
  have match: "\<forall>r\<in>E. delta (?b r) = Some (ri_rho e r) \<and> ?u (?b r) = v r"
  proof (rule ballI)
    fix r assume r: "r \<in> E"
    obtain i where i: "i \<in> ?I" and ri: "r = ?g i" using r unfolding image_g by (elim imageE) auto
    have mem0: "?h i \<in> ?h ` ?I" by (rule imageI[OF i])
    have mem: "?h i \<in> dom delta" by (fact mem0[unfolded image_h])
    obtain a where a: "delta (?h i) = Some a" using mem by (cases "delta (?h i)") (auto simp: dom_def)
    have s: "the (delta (?h i)) = ri_rho e (?g i)" using subjects i by simp
    have at: "delta (?h i) = Some (ri_rho e (?g i))" using a s by simp
    show "delta (?b r) = Some (ri_rho e r) \<and> ?u (?b r) = v r"
      unfolding ri b_at[OF i] u_at[OF i] by (rule conjI, rule at, rule refl)
  qed
  have semantic: "\<forall>z a D. delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (?u z)"
  proof (intro allI impI)
    fix z a D assume at: "delta z = Some a" and dec: "G a = Some (RIValueKind D)"
    have mem: "z \<in> dom delta" using at by (simp add: dom_def)
    obtain i where i: "i \<in> ?I" and z: "z = ?h i" using mem unfolding image_h[symmetric] by (elim imageE) auto
    obtain F where d: "G (the (delta (?h i))) = Some (RIValueKind F)" and ev: "ri_value_eq T F (nu (?h i)) (v (?g i))"
      using sem i by auto
    have eq: "F = D" using d dec at unfolding z by simp
    show "ri_value_eq T D (nu z) (?u z)" unfolding z u_at[OF i] by (fact ev[unfolded eq])
  qed
  have assignment: "ri_demand_assignment G T delta ?u"
  proof (unfold ri_demand_assignment_def, intro allI impI)
    fix z a assume at: "delta z = Some a"
    have mem: "z \<in> dom delta" using at by (simp add: dom_def)
    obtain i where i: "i \<in> ?I" and z: "z = ?h i" using mem unfolding image_h[symmetric] by (elim imageE) auto
    obtain D where d: "G (the (delta (?h i))) = Some (RIValueKind D)" and ev: "ri_value_eq T D (nu (?h i)) (v (?g i))" using sem i by auto
    have dec: "G a = Some (RIValueKind D)" using d at unfolding z by simp
    have adm: "ri_value_adm T (?u z) D" unfolding z u_at[OF i] by (rule ev[unfolded ri_value_eq_def, THEN conjunct2, THEN conjunct1])
    show "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T (?u z) D" by (rule exI[where x=D], rule conjI, rule dec, rule adm)
  qed
  have enum_distinct: "distinct [0..<length zs]" by simp
  have enum_inj: "inj_on ?g (set [0..<length zs])"
    unfolding ri_boundary_enum_set by (rule gi)
  have d: "distinct (map ((!) rs) js)"
    unfolding js_def map_map comp_def
    by (simp only: distinct_map enum_distinct enum_inj simp_thms)
  have b: "\<forall>j\<in>set js. j < length rs" unfolding js_def using bound by auto
  show ?thesis by (rule exI[where x="?b"], rule exI[where x="?u"], rule conjI, rule bi, rule conjI, rule im,
      rule conjI, rule match, rule conjI, rule semantic, rule conjI, rule assignment, rule conjI, rule d, rule b)
qed

end
