theory RI_R11_Hierarchy
  imports "RI_EXT5_Collapse.RI_EXT5_Collapse" "RI_RW6_D6_Ren_Bridge.RI_RW6_D6_Ren_Bridge"
    "IF9C_R16.RI_IF9C_R16_Resource"
begin

lemmas ri_r11_mobility_identification = ri_if8_mobility_induced_resource_identification
lemmas ri_r11_occ_sharing_identification = ri_if8_occurrence_sharing_iso_iff
lemmas ri_r11_occ_sharing_inclusion = ri_ext_occ_iso_sharing_iso

lemma ri_r11_sharing_poly_inclusion:
  assumes "ri_input_iso Sharing e Sharing f"
  shows "ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)"
  using assms rw6_sharing_iso_iff_names_poly by blast

lemma r11_occ_iso_card:
  assumes "ri_input_iso Occurrence e Occurrence f"
  shows "card (ri_roles e) = card (ri_roles f)"
proof -
  obtain h where b: "bij_betw h (ri_resources Occurrence e) (ri_resources Occurrence f)"
    using assms unfolding ri_pres_iso_def by blast
  have e: "card (ri_roles e) = card (ri_resources Occurrence e)"
    by (rule bij_betw_same_card, rule ri_occ_bij)
  have f: "card (ri_roles f) = card (ri_resources Occurrence f)"
    by (rule bij_betw_same_card, rule ri_occ_bij)
  show ?thesis using bij_betw_same_card[OF b] e f by simp
qed

lemma ri_r11_occ_sharing_strict:
  "ri_input_iso Sharing (rw6_zero_pad (RILeaf a) a) Sharing (RILeaf a) \<and>
   \<not> ri_input_iso Occurrence (rw6_zero_pad (RILeaf a) a) Occurrence (RILeaf a)"
proof
  show "ri_input_iso Sharing (rw6_zero_pad (RILeaf a) a) Sharing (RILeaf a)"
    by (simp only: rw6_zero_pad_iso_iff d6_names_Leaf singleton_iff)
  show "\<not> ri_input_iso Occurrence (rw6_zero_pad (RILeaf a) a) Occurrence (RILeaf a)"
  proof
    assume iso: "ri_input_iso Occurrence (rw6_zero_pad (RILeaf a) a) Occurrence (RILeaf a)"
    have c: "card (ri_roles (rw6_zero_pad (RILeaf a) a)) = card (ri_roles (RILeaf a))"
      by (rule r11_occ_iso_card[OF iso])
    have roles: "ri_roles (rw6_zero_pad (RILeaf a) a) = {[False], [True,False], [True,True]}"
      by (auto simp add: rw6_zero_pad_def)
    show False using c by (simp add: roles)
  qed
qed

lemma ri_r11_sharing_poly_strict:
  assumes "a \<noteq> b"
  shows "ri_poly_eq (rw6_name_poly (rw6_zero_pad (RILeaf a) b)) (rw6_name_poly (RILeaf a)) \<and>
    \<not> ri_input_iso Sharing (rw6_zero_pad (RILeaf a) b) Sharing (RILeaf a)"
proof
  show "ri_poly_eq (rw6_name_poly (rw6_zero_pad (RILeaf a) b)) (rw6_name_poly (RILeaf a))"
    by (rule rw6_zero_pad_poly)
  show "\<not> ri_input_iso Sharing (rw6_zero_pad (RILeaf a) b) Sharing (RILeaf a)"
    using assms by (simp only: rw6_zero_pad_iso_iff d6_names_Leaf singleton_iff; blast)
qed

lemma ri_r11_hierarchy:
  fixes a b :: ri_name
  assumes ab: "a \<noteq> b"
  shows "{(e,f). ri_input_iso Occurrence e Occurrence f} \<subset>
   {(e,f). ri_input_iso Sharing e Sharing f}"
  "{(e,f). ri_input_iso Sharing e Sharing f} \<subset>
   {(e,f). ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)}"
proof -
  have os: "{(e,f). ri_input_iso Occurrence e Occurrence f} \<subseteq> {(e,f). ri_input_iso Sharing e Sharing f}"
    using ri_r11_occ_sharing_inclusion by auto
  have sp: "{(e,f). ri_input_iso Sharing e Sharing f} \<subseteq> {(e,f). ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)}"
    using ri_r11_sharing_poly_inclusion by auto
  show "{(e,f). ri_input_iso Occurrence e Occurrence f} \<subset> {(e,f). ri_input_iso Sharing e Sharing f}"
    using os ri_r11_occ_sharing_strict[of a] by blast
  show "{(e,f). ri_input_iso Sharing e Sharing f} \<subset> {(e,f). ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)}"
    using sp ri_r11_sharing_poly_strict[OF ab] by blast
qed

lemma ri_r11_typed_inclusions:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fin: "finite (dom G)" and e: "ri_input_dim G e D" and f: "ri_input_dim G f D"
  shows "ri_input_ewbc Occurrence G e f D \<Longrightarrow> ri_input_ewbc Sharing G e f D"
    "ri_input_ewbc Sharing G e f D \<Longrightarrow> ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)"
  using ri_paper_finite_input_full_abstraction(1)[OF fin e f, where k=Occurrence]
    ri_paper_finite_input_full_abstraction(1)[OF fin e f, where k=Sharing]
    ri_r11_occ_sharing_inclusion ri_r11_sharing_poly_inclusion by blast+

lemma ri_r11_typed_strict_witnesses:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fin: "finite (dom G)" and a: "G a = Some (RIValueKind D)"
    and b: "G b = Some (RIValueKind D)" and ab: "a \<noteq> b"
  shows "ri_input_dim G (rw6_zero_pad (RILeaf a) a) D \<and>
    ri_input_dim G (rw6_zero_pad (RILeaf a) b) D \<and> ri_input_dim G (RILeaf a) D \<and>
    ri_input_ewbc Sharing G (rw6_zero_pad (RILeaf a) a) (RILeaf a) D \<and>
    \<not> ri_input_ewbc Occurrence G (rw6_zero_pad (RILeaf a) a) (RILeaf a) D \<and>
    ri_poly_eq (rw6_name_poly (rw6_zero_pad (RILeaf a) b)) (rw6_name_poly (RILeaf a)) \<and>
    \<not> ri_input_ewbc Sharing G (rw6_zero_pad (RILeaf a) b) (RILeaf a) D"
proof -
  have leaf: "ri_input_dim G (RILeaf a) D" by (rule ri_input_dim.Leaf, fact a)
  have pa: "ri_input_dim G (rw6_zero_pad (RILeaf a) a) D" by (rule rw6_zero_pad_typed, fact leaf, fact a)
  have pb: "ri_input_dim G (rw6_zero_pad (RILeaf a) b) D" by (rule rw6_zero_pad_typed, fact leaf, fact b)
  have occ_a: "ri_input_ewbc Occurrence G (rw6_zero_pad (RILeaf a) a) (RILeaf a) D \<longleftrightarrow>
      ri_input_iso Occurrence (rw6_zero_pad (RILeaf a) a) Occurrence (RILeaf a)"
    by (rule ri_paper_finite_input_full_abstraction(1), fact fin, fact pa, fact leaf)
  have sh_a: "ri_input_ewbc Sharing G (rw6_zero_pad (RILeaf a) a) (RILeaf a) D \<longleftrightarrow>
      ri_input_iso Sharing (rw6_zero_pad (RILeaf a) a) Sharing (RILeaf a)"
    by (rule ri_paper_finite_input_full_abstraction(1), fact fin, fact pa, fact leaf)
  have sh_b: "ri_input_ewbc Sharing G (rw6_zero_pad (RILeaf a) b) (RILeaf a) D \<longleftrightarrow>
      ri_input_iso Sharing (rw6_zero_pad (RILeaf a) b) Sharing (RILeaf a)"
    by (rule ri_paper_finite_input_full_abstraction(1), fact fin, fact pb, fact leaf)
  show ?thesis using leaf pa pb occ_a sh_a sh_b ri_r11_occ_sharing_strict[of a]
    ri_r11_sharing_poly_strict[OF ab] by blast
qed

lemma ri_r11_unit_hierarchy:
  fixes a b :: ri_name
  assumes "a \<noteq> b"
  shows "{(e,f). d6_unit_equiv TYPE('d::{fs,ab_group_add}) Occurrence e f} \<subset>
    {(e,f). d6_unit_equiv TYPE('d) Sharing e f}"
    "{(e,f). d6_unit_equiv TYPE('d) Sharing e f} \<subset>
    {(e,f). ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)}"
proof -
  show "{(e,f). d6_unit_equiv TYPE('d) Occurrence e f} \<subset>
      {(e,f). d6_unit_equiv TYPE('d) Sharing e f}"
    unfolding d6_unit_equiv_iso
    by (rule ri_r11_hierarchy(1), fact assms)
  show "{(e,f). d6_unit_equiv TYPE('d) Sharing e f} \<subset>
      {(e,f). ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)}"
    unfolding d6_unit_equiv_iso
    by (rule ri_r11_hierarchy(2), fact assms)
qed

end
