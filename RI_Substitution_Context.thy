theory RI_Substitution_Context
  imports RI_Substitution_Permutation
begin

text \<open>Identity maps on context inclusions are genuine identity
substitutions even if new declarations collide with an old binder
representative. The permutation-result theorem handles that collision.
Composition and functionality then establish context independence.\<close>

lemma ri_subst_pair_extension:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and ng: "ri_ctx_extends G H" and vt: "ri_ctx_extends T U"
  shows "ri_subst_pair G T H U id RI_X"
proof -
  have n: "ri_typed_map G H id" by (rule ri_typed_map_extension[OF fg fh ng])
  have v: "ri_typed_vsubst T U RI_X" by (rule ri_typed_vsubst_extension[OF ft fu vt])
  show ?thesis unfolding ri_subst_pair_def by (rule conjI[OF n v])
qed

lemma ri_proc_subst_extension_id:
  assumes wf: "ri_proc_wf G T P"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and ng: "ri_ctx_extends G H" and vt: "ri_ctx_extends T U"
  shows "ri_proc_subst G T H U id RI_X P P"
proof -
  have fin: "finite (dom G) \<and> finite (dom T)" by (rule ri_proc_wf_finite[OF wf])
  have pair: "ri_subst_pair G T H U id RI_X"
    by (rule ri_subst_pair_extension[OF fin[THEN conjunct1] fin[THEN conjunct2] fh fu ng vt])
  obtain Q where r: "ri_proc_subst G T H U id RI_X P Q"
    using ri_proc_subst_total[OF wf pair] by (elim exE)
  have eq: "Q = P" by (rule ri_proc_subst_id_result[OF r])
  show ?thesis by (rule r[unfolded eq])
qed

lemma ri_proc_wf_weaken:
  assumes wf: "ri_proc_wf G T P"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and ng: "ri_ctx_extends G H" and vt: "ri_ctx_extends T U"
  shows "ri_proc_wf H U P"
  by (rule ri_proc_subst_target[OF ri_proc_subst_extension_id[OF wf fh fu ng vt]])

lemma ri_proc_subst_identity:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_proc_subst G T G T id RI_X P P"
proof -
  have fin: "finite (dom G) \<and> finite (dom T)" by (rule ri_proc_wf_finite[OF wf])
  have ge: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have te: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show ?thesis by (rule ri_proc_subst_extension_id[OF wf fin[THEN conjunct1] fin[THEN conjunct2] ge te])
qed

lemma ri_vmap_comp_left_id:
  fixes s :: "ri_vvar \<Rightarrow> ri_value_expression"
  shows "ri_vmap_comp RI_X s = s"
  by (rule ext) (simp add: ri_vmap_comp_def)

lemma ri_vmap_comp_right_id:
  fixes s :: "ri_vvar \<Rightarrow> ri_value_expression"
  shows "ri_vmap_comp s RI_X = s"
  by (rule ext) (simp add: ri_vmap_comp_def)

lemma ri_proc_subst_context_extension:
  assumes r: "ri_proc_subst G T H U g s P Q"
    and pair: "ri_subst_pair G' T' H' U' h t"
    and eg: "ri_ctx_extends G G'" and et: "ri_ctx_extends T T'"
    and eh: "ri_ctx_extends H H'" and eu: "ri_ctx_extends U U'"
    and ag: "ri_maps_agree G T g s h t"
  shows "ri_proc_subst G' T' H' U' h t P Q"
proof -
  have src: "ri_proc_wf G T P" by (rule ri_proc_subst_source[OF r])
  have dst: "ri_proc_wf H U Q" by (rule ri_proc_subst_target[OF r])
  note fin = ri_subst_pair_finite[OF pair]
  have src_id: "ri_proc_subst G T G' T' id RI_X P P"
    by (rule ri_proc_subst_extension_id[OF src fin(1,2) eg et])
  have dst_id: "ri_proc_subst H U H' U' id RI_X Q Q"
    by (rule ri_proc_subst_extension_id[OF dst fin(3,4) eh eu])
  have wf': "ri_proc_wf G' T' P" by (rule ri_proc_subst_target[OF src_id])
  obtain R where r': "ri_proc_subst G' T' H' U' h t P R"
    using ri_proc_subst_total[OF wf' pair] by (elim exE)
  have lhs0: "ri_proc_subst G T H' U' (id \<circ> g) (ri_vmap_comp RI_X s) P Q"
    by (rule ri_proc_subst_comp[OF r dst_id])
  have lhs: "ri_proc_subst G T H' U' g s P Q"
    using lhs0 by (simp only: id_comp ri_vmap_comp_left_id)
  have rhs0: "ri_proc_subst G T H' U' (h \<circ> id) (ri_vmap_comp t RI_X) P R"
    by (rule ri_proc_subst_comp[OF src_id r'])
  have rhs: "ri_proc_subst G T H' U' h t P R"
    using rhs0 by (simp only: comp_id ri_vmap_comp_right_id)
  have eq: "R = Q" by (rule sym, rule ri_proc_subst_unique_agree[OF lhs rhs ag])
  show ?thesis by (rule r'[unfolded eq])
qed

text \<open>Converse on a common admissible source: a larger-world
derivation has the same result as the smaller-world derivation. This
is not unrestricted typing strengthening; the small typing and typed
maps are necessary and are explicit.\<close>
lemma ri_proc_subst_context_restriction:
  assumes r: "ri_proc_subst G' T' H' U' h t P Q"
    and wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
    and eg: "ri_ctx_extends G G'" and et: "ri_ctx_extends T T'"
    and eh: "ri_ctx_extends H H'" and eu: "ri_ctx_extends U U'"
    and ag: "ri_maps_agree G T g s h t"
  shows "ri_proc_subst G T H U g s P Q"
proof -
  obtain R where small: "ri_proc_subst G T H U g s P R"
    using ri_proc_subst_total[OF wf pair] by (elim exE)
  have large_pair: "ri_subst_pair G' T' H' U' h t" by (rule ri_proc_subst_pair[OF r])
  have large: "ri_proc_subst G' T' H' U' h t P R"
    by (rule ri_proc_subst_context_extension[OF small large_pair eg et eh eu ag])
  have eq: "R = Q" by (rule ri_proc_subst_unique[OF large r])
  show ?thesis by (rule small[unfolded eq])
qed

end
