theory DIM2_Seal_Causal_Checks
  imports DIM2_NWSS_Checks RI_Causal_Parallel_Mixed
begin

text \<open>Actual seal and unary closure, plus administrative closure of the causal family.
  No action-matching or root soundness theorem is claimed by this checkpoint.\<close>

lemmas dim2_b5b_replay = ri_nwss_seal_image_obligations
  ri_nwss_seal_image_is_nwss ri_nwss_equiv_sealing
  ri_close_prom_seal_iff ri_nwss_equiv_close ri_nwss_equiv_close_rep
  ri_nwss_equiv_hw_edges ri_nwss_equiv_hw_total ri_nwss_equiv_hw
  ri_unary_image_nwss ri_unary_closure_least ri_unary_closure_is_nwss
  ri_unary_closure_equiv ri_causal_word_characterization ri_causal_admin_closed
  ri_causal_nwss_admin ri_cpar_mixed_known_input ri_cpar_mixed_value_input

lemma dim2_empty_sealing:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes rel: "ri_nwss_equiv k G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U"
    and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_equiv k G H T U V"
  by (rule ri_nwss_equiv_sealing[OF rel sx sy])

lemma dim2_empty_close:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes rel: "ri_nwss_equiv k (G(n := Some K)) H T X Y"
    and cx: "ri_name_close_at G H T n K X U"
    and cy: "ri_name_close_at G H T n K Y V"
  shows "ri_nwss_equiv k G H T U V"
  by (rule ri_nwss_equiv_close[OF rel cx cy])

lemma dim2_empty_unary_closure:
  fixes R :: "dim2_empty_grade ri_nwss_family"
  assumes nw: "ri_nwss k R"
  shows "ri_nwss k (ri_unary_closure R)"
  by (rule ri_unary_closure_is_nwss[OF nw])

lemma dim2_empty_causal_admin:
  fixes R :: "dim2_empty_grade ri_nwss_family"
  assumes adm: "ri_admin_closed R"
  shows "ri_admin_closed (ri_causal R)"
  by (rule ri_causal_admin_closed[OF adm])

declare [[show_sorts = true]]
thm dim2_b5b_replay

ML \<open>
  val dim2_b5b_facts = @{thms dim2_b5b_replay dim2_empty_sealing dim2_empty_close
    dim2_empty_unary_closure dim2_empty_causal_admin};
  val dim2_b5b_oracles = Thm_Deps.all_oracles dim2_b5b_facts;
  val _ = if null dim2_b5b_oracles then
    writeln ("DIM2 B5b selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_b5b_facts))
    else error "DIM2 B5b selected-fact oracle audit failed";
\<close>

end
