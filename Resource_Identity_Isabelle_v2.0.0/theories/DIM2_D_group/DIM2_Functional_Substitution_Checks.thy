theory DIM2_Functional_Substitution_Checks
  imports DIM2_Process_Substitution_Checks RI_Process_Strengthening
begin

text \<open>All four original B1c theories are copied byte-for-byte from the
  source snapshot. Their proofs are replayed over the abstract group interface.
  The following aliases and specializations check actual RI theorems, not a
  second syntax or an altered substitution relation.\<close>

lemmas dim2_b1c_replay = ri_maps_agree_sym ri_subst_pair_agree
  ri_proc_subst_agree ri_proc_subst_bimap ri_subst_new_align
  ri_subst_nin_align ri_subst_vin_align ri_proc_subst_unique
  ri_proc_subst_ex1 ri_proc_subst_unique_agree ri_subst_pair_comp
  ri_proc_subst_comp ri_proc_subst_perm_result ri_proc_wf_weaken
  ri_proc_subst_identity ri_proc_subst_context_extension
  ri_proc_subst_context_restriction ri_psubst_eq ri_psubst_graph
  ri_psubst_wf ri_psubst_graph_iff ri_psubst_identity ri_psubst_comp
  ri_psubst_agree ri_psubst_context_extension ri_psubst_bimap
  ri_input_dim_local ri_value_adm_local ri_ncond_wf_local
  ri_vcond_wf_local ri_proc_wf_local_restrict ri_proc_wf_strengthen
  ri_proc_wf_drop_name ri_proc_wf_drop_var

lemma dim2_empty_subst_ex1:
  fixes G H :: "dim2_empty_grade ri_nctx"
    and T U :: "dim2_empty_grade ri_vctx"
    and P :: "dim2_empty_grade ri_proc"
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "\<exists>!Q. ri_proc_subst G T H U g s P Q"
  by (rule ri_proc_subst_ex1; rule wf pair)

lemma dim2_empty_psubst_comp:
  fixes G H J :: "dim2_empty_grade ri_nctx"
    and T U W :: "dim2_empty_grade ri_vctx"
    and P :: "dim2_empty_grade ri_proc"
  assumes wf: "ri_proc_wf G T P" and p: "ri_subst_pair G T H U g s"
    and q: "ri_subst_pair H U J W h t"
  shows "ri_psubst H U J W h t (ri_psubst G T H U g s P) =
         ri_psubst G T J W (h \<circ> g) (ri_vmap_comp t s) P"
  by (rule ri_psubst_comp; rule wf p q)

lemma dim2_empty_wf_strengthen:
  fixes G H :: "dim2_empty_grade ri_nctx"
    and T U :: "dim2_empty_grade ri_vctx"
    and P :: "dim2_empty_grade ri_proc"
  assumes wf: "ri_proc_wf G T P"
    and eg: "ri_ctx_extends H G" and et: "ri_ctx_extends U T"
    and ng: "ri_proc_names P \<subseteq> dom H" and vt: "ri_proc_vars P \<subseteq> dom U"
  shows "ri_proc_wf H U P"
  by (rule ri_proc_wf_strengthen; rule wf eg et ng vt)

text \<open>The audit below is a gate on the selected facts. It is not an
  audit of all axioms or all facts in the session.\<close>
declare [[show_sorts = true]]
thm dim2_b1c_replay

ML \<open>
  val dim2_b1c_facts = @{thms dim2_b1c_replay dim2_empty_subst_ex1
    dim2_empty_psubst_comp dim2_empty_wf_strengthen};
  val dim2_b1c_oracles = Thm_Deps.all_oracles dim2_b1c_facts;
  val _ = if null dim2_b1c_oracles then
    writeln ("DIM2 B1c selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_b1c_facts))
    else error "DIM2 B1c selected-fact oracle audit failed";
\<close>

end
