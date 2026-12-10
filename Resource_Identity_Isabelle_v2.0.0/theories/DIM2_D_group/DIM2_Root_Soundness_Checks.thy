theory DIM2_Root_Soundness_Checks
  imports DIM2_Causal_VSync_Checks RI_Root_Soundness_Complete
begin

text \<open>Root soundness with no added constructor or Pack assumption.
  The empty grade instance ranges over the whole calculus, including
  contexts, worlds and observers. Root completeness is not certified here.\<close>

lemmas dim2_root_soundness_replay = ri_cpar_nwss_tau_causal ri_cpar_visible_contract_complete ri_causal_budget_nwss
  ri_causal_closure_nwss ri_causal_equiv_closed ri_cpar_equiv_closed
  ri_nwss_equiv_trans ri_root_nwss_par_left ri_root_nwss_par_right
  ri_root_nwss_new ri_root_nwss_nin ri_root_nwss_vin
  ri_root_nwss_nguard ri_root_nwss_vguard ri_rep_unary_nwss
  ri_nwss_equiv_replication ri_root_nwss_replication ri_root_nwss_ctx_if_constructors
  ri_root_family_if_context ri_root_soundness_complete

lemma dim2_empty_root_soundness:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes rel: "ri_root_nwss k G T P Q"
  shows "ri_ewbc k G T P Q"
  by (rule ri_root_soundness_complete[OF rel])

lemma dim2_empty_causal_closure:
  fixes R :: "dim2_empty_grade ri_nwss_family"
  assumes nw: "ri_nwss k R"
  shows "ri_nwss k (ri_causal R)"
  by (rule ri_causal_closure_nwss[OF nw])

lemma dim2_empty_root_replication:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes rel: "ri_root_nwss k G T P Q"
  shows "ri_root_nwss k G T (RIPRep P) (RIPRep Q)"
  by (rule ri_root_nwss_replication[OF rel])

declare [[show_sorts = true]]
thm ri_root_soundness_complete dim2_empty_root_soundness

ML \<open>
  val dim2_root_facts = @{thms dim2_root_soundness_replay
    dim2_empty_root_soundness dim2_empty_causal_closure dim2_empty_root_replication};
  val dim2_root_oracles = Thm_Deps.all_oracles dim2_root_facts;
  val _ = if null dim2_root_oracles then
    writeln ("DIM2 Root Soundness selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_root_facts))
    else error "DIM2 Root Soundness selected-fact oracle audit failed";
\<close>

end
