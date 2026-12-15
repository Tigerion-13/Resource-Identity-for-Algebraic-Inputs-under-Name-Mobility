theory DIM2_Root_Completeness_Checks
  imports DIM2_Root_Soundness_Checks RI_Root_Full_Abstraction
begin

text \<open>All nine Pack obligations, root completeness and root full abstraction
  on the abstract abelian grade group, including the singleton grade carrier.
  No further Pack or operational contract is assumed.\<close>

lemmas dim2_root_completeness_replay = ri_pack_candidate_tau
  ri_pack_candidate_nin ri_pack_candidate_vin ri_pack_candidate_out
  ri_pack_candidate_bout ri_pack_candidate_pdis ri_pack_candidate_vdis
  ri_pack_candidate_mon ri_pack_candidate_world
  ri_rc_a_beta_nwss ri_rc_a_nbeta_contract_proved ri_rc_a_vbeta_contract_proved
  ri_rc_b_supplied_match ri_rc_b_supplied_trace_match
  ri_rc_b_value_match_raw ri_rc_b_name_match_raw ri_rc_b_bound_match_raw
  ri_rc_b_bound_terminal_assembly ri_pack_candidate_obligations
  ri_pack_candidate_nwss ri_root_soundness_complete
  ri_root_completeness_complete ri_root_full_abstraction

lemma dim2_empty_pack_nwss:
  fixes k :: ri_discipline
  shows "ri_nwss k (ri_pack_candidate k :: dim2_empty_grade ri_nwss_family)"
  by (rule ri_pack_candidate_nwss)

lemma dim2_empty_root_completeness:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes ew: "ri_ewbc k G T P Q"
  shows "ri_root_nwss k G T P Q"
  by (rule ri_root_completeness_complete[OF ew])

lemma dim2_empty_root_full_abstraction:
  fixes G :: "dim2_empty_grade ri_nctx"
  shows "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
  by (rule ri_root_full_abstraction)

lemma dim2_empty_root_full_abstraction_explicit:
  fixes G :: "dim2_empty_grade ri_nctx"
  shows "ri_ewbc k G T P Q \<longleftrightarrow>
    ri_nwss_equiv k G Map.empty T (ri_root_class G T P) (ri_root_class G T Q)"
  using dim2_empty_root_full_abstraction[where G=G and T=T and P=P and Q=Q and k=k]
  unfolding ri_root_nwss_def .

declare [[show_sorts = true]]
thm ri_root_completeness_complete ri_root_full_abstraction dim2_empty_root_full_abstraction

ML \<open>
  val dim2_complete_facts = @{thms dim2_root_completeness_replay
    dim2_empty_pack_nwss dim2_empty_root_completeness
    dim2_empty_root_full_abstraction dim2_empty_root_full_abstraction_explicit};
  val dim2_complete_oracles = Thm_Deps.all_oracles dim2_complete_facts;
  val _ = if null dim2_complete_oracles then
    writeln ("DIM2 Root Completeness selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_complete_facts))
    else error "DIM2 Root Completeness selected-fact oracle audit failed";
\<close>

end
