theory RI_IF9C_R16_Oracle
  imports RI_IF9C_R16_Paper_Interface
begin

ML \<open>
  val groups = [
    ("ri_paper_subject_reduction", @{thms ri_paper_subject_reduction}),
    ("ri_paper_finite_one_shot_separation", @{thms ri_paper_finite_one_shot_separation}),
    ("ri_paper_operational_adequacy", @{thms ri_paper_operational_adequacy}),
    ("ri_if9c_paper_lemma2", @{thms ri_if9c_paper_lemma2}),
    ("ri_paper_finite_input_full_abstraction", @{thms ri_paper_finite_input_full_abstraction}),
    ("ri_paper_mobility_corollary", @{thms ri_paper_mobility_corollary}),
    ("ri_paper_demand_completion", @{thms ri_paper_demand_completion}),
    ("ri_if9c_paper_boundary", @{thms ri_if9c_paper_boundary}),
    ("ri_if9c_paper_representatives", @{thms ri_if9c_paper_representatives}),
    ("ri_if9c_paper_greatest", @{thms ri_if9c_paper_greatest}),
    ("ri_if8_root_context_closure", @{thms ri_if8_root_context_closure}),
    ("ri_root_soundness_complete", @{thms ri_root_soundness_complete}),
    ("ri_root_completeness_complete", @{thms ri_root_completeness_complete}),
    ("ri_paper_root_full_abstraction", @{thms ri_paper_root_full_abstraction}),
    ("ri_if9c_r16_dimension_representation", @{thms ri_if9c_r16_dimension_representation}),
    ("ri_if9c_r16_full_carrier", @{thms ri_if9c_r16_full_carrier}),
    ("ri_if9c_r16_collapse_not_reflecting", @{thms ri_if9c_r16_collapse_not_reflecting}),
    ("ri_if8_typed_replacement_iff", @{thms ri_if8_typed_replacement_iff}),
    ("ri_proc_subst_agree", @{thms ri_proc_subst_agree}),
    ("ri_if9c_typed_separation_infinite_index", @{thms ri_if9c_typed_separation_infinite_index}),
    ("ri_if9c_ewbc_carrier", @{thms ri_if9c_ewbc_carrier}),
    ("ri_if9c_handle_free_carrier", @{thms ri_if9c_handle_free_carrier}),
    ("ri_if9c_paper_pack_unit", @{thms ri_if9c_paper_pack_unit})];
  fun audit (n, ts) =
    let
      val os = Thm_Deps.all_oracles ts;
      val _ = List.app (fn t => writeln ("IF9C_R16_STATEMENT " ^ n ^ " " ^
        Syntax.string_of_term @{context} (Thm.prop_of t))) ts;
      val _ = writeln ("IF9C_R16_ORACLE " ^ n ^ " facts=" ^ Int.toString (length ts) ^
        " oracles=" ^ Int.toString (length os));
    in if null os then () else error ("Oracle dependency: " ^ n) end;
  val _ = List.app audit groups;
  val _ = writeln "IF9C_R16_ORACLE_PASS";
\<close>

thm_deps ri_root_soundness_complete
thm_deps ri_root_completeness_complete
thm_deps ri_paper_root_full_abstraction

end
