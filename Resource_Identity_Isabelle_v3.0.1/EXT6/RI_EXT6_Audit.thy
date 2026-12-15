theory RI_EXT6_Audit
  imports RI_EXT6_Operational
begin

ML \<open>
  val roots = [
    "ext6_external_mem",
    "ext6_partition",
    "ext6_section_external",
    "ext6_selected_transport",
    "ext6_retained_internal",
    "ext6_unused_pool",
    "ri_ext6_mobility_selected",
    "ext6_prefer",
    "ext6_external_bounds",
    "ext6_minimum_attained",
    "ext6_maximum_attained",
    "ext6_arity_bounds",
    "ext6_fibre_spectrum",
    "ext6_sum_rectangle",
    "ext6_weighted_sections",
    "ext6_weight_fibre",
    "ext6_weight_section",
    "ext6_generating_evaluation",
    "ext6_eval_power_expr",
    "ext6_eval_sum_expr",
    "ext6_eval_product_expr",
    "ext6_generating_polynomial",
    "ext6_literal_eval",
    "ext6_literal_grid_eval",
    "ext6_fixed_external_iff",
    "ext6_finite_external_iff",
    "ri_ext6_conditional_uniform",
    "ri_ext6_conditional_quantifiers",
    "ext6_specialize_literals",
    "ext6_specialize_external_vars",
    "ext6_conditional_essential_necessary",
    "ext6_provider_list_agree",
    "ri_ext6_selected_packet",
    "ext6_demand_domain",
    "ri_ext6_selected_partial_step",
    "ri_ext6_empty_demand_impossible",
    "ri_ext6_selected_internal_step",
    "ri_ext6_completion",
    "ri_ext6_typed_conditional"];
  val _ = List.app (fn n =>
    let val ts = Proof_Context.get_thms @{context} n;
        val _ = if length ts = 1 then () else error ("Fact count " ^ n);
        val t = hd ts;
        val os = Thm_Deps.all_oracles [t];
        val _ = writeln ("EXT6_STATEMENT " ^ n ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} t));
        val _ = writeln ("EXT6_ORACLE " ^ n ^ " count=" ^ string_of_int (length os));
    in if null os then () else error ("Oracle dependency " ^ n) end) roots;
  val thy = @{theory RI_EXT6_Operational};
  val parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) [@{theory RI_EXT4_Typed_Preservation}, @{theory RI_Boundary_Prescribed_Matching}]);
  val new_ax = filter_out (Symtab.defined parent_ax o fst) (Theory.all_axioms_of thy);
  val defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of thy)));
  val bad = filter_out (Symtab.defined defs o fst) new_ax;
  val _ = List.app (fn (n,t) => writeln ("EXT6_NEW_AXIOM " ^ n ^ " " ^ Syntax.string_of_term @{context} t)) new_ax;
  val _ = writeln ("EXT6_NEW_AXIOM_COUNT " ^ string_of_int (length new_ax) ^ " unclassified=" ^ string_of_int (length bad));
  val _ = if null bad then () else error "Unclassified axiom";
  val _ = writeln "EXT6_AUDIT_COMPLETE";
\<close>

end
