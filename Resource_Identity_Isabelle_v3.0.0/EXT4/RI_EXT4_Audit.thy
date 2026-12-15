theory RI_EXT4_Audit
  imports RI_EXT4_Typed_Preservation
begin

ML \<open>
  val ext_roots = [
    "ri_ext_thinned_aggregate",
    "ri_ext_literal_payload",
    "ri_ext_literal_eval",
    "ri_ext_typed_fixed_payload",
    "ri_ext_poly_preserves_typed",
    "ri_ext_literal_reflects",
    "ri_ext_typed_fixed_section",
    "ri_ext_typed_uniform_preservation",
    "ri_ext_typed_every_section",
    "ext_inj_refinement",
    "ext_singleton_refinement",
    "ext_term_product_vars",
    "ext_terms_vars",
    "ext_coeff_vars",
    "ext_essential_subset",
    "ext_essential_finite",
    "ext_essential_poly_eq",
    "ext_essential_zero",
    "ext_monomial_eval_cong",
    "ext_eval_essential_cong",
    "ext_reindex_fixes_essential",
    "ext_fixed_section_iff",
    "ext_essential_semantic_dependency",
    "ext_uniform_grid_iff",
    "ext_poly_section_exists_iff",
    "ext_grid_fixed_section",
    "ri_ext_uniform_preservation",
    "ext_all_sections_element",
    "ri_ext_every_section_preserves"
  ];
  val _ = List.app (fn name =>
    let val ths = Proof_Context.get_thms @{context} name;
        val _ = if null ths then error ("Empty fact: " ^ name) else ();
        val _ = List.app (fn (i,th) =>
          let val os = Thm_Deps.all_oracles [th];
              val tag = name ^ "[" ^ string_of_int (i+1) ^ "]";
              val _ = writeln ("EXT_STATEMENT " ^ tag ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} th));
              val _ = writeln ("EXT_ORACLE " ^ tag ^ " count=" ^ string_of_int (length os));
          in if null os then () else error ("Oracle dependency: " ^ tag) end)
          (map_index I ths)
    in () end) ext_roots;
  val ext_thys = [@{theory RI_EXT4_Typed_Preservation}, @{theory RI_EXT4_Essential}, @{theory RI_EXT4_Uniform}];
  val _ = List.app (fn thy =>
    let val parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of thy));
        val new_ax = filter_out (Symtab.defined parent_ax o fst) (Theory.all_axioms_of thy);
        val defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of thy)));
        val _ = List.app (fn (name,t) => writeln ("EXT_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined defs name) ^ " " ^ Syntax.string_of_term @{context} t)) new_ax;
        val unclassified = length (filter_out (Symtab.defined defs o fst) new_ax);
    in writeln ("EXT_NEW_AXIOM_COUNT " ^ string_of_int (length new_ax) ^ " unclassified=" ^ string_of_int unclassified) end) ext_thys;
  val _ = writeln "EXT_ORACLE_AUDIT_COMPLETE EXT4";
\<close>

end
