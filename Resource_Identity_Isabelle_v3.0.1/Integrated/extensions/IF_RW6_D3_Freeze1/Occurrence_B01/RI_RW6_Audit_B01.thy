theory RI_RW6_Audit_B01
  imports RI_RW6_Occurrence_Foundation
begin

ML \<open>
  val d3_roots = ["rw3_linear_reindex",
    "rw3_occ_linear",
    "rw3_linear_vars_nonempty",
    "rw3_res_linear",
    "rw3_disjoint_mset_split",
    "rw3_term_product_memberI",
    "rw3_term_product_memberE",
    "rw3_term_product_set",
    "rw3_product_distinct",
    "rw3_nonempty_disjoint_support",
    "rw3_terms_plus_good",
    "rw3_terms_cover",
    "rw3_terms_neg_good",
    "rw3_terms_times_good",
    "rw3_linear_terms_good",
    "rw3_unique_term_coeff",
    "rw3_term_fst_member",
    "rw3_linear_coeff_support",
    "rw3_linear_coeff_properties",
    "rw3_linear_nonzero",
    "rw3_linear_essential",
    "rw3_occ_coeff_properties",
    "rw3_occ_nonzero",
    "rw3_occ_essential"];
  val _ = List.app (fn name =>
    let val ths = Proof_Context.get_thms @{context} name;
        val _ = if null ths then error ("Empty fact bundle: " ^ name) else ();
        val _ = List.app (fn (i,th) =>
          let val os = Thm_Deps.all_oracles [th];
              val tag = name ^ "[" ^ string_of_int (i+1) ^ "]";
              val _ = writeln ("D3_STATEMENT " ^ tag ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} th));
              val _ = writeln ("D3_ORACLE " ^ tag ^ " count=" ^ string_of_int (length os));
          in if null os then () else error ("Oracle dependency: " ^ tag) end)
          (map_index I ths)
    in () end) d3_roots;
  val _ = writeln "D3_ROOT_ORACLE_COMPLETE B01";
  val d3_thy = @{theory RI_RW6_Occurrence_Foundation};
  val d3_parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of d3_thy));
  val d3_new_ax = filter_out (Symtab.defined d3_parent_ax o fst) (Theory.all_axioms_of d3_thy);
  val d3_defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of d3_thy)));
  val _ = List.app (fn (name,t) => writeln ("D3_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined d3_defs name) ^ " " ^ Syntax.string_of_term @{context} t)) d3_new_ax;
  val _ = writeln ("D3_NEW_AXIOM_COUNT " ^ string_of_int (length d3_new_ax) ^ " unclassified=" ^ string_of_int (length (filter_out (Symtab.defined d3_defs o fst) d3_new_ax)));
  val _ = writeln "D3_NEW_AXIOM_INVENTORY_COMPLETE B01";
\<close>

end
