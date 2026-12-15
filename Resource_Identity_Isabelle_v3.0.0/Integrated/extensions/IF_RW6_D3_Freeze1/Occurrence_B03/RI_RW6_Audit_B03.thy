theory RI_RW6_Audit_B03
  imports RI_RW6_Occurrence_Graph
begin

ML \<open>
  val d3_roots = ["rw3_connected_singleton",
    "rw3_component_overlap",
    "rw3_components_unique",
    "rw3_connected_cong",
    "rw3_cross_join_connected",
    "rw3_disconnected_complement",
    "rw3_partition_root_exclusive",
    "rw3_connected_only_component",
    "rw3_support_terms",
    "rw3_support_nonempty",
    "rw3_support_carrier",
    "rw3_support_plus",
    "rw3_support_times",
    "rw3_support_neg",
    "rw3_edges_sym",
    "rw3_sum_edges",
    "rw3_product_cross",
    "rw3_product_internal",
    "rw3_product_connected",
    "rw3_sum_complement_connected",
    "rw3_equal_poly_same_graph",
    "rw3_components_single",
    "rw3_components_merge",
    "rw3_sum_merge_components",
    "rw3_prod_merge_components",
    "rw3_flat_sum_components",
    "rw3_flat_prod_components",
    "rw3_rigidity_partitions",
    "rw3_support_leaf",
    "rw3_support_reindex",
    "rw3_support_member"];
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
  val _ = writeln "D3_ROOT_ORACLE_COMPLETE B03";
  val d3_thy = @{theory RI_RW6_Occurrence_Graph};
  val d3_parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of d3_thy));
  val d3_new_ax = filter_out (Symtab.defined d3_parent_ax o fst) (Theory.all_axioms_of d3_thy);
  val d3_defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of d3_thy)));
  val _ = List.app (fn (name,t) => writeln ("D3_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined d3_defs name) ^ " " ^ Syntax.string_of_term @{context} t)) d3_new_ax;
  val _ = writeln ("D3_NEW_AXIOM_COUNT " ^ string_of_int (length d3_new_ax) ^ " unclassified=" ^ string_of_int (length (filter_out (Symtab.defined d3_defs o fst) d3_new_ax)));
  val _ = writeln "D3_NEW_AXIOM_INVENTORY_COMPLETE B03";
\<close>

end
