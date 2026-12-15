theory RI_RW6_D4_Audit_Factors
  imports RI_RW6_D4_Factors
begin

ML \<open>
  val d4_roots = [
    "rw4_pchain_vars",
    "rw4_pchain_linear_tail",
    "rw4_pchain_coeff",
    "rw4_pchain_support",
    "rw4_pchain_project_head",
    "rw4_factor_polys_nonempty",
    "rw4_factor_polys_prefix",
    "rw4_flat_eval",
    "rw4_pchain_eval",
    "rw4_flat_product_poly",
    "rw4_coeff_sign_ratio",
    "rw4_join_comm",
    "rw4_pchain_project_tail",
    "rw4_pchain_factor_vars",
    "rw4_project_comp",
    "rw4_pchain_project_factor",
    "rw4_squarefree_mset_unique",
    "rw4_support_nonzero_transport",
    "rw4_support_coeff_iff",
    "rw4_prod_list_set",
    "rw4_pchain_index_coeff",
    "rw4_aligned_product_signs",
    "rw4_schain_vars",
    "rw4_schain_linear_factor",
    "rw4_schain_factor_vars",
    "rw4_coeff_zero_disjoint",
    "rw4_schain_coeff_restrict",
    "rw4_aligned_sum_factor",
    "rw4_schain_eval",
    "rw4_flat_sum_poly"
];
  val _ = List.app (fn name =>
    let val ths = Proof_Context.get_thms @{context} name;
        val _ = if null ths then error ("Empty fact bundle: " ^ name) else ();
        val _ = List.app (fn (i,th) =>
          let val os = Thm_Deps.all_oracles [th];
              val tag = name ^ "[" ^ string_of_int (i+1) ^ "]";
              val _ = writeln ("D4_STATEMENT " ^ tag ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} th));
              val _ = writeln ("D4_ORACLE " ^ tag ^ " count=" ^ string_of_int (length os));
          in if null os then () else error ("Oracle dependency: " ^ tag) end)
          (map_index I ths)
    in () end) d4_roots;
  val _ = writeln "D4_ROOT_ORACLE_COMPLETE Factors";
  val d4_thy = @{theory RI_RW6_D4_Factors};
  val d4_parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of d4_thy));
  val d4_new_ax = filter_out (Symtab.defined d4_parent_ax o fst) (Theory.all_axioms_of d4_thy);
  val d4_defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of d4_thy)));
  val _ = List.app (fn (name,t) => writeln ("D4_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined d4_defs name) ^ " " ^ Syntax.string_of_term @{context} t)) d4_new_ax;
  val _ = writeln ("D4_NEW_AXIOM_COUNT " ^ string_of_int (length d4_new_ax) ^ " unclassified=" ^ string_of_int (length (filter_out (Symtab.defined d4_defs o fst) d4_new_ax)));
  val _ = if forall (fn (name,_) => Symtab.defined d4_defs name) d4_new_ax then () else error "Unclassified new axiom";
  val _ = writeln "D4_NEW_AXIOM_INVENTORY_COMPLETE Factors";
\<close>

end
