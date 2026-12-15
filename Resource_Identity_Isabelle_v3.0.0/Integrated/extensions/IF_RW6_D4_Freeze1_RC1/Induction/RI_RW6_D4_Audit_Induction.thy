theory RI_RW6_D4_Audit_Induction
  imports RI_RW6_D4_Induction
begin

ML \<open>
  val d4_roots = [
    "rw4_expr_vars_finite",
    "rw4_roles_finite",
    "rw4_roles_nonempty",
    "rw4_prefix_card",
    "rw4_factor_smaller",
    "rw4_iso_card",
    "rw4_leaf_roles",
    "rw4_signed_leaf_roles",
    "rw4_signed_leaf_incidence",
    "rw4_signed_leaf_eval",
    "rw4_signed_leaf_iso_eq",
    "rw4_nnf_one_role",
    "rw4_nnf_base",
    "rw4_reduce_to_nnf"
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
  val _ = writeln "D4_ROOT_ORACLE_COMPLETE Induction";
  val d4_thy = @{theory RI_RW6_D4_Induction};
  val d4_parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of d4_thy));
  val d4_new_ax = filter_out (Symtab.defined d4_parent_ax o fst) (Theory.all_axioms_of d4_thy);
  val d4_defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of d4_thy)));
  val _ = List.app (fn (name,t) => writeln ("D4_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined d4_defs name) ^ " " ^ Syntax.string_of_term @{context} t)) d4_new_ax;
  val _ = writeln ("D4_NEW_AXIOM_COUNT " ^ string_of_int (length d4_new_ax) ^ " unclassified=" ^ string_of_int (length (filter_out (Symtab.defined d4_defs o fst) d4_new_ax)));
  val _ = if forall (fn (name,_) => Symtab.defined d4_defs name) d4_new_ax then () else error "Unclassified new axiom";
  val _ = writeln "D4_NEW_AXIOM_INVENTORY_COMPLETE Induction";
\<close>

end
