theory RI_RW6_D5_Audit_Completeness
  imports RI_RW6_D5_Completeness
begin

ML \<open>
  val d5_roots = [
    "rw5_roles_card_pos",
    "rw5_eq_role_card",
    "rw5_nnf_step",
    "rw5_role_complete_measure",
    "rw5_role_complete",
    "rw5_occurrence_complete",
    "rw5_occurrence_equations_iff"
  ];
  val _ = List.app (fn name =>
    let val ths = Proof_Context.get_thms @{context} name;
        val _ = if null ths then error ("Empty fact bundle: " ^ name) else ();
        val _ = List.app (fn (i,th) =>
          let val os = Thm_Deps.all_oracles [th];
              val tag = name ^ "[" ^ string_of_int (i+1) ^ "]";
              val _ = writeln ("D5_STATEMENT " ^ tag ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} th));
              val _ = writeln ("D5_ORACLE " ^ tag ^ " count=" ^ string_of_int (length os));
          in if null os then () else error ("Oracle dependency: " ^ tag) end)
          (map_index I ths)
    in () end) d5_roots;
  val _ = writeln "D5_ROOT_ORACLE_COMPLETE Completeness";
  val d5_thy = @{theory RI_RW6_D5_Completeness};
  val d5_parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of d5_thy));
  val d5_new_ax = filter_out (Symtab.defined d5_parent_ax o fst) (Theory.all_axioms_of d5_thy);
  val d5_defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of d5_thy)));
  val _ = List.app (fn (name,t) => writeln ("D5_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined d5_defs name) ^ " " ^ Syntax.string_of_term @{context} t)) d5_new_ax;
  val _ = writeln ("D5_NEW_AXIOM_COUNT " ^ string_of_int (length d5_new_ax) ^ " unclassified=" ^ string_of_int (length (filter_out (Symtab.defined d5_defs o fst) d5_new_ax)));
  val _ = if forall (fn (name,_) => Symtab.defined d5_defs name) d5_new_ax then () else error "Unclassified new axiom";
  val _ = writeln "D5_NEW_AXIOM_INVENTORY_COMPLETE Completeness";
\<close>

end
