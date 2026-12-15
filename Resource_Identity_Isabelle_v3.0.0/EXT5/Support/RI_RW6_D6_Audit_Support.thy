theory RI_RW6_D6_Audit_Support
  imports RI_RW6_D6_Ren_Support
begin
ML \<open>
  val d6_roots = [
    ("d6_iso_refl", 1),
    ("d6_iso_sym", 1),
    ("d6_iso_trans", 1),
    ("d6_class_self", 1),
    ("d6_class_eq", 1),
    ("d6_act_class", 1),
    ("d6_act_closed", 1),
    ("d6_act_identity", 1),
    ("d6_act_composition", 1),
    ("d6_finite_change_id", 1),
    ("d6_finite_change_comp", 1),
    ("d6_finite_change_update", 1),
    ("d6_fresh_name", 1),
    ("d6_support_names", 1),
    ("d6_support_least", 1),
    ("d6_support_exact_iff", 1),
    ("d6_exact_support", 1),
    ("d6_relevance", 1),
    ("d6_sharing_zero_support", 2)
  ];
  val _ = List.app (fn (name, expected) =>
    let val ths = Proof_Context.get_thms @{context} name;
        val _ = if length ths = expected then () else error ("Fact count: " ^ name);
        val _ = List.app (fn (i,th) =>
          let val os = Thm_Deps.all_oracles [th];
              val tag = name ^ "[" ^ string_of_int (i+1) ^ "]";
              val _ = writeln ("D6_STATEMENT " ^ tag ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} th));
              val _ = writeln ("D6_ORACLE " ^ tag ^ " count=" ^ string_of_int (length os));
              val _ = writeln ("D6_PREMISES " ^ tag ^ " count=" ^ string_of_int (Thm.nprems_of th));
          in if null os then () else error ("Oracle dependency: " ^ tag) end)
          (map_index I ths)
    in () end) d6_roots;
  val _ = writeln "D6_ROOT_ORACLE_COMPLETE Support";
  val d6_thy = @{theory RI_RW6_D6_Ren_Support};
  val d6_parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of d6_thy));
  val d6_new_ax = filter_out (Symtab.defined d6_parent_ax o fst) (Theory.all_axioms_of d6_thy);
  val d6_defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of d6_thy)));
  val d6_bad = filter_out (Symtab.defined d6_defs o fst) d6_new_ax;
  val _ = List.app (fn (name,t) => writeln ("D6_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined d6_defs name) ^ " " ^ Syntax.string_of_term @{context} t)) d6_new_ax;
  val _ = writeln ("D6_NEW_AXIOM_COUNT " ^ string_of_int (length d6_new_ax) ^ " unclassified=" ^ string_of_int (length d6_bad));
  val _ = if null d6_bad then () else error "Unclassified new axiom";
  val _ = writeln "D6_NEW_AXIOM_INVENTORY_COMPLETE Support";
\<close>

end
