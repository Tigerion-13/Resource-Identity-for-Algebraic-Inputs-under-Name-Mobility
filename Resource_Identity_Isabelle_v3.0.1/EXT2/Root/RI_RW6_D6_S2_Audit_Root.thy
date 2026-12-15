theory RI_RW6_D6_S2_Audit_Root
  imports RI_RW6_D6_S2_Root
begin

declare [[show_types = true]]

ML \<open>
  val roots = [
    ("d6s2_root_transport_exists", 2),
    ("d6s2_root_transport", 4),
    ("ri_paper_ewbc_name_substitution", 4),
    ("d6s2_ewbc_name_substitution_exists", 2)
  ];
  val inherited = [
    ("ri_paper_root_full_abstraction", 1),
    ("ri_root_nwss_name_perm", 1),
    ("ri_root_nwss_ext", 1),
    ("ri_proc_subst_extension_id", 1),
    ("ri_proc_subst_unique", 1),
    ("ri_nwss_equiv_is_nwss", 1),
    ("ri_nwss_equiv_greatest", 1),
    ("ri_nwss_union_closed", 1)
  ];
  val _ = List.app (fn (name, expected) =>
    let val ths = Proof_Context.get_thms @{context} name;
        val _ = if length ths = 1 then () else error ("Fact count: " ^ name);
        val th = hd ths;
        val os = Thm_Deps.all_oracles [th];
        val tag = name ^ "[1]";
        val _ = writeln ("D6S2_STATEMENT " ^ tag ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} th));
        val _ = writeln ("D6S2_ORACLE " ^ tag ^ " count=" ^ string_of_int (length os));
        val n = Thm.nprems_of th;
        val _ = writeln ("D6S2_PREMISES " ^ tag ^ " count=" ^ string_of_int n);
        val _ = if n = expected then () else error ("Premise count: " ^ tag);
    in if null os then () else error ("Oracle dependency: " ^ tag) end) roots;
  val _ = writeln "D6S2_ROOT_ORACLE_COMPLETE Root";
  val thy = @{theory RI_RW6_D6_S2_Root};
  val parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of thy));
  val new_ax = filter_out (Symtab.defined parent_ax o fst) (Theory.all_axioms_of thy);
  val defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of thy)));
  val _ = List.app (fn (name,t) => writeln ("D6S2_NEW_AXIOM " ^ name ^ " registered_definition=" ^
    Bool.toString (Symtab.defined defs name) ^ " " ^ Syntax.string_of_term @{context} t)) new_ax;
  val _ = writeln ("D6S2_NEW_AXIOM_COUNT " ^ string_of_int (length new_ax) ^ " unclassified=" ^
    string_of_int (length (filter_out (Symtab.defined defs o fst) new_ax)));
  val _ = if null new_ax then () else error "Unexpected new axiom registration";
  val _ = writeln "D6S2_NEW_AXIOM_INVENTORY_COMPLETE Root";
  val _ = List.app (fn (name,expected) =>
    let val ths = Proof_Context.get_thms @{context} name;
        val _ = if length ths = expected then () else error ("Inherited count: " ^ name);
        val _ = List.app (fn (i,th) =>
          let val tag = name ^ "[" ^ string_of_int (i+1) ^ "]";
              val os = Thm_Deps.all_oracles [th];
              val _ = writeln ("D6S2_INHERITED " ^ tag ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} th));
              val _ = writeln ("D6S2_INHERITED_ORACLE " ^ tag ^ " count=" ^ string_of_int (length os));
          in if null os then () else error ("Inherited oracle: " ^ tag) end)
          (map_index I ths)
    in () end) inherited;
  val _ = writeln "D6S2_INHERITED_COMPLETE Root";
\<close>

end
