theory RI_RW6_D6_S2_Audit_Fresh
  imports RI_RW6_D6_S2_Fresh
begin

declare [[show_types = true]]

ML \<open>
  val roots = [
    ("d6s2_fresh_copy", 2),
    ("d6s2_fresh_copy_typed", 2),
    ("d6s2_name_pair", 2),
    ("d6s2_perm_graph", 2),
    ("d6s2_name_comp", 2)
  ];
  val inherited = [
    ("ri_finite_fresh_chart_names", 1),
    ("ri_chart_align_finite", 1),
    ("ri_typed_map_perm", 1),
    ("ri_proc_subst_perm_result", 1),
    ("ri_proc_subst_comp", 1)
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
  val _ = writeln "D6S2_ROOT_ORACLE_COMPLETE Fresh";
  val thy = @{theory RI_RW6_D6_S2_Fresh};
  val parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of thy));
  val new_ax = filter_out (Symtab.defined parent_ax o fst) (Theory.all_axioms_of thy);
  val defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of thy)));
  val _ = List.app (fn (name,t) => writeln ("D6S2_NEW_AXIOM " ^ name ^ " registered_definition=" ^
    Bool.toString (Symtab.defined defs name) ^ " " ^ Syntax.string_of_term @{context} t)) new_ax;
  val _ = writeln ("D6S2_NEW_AXIOM_COUNT " ^ string_of_int (length new_ax) ^ " unclassified=" ^
    string_of_int (length (filter_out (Symtab.defined defs o fst) new_ax)));
  val _ = if null new_ax then () else error "Unexpected new axiom registration";
  val _ = writeln "D6S2_NEW_AXIOM_INVENTORY_COMPLETE Fresh";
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
  val _ = writeln "D6S2_INHERITED_COMPLETE Fresh";
\<close>

end
