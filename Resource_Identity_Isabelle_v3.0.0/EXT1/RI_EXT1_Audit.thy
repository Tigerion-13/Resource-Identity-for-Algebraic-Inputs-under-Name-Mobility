theory RI_EXT1_Audit
  imports RI_EXT1_Dimension
begin

ML \<open>
  val ext_roots = [
    "ri_ext_input_dimension",
    "ri_ext_aggregate_dimension",
    "ri_ext_resource_grade",
    "ri_ext_same_fibre_grade",
    "ri_ext_pull_payload",
    "ri_ext_aggregate_mobility_dimension",
    "ri_ext_var_grade",
    "ri_ext_forwarding_dimension",
    "ri_ext_forwarding_chain",
    "ri_ext_forwarding_reduction"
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
  val ext_thys = [@{theory RI_EXT1_Dimension}];
  val _ = List.app (fn thy =>
    let val parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of thy));
        val new_ax = filter_out (Symtab.defined parent_ax o fst) (Theory.all_axioms_of thy);
        val defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of thy)));
        val _ = List.app (fn (name,t) => writeln ("EXT_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined defs name) ^ " " ^ Syntax.string_of_term @{context} t)) new_ax;
        val unclassified = length (filter_out (Symtab.defined defs o fst) new_ax);
    in writeln ("EXT_NEW_AXIOM_COUNT " ^ string_of_int (length new_ax) ^ " unclassified=" ^ string_of_int unclassified) end) ext_thys;
  val _ = writeln "EXT_ORACLE_AUDIT_COMPLETE EXT1";
\<close>

end
