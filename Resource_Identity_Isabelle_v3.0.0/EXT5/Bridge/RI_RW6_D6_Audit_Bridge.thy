theory RI_RW6_D6_Audit_Bridge
  imports RI_RW6_D6_Ren_Bridge
begin
ML \<open>
  val d6_roots = [
    ("d6_obs_class_bridge", 1),
    ("d6_typed_class_eq", 1),
    ("d6_act_restricted", 1),
    ("d6_typed_act_class", 1),
    ("d6_typed_ewbc_rename", 1),
    ("d6_typed_observational_naturality", 1),
    ("d6_typed_act_id", 1),
    ("d6_typed_act_comp", 1),
    ("d6_unit_context_dom", 1),
    ("d6_unit_typable", 1),
    ("d6_unit_equiv_iso", 1),
    ("d6_unit_obs_class", 1),
    ("d6_unit_observational_relevance", 3)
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
  val _ = writeln "D6_ROOT_ORACLE_COMPLETE Bridge";
  val d6_thy = @{theory RI_RW6_D6_Ren_Bridge};
  val d6_parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of d6_thy));
  val d6_new_ax = filter_out (Symtab.defined d6_parent_ax o fst) (Theory.all_axioms_of d6_thy);
  val d6_defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of d6_thy)));
  val d6_bad = filter_out (Symtab.defined d6_defs o fst) d6_new_ax;
  val _ = List.app (fn (name,t) => writeln ("D6_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined d6_defs name) ^ " " ^ Syntax.string_of_term @{context} t)) d6_new_ax;
  val _ = writeln ("D6_NEW_AXIOM_COUNT " ^ string_of_int (length d6_new_ax) ^ " unclassified=" ^ string_of_int (length d6_bad));
  val _ = if null d6_bad then () else error "Unclassified new axiom";
  val _ = writeln "D6_NEW_AXIOM_INVENTORY_COMPLETE Bridge";
  val pub = Proof_Context.get_thms @{context} "ri_paper_finite_input_full_abstraction";
  val core = Proof_Context.get_thms @{context} "ri_finite_input_full_abstraction";
  val _ = if length pub = 3 andalso length core = 3 then () else error "T2 fact count";
  val _ = List.app (fn (i,(p,c)) =>
    let val same = Thm.eq_thm_prop (p,c);
        val _ = writeln ("D6_T2_INTERFACE " ^ string_of_int (i+1) ^ " same_prop=" ^ Bool.toString same);
    in if same then () else error "T2 interface mismatch" end) (map_index I (pub ~~ core));
  val _ = writeln "D6_T2_INTERFACE_COMPLETE";
\<close>

end
