theory RI_RW6_D5_Audit_T2
  imports RI_RW6_D5_T2
begin

ML \<open>
  val d5_roots = [
    "ri_paper_occurrence_equational_characterization",
    "rw5_t2_five_way"
  ];
  val _ = List.app (fn name =>
    let val ths = Proof_Context.get_thms @{context} name;
        val _ = if null ths then error ("Empty fact bundle: " ^ name) else ();
        val _ = List.app (fn (i,th) =>
          let val os = Thm_Deps.all_oracles [th];
              val tag = name ^ "[" ^ string_of_int (i+1) ^ "]";
              val _ = writeln ("D5_STATEMENT " ^ tag ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} th));
              val _ = writeln ("D5_ORACLE " ^ tag ^ " count=" ^ string_of_int (length os));
              val n = Thm.nprems_of th;
              val _ = writeln ("D5_PREMISES " ^ tag ^ " count=" ^ string_of_int n);
              val _ = if n = 3 then () else error ("Unexpected public premise count: " ^ tag);
          in if null os then () else error ("Oracle dependency: " ^ tag) end)
          (map_index I ths)
    in () end) d5_roots;
  val _ = writeln "D5_ROOT_ORACLE_COMPLETE T2";
  val d5_thy = @{theory RI_RW6_D5_T2};
  val d5_parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of d5_thy));
  val d5_new_ax = filter_out (Symtab.defined d5_parent_ax o fst) (Theory.all_axioms_of d5_thy);
  val d5_defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of d5_thy)));
  val _ = List.app (fn (name,t) => writeln ("D5_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined d5_defs name) ^ " " ^ Syntax.string_of_term @{context} t)) d5_new_ax;
  val _ = writeln ("D5_NEW_AXIOM_COUNT " ^ string_of_int (length d5_new_ax) ^ " unclassified=" ^ string_of_int (length (filter_out (Symtab.defined d5_defs o fst) d5_new_ax)));
  val _ = if null d5_new_ax then () else error "Unexpected new axiom registration";
  val _ = writeln "D5_NEW_AXIOM_INVENTORY_COMPLETE T2";
  val original_public = Proof_Context.get_thms @{context} "ri_paper_finite_input_full_abstraction";
  val original_core = Proof_Context.get_thms @{context} "ri_finite_input_full_abstraction";
  val _ = if length original_public = 3 andalso length original_core = 3 then ()
    else error "Unexpected original T2 fact count";
  val _ = List.app (fn (i,(p,c)) =>
    let val same = Thm.eq_thm_prop (p,c);
        val _ = writeln ("D5_T2_INTERFACE " ^ string_of_int (i+1) ^ " same_prop=" ^ Bool.toString same);
    in if same then () else error "Public/core T2 mismatch" end)
    (map_index I (original_public ~~ original_core));
  val _ = writeln "D5_T2_INTERFACE_COMPLETE";
\<close>

end
