theory RI_RW6_Audit_B02
  imports RI_RW6_Occurrence_Equations
begin

ML \<open>
  val d3_roots = ["rw6_eq_typed",
    "rw6_occ_leaf_variable_set",
    "rw3_pres_trans",
    "rw3_role_resource",
    "rw3_resource_role",
    "rw3_role_iso_iff",
    "rw3_bij_inverse",
    "rw3_swap_bij",
    "rw3_assoc_bij",
    "rw3_schema_add_assoc",
    "rw3_schema_mul_assoc",
    "rw3_schema_add_comm",
    "rw3_schema_mul_comm",
    "rw3_schema_neg_neg",
    "rw3_schema_neg_add",
    "rw3_schema_neg_mul",
    "rw3_schema_sound",
    "rw3_glue_bij",
    "rw3_role_iso_Add",
    "rw3_role_iso_Mul",
    "rw3_role_iso_Neg",
    "rw3_eq_role_sound",
    "rw3_equations_sound",
    "rw3_equations_sound_t2"];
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
  val _ = writeln "D3_ROOT_ORACLE_COMPLETE B02";
  val d3_thy = @{theory RI_RW6_Occurrence_Equations};
  val d3_parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of d3_thy));
  val d3_new_ax = filter_out (Symtab.defined d3_parent_ax o fst) (Theory.all_axioms_of d3_thy);
  val d3_defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of d3_thy)));
  val _ = List.app (fn (name,t) => writeln ("D3_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined d3_defs name) ^ " " ^ Syntax.string_of_term @{context} t)) d3_new_ax;
  val _ = writeln ("D3_NEW_AXIOM_COUNT " ^ string_of_int (length d3_new_ax) ^ " unclassified=" ^ string_of_int (length (filter_out (Symtab.defined d3_defs o fst) d3_new_ax)));
  val _ = writeln "D3_NEW_AXIOM_INVENTORY_COMPLETE B02";
\<close>

end
