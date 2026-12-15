theory RI_RW6_D6_Audit_Action
  imports RI_RW6_D6_Ren_Action
begin
ML \<open>
  val d6_roots = [
    ("d6_names_Leaf", 1),
    ("d6_names_Add", 1),
    ("d6_names_Mul", 1),
    ("d6_names_Neg", 1),
    ("d6_rename_identity", 1),
    ("d6_rename_composition", 1),
    ("d6_rename_agreement", 1),
    ("d6_names_image", 1),
    ("d6_roles_image", 1),
    ("d6_occ_resources", 1),
    ("d6_occ_resource_poly", 1),
    ("d6_occ_resource_incidence", 1),
    ("d6_sharing_carrier_image", 1),
    ("d6_name_poly_rename", 1),
    ("d6_role_iso_rename", 1),
    ("d6_iso_rename", 1),
    ("d6_iso_names", 1)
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
  val _ = writeln "D6_ROOT_ORACLE_COMPLETE Action";
  val d6_thy = @{theory RI_RW6_D6_Ren_Action};
  val d6_parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of d6_thy));
  val d6_new_ax = filter_out (Symtab.defined d6_parent_ax o fst) (Theory.all_axioms_of d6_thy);
  val d6_defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of d6_thy)));
  val d6_bad = filter_out (Symtab.defined d6_defs o fst) d6_new_ax;
  val _ = List.app (fn (name,t) => writeln ("D6_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined d6_defs name) ^ " " ^ Syntax.string_of_term @{context} t)) d6_new_ax;
  val _ = writeln ("D6_NEW_AXIOM_COUNT " ^ string_of_int (length d6_new_ax) ^ " unclassified=" ^ string_of_int (length d6_bad));
  val _ = if null d6_bad then () else error "Unclassified new axiom";
  val _ = writeln "D6_NEW_AXIOM_INVENTORY_COMPLETE Action";
  (* Optional existing interface recovery: missing binding is reported, not invented. *)
  val d6_old_names = ["ri_rename_def", "ri_rename_Leaf", "ri_rename_Add", "ri_rename_Mul", "ri_rename_Neg", "ri_rename_comp", "ri_incidence_mobility", "ri_input_ewbc_def", "ri_input_uniform_def", "ri_typed_map_def", "ri_subst_fresh_decl", "ri_dim_one_def", "ri_dim_mul_def", "ri_paper_uniform_presentation_mobility", "ri_paper_root_full_abstraction", "ri_if8_root_context_closure", "ri_if9c_paper_greatest", "ri_paper_nwss_union", "ri_paper_pack_nwss", "ri_paper_demand_alpha_discharge"];
  val _ = List.app (fn name =>
    (case try (Proof_Context.get_thms @{context}) name of
      NONE => writeln ("D6_INTERFACE_MISSING " ^ name)
    | SOME ths => List.app (fn (i,th) =>
        writeln ("D6_INTERFACE " ^ name ^ "[" ^ string_of_int (i+1) ^ "] " ^ Pretty.string_of (Thm.pretty_thm @{context} th))) (map_index I ths))) d6_old_names;
  val _ = writeln "D6_INTERFACE_RECOVERY_COMPLETE";
\<close>

end
