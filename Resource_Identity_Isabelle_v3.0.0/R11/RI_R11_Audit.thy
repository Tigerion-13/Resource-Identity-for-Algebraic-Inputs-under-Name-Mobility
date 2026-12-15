theory RI_R11_Audit
  imports RI_R11_Matching_Count RI_R11_Alias RI_R11_Reflection "RI_R6_Completion.RI_R6_Audit"
begin

ML \<open>
  val roots = [
    ("r11_kernel_factor", 1),
    ("r11_rename_factor", 1),
    ("ri_r11_alias_monotone", 1),
    ("ri_r11_alias_kernel_iff", 1),
    ("ri_r11_alias_inclusions", 2),
    ("ri_r11_algebra_alias_monotone", 1),
    ("r11_alias_rep_mem", 1),
    ("r11_alias_rep_kernel", 1),
    ("ri_r11_alias_typed_realization", 1),
    ("ri_r11_alias_upward_closed", 1),
    ("ri_r11_alias_zero_pad", 1),
    ("ri_r11_alias_occ_never", 1),
    ("ri_r11_alias_no_least", 1),
    ("ri_r11_typed_alias_monotone", 1),
    ("r11_factor_at", 1),
    ("r11_factor_unique", 1),
    ("r11_kernel_compatible", 1),
    ("r11_discrete_compatible", 1),
    ("r11_compatible_sandwich", 2),
    ("r11_class_eq", 1),
    ("r11_class_incidence", 1),
    ("r11_refinement_at", 1),
    ("r11_refinement_onto", 1),
    ("r11_refinement_incidence", 1),
    ("r11_refinement_poly", 1),
    ("r11_refinement_comp", 1),
    ("r11_refinement_injective_iff", 1),
    ("r11_discrete_mu", 1),
    ("r11_sharing_mu", 1),
    ("r11_extremal_presentations", 3),
    ("r11_compatible_relabel", 1),
    ("r11_enabled_coarsen", 1),
    ("r11_enabled_reflect_injective", 1),
    ("r11_fibre_image", 1),
    ("r11_coarsening_fibre_card", 1),
    ("r11_noninjective_card", 1),
    ("r11_self_enabled", 1),
    ("r11_no_match_smaller", 1),
    ("r11_strict_coarsening_witness", 1),
    ("ri_r11_partition_enabling", 1),
    ("ri_r11_partition_fibre_card", 1),
    ("ri_r11_partition_strict", 1),
    ("r11_collapse_resource_at", 1),
    ("r11_collapse_resource_onto", 1),
    ("r11_collapse_resource_inc", 1),
    ("r11_collapse_resource_inj_iff", 1),
    ("ri_r11_enabled_occ_sharing", 1),
    ("ri_r11_executability_separation", 1),
    ("ri_r11_mobility_separation", 1),
    ("r11_zero_packet_adm", 1),
    ("ri_r11_typed_separation", 1),
    ("r11_occ_moved_fibre", 1),
    ("ri_r11_sharing_moved_demand", 1),
    ("ri_r11_mobility_identification", 1),
    ("ri_r11_occ_sharing_identification", 1),
    ("ri_r11_occ_sharing_inclusion", 1),
    ("ri_r11_sharing_poly_inclusion", 1),
    ("r11_occ_iso_card", 1),
    ("ri_r11_occ_sharing_strict", 1),
    ("ri_r11_sharing_poly_strict", 1),
    ("ri_r11_hierarchy", 2),
    ("ri_r11_typed_inclusions", 2),
    ("ri_r11_typed_strict_witnesses", 1),
    ("ri_r11_unit_hierarchy", 2),
    ("r11_matchings_finite", 1),
    ("r11_matching_normalize", 1),
    ("r11_matching_nonempty", 1),
    ("r11_card_disjoint_union", 1),
    ("r11_card_pairs", 1),
    ("r11_matchings_insert_bij", 1),
    ("r11_matching_insert_count", 1),
    ("r11_falling_zero", 1),
    ("r11_fibre_delete", 1),
    ("r11_fibre_insert_card", 1),
    ("r11_matching_count_on", 1),
    ("ri_r11_ambient_matching_count", 1),
    ("ri_r11_sharing_ambient_count", 1),
    ("r11_fibre_union", 1),
    ("ri_r11_occ_moved_demand", 1),
    ("ri_r11_moved_sharing_count", 1),
    ("ri_r11_moved_occurrence_count", 1),
    ("r11_morphism_id", 1),
    ("r11_morphism_comp", 1),
    ("r11_morphism_cong", 1),
    ("r11_reflection_unit", 1),
    ("r11_reflection_factor", 3),
    ("ri_r11_reflection_universal", 1),
    ("ri_r11_reflection_arrow", 1),
    ("ri_r11_generated_canonical", 1),
    ("ri_r11_reflection_generated", 1),
    ("ri_r11_generated_base_change", 1),
    ("ri_r11_base_change_comparison", 1),
    ("ri_r11_base_change_naturality", 3),
    ("ri_r11_comparison_bij_iff", 1),
    ("ri_r11_comparison_iso_iff", 1),
    ("ri_r11_comparison_inverse", 3),
    ("ri_r11_reflection_sharing", 1)];
  val _ = List.app (fn (n,k) =>
    let val ts = Proof_Context.get_thms @{context} n;
        val _ = if length ts = k then () else error ("R11 fact count " ^ n);
        val _ = List.app (fn (i,t) =>
          let val tag = n ^ "[" ^ string_of_int (i+1) ^ "]";
              val os = Thm_Deps.all_oracles [t];
              val _ = writeln ("R11_STATEMENT " ^ tag ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} t));
              val _ = writeln ("R11_ORACLE " ^ tag ^ " count=" ^ string_of_int (length os));
              val _ = writeln ("R11_PREMISES " ^ tag ^ " count=" ^ string_of_int (Thm.nprems_of t));
          in if null os then () else error ("Oracle dependency " ^ tag) end) (map_index I ts);
    in () end) roots;
  val thy = Proof_Context.theory_of @{context};
  val baseline = [@{theory RI_R6_Audit}, @{theory RI_EXT5_Collapse}, @{theory RI_RW6_D6_Ren_Bridge}];
  val parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) baseline);
  val new_ax = filter_out (Symtab.defined parent_ax o fst) (Theory.all_axioms_of thy);
  val defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of thy)));
  val bad = filter_out (Symtab.defined defs o fst) new_ax;
  val _ = List.app (fn (n,t) => writeln ("R11_NEW_AXIOM " ^ n ^ " registered_definition=" ^ Bool.toString (Symtab.defined defs n) ^ " " ^ Syntax.string_of_term @{context} t)) new_ax;
  val _ = writeln ("R11_NEW_AXIOM_COUNT " ^ string_of_int (length new_ax) ^ " unclassified=" ^ string_of_int (length bad));
  val _ = if null bad then () else error "Unclassified R11 axiom registration";
  val _ = writeln "R11_AUDIT_COMPLETE";
\<close>

end
