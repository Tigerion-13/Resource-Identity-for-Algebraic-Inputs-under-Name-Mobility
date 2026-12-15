theory RI_EXT5_Free_Audit
  imports RI_EXT5_Free_Universal
begin

ML \<open>
  val roots = [
    "ri_ext_finite_restrict",
    "ri_ext_finite_label_injection",
    "ri_ext_swap_perm",
    "ri_ext_perm_extend",
    "ri_ext_role_labels_all",
    "ri_ext_role_labels",
    "ri_ext_linear_bij",
    "ri_ext_linear_iso",
    "ri_ext_linear_rename",
    "ri_ext_linearize",
    "ri_ext_linear_representation_unique",
    "ri_ext_free_class_self",
    "ri_ext_free_class_eq",
    "ri_ext_free_lift_class",
    "ri_ext_free_respects",
    "ri_ext_free_rel_left",
    "ri_ext_free_act_class",
    "ri_ext_free_spaceI",
    "ri_ext_free_spaceE",
    "ri_ext_free_closed",
    "ri_ext_free_agreement",
    "ri_ext_free_identity",
    "ri_ext_free_composition",
    "ri_ext_free_unit_perm",
    "ri_ext_free_rank_class",
    "ri_ext_lin_spaceI",
    "ri_ext_lin_spaceE",
    "ri_ext_lin_generated",
    "ri_ext_lin_perm_closed",
    "ri_ext_perm_support_iff",
    "ri_ext_lin_support_finite",
    "ri_ext_lin_support_fixed",
    "ri_ext_lin_support_card",
    "ri_ext_occ_free_sound",
    "ri_ext_occ_free_complete",
    "ri_ext_free_to_occ_class",
    "ri_ext_free_to_occ_bij",
    "ri_ext_free_to_occ_equivariant",
    "ri_ext_free_rank_model.rank_class",
    "ri_ext_free_rank_model.rank_invariant",
    "ri_ext_free_rank_model.no_sharing_iso",
    "ri_ext_finite_update",
    "ri_ext_support_transfer",
    "ri_ext_free_universal.f_agreement",
    "ri_ext_free_universal.extension_class",
    "ri_ext_free_universal.extension_closed",
    "ri_ext_free_universal.extension_unit",
    "ri_ext_free_universal.extension_equivariant",
    "ri_ext_free_universal.extension_unique"];
  val _ = List.app (fn n =>
    let val ts = Proof_Context.get_thms @{context} n;
        val _ = if length ts = 1 then () else error ("Fact count " ^ n);
        val t = hd ts;
        val os = Thm_Deps.all_oracles [t];
        val _ = writeln ("EXT5_FREE_STATEMENT " ^ n ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} t));
        val _ = writeln ("EXT5_FREE_ORACLE " ^ n ^ " count=" ^ string_of_int (length os));
    in if null os then () else error ("Oracle dependency " ^ n) end) roots;
  val thy = @{theory RI_EXT5_Free_Universal};
  val parent_ax = Symtab.make_set (map fst (Theory.all_axioms_of @{theory RI_EXT5_Obstruction}));
  val new_ax = filter_out (Symtab.defined parent_ax o fst) (Theory.all_axioms_of thy);
  val defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of thy)));
  val bad = filter_out (Symtab.defined defs o fst) new_ax;
  val _ = List.app (fn (n,t) => writeln ("EXT5_FREE_NEW_AXIOM " ^ n ^ " " ^ Syntax.string_of_term @{context} t)) new_ax;
  val _ = writeln ("EXT5_FREE_NEW_AXIOM_COUNT " ^ string_of_int (length new_ax) ^ " unclassified=" ^ string_of_int (length bad));
  val _ = if null bad then () else error "Unclassified axiom";
  val _ = writeln "EXT5_FREE_AUDIT_COMPLETE";
\<close>

end
