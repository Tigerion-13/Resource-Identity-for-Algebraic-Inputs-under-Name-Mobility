theory RI_R15_F1_Audit
  imports RI_R15_F1_Reflection "RI_R11_Resource_Identity.RI_R11_Audit"
begin

ML \<open>
  val r15_roots = [
    "r15_norm_on",
    "r15_norm_off",
    "r15_norm_eq_iff",
    "r15_norm_idem",
    "r15_generated_vars",
    "r15_hom_norm",
    "r15_hom_morphism",
    "r15_hom_fixed",
    "r15_morphism_image",
    "r15_hom_into",
    "r15_hom_identity",
    "r15_hom_comp",
    "r15_comp_left_identity",
    "r15_comp_right_identity",
    "r15_comp_assoc",
    "r15_generated_hom_identity",
    "r15_generated_hom_comp",
    "r15_reflect_generated",
    "r15_unit_hom",
    "r15_reflect_hom",
    "r15_unit_natural",
    "r15_reflection_unique_normalized",
    "r15_inverted_iff_image",
    "r15_unit_inverted",
    "r15_reflect_comp",
    "r15_local_unit_inverse"];
  val _ = List.app (fn n =>
    let val ts = Proof_Context.get_thms @{context} n;
        val _ = if length ts = 1 then () else error ("R15 fact count " ^ n);
        val _ = List.app (fn t =>
          let val os = Thm_Deps.all_oracles [t];
              val _ = writeln ("R15_STATEMENT " ^ n ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} t));
              val _ = writeln ("R15_ORACLE " ^ n ^ " count=" ^ string_of_int (length os));
              val _ = writeln ("R15_PREMISES " ^ n ^ " count=" ^ string_of_int (Thm.nprems_of t));
          in if null os then () else error ("Oracle dependency " ^ n) end) ts;
    in () end) r15_roots;
  val r15_thy = Proof_Context.theory_of @{context};
  val r15_parent_ax = Symtab.make_set (map fst (Theory.all_axioms_of @{theory RI_R11_Audit}));
  val r15_new_ax = filter_out (Symtab.defined r15_parent_ax o fst) (Theory.all_axioms_of r15_thy);
  val r15_defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of r15_thy)));
  val r15_bad = filter_out (Symtab.defined r15_defs o fst) r15_new_ax;
  val _ = List.app (fn (n,t) => writeln ("R15_NEW_AXIOM " ^ n ^ " registered_definition=" ^ Bool.toString (Symtab.defined r15_defs n) ^ " " ^ Syntax.string_of_term @{context} t)) r15_new_ax;
  val _ = writeln ("R15_NEW_AXIOM_COUNT " ^ string_of_int (length r15_new_ax) ^ " unclassified=" ^ string_of_int (length r15_bad));
  val _ = if null r15_bad then () else error "Unclassified R15 axiom registration";
  val _ = writeln "R15_F1_AUDIT_COMPLETE";
\<close>

end
