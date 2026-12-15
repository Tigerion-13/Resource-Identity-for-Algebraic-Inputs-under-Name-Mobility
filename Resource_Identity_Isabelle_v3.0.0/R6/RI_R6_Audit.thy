theory RI_R6_Audit
  imports RI_R6_Occurrence_Essential RI_R6_Selected_Uniform
begin

ML \<open>
  val roots = [
    "r6_probe_reindex",
    "r6_probe_value",
    "r6_probe_binary_left",
    "r6_probe_binary",
    "r6_probe_neg",
    "r6_probe_prefix",
    "r6_occ_binary",
    "r6_occ_probe_all",
    "r6_occ_probe",
    "r6_probe_essential",
    "ri_r6_occurrence_roles_essential",
    "ri_r6_occurrence_resources_essential",
    "r6_canonical_step_graph",
    "r6_fixed_partial_graph",
    "r6_canonical_complete_graph",
    "ri_r6_boundary_uniform",
    "ri_r6_boundary_uniform_external",
    "ri_r6_selected_uniform"];
  val _ = List.app (fn n =>
    let val ts = Proof_Context.get_thms @{context} n;
        val _ = if length ts = 1 then () else error ("Fact count " ^ n);
        val t = hd ts;
        val os = Thm_Deps.all_oracles [t];
        val _ = writeln ("R6_STATEMENT " ^ n ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} t));
        val _ = writeln ("R6_ORACLE " ^ n ^ " count=" ^ string_of_int (length os));
    in if null os then () else error ("Oracle dependency " ^ n) end) roots;
  val thy = Proof_Context.theory_of @{context};
  val parent_ax = Symtab.make_set (map fst (Theory.all_axioms_of @{theory RI_EXT6_Operational}));
  val new_ax = filter_out (Symtab.defined parent_ax o fst) (Theory.all_axioms_of thy);
  val defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of thy)));
  val bad = filter_out (Symtab.defined defs o fst) new_ax;
  val _ = List.app (fn (n,t) => writeln ("R6_NEW_AXIOM " ^ n ^ " " ^ Syntax.string_of_term @{context} t)) new_ax;
  val _ = writeln ("R6_NEW_AXIOM_COUNT " ^ string_of_int (length new_ax) ^ " unclassified=" ^ string_of_int (length bad));
  val _ = if null bad then () else error "Unclassified axiom";
  val _ = writeln "R6_AUDIT_COMPLETE";
\<close>

end
