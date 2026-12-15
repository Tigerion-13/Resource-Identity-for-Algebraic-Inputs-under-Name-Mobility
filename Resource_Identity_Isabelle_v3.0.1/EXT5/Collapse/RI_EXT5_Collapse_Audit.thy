theory RI_EXT5_Collapse_Audit
  imports RI_EXT5_Collapse
begin

ML \<open>
  val roots = ["ri_ext_name_poly_normalization", "ri_ext_occ_iso_sharing_iso",
    "ri_ext_collapse_def", "ri_ext_collapse_class", "ri_ext_collapse_surjective",
    "ri_ext_collapse_equivariant", "ri_ext_collapse_support"];
  val _ = List.app (fn n =>
    let val ts = Proof_Context.get_thms @{context} n;
        val _ = if length ts = 1 then () else error ("Fact count " ^ n);
        val t = hd ts;
        val os = Thm_Deps.all_oracles [t];
        val _ = writeln ("EXT5_COLLAPSE_STATEMENT " ^ n ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} t));
        val _ = writeln ("EXT5_COLLAPSE_ORACLE " ^ n ^ " count=" ^ string_of_int (length os));
    in if null os then () else error ("Oracle dependency " ^ n) end) roots;
  val thy = @{theory RI_EXT5_Collapse};
  val parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of thy));
  val new_ax = filter_out (Symtab.defined parent_ax o fst) (Theory.all_axioms_of thy);
  val defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of thy)));
  val bad = filter_out (Symtab.defined defs o fst) new_ax;
  val _ = List.app (fn (n,t) => writeln ("EXT5_COLLAPSE_NEW_AXIOM " ^ n ^ " " ^ Syntax.string_of_term @{context} t)) new_ax;
  val _ = writeln ("EXT5_COLLAPSE_NEW_AXIOM_COUNT " ^ string_of_int (length new_ax) ^ " unclassified=" ^ string_of_int (length bad));
  val _ = if null bad then () else error "Unclassified axiom";
  val _ = writeln "EXT5_COLLAPSE_AUDIT_COMPLETE";
\<close>

end
