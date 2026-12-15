theory RI_EXT3_Audit
  imports RI_EXT3_Resource_Transport
begin

ML \<open>
  val ext_roots = [
    "ext_fibre_finite",
    "ext_match_fibre_card",
    "ext_fibre_insert",
    "ext_match_from_card",
    "ext_enabled_iff_fibre_card",
    "ext_section_at",
    "ext_section_inj",
    "ext_section_image",
    "ext_section_normalize",
    "ext_section_exists",
    "ext_finite_functions",
    "ext_sections_finite",
    "ext_section_contains_iff",
    "ext_thin_match",
    "ext_thin_characterization",
    "ext_thin_residual",
    "ext_thin_exact_iff",
    "ext_thin_omitted_card",
    "ext_section_compose",
    "ext_section_factor",
    "ext_sections_insert_bij",
    "ext_sections_card",
    "ext_enabled_quotient",
    "ri_ext_acquisition_enabling",
    "ri_ext_enabled_mobility",
    "ri_ext_occ_resources",
    "ri_ext_occ_move",
    "ri_ext_occ_transport",
    "ri_ext_occ_aggregate",
    "ri_ext_sharing_demand",
    "ri_ext_sharing_thinnings",
    "ri_ext_section_payload",
    "ext_packet_relabel_adm",
    "ext_match_payload",
    "ext_packet_selected",
    "ri_ext_selected_vsync",
    "ri_ext_flat_vsync_from_counts"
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
  val ext_thys = [@{theory RI_EXT3_Finite_Matching}, @{theory RI_EXT3_Resource_Transport}];
  val _ = List.app (fn thy =>
    let val parent_ax = Symtab.make_set (maps (map fst o Theory.all_axioms_of) (Theory.parents_of thy));
        val new_ax = filter_out (Symtab.defined parent_ax o fst) (Theory.all_axioms_of thy);
        val defs = Symtab.make_set (map snd (Defs.dest_constdefs [] (Theory.defs_of thy)));
        val _ = List.app (fn (name,t) => writeln ("EXT_NEW_AXIOM " ^ name ^ " registered_definition=" ^ Bool.toString (Symtab.defined defs name) ^ " " ^ Syntax.string_of_term @{context} t)) new_ax;
        val unclassified = length (filter_out (Symtab.defined defs o fst) new_ax);
    in writeln ("EXT_NEW_AXIOM_COUNT " ^ string_of_int (length new_ax) ^ " unclassified=" ^ string_of_int unclassified) end) ext_thys;
  val _ = writeln "EXT_ORACLE_AUDIT_COMPLETE EXT3";
\<close>

end
