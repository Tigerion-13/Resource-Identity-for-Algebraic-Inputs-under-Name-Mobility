theory RI_EXT4_Paper_Interface
  imports "RI_EXT4_Preservation.RI_EXT4_Typed_Preservation" "RI_RW6_D6_S2_Root.RI_RW6_D6_S2_Root"
begin

text \<open>Only imports and aliases, not a new axiomatic interface. The
following facts remain proof candidates until an actual build succeeds.\<close>
lemmas ri_ext_paper_dimension = ri_ext_input_dimension ri_ext_aggregate_dimension
  ri_ext_resource_grade ri_ext_same_fibre_grade ri_ext_forwarding_dimension ri_ext_forwarding_reduction ri_ext_forwarding_chain
lemmas ri_ext_paper_mobility = ri_paper_ewbc_name_substitution d6s2_ewbc_name_substitution_exists
lemmas ri_ext_paper_enabling = ri_ext_acquisition_enabling ri_ext_enabled_mobility ri_ext_flat_vsync_from_counts
lemmas ri_ext_paper_transport = ri_ext_occ_transport ri_ext_occ_aggregate ri_ext_sharing_thinnings
  ext_thin_residual ext_thin_exact_iff ext_thin_omitted_card ext_sections_card ext_section_compose ext_section_factor
lemmas ri_ext_paper_preservation = ri_ext_uniform_preservation ri_ext_every_section_preserves
  ri_ext_typed_fixed_payload ri_ext_typed_uniform_preservation ri_ext_typed_every_section

ML \<open>
  val roots = ["ri_ext_paper_dimension", "ri_ext_paper_mobility", "ri_ext_paper_enabling", "ri_ext_paper_transport", "ri_ext_paper_preservation"];
  val _ = List.app (fn n => List.app (fn (i,t) =>
    let val os = Thm_Deps.all_oracles [t];
        val tag = n ^ "[" ^ string_of_int (i+1) ^ "]";
        val _ = writeln ("EXT_PUBLIC_STATEMENT " ^ tag ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} t));
        val _ = writeln ("EXT_PUBLIC_ORACLE " ^ tag ^ " count=" ^ string_of_int (length os));
    in if null os then () else error ("Oracle dependency " ^ tag) end)
    (map_index I (Proof_Context.get_thms @{context} n))) roots;
  val _ = writeln "EXT_PUBLIC_AUDIT_COMPLETE";
\<close>

end
