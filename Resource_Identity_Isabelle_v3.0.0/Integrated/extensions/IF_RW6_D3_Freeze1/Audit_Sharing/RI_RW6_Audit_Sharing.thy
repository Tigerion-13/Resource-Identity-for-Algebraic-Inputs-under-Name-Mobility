theory RI_RW6_Audit_Sharing
  imports "RI_RW6_D2_Sharing.RI_RW6_Sharing"
begin

text \<open>D2 audit. Actual fact statements and per-fact transitive oracle counts;
  immediate recorded theorem dependencies and a new-theory axiom inventory. This does not
  establish global conservativity or a complete primitive kernel dependency graph.\<close>
ML \<open>
  val rw6_roots =
    ["rw6_sharing_role_incidence", "rw6_sharing_incidence_well_defined", "rw6_sharing_carrier", "rw6_sharing_unique_on",
     "rw6_sharing_bijection_witness", "rw6_name_poly_reindex", "rw6_name_poly_vars", "rw6_int_poly_eval_iff",
     "rw6_eval_on_domain", "rw6_int_poly_eval_on_set_iff", "rw6_int_poly_eval_finite_map_iff", "rw6_int_poly_reindex_preserves",
     "rw6_int_poly_reindex_reflects", "rw6_eval_name_poly", "rw6_sharing_iso_iff_names_poly", "rw6_input_equiv_sh_iff_names_poly",
     "rw6_name_poly_leaf", "rw6_name_poly_neg", "rw6_name_poly_add", "rw6_name_poly_mul",
     "rw6_zero_pad_poly", "rw6_zero_pad_names", "rw6_zero_pad_typed", "rw6_zero_pad_iso_iff",
     "rw6_distinct_zero_inputs", "rw6_pad_list_names", "rw6_pad_list_poly", "rw6_pad_list_typed",
     "rw6_pad_list_iso_iff", "rw6_zero_input_poly", "rw6_zero_pad_ewbc_iff", "rw6_distinct_zero_inputs_ewbc",
     "rw6_pad_list_ewbc_iff", "rw6_finite_pad_exists"];
  val _ = List.app (fn name =>
    let
      val ths = Proof_Context.get_thms @{context} name;
      val _ = if null ths then error ("Empty theorem bundle: " ^ name) else ();
      val _ = List.app (fn (i,th) =>
        let val os = Thm_Deps.all_oracles [th]
            val tag = name ^ "[" ^ string_of_int (i+1) ^ "]"
            val _ = writeln ("D2_STATEMENT " ^ tag ^ " " ^ Pretty.string_of (Thm.pretty_thm @{context} th))
            val _ = writeln ("D2_ORACLE " ^ tag ^ " count=" ^ string_of_int (length os))
        in if null os then () else error ("Oracle dependency: " ^ tag) end)
        (map_index I ths);
    in () end) rw6_roots;
  val _ = writeln "D2_ROOT_ORACLE_COMPLETE";
\<close>

ML \<open>
  val rw6_new_thy = @{theory RI_RW6_Sharing};
  val rw6_parent_ax = Symtab.make_set
    (maps (map fst o Theory.all_axioms_of) (Theory.parents_of rw6_new_thy));
  val rw6_new_ax = filter_out (Symtab.defined rw6_parent_ax o fst)
    (Theory.all_axioms_of rw6_new_thy);
  val rw6_defs = Symtab.make_set
    (map snd (Defs.dest_constdefs [] (Theory.defs_of rw6_new_thy)));
  val _ = List.app (fn (name, t) =>
    writeln ("D2_NEW_AXIOM " ^ name ^ " registered_definition=" ^
      Bool.toString (Symtab.defined rw6_defs name) ^ " " ^
      Syntax.string_of_term @{context} t)) rw6_new_ax;
  val rw6_unclassified = filter_out (Symtab.defined rw6_defs o fst) rw6_new_ax;
  val _ = writeln ("D2_NEW_AXIOM_COUNT " ^ string_of_int (length rw6_new_ax) ^
    " unclassified=" ^ string_of_int (length rw6_unclassified));
  val _ = writeln "D2_NEW_AXIOM_INVENTORY_COMPLETE";
\<close>

text \<open>Audit root rw6_sharing_role_incidence.\<close>
thm_deps rw6_sharing_role_incidence
thm_oracles rw6_sharing_role_incidence

text \<open>Audit root rw6_sharing_incidence_well_defined.\<close>
thm_deps rw6_sharing_incidence_well_defined
thm_oracles rw6_sharing_incidence_well_defined

text \<open>Audit root rw6_sharing_carrier.\<close>
thm_deps rw6_sharing_carrier
thm_oracles rw6_sharing_carrier

text \<open>Audit root rw6_sharing_unique_on.\<close>
thm_deps rw6_sharing_unique_on
thm_oracles rw6_sharing_unique_on

text \<open>Audit root rw6_sharing_bijection_witness.\<close>
thm_deps rw6_sharing_bijection_witness
thm_oracles rw6_sharing_bijection_witness

text \<open>Audit root rw6_name_poly_reindex.\<close>
thm_deps rw6_name_poly_reindex
thm_oracles rw6_name_poly_reindex

text \<open>Audit root rw6_name_poly_vars.\<close>
thm_deps rw6_name_poly_vars
thm_oracles rw6_name_poly_vars

text \<open>Audit root rw6_int_poly_eval_iff.\<close>
thm_deps rw6_int_poly_eval_iff
thm_oracles rw6_int_poly_eval_iff

text \<open>Audit root rw6_eval_on_domain.\<close>
thm_deps rw6_eval_on_domain
thm_oracles rw6_eval_on_domain

text \<open>Audit root rw6_int_poly_eval_on_set_iff.\<close>
thm_deps rw6_int_poly_eval_on_set_iff
thm_oracles rw6_int_poly_eval_on_set_iff

text \<open>Audit root rw6_int_poly_eval_finite_map_iff.\<close>
thm_deps rw6_int_poly_eval_finite_map_iff
thm_oracles rw6_int_poly_eval_finite_map_iff

text \<open>Audit root rw6_int_poly_reindex_preserves.\<close>
thm_deps rw6_int_poly_reindex_preserves
thm_oracles rw6_int_poly_reindex_preserves

text \<open>Audit root rw6_int_poly_reindex_reflects.\<close>
thm_deps rw6_int_poly_reindex_reflects
thm_oracles rw6_int_poly_reindex_reflects

text \<open>Audit root rw6_eval_name_poly.\<close>
thm_deps rw6_eval_name_poly
thm_oracles rw6_eval_name_poly

text \<open>Audit root rw6_sharing_iso_iff_names_poly.\<close>
thm_deps rw6_sharing_iso_iff_names_poly
thm_oracles rw6_sharing_iso_iff_names_poly

text \<open>Audit root rw6_input_equiv_sh_iff_names_poly.\<close>
thm_deps rw6_input_equiv_sh_iff_names_poly
thm_oracles rw6_input_equiv_sh_iff_names_poly

text \<open>Audit root rw6_name_poly_leaf.\<close>
thm_deps rw6_name_poly_leaf
thm_oracles rw6_name_poly_leaf

text \<open>Audit root rw6_name_poly_neg.\<close>
thm_deps rw6_name_poly_neg
thm_oracles rw6_name_poly_neg

text \<open>Audit root rw6_name_poly_add.\<close>
thm_deps rw6_name_poly_add
thm_oracles rw6_name_poly_add

text \<open>Audit root rw6_name_poly_mul.\<close>
thm_deps rw6_name_poly_mul
thm_oracles rw6_name_poly_mul

text \<open>Audit root rw6_zero_pad_poly.\<close>
thm_deps rw6_zero_pad_poly
thm_oracles rw6_zero_pad_poly

text \<open>Audit root rw6_zero_pad_names.\<close>
thm_deps rw6_zero_pad_names
thm_oracles rw6_zero_pad_names

text \<open>Audit root rw6_zero_pad_typed.\<close>
thm_deps rw6_zero_pad_typed
thm_oracles rw6_zero_pad_typed

text \<open>Audit root rw6_zero_pad_iso_iff.\<close>
thm_deps rw6_zero_pad_iso_iff
thm_oracles rw6_zero_pad_iso_iff

text \<open>Audit root rw6_distinct_zero_inputs.\<close>
thm_deps rw6_distinct_zero_inputs
thm_oracles rw6_distinct_zero_inputs

text \<open>Audit root rw6_pad_list_names.\<close>
thm_deps rw6_pad_list_names
thm_oracles rw6_pad_list_names

text \<open>Audit root rw6_pad_list_poly.\<close>
thm_deps rw6_pad_list_poly
thm_oracles rw6_pad_list_poly

text \<open>Audit root rw6_pad_list_typed.\<close>
thm_deps rw6_pad_list_typed
thm_oracles rw6_pad_list_typed

text \<open>Audit root rw6_pad_list_iso_iff.\<close>
thm_deps rw6_pad_list_iso_iff
thm_oracles rw6_pad_list_iso_iff

text \<open>Audit root rw6_zero_input_poly.\<close>
thm_deps rw6_zero_input_poly
thm_oracles rw6_zero_input_poly

text \<open>Audit root rw6_zero_pad_ewbc_iff.\<close>
thm_deps rw6_zero_pad_ewbc_iff
thm_oracles rw6_zero_pad_ewbc_iff

text \<open>Audit root rw6_distinct_zero_inputs_ewbc.\<close>
thm_deps rw6_distinct_zero_inputs_ewbc
thm_oracles rw6_distinct_zero_inputs_ewbc

text \<open>Audit root rw6_pad_list_ewbc_iff.\<close>
thm_deps rw6_pad_list_ewbc_iff
thm_oracles rw6_pad_list_ewbc_iff

text \<open>Audit root rw6_finite_pad_exists.\<close>
thm_deps rw6_finite_pad_exists
thm_oracles rw6_finite_pad_exists

end
