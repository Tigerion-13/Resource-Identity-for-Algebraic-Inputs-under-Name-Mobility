theory RI_RW6_D2_Preflight
  imports "IF9C_R16.RI_IF9C_R16_Paper_Interface"
begin

text \<open>Inspect actual imported constants and facts, independently of new proofs.\<close>
term ri_resources
term ri_mu
term ri_rho
term ri_input_names
term ri_occ_expr
term ri_res_expr
term ri_reindex
term ri_poly_eq
term ri_pres_iso
term ri_input_dim
term ri_input_ewbc
term ri_input_sbc
term ri_input_wbc
term ri_eval
thm ri_resources_def ri_mu_def ri_rho_def ri_input_names_def
thm ri_occ_expr_def ri_res_expr_def ri_reindex.simps ri_poly_eq_def ri_pres_iso_def
thm ri_input_dim.intros ri_input_uniform_def
ML \<open>
  val rw6_interface_names =
    ["ri_sharing_bij", "ri_rho_mu", "ri_mu_image", "ri_rho_image", "ri_mu_sharing_eq",
     "ri_occ_vars", "ri_res_vars", "ri_reindex_comp", "ri_reindex_cong", "ri_eval_reindex",
     "ri_eval_cong", "ri_poly_eq_eval_iff", "ri_finite_input_full_abstraction",
     "ri_paper_finite_one_shot_separation", "ri_paper_finite_input_full_abstraction",
     "ri_paper_root_full_abstraction"];
  val _ = List.app (fn name =>
    let val ths = Proof_Context.get_thms @{context} name
        val _ = if null ths then error ("Empty fact: " ^ name) else ()
        val _ = if name = "ri_paper_finite_input_full_abstraction" orelse
          name = "ri_finite_input_full_abstraction" then
          if length ths = 3 then () else error ("Unexpected T2 fact count: " ^ name)
          else ()
        val _ = List.app (fn (i,th) =>
          writeln ("D2_INTERFACE " ^ name ^ "[" ^ string_of_int (i+1) ^ "] " ^
            Pretty.string_of (Thm.pretty_thm @{context} th))) (map_index I ths)
    in () end) rw6_interface_names;
  val rw6_public_t2 = Proof_Context.get_thms @{context} "ri_paper_finite_input_full_abstraction";
  val rw6_core_t2 = Proof_Context.get_thms @{context} "ri_finite_input_full_abstraction";
  val _ = List.app (fn (i,(p,c)) =>
    writeln ("D2_T2_FACT " ^ string_of_int (i+1) ^ " same_prop=" ^
      Bool.toString (Thm.eq_thm_prop (p,c)))) (map_index I (rw6_public_t2 ~~ rw6_core_t2));
  val rw6_loaded_names =
    ["RI_Canonical_Resources", "RI_Input_Roles", "RI_Resource_Polynomial", "RI_Poly_Expr",
     "RI_Poly_Reflection", "RI_Presentation_Tests", "RI_Static_Typing", "RI_Input_Full_Abstraction",
     "RI_IF9C_R16_Paper_Interface"];
  val _ = List.app (fn short =>
    let val hits = filter (fn thy => Long_Name.base_name (Context.theory_name {long = true} thy) = short)
           (Theory.ancestors_of @{theory});
        val thy = (case hits of [t] => t | _ => error ("Nonunique loaded theory: " ^ short));
    in writeln ("D2_LOADED " ^ Context.theory_name {long = true} thy ^ " master=" ^
      Path.implode (Resources.master_directory thy)) end) rw6_loaded_names;
  val _ = writeln "D2_INTERFACE_COMPLETE";
\<close>
end
