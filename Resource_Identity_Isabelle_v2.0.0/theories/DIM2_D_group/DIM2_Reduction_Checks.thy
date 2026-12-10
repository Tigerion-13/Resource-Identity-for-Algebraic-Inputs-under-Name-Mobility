theory DIM2_Reduction_Checks
  imports DIM2_Resource_Checks RI_Integer_Test_Payload RI_Regression_Reduction_Exposure
begin

text \<open>Actual reduction and contextual semantics, with the full original
  constructors and premises. This stage does not yet establish one-shot
  operational adequacy or finite input full abstraction.\<close>
lemmas dim2_b3a_replay = ri_sc_typed ri_sc_subst ri_sc_perm_iff
  ri_sc_weaken ri_sc_strengthen ri_test_completion
  ri_prim_typed ri_prim_ncom_exists ri_prim_vsync_exists
  ri_red_typed ri_red_subject ri_red_star_subject
  ri_red_exact_iff ri_red_exposure_iff ri_red_single_primitive
  ri_prim_perm_iff ri_red_perm_iff ri_red_weaken ri_red_star_weaken
  ri_weak_equiv_family ri_weak_equiv_ctx ri_ewbc_public_extension
  ri_weak_equiv_perm_iff ri_model_vsync_witness
  ri_sc_extrusion_alias_capture ri_sc_strengthen_cancellation_detour
  ri_vsync_zero_repeated_subject ri_provider_two_occ_order ri_private_spawn_exact

lemma dim2_empty_red_typed:
  fixes G :: "dim2_empty_grade ri_nctx" and T :: "dim2_empty_grade ri_vctx"
  assumes r: "ri_red k G T P Q"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
  by (rule ri_red_typed[OF r])

lemma dim2_empty_red_exact:
  fixes G :: "dim2_empty_grade ri_nctx" and T :: "dim2_empty_grade ri_vctx"
  shows "ri_red_exact k G T P Q \<longleftrightarrow> ri_red k G T P Q"
  by (rule iffI, rule ri_exact_to_red, assumption, rule ri_red_to_exact, assumption)

lemma dim2_empty_ncom_exists:
  fixes G :: "dim2_empty_grade ri_nctx" and T :: "dim2_empty_grade ri_vctx"
  assumes fg: "finite (dom G)" and ch: "G a = Some RINameKind"
    and dec: "G m = Some K" and fr: "n \<notin> dom G"
    and wf: "ri_proc_wf (G(n := Some K)) T P"
  shows "\<exists>Q. ri_red k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q
    \<and> ri_proc_wf G T Q"
proof -
  have ex: "\<exists>Q. ri_prim k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q"
    by (rule ri_prim_ncom_exists[where k=k, OF fg ch dec fr wf])
  from ex obtain Q where p: "ri_prim k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q"
    by (elim exE)
  have r: "ri_red k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q"
    by (rule ri_red.Prim[OF p])
  show ?thesis by (rule exI[where x=Q], rule conjI[OF r ri_red_subject[OF r]])
qed

lemma dim2_empty_vsync_exists:
  fixes G :: "dim2_empty_grade ri_nctx" and T :: "dim2_empty_grade ri_vctx"
  assumes ft: "finite (dom T)" and en: "ri_provider_enum k e rs"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
    and wf: "ri_proc_wf G (T(x := Some D)) P"
  shows "\<exists>Q. ri_red k G T
    (RIPPar (ri_provider_list e (\<lambda>_. RI_C 0) rs) (RIPVIn e x P)) Q
    \<and> ri_proc_wf G T Q"
proof -
  have pay: "ri_payload_resources G T k e (\<lambda>_. RI_C (of_int 0))"
    by (rule ri_integer_resource_payload[OF dim, where z="\<lambda>_. 0"])
  have pay0: "ri_payload_resources G T k e (\<lambda>_. RI_C 0)" using pay by simp
  have ex: "\<exists>Q. ri_prim k G T
    (RIPPar (ri_provider_list e (\<lambda>_. RI_C 0) rs) (RIPVIn e x P)) Q"
    by (rule ri_prim_vsync_exists[OF ft en pay0 dim fr wf])
  from ex obtain Q where p: "ri_prim k G T
    (RIPPar (ri_provider_list e (\<lambda>_. RI_C 0) rs) (RIPVIn e x P)) Q"
    by (elim exE)
  have r: "ri_red k G T
    (RIPPar (ri_provider_list e (\<lambda>_. RI_C 0) rs) (RIPVIn e x P)) Q"
    by (rule ri_red.Prim[OF p])
  show ?thesis by (rule exI[where x=Q], rule conjI[OF r ri_red_subject[OF r]])
qed

lemma dim2_empty_context_closure:
  fixes G H :: "dim2_empty_grade ri_nctx" and T U :: "dim2_empty_grade ri_vctx"
  assumes r: "ri_weak_equiv k ext_flag H U P Q" and c: "ri_ctx_wf G T C H U"
  shows "ri_weak_equiv k ext_flag G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
  by (rule ri_weak_equiv_ctx[OF r c])

declare [[show_sorts = true]]
thm dim2_b3a_replay

ML \<open>
  val dim2_b3a_facts = @{thms dim2_b3a_replay dim2_empty_red_typed
    dim2_empty_red_exact dim2_empty_ncom_exists dim2_empty_vsync_exists
    dim2_empty_context_closure};
  val dim2_b3a_oracles = Thm_Deps.all_oracles dim2_b3a_facts;
  val _ = if null dim2_b3a_oracles then
    writeln ("DIM2 B3a selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_b3a_facts))
    else error "DIM2 B3a selected-fact oracle audit failed";
\<close>

end
