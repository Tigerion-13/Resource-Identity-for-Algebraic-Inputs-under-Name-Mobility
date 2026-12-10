theory DIM2_Labelled_Checks
  imports DIM2_Input_FA_Checks RI_Boundary_Record_Decomposition RI_Regression_LTS_Introduction
begin

text \<open>Concrete trivial-grade instances of the original labelled semantics,
  full demand completion, and fixed-record boundary decomposition. These
  are not restricted to a subset of a larger ambient observer type.\<close>

lemmas dim2_b4a_replay = ri_lts_source ri_lts_label ri_lts_subject
  ri_lts_tau_iff ri_lts_canonical_vin_exists ri_lts_vfill_exists
  ri_lts_move_iff ri_lts_residual_alpha_iff ri_residual_class_eq
  ri_lts_class_rep_iff ri_residual_demand_card
  ri_lts_demand_full_exists ri_lts_demand_full_red
  ri_boundary_exposed_prescribed ri_boundary_slot_typed_transfer
  ri_boundary_routed_vsync ri_red_cert_iff ri_boundary_record_vsync

lemma dim2_empty_lts_tau:
  fixes G :: "dim2_empty_grade ri_nctx"
  shows "ri_lts k G T P RITau Q \<longleftrightarrow> ri_red k G T P Q"
  by (rule ri_lts_tau_iff)

lemma dim2_empty_lts_class:
  fixes G :: "dim2_empty_grade ri_nctx"
  shows "ri_lts_class k G T P (ri_residual_class G T l Q) \<longleftrightarrow> ri_lts k G T P l Q"
  by (rule ri_lts_class_rep_iff)

lemma dim2_empty_demand_full:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes step: "ri_lts k G T P (RIADemand d) Q"
    and pay: "ri_demand_assignment G T d u" and dz: "distinct zs" and sz: "set zs = dom d"
  shows "\<exists>R. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q R \<and>
      ri_red k G T (RIPPar (ri_demand_providers d u zs) P) R"
  by (rule ri_lts_demand_full_exists[OF step pay dz sz])

lemma dim2_empty_boundary_record:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar (ri_demand_providers delta nu zs) S) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x P W rs v)"
    and ok: "ri_demand_ok G T delta" and pay: "ri_demand_assignment G T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta" and ne: "dom delta \<noteq> {}"
    and cover: "ri_record_consumes r zs rs"
  shows "\<exists>A Z. ri_lts k G T S (RIADemand delta) A \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A Z \<and>
    ri_sc G T Z V"
  by (rule ri_boundary_record_vsync[OF red leaf ok pay dz sz ne cover])

declare [[show_sorts = true]]
thm dim2_b4a_replay

ML \<open>
  val dim2_b4a_facts = @{thms dim2_b4a_replay dim2_empty_lts_tau
    dim2_empty_lts_class dim2_empty_demand_full dim2_empty_boundary_record};
  val dim2_b4a_oracles = Thm_Deps.all_oracles dim2_b4a_facts;
  val _ = if null dim2_b4a_oracles then
    writeln ("DIM2 B4a selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_b4a_facts))
    else error "DIM2 B4a selected-fact oracle audit failed";
\<close>

end
