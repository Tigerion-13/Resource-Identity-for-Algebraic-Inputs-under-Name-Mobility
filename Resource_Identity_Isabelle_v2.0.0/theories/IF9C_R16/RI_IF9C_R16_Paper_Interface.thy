theory RI_IF9C_R16_Paper_Interface
  imports "DIM2_D_group.DIM2_Free_Grade_Checks"
    RI_IF9C_R16_Static
    RI_IF9C_R16_Resource
    RI_IF9C_R16_Indexed
    RI_IF9C_R16_Test_Reindex
    RI_IF9C_R16_Residuals
    RI_IF9C_R16_Selected_Boundary
begin

section \<open>Paper-facing interface: exact statements and source dependencies\<close>

text \<open>The following aliases are the existing kernel theorems, not
  additional assumptions or re-statements using independently defined
  semantics. The correspondence notes specify the carrier restrictions,
  syntactic representatives and typed-domain conventions.\<close>

lemmas ri_paper_subject_reduction = ri_red_subject
lemmas ri_paper_operational_adequacy = ri_one_shot_adequacy
lemmas ri_paper_finite_one_shot_separation = ri_typed_input_finite_separation
lemmas ri_paper_uniform_presentation_mobility = ri_typed_input_iso_mobility
lemmas ri_paper_finite_input_full_abstraction = ri_finite_input_full_abstraction
lemmas ri_paper_mobility_corollary = ri_if8_mobility_induced_resource_identification
lemmas ri_paper_demand_completion = ri_lts_demand_full_exists
lemmas ri_paper_boundary_record_decomposition = ri_boundary_record_vsync
lemmas ri_paper_demand_alpha_discharge = ri_demand_alpha_discharge_square
lemmas ri_paper_nwss_union = ri_nwss_union_closed
lemmas ri_paper_pack_nwss = ri_pack_candidate_nwss
lemmas ri_paper_whole_process_soundness = ri_root_soundness_complete
lemmas ri_paper_whole_process_completeness = ri_root_completeness_complete

section \<open>Root configuration and context closure in the notation of the paper\<close>

lemma ri_if8_root_class_sc:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes p: "ri_proc_wf G T P" and q: "ri_proc_wf G T Q"
  shows "ri_root_class G T P = ri_root_class G T Q \<longleftrightarrow> ri_sc G T P Q"
  unfolding ri_root_class_def by (rule ri_root_class_exact[OF p q])

theorem ri_if8_root_context_closure:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_root_nwss k H U P Q" and ctx: "ri_ctx_wf G T C H U"
  shows "ri_root_nwss k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
proof (rule ri_root_nwss_ctx_if_constructors)
  show "\<And>J V A B. ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow> ri_root_nwss k J V (RIPRep A) (RIPRep B)"
    by (fact ri_root_nwss_replication)
next
  show "\<And>J V a n K A B. (J :: 'd ri_nctx) a = Some RINameKind \<Longrightarrow> n \<notin> dom J \<Longrightarrow>
      ri_root_nwss k (J(n := Some K)) V A B \<Longrightarrow> ri_root_nwss k J V (RIPNIn a n K A) (RIPNIn a n K B)"
    by (fact ri_root_nwss_nin)
next
  show "\<And>J V e x D A B. ri_input_dim (J :: 'd ri_nctx) e D \<Longrightarrow> x \<notin> dom V \<Longrightarrow>
      ri_root_nwss k J (V(x := Some D)) A B \<Longrightarrow> ri_root_nwss k J V (RIPVIn e x A) (RIPVIn e x B)"
    by (fact ri_root_nwss_vin)
next
  show "\<And>J V c A B. ri_ncond_wf (J :: 'd ri_nctx) c \<Longrightarrow> ri_root_nwss k J V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPNGuard c A) (RIPNGuard c B)"
    by (fact ri_root_nwss_nguard)
next
  show "\<And>J V c A B. ri_vcond_wf V c \<Longrightarrow> ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPVGuard c A) (RIPVGuard c B)"
    by (fact ri_root_nwss_vguard)
next
  show "ri_ctx_wf G T C H U" by (fact ctx)
next
  show "ri_root_nwss k H U P Q" by (fact rel)
qed

text \<open>This constructor-based context closure does not depend on
  the completeness direction of full abstraction.\<close>

theorem ri_paper_root_full_abstraction:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  shows "ri_ewbc k G T P Q \<longleftrightarrow>
    ri_nwss_equiv k G Map.empty T (ri_root_class G T P) (ri_root_class G T Q)"
  using ri_root_full_abstraction[where G=G and T=T and P=P and Q=Q and k=k]
  unfolding ri_root_nwss_def .

section \<open>Subject reduction and uniform input replacement\<close>

lemmas ri_if9c_paper_subject_reduction = ri_red_typed ri_red_source ri_red_subject

lemma ri_if9c_marked_sat_sc:
  assumes l: "ri_sc G T P' P" and m: "ri_marked_sat k G T P Q" and r: "ri_sc G T Q Q'"
  shows "ri_marked_sat k G T P' Q'"
proof -
  from m obtain X Y where px: "ri_sc G T P X" and xy: "ri_marked k G T X Y" and yq: "ri_sc G T Y Q"
    by (rule ri_marked_satE)
  show ?thesis by (rule ri_marked_satI[OF ri_sc.SCTrans[OF l px] xy ri_sc.SCTrans[OF yq r]])
qed

text \<open>The first fact is the algebraic mobility component only.
The remaining facts expose the operational and contextual part of the
submitted uniform replacement lemma. This is a fact bundle, not one thm.\<close>
lemmas ri_if9c_paper_lemma2 =
  ri_typed_input_iso_mobility ri_marked_sat_base ri_if9c_marked_sat_sc
  ri_marked_sat_ctx ri_marked_sat_weaken ri_marked_sat_red_match ri_marked_sat_barb
  ri_marked_sat_weak_family ri_marked_sat_strong_family
  ri_input_iso_uniform_ewbc ri_input_iso_uniform_sbc

section \<open>Carrier and handle-free theorem\<close>

lemma ri_if9c_ewbc_carrier:
  assumes "ri_ewbc k G T P Q"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
  by (rule ri_family_typed[OF ri_weak_equiv_family assms])

lemma ri_if9c_handle_free_carrier:
  assumes "ri_root_nwss k G T P Q"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
  by (rule conjI, rule ri_root_nwss_typed(1)[OF assms], rule ri_root_nwss_typed(2)[OF assms])

lemmas ri_if9c_paper_handle_free = ri_paper_root_full_abstraction
lemmas ri_if9c_paper_handle_free_context = ri_if8_root_context_closure
lemmas ri_if9c_paper_pack_unit = ri_pack_empty_sc
lemmas ri_if9c_paper_greatest = ri_nwss_equiv_is_nwss ri_nwss_equiv_greatest ri_nwss_union_closed
lemmas ri_if9c_paper_representatives = ri_if8_indexed_reindex ri_demand_res_class_eq
  ri_demand_alpha_discharge_square ri_if9c_common_chart_avoiding ri_if9c_fresh_receive_rep_iff ri_if9c_known_receive_open_iff ri_if9c_nin_step_channel ri_if9c_nin_fresh_chart_iff
  ri_if9c_vin_all_residual_members ri_if9c_vin_one_rep_per_residual
lemmas ri_if9c_paper_boundary = ri_boundary_record_vsync ri_if9c_boundary_selected_pairs
lemmas ri_if9c_paper_finite_separation = ri_paper_finite_one_shot_separation ri_if9c_typed_separation_infinite_index


text \<open>Full-carrier instances, not observational transport along an
  embedding into a larger grade universe.\<close>
lemmas ri_if9c_r16_full_carrier = dim2_free_typed_separation dim2_free_input_fa
  dim2_free_root_fa dim2_empty_input_fa dim2_empty_root_full_abstraction_explicit
  dim2_empty_kind_all

end
