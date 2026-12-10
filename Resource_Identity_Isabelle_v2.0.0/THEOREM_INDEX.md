# Theorem index

The source statements are authoritative. Identifiers below are theory-qualified Isabelle fact names (not session-qualified theory paths). For multi-fact bundles use `thm name` or `name(1)` etc. The paper numbering refers to the corresponding research claims, not a certificate of every rule in the submitted or revised manuscript. This index is generated from the frozen declarations; it does not independently query Isabelle’s runtime namespace.

Suggested route: start with `RI_Resource_Core`, `RI_Input_Roles`, `RI_Canonical_Resources`, `RI_Presentation_Tests`, then `RI_Integer_Test_Data`, `RI_One_Shot_Adequacy`, `RI_Input_Full_Abstraction`, `RI_NWSS_Clauses`, `RI_Root_Full_Abstraction`, `RI_IF9C_R16_Paper_Interface`, `DIM2_D_Distinct_Checks`, and `RI_IF10_Factors`.

## 1. Finite input separation (Theorem 1)

### `RI_Integer_Test_Data.ri_typed_input_finite_separation`

Typed finite separation over valid finite tests; same discipline; finite typed base and context.

Session: `DIM2_D_group` · Theory: `RI_Integer_Test_Data` · [Source](theories/DIM2_D_group/RI_Integer_Test_Data.thy#L21), line 21.

```isabelle
lemma ri_typed_input_finite_separation:
  assumes e: "ri_input_dim G e D" and f: "ri_input_dim G f D"
    and ea: "ri_input_names e \<subseteq> A" and fa: "ri_input_names f \<subseteq> A"
    and base: "\<forall>a\<in>A. \<exists>E. G a = Some (RIValueKind E)" and fin: "finite A" and fg: "finite (dom G)"
  shows "ri_input_iso k e k f \<longleftrightarrow>
    (\<forall>(Os :: ri_role set set) subj z c. ri_test_valid A Os subj \<longrightarrow>
      (ri_input_models k e Os subj z c \<longleftrightarrow> ri_input_models k f Os subj z c))"
```

### `RI_IF9C_R16_Test_Reindex.ri_if9c_typed_separation_infinite_index`

Arbitrary infinite index set K; each valid test remains finite. Not a uniform finite list of valuations.

Session: `IF9C_R16` · Theory: `RI_IF9C_R16_Test_Reindex` · [Source](theories/IF9C_R16/RI_IF9C_R16_Test_Reindex.thy#L230), line 230.

```isabelle
lemma ri_if9c_typed_separation_infinite_index:
  fixes K :: "'i set"
  assumes e: "ri_input_dim G e D" and f: "ri_input_dim G f D"
    and ea: "ri_input_names e \<subseteq> A" and fa: "ri_input_names f \<subseteq> A"
    and base: "\<forall>a\<in>A. \<exists>E. G a = Some (RIValueKind E)" and fin: "finite A" and fg: "finite (dom G)"
    and inf: "infinite K"
  shows "ri_input_iso k e k f \<longleftrightarrow>
    (\<forall>(I :: 'i set) subj z c. I \<subseteq> K \<longrightarrow> ri_test_valid A I subj \<longrightarrow>
       (ri_input_models k e I subj z c \<longleftrightarrow> ri_input_models k f I subj z c))"
```

## 2. Operational adequacy and finite input full abstraction (Lemma 1, Theorem 2)

### `RI_One_Shot_Adequacy.ri_one_shot_adequacy`

Operational adequacy of one-shot tests.

Session: `DIM2_D_group` · Theory: `RI_One_Shot_Adequacy` · [Source](theories/DIM2_D_group/RI_One_Shot_Adequacy.thy#L109), line 109.

```isabelle
lemma ri_one_shot_adequacy:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx" and z :: "'idx \<Rightarrow> int"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
    and suc: "G s = Some (RIValueKind E)"
    and fresh_input: "s \<notin> ri_input_names e"
    and fresh_providers: "s \<notin> subj ` Os"
    and dec: "\<forall>idx\<in>Os. \<exists>F. G (subj idx) = Some (RIValueKind F)"
    and en: "distinct os" "set os = Os"
  shows "ri_weak_barb k G T (ri_one_shot subj z os e x c s) s \<longleftrightarrow>
    ri_input_models k e Os subj z c"
```

### `RI_Input_Full_Abstraction.ri_finite_input_full_abstraction`

Three facts forming a chain of four equivalent relations at a common typed dimension and fixed discipline.

Session: `DIM2_D_group` · Theory: `RI_Input_Full_Abstraction` · [Source](theories/DIM2_D_group/RI_Input_Full_Abstraction.thy#L145), line 145.

```isabelle
theorem ri_finite_input_full_abstraction:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
  shows "ri_input_ewbc k G e f D \<longleftrightarrow> ri_input_iso k e k f"
    and "ri_input_iso k e k f \<longleftrightarrow> ri_input_sbc k G e f D"
    and "ri_input_sbc k G e f D \<longleftrightarrow> ri_input_wbc k G e f D"
```

## 3. Root weak labelled full abstraction (Theorem 3)

### `RI_Root_Soundness_Complete.ri_root_soundness_complete`

Root NWSS implies EWBC; no additional constructor or Pack premise.

Session: `DIM2_D_group` · Theory: `RI_Root_Soundness_Complete` · [Source](theories/DIM2_D_group/RI_Root_Soundness_Complete.thy#L8), line 8.

```isabelle
theorem ri_root_soundness_complete:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_root_nwss k G T P Q"
  shows "ri_ewbc k G T P Q"
```

### `RI_Root_Full_Abstraction.ri_root_completeness_complete`

EWBC implies root NWSS using the proved Pack family.

Session: `DIM2_D_group` · Theory: `RI_Root_Full_Abstraction` · [Source](theories/DIM2_D_group/RI_Root_Full_Abstraction.thy#L65), line 65.

```isabelle
theorem ri_root_completeness_complete:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ew: "ri_ewbc k G T P Q"
  shows "ri_root_nwss k G T P Q"
```

### `RI_Root_Full_Abstraction.ri_root_full_abstraction`

Both directions; fixed discipline, typedness internal to the relations.

Session: `DIM2_D_group` · Theory: `RI_Root_Full_Abstraction` · [Source](theories/DIM2_D_group/RI_Root_Full_Abstraction.thy#L78), line 78.

```isabelle
theorem ri_root_full_abstraction:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  shows "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
```

### `RI_IF9C_R16_Paper_Interface.ri_paper_root_full_abstraction`

Explicit empty handle map and root configuration classes.

Session: `IF9C_R16` · Theory: `RI_IF9C_R16_Paper_Interface` · [Source](theories/IF9C_R16/RI_IF9C_R16_Paper_Interface.thy#L72), line 72.

```isabelle
theorem ri_paper_root_full_abstraction:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  shows "ri_ewbc k G T P Q \<longleftrightarrow>
    ri_nwss_equiv k G Map.empty T (ri_root_class G T P) (ri_root_class G T Q)"
```

### `RI_IF9C_R16_Paper_Interface.ri_if8_root_context_closure`

Exact typed hole, no completeness premise.

Session: `IF9C_R16` · Theory: `RI_IF9C_R16_Paper_Interface` · [Source](theories/IF9C_R16/RI_IF9C_R16_Paper_Interface.thy#L40), line 40.

```isabelle
theorem ri_if8_root_context_closure:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_root_nwss k H U P Q" and ctx: "ri_ctx_wf G T C H U"
  shows "ri_root_nwss k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
```

### `RI_Pack_Candidate.ri_pack_empty_sc`

Empty-handle Pack: structural congruence, not literal equality.

Session: `DIM2_D_group` · Theory: `RI_Pack_Candidate` · [Source](theories/DIM2_D_group/RI_Pack_Candidate.thy#L117), line 117.

```isabelle
lemma ri_pack_empty_sc:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_sc G T (ri_pack_process Map.empty c t [] P) P"
```

## 4. Paper-facing interfaces and operational foundations

### `RI_IF9C_R16_Paper_Interface.ri_if9c_paper_subject_reduction`

Bundle for typed endpoints and preservation (Proposition 1).

Session: `IF9C_R16` · Theory: `RI_IF9C_R16_Paper_Interface` · [Source](theories/IF9C_R16/RI_IF9C_R16_Paper_Interface.thy#L81), line 81.

```isabelle
lemmas ri_if9c_paper_subject_reduction = ri_red_typed ri_red_source ri_red_subject
```

Bundle constituents (in source order):
- `RI_Reduction.ri_red_typed`
- `RI_Reduction.ri_red_source`
- `RI_Reduction.ri_red_subject`

### `RI_IF9C_R16_Paper_Interface.ri_if9c_paper_lemma2`

Bundle for typed mobility and marked replacement (Lemma 2).

Session: `IF9C_R16` · Theory: `RI_IF9C_R16_Paper_Interface` · [Source](theories/IF9C_R16/RI_IF9C_R16_Paper_Interface.thy#L95), line 95.

```isabelle
lemmas ri_if9c_paper_lemma2 =
  ri_typed_input_iso_mobility ri_marked_sat_base ri_if9c_marked_sat_sc
  ri_marked_sat_ctx ri_marked_sat_weaken ri_marked_sat_red_match ri_marked_sat_barb
  ri_marked_sat_weak_family ri_marked_sat_strong_family
  ri_input_iso_uniform_ewbc ri_input_iso_uniform_sbc
```

Bundle constituents (in source order):
- `RI_Presentation_Mobility.ri_typed_input_iso_mobility`
- `RI_Marked_Replacement_Closure.ri_marked_sat_base`
- `RI_IF9C_R16_Paper_Interface.ri_if9c_marked_sat_sc`
- `RI_Marked_Replacement_Closure.ri_marked_sat_ctx`
- `RI_Marked_Replacement_Closure.ri_marked_sat_weaken`
- `RI_Marked_Replacement_Closure.ri_marked_sat_red_match`
- `RI_Marked_Replacement_Closure.ri_marked_sat_barb`
- `RI_Marked_Replacement_Closure.ri_marked_sat_weak_family`
- `RI_Uniform_Input_Equivalence.ri_marked_sat_strong_family`
- `RI_Uniform_Input_Equivalence.ri_input_iso_uniform_ewbc`
- `RI_Uniform_Input_Equivalence.ri_input_iso_uniform_sbc`

### `RI_IF9C_R16_Resource.ri_if8_mobility_induced_resource_identification`

Mobility-induced resource identification (Corollary 1).

Session: `IF9C_R16` · Theory: `RI_IF9C_R16_Resource` · [Source](theories/IF9C_R16/RI_IF9C_R16_Resource.thy#L84), line 84.

```isabelle
theorem ri_if8_mobility_induced_resource_identification:
  assumes lin: "inj_on (ri_incidence e) (ri_roles e)"
  shows "ri_input_iso Occurrence (ri_rename g e) Sharing (ri_rename g e)
    \<longleftrightarrow> inj_on g (ri_input_names e)"
```

### `RI_Demand_Completion.ri_lts_demand_full_exists`

Demand completion.

Session: `DIM2_D_group` · Theory: `RI_Demand_Completion` · [Source](theories/DIM2_D_group/RI_Demand_Completion.thy#L663), line 663.

```isabelle
theorem ri_lts_demand_full_exists:
  assumes step: "ri_lts k G T P (RIADemand d) Q"
    and pay: "ri_demand_assignment G T d u" and dz: "distinct zs" and sz: "set zs = dom d"
  shows "\<exists>R. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q R \<and>
      ri_red k G T (RIPPar (ri_demand_providers d u zs) P) R"
```

### `RI_IF9C_R16_Paper_Interface.ri_if9c_paper_boundary`

Selected boundary decomposition, not just existence of a transition.

Session: `IF9C_R16` · Theory: `RI_IF9C_R16_Paper_Interface` · [Source](theories/IF9C_R16/RI_IF9C_R16_Paper_Interface.thy#L120), line 120.

```isabelle
lemmas ri_if9c_paper_boundary = ri_boundary_record_vsync ri_if9c_boundary_selected_pairs
```

Bundle constituents (in source order):
- `RI_Boundary_Record_Decomposition.ri_boundary_record_vsync`
- `RI_IF9C_R16_Selected_Boundary.ri_if9c_boundary_selected_pairs`

### `RI_IF9C_R16_Paper_Interface.ri_if9c_paper_representatives`

Representative independence across the indexed, chart, and residual constructions.

Session: `IF9C_R16` · Theory: `RI_IF9C_R16_Paper_Interface` · [Source](theories/IF9C_R16/RI_IF9C_R16_Paper_Interface.thy#L117), line 117.

```isabelle
lemmas ri_if9c_paper_representatives = ri_if8_indexed_reindex ri_demand_res_class_eq
  ri_demand_alpha_discharge_square ri_if9c_common_chart_avoiding ri_if9c_fresh_receive_rep_iff ri_if9c_known_receive_open_iff ri_if9c_nin_step_channel ri_if9c_nin_fresh_chart_iff
  ri_if9c_vin_all_residual_members ri_if9c_vin_one_rep_per_residual
```

Bundle constituents (in source order):
- `RI_IF9C_R16_Indexed.ri_if8_indexed_reindex`
- `RI_Demand_Alpha_Discharge.ri_demand_res_class_eq`
- `RI_Demand_Alpha_Discharge.ri_demand_alpha_discharge_square`
- `RI_IF9C_R16_Residuals.ri_if9c_common_chart_avoiding`
- `RI_IF9C_R16_Residuals.ri_if9c_fresh_receive_rep_iff`
- `RI_IF9C_R16_Residuals.ri_if9c_known_receive_open_iff`
- `RI_IF9C_R16_Residuals.ri_if9c_nin_step_channel`
- `RI_IF9C_R16_Residuals.ri_if9c_nin_fresh_chart_iff`
- `RI_IF9C_R16_Residuals.ri_if9c_vin_all_residual_members`
- `RI_IF9C_R16_Residuals.ri_if9c_vin_one_rep_per_residual`

### `RI_IF9C_R16_Paper_Interface.ri_if9c_paper_greatest`

Greatest NWSS, union closure and NWSS membership; not by itself transitivity.

Session: `IF9C_R16` · Theory: `RI_IF9C_R16_Paper_Interface` · [Source](theories/IF9C_R16/RI_IF9C_R16_Paper_Interface.thy#L116), line 116.

```isabelle
lemmas ri_if9c_paper_greatest = ri_nwss_equiv_is_nwss ri_nwss_equiv_greatest ri_nwss_union_closed
```

Bundle constituents (in source order):
- `RI_NWSS_Greatest.ri_nwss_equiv_is_nwss`
- `RI_NWSS_Greatest.ri_nwss_equiv_greatest`
- `RI_NWSS_Greatest.ri_nwss_union_closed`

### `RI_NWSS_Composition.ri_nwss_equiv_trans`

Separate transitivity theorem.

Session: `DIM2_D_group` · Theory: `RI_NWSS_Composition` · [Source](theories/DIM2_D_group/RI_NWSS_Composition.thy#L286), line 286.

```isabelle
theorem ri_nwss_equiv_trans:
  assumes xm: "ri_nwss_equiv k G H T X M" and my: "ri_nwss_equiv k G H T M Y"
  shows "ri_nwss_equiv k G H T X Y"
```

### `RI_IF9C_R16_Paper_Interface.ri_if9c_paper_finite_separation`

Two separation interfaces.

Session: `IF9C_R16` · Theory: `RI_IF9C_R16_Paper_Interface` · [Source](theories/IF9C_R16/RI_IF9C_R16_Paper_Interface.thy#L121), line 121.

```isabelle
lemmas ri_if9c_paper_finite_separation = ri_paper_finite_one_shot_separation ri_if9c_typed_separation_infinite_index
```

Bundle constituents (in source order):
- `RI_IF9C_R16_Paper_Interface.ri_paper_finite_one_shot_separation`
- `RI_IF9C_R16_Test_Reindex.ri_if9c_typed_separation_infinite_index`

### `RI_IF9C_R16_Paper_Interface.ri_if9c_r16_full_carrier`

Free and empty-base instances; not proper subgroup observation transport.

Session: `IF9C_R16` · Theory: `RI_IF9C_R16_Paper_Interface` · [Source](theories/IF9C_R16/RI_IF9C_R16_Paper_Interface.thy#L126), line 126.

```isabelle
lemmas ri_if9c_r16_full_carrier = dim2_free_typed_separation dim2_free_input_fa
  dim2_free_root_fa dim2_empty_input_fa dim2_empty_root_full_abstraction_explicit
  dim2_empty_kind_all
```

Bundle constituents (in source order):
- `DIM2_Free_Grade_Checks.dim2_free_typed_separation`
- `DIM2_Free_Grade_Checks.dim2_free_input_fa`
- `DIM2_Free_Grade_Checks.dim2_free_root_fa`
- `DIM2_Input_FA_Checks.dim2_empty_input_fa`
- `DIM2_Root_Completeness_Checks.dim2_empty_root_full_abstraction_explicit`
- `DIM2_Grade_Instances.dim2_empty_kind_all`

## 5. Dimension algebra and independent old/new semantics

### `DIM2_Abstract_Grade.ri_grade_bij`

Semantic grade wrapper is bijective.

Session: `DIM2_D_group` · Theory: `DIM2_Abstract_Grade` · [Source](theories/DIM2_D_group/DIM2_Abstract_Grade.thy#L22), line 22.

```isabelle
lemma ri_grade_bij: "bij (ri_grade :: 'd ri_dim \<Rightarrow> 'd)"
```

### `DIM2_Abstract_Grade.ri_dim_mul_comm`

Abstract group multiplication law.

Session: `DIM2_D_group` · Theory: `DIM2_Abstract_Grade` · [Source](theories/DIM2_D_group/DIM2_Abstract_Grade.thy#L55), line 55.

```isabelle
lemma ri_dim_mul_comm:
  fixes D E :: "'d::ab_semigroup_add ri_dim"
  shows "ri_dim_mul D E = ri_dim_mul E D"
```

### `DIM2_Grade_Instances.dim2_abstract_grade_action`

Trivial nominal action on dimensions; dim2_pure is the adapter for arbitrary HOL abelian groups.

Session: `DIM2_D_group` · Theory: `DIM2_Grade_Instances` · [Source](theories/DIM2_D_group/DIM2_Grade_Instances.thy#L52), line 52.

```isabelle
lemma dim2_abstract_grade_action: "p \<bullet> (D::'d ri_dim) = D"
```

### `DIM2_Grade_Instances.dim2_abstract_grade_support`

Empty support.

Session: `DIM2_D_group` · Theory: `DIM2_Grade_Instances` · [Source](theories/DIM2_D_group/DIM2_Grade_Instances.thy#L54), line 54.

```isabelle
lemma dim2_abstract_grade_support: "supp (D::'d ri_dim) = {}"
```

### `DIM2_Free_Group.dim2_free_extension_unique_on`

Universal extension on the restricted algebraic carrier.

Session: `DIM2_D_group` · Theory: `DIM2_Free_Group` · [Source](theories/DIM2_D_group/DIM2_Free_Group.thy#L93), line 93.

```isabelle
theorem dim2_free_extension_unique_on:
  fixes h :: "'b dim2_old_dim \<Rightarrow> 'g::ab_group_add"
  assumes z: "h 0 = 0"
    and b: "\<And>a. a \<in> B \<Longrightarrow> h (dim2_old_dim_base a) = f a"
    and m: "\<And>D E. D \<in> dim2_old_carrier B \<Longrightarrow> E \<in> dim2_old_carrier B \<Longrightarrow> h (D + E) = h D + h E"
    and n: "\<And>D. D \<in> dim2_old_carrier B \<Longrightarrow> h (- D) = - h D"
    and d: "D \<in> dim2_old_carrier B"
  shows "h D = dim2_extend f D"
```

### `DIM2_Free_Group.dim2_to_grade_bij`

Full-carrier bijection.

Session: `DIM2_D_group` · Theory: `DIM2_Free_Group` · [Source](theories/DIM2_D_group/DIM2_Free_Group.thy#L142), line 142.

```isabelle
lemma dim2_to_grade_bij: "bij dim2_to_grade"
```

### `DIM2_Free_Group.dim2_to_grade_mul`

Product preservation.

Session: `DIM2_D_group` · Theory: `DIM2_Free_Group` · [Source](theories/DIM2_D_group/DIM2_Free_Group.thy#L153), line 153.

```isabelle
lemma dim2_to_grade_mul [simp]: "dim2_to_grade (dim2_old_dim_mul D E) = ri_dim_mul (dim2_to_grade D) (dim2_to_grade E)"
```

### `DIM2_Free_Group.dim2_to_grade_inv`

Inverse preservation.

Session: `DIM2_D_group` · Theory: `DIM2_Free_Group` · [Source](theories/DIM2_D_group/DIM2_Free_Group.thy#L155), line 155.

```isabelle
lemma dim2_to_grade_inv [simp]: "dim2_to_grade (dim2_old_dim_inv D) = ri_dim_inv (dim2_to_grade D)"
```

### `DIM2_Free_Group.dim2_empty_carrier_iso`

Empty-base algebraic carrier.

Session: `DIM2_D_group` · Theory: `DIM2_Free_Group` · [Source](theories/DIM2_D_group/DIM2_Free_Group.thy#L232), line 232.

```isabelle
lemma dim2_empty_carrier_iso:
  "bij_betw (\<lambda>D::'b dim2_free_grade ri_dim. ri_dim_one :: dim2_empty_grade ri_dim)
    (dim2_grade_carrier {}) UNIV"
```

### `DIM2_Grade_Instances.dim2_empty_kind_all`

Only name kind and unit-grade value kind.

Session: `DIM2_D_group` · Theory: `DIM2_Grade_Instances` · [Source](theories/DIM2_D_group/DIM2_Grade_Instances.thy#L49), line 49.

```isabelle
lemma dim2_empty_kind_all:
  "(K::dim2_empty_grade ri_kind) = RINameKind \<or> K = RIValueKind ri_dim_one"
```

### `DIM2_Resource_Checks.dim2_empty_finite_separation`

Empty-base Theorem 1 instance.

Session: `DIM2_D_group` · Theory: `DIM2_Resource_Checks` · [Source](theories/DIM2_D_group/DIM2_Resource_Checks.thy#L30), line 30.

```isabelle
lemma dim2_empty_finite_separation:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes e: "ri_input_dim G e D" and f: "ri_input_dim G f D"
    and ea: "ri_input_names e \<subseteq> A" and fa: "ri_input_names f \<subseteq> A"
    and base: "\<forall>a\<in>A. \<exists>E. G a = Some (RIValueKind E)"
    and fin: "finite A" and fg: "finite (dom G)"
  shows "ri_input_iso k e k f \<longleftrightarrow>
    (\<forall>(Os :: ri_role set set) subj z c. ri_test_valid A Os subj \<longrightarrow>
      (ri_input_models k e Os subj z c \<longleftrightarrow> ri_input_models k f Os subj z c))"
```

### `DIM2_Input_FA_Checks.dim2_empty_input_fa`

Empty-base Theorem 2 instance.

Session: `DIM2_D_group` · Theory: `DIM2_Input_FA_Checks` · [Source](theories/DIM2_D_group/DIM2_Input_FA_Checks.thy#L50), line 50.

```isabelle
lemma dim2_empty_input_fa:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes fg: "finite (dom G)" and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
  shows "ri_input_ewbc k G e f D \<longleftrightarrow> ri_input_iso k e k f"
    and "ri_input_iso k e k f \<longleftrightarrow> ri_input_sbc k G e f D"
    and "ri_input_sbc k G e f D \<longleftrightarrow> ri_input_wbc k G e f D"
```

### `DIM2_Root_Completeness_Checks.dim2_empty_root_full_abstraction_explicit`

Empty-base Theorem 3 instance.

Session: `DIM2_D_group` · Theory: `DIM2_Root_Completeness_Checks` · [Source](theories/DIM2_D_group/DIM2_Root_Completeness_Checks.thy#L36), line 36.

```isabelle
lemma dim2_empty_root_full_abstraction_explicit:
  fixes G :: "dim2_empty_grade ri_nctx"
  shows "ri_ewbc k G T P Q \<longleftrightarrow>
    ri_nwss_equiv k G Map.empty T (ri_root_class G T P) (ri_root_class G T Q)"
```

### `DIM2_Free_Grade_Checks.dim2_free_typed_separation`

Free grade Theorem 1 instance.

Session: `DIM2_D_group` · Theory: `DIM2_Free_Grade_Checks` · [Source](theories/DIM2_D_group/DIM2_Free_Grade_Checks.thy#L35), line 35.

```isabelle
lemma dim2_free_typed_separation:
  fixes G :: "'b dim2_free_grade ri_nctx"
  assumes e: "ri_input_dim G e D" and f: "ri_input_dim G f D"
    and ea: "ri_input_names e \<subseteq> A" and fa: "ri_input_names f \<subseteq> A"
    and base: "\<forall>a\<in>A. \<exists>E. G a = Some (RIValueKind E)" and fin: "finite A" and fg: "finite (dom G)"
  shows "ri_input_iso k e k f \<longleftrightarrow>
    (\<forall>(Os :: ri_role set set) subj z c. ri_test_valid A Os subj \<longrightarrow>
      (ri_input_models k e Os subj z c \<longleftrightarrow> ri_input_models k f Os subj z c))"
```

### `DIM2_Free_Grade_Checks.dim2_free_input_fa`

Free grade Theorem 2 instance.

Session: `DIM2_D_group` · Theory: `DIM2_Free_Grade_Checks` · [Source](theories/DIM2_D_group/DIM2_Free_Grade_Checks.thy#L9), line 9.

```isabelle
lemma dim2_free_input_fa:
  fixes G :: "'b dim2_free_grade ri_nctx"
  assumes fg: "finite (dom G)" and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
  shows "ri_input_ewbc k G e f D \<longleftrightarrow> ri_input_iso k e k f"
    and "ri_input_iso k e k f \<longleftrightarrow> ri_input_sbc k G e f D"
    and "ri_input_sbc k G e f D \<longleftrightarrow> ri_input_wbc k G e f D"
```

### `DIM2_Free_Grade_Checks.dim2_free_root_fa`

Free grade Theorem 3 instance.

Session: `DIM2_D_group` · Theory: `DIM2_Free_Grade_Checks` · [Source](theories/DIM2_D_group/DIM2_Free_Grade_Checks.thy#L24), line 24.

```isabelle
lemma dim2_free_root_fa:
  fixes G :: "'b dim2_free_grade ri_nctx"
  shows "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
```

### `DIM2_D_Family_Transport.dim2_d_vector_nwss_equiv_transport`

Full-carrier family transport.

Session: `DIM2_D_group` · Theory: `DIM2_D_Family_Transport` · [Source](theories/DIM2_D_group/DIM2_D_Family_Transport.thy#L118), line 118.

```isabelle
lemma dim2_d_vector_nwss_equiv_transport:
  "dim2_d_vector_nwss_equiv k G H T X Y \<longleftrightarrow>
    ri_nwss_equiv k (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) X Y"
```

### `DIM2_D_Distinct_Checks.dim2_dx_proc_wf_iff`

Distinct legacy syntax typing preservation/reflection.

Session: `DIM2_D_group` · Theory: `DIM2_D_Distinct_Checks` · [Source](theories/DIM2_D_group/DIM2_D_Distinct_Checks.thy#L143), line 143.

```isabelle
lemma dim2_dx_proc_wf_iff:
  "dim2_dx_proc_wf G T P \<longleftrightarrow>
    ri_proc_wf (dim2_d_encode_kctx G) (dim2_d_encode_vctx T) (dim2_dx_encode P)"
```

### `DIM2_D_Distinct_Checks.dim2_dx_proc_subst_iff`

Distinct legacy substitution transport.

Session: `DIM2_D_group` · Theory: `DIM2_D_Distinct_Checks` · [Source](theories/DIM2_D_group/DIM2_D_Distinct_Checks.thy#L153), line 153.

```isabelle
lemma dim2_dx_proc_subst_iff:
  "dim2_dx_proc_subst G T H U g s P Q \<longleftrightarrow>
    ri_proc_subst (dim2_d_encode_kctx G) (dim2_d_encode_vctx T) (dim2_d_encode_kctx H) (dim2_d_encode_vctx U) g s (dim2_dx_encode P) (dim2_dx_encode Q)"
```

### `DIM2_D_Distinct_Checks.dim2_dx_red_iff`

Distinct legacy reduction transport.

Session: `DIM2_D_group` · Theory: `DIM2_D_Distinct_Checks` · [Source](theories/DIM2_D_group/DIM2_D_Distinct_Checks.thy#L179), line 179.

```isabelle
lemma dim2_dx_red_iff:
  "dim2_dx_red k G T P Q \<longleftrightarrow>
    ri_red k (dim2_d_encode_kctx G) (dim2_d_encode_vctx T) (dim2_dx_encode P) (dim2_dx_encode Q)"
```

### `DIM2_D_Distinct_Checks.dim2_dx_lts_iff`

Distinct legacy LTS transport.

Session: `DIM2_D_group` · Theory: `DIM2_D_Distinct_Checks` · [Source](theories/DIM2_D_group/DIM2_D_Distinct_Checks.thy#L191), line 191.

```isabelle
lemma dim2_dx_lts_iff:
  "dim2_dx_lts k G T P l Q \<longleftrightarrow>
    ri_lts k (dim2_d_encode_kctx G) (dim2_d_encode_vctx T) (dim2_dx_encode P) (dim2_dx_encode_action l) (dim2_dx_encode Q)"
```

### `DIM2_D_Distinct_Checks.dim2_dx_weak_equiv_iff`

Distinct legacy contextual equivalence transport.

Session: `DIM2_D_group` · Theory: `DIM2_D_Distinct_Checks` · [Source](theories/DIM2_D_group/DIM2_D_Distinct_Checks.thy#L218), line 218.

```isabelle
lemma dim2_dx_weak_equiv_iff:
  "dim2_dx_weak_equiv k ext_flag G T P Q \<longleftrightarrow>
    ri_weak_equiv k ext_flag (dim2_d_encode_kctx G) (dim2_d_encode_vctx T) (dim2_dx_encode P) (dim2_dx_encode Q)"
```

### `DIM2_D_Distinct_Checks.dim2_dx_nwss_equiv_iff`

Distinct legacy NWSS transport.

Session: `DIM2_D_group` · Theory: `DIM2_D_Distinct_Checks` · [Source](theories/DIM2_D_group/DIM2_D_Distinct_Checks.thy#L231), line 231.

```isabelle
lemma dim2_dx_nwss_equiv_iff:
  "dim2_dx_nwss_equiv k G H T X Y \<longleftrightarrow>
    ri_nwss_equiv k (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) (dim2_dx_encode_conf X) (dim2_dx_encode_conf Y)"
```

### `DIM2_D_Distinct_Checks.dim2_dx_legacy_root_full_abstraction`

Independent legacy full abstraction on the full free carrier.

Session: `DIM2_D_group` · Theory: `DIM2_D_Distinct_Checks` · [Source](theories/DIM2_D_group/DIM2_D_Distinct_Checks.thy#L256), line 256.

```isabelle
theorem dim2_dx_legacy_root_full_abstraction:
  fixes G :: "'b::fs dim2_dx_nctx"
  shows "dim2_dx_weak_equiv k True G T P Q \<longleftrightarrow>
    dim2_dx_root_nwss k G T P Q"
```

## 6. Additional proof factors (IF10)

### `RI_IF10_Factors.ri_if10_pres_iso_self_tests`

Finite carriers, variable support of p inside R; one zero test and all integer valuations of the other carrier.

Session: `IF10` · Theory: `RI_IF10_Factors` · [Source](theories/IF10/RI_IF10_Factors.thy#L10), line 10.

```isabelle
lemma ri_if10_pres_iso_self_tests:
  fixes p :: "('r,int) ri_expr" and q :: "('s,int) ri_expr"
  assumes fr: "finite R" and fs: "finite S" and pv: "ri_expr_vars p \<subseteq> R"
  shows "ri_pres_iso R rho p S sig q \<longleftrightarrow>
    (ri_pres_models S sig q R rho (\<lambda>_::'r. 0) (ri_eval (\<lambda>_::'r. 0) p) \<and>
      (\<forall>u::'s \<Rightarrow> int. ri_pres_models R rho p S sig u (ri_eval u q)))"
```

### `RI_IF10_Factors.ri_if10_supply_matching_transport`

Abstract witness transport under cover/discharge/challenge and old matching hypotheses.

Session: `IF10` · Theory: `RI_IF10_Factors` · [Source](theories/IF10/RI_IF10_Factors.thy#L60), line 60.

```isabelle
lemma ri_if10_supply_matching_transport:
  fixes pull_supply :: "'w \<Rightarrow> 'v"
    and ok :: "'v \<Rightarrow> bool" and ok' :: "'w \<Rightarrow> bool"
    and D :: "'v \<Rightarrow> 'b \<Rightarrow> bool" and D' :: "'w \<Rightarrow> 'b \<Rightarrow> bool"
    and C :: "'v \<Rightarrow> 'c \<Rightarrow> bool" and C' :: "'w \<Rightarrow> 'c \<Rightarrow> bool"
    and response_path :: "'c \<Rightarrow> 'z \<Rightarrow> bool" and rel :: "'b \<Rightarrow> 'z \<Rightarrow> bool"
  assumes cover: "\<And>w. ok' w \<Longrightarrow> ok (pull_supply w)"
    and discharge: "\<And>w b. ok' w \<Longrightarrow> D (pull_supply w) b \<Longrightarrow> D' w b"
    and challenge: "\<And>w c. ok' w \<Longrightarrow> C (pull_supply w) c \<Longrightarrow> C' w c"
    and old_match: "\<forall>v. ok v \<longrightarrow> (\<exists>b c z. D v b \<and> C v c \<and> response_path c z \<and> rel b z)"
  shows "\<forall>w. ok' w \<longrightarrow> (\<exists>b c z. D' w b \<and> C' w c \<and> response_path c z \<and> rel b z)"
```

### `RI_IF10_Factors.ri_if10_vin_match_alpha_factored`

Joint residual alpha transport of VIn matching.

Session: `IF10` · Theory: `RI_IF10_Factors` · [Source](theories/IF10/RI_IF10_Factors.thy#L85), line 85.

```isabelle
lemma ri_if10_vin_match_alpha_factored:
  assumes alpha: "ri_demand_res_alpha G H T d A e E"
    and old: "ri_if9c_vin_match k R G H T Y d A"
  shows "ri_if9c_vin_match k R G H T Y e E"
```

### `RI_IF10_Factors.ri_if10_supplied_star_match`

Common well-typed supply, representative hypotheses and attack tau-star; trace-based weak response. Not a refactoring of upstream full abstraction.

Session: `IF10` · Theory: `RI_IF10_Factors` · [Source](theories/IF10/RI_IF10_Factors.thy#L148), line 148.

```isabelle
lemma ri_if10_supplied_star_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and aw: "ri_proc_wf (ri_chart_env G H c) T A"
    and attack: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar A P)) X"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar A Q)) Z \<and> ri_pack_candidate k G H T X Z"
```
