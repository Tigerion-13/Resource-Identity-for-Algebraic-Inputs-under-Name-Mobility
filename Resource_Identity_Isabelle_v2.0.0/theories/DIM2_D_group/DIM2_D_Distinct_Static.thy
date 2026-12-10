theory DIM2_D_Distinct_Static
  imports DIM2_D_Distinct_Syntax
begin

type_synonym 'b dim2_dx_nctx = "ri_name \<Rightarrow> 'b dim2_d_old_kind option"
type_synonym 'b dim2_dx_hctx = "ri_handle \<Rightarrow> 'b dim2_d_old_kind option"
type_synonym 'b dim2_dx_vctx = "ri_vvar \<Rightarrow> 'b dim2_old_dim option"
type_synonym 'b dim2_dx_conf_class = "(ri_chart \<times> 'b dim2_dx_proc) set"
type_synonym 'b dim2_dx_name_res_class_type = "(ri_name \<times> 'b dim2_dx_conf_class) set"
type_synonym 'b dim2_dx_handle_res_class_type = "(ri_handle \<times> 'b dim2_dx_conf_class) set"
type_synonym 'b dim2_dx_demand_res_class_type = "(ri_sem_demand \<times> 'b dim2_dx_conf_class) set"
type_synonym 'b dim2_dx_relation_family = "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool"
type_synonym 'b dim2_dx_nwss_family = "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool"

text \<open>Legacy source Foundations/RI_Dimensions.thy: ri_typed_map.\<close>
definition dim2_dx_typed_map :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> bool" where
  "dim2_dx_typed_map G H g \<longleftrightarrow> finite (dom G) \<and> finite (dom H) \<and>
     (\<forall>a K. G a = Some K \<longrightarrow> H (g a) = Some K)"

lemma dim2_dx_typed_map_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (=))) dim2_dx_typed_map ri_typed_map"
  unfolding dim2_dx_typed_map_def ri_typed_map_def by transfer_prover


text \<open>Legacy source Calculus/RI_Static_Typing.thy: ri_input_dim.\<close>
inductive dim2_dx_input_dim :: "'b dim2_dx_nctx \<Rightarrow> ri_input \<Rightarrow> 'b dim2_old_dim \<Rightarrow> bool" where
  Leaf: "G a = Some (D2DValue D) \<Longrightarrow> dim2_dx_input_dim G (RILeaf a) D"
| Add: "dim2_dx_input_dim G e D \<Longrightarrow> dim2_dx_input_dim G f D \<Longrightarrow> dim2_dx_input_dim G (RIAdd e f) D"
| Mul: "dim2_dx_input_dim G e D \<Longrightarrow> dim2_dx_input_dim G f E \<Longrightarrow> dim2_dx_input_dim G (RIMul e f) (dim2_old_dim_mul D E)"
| Neg: "dim2_dx_input_dim G e D \<Longrightarrow> dim2_dx_input_dim G (RINeg e) D"

lemma dim2_dx_old_input_dim_least_point:
  fixes a0 :: "'b dim2_dx_nctx"
    and a1 :: "ri_input"
    and a2 :: "'b dim2_old_dim"
  shows
  "dim2_dx_input_dim a0 a1 a2 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G a D. G a = Some (D2DValue D) \<longrightarrow> RR G (RILeaf a) D) \<and>
      (\<forall>G e D f. RR G e D \<longrightarrow> RR G f D \<longrightarrow> RR G (RIAdd e f) D) \<and>
      (\<forall>G e D f E. RR G e D \<longrightarrow> RR G f E \<longrightarrow> RR G (RIMul e f) (dim2_old_dim_mul D E)) \<and>
      (\<forall>G e D. RR G e D \<longrightarrow> RR G (RINeg e) D)) \<longrightarrow> RR a0 a1 a2)"
proof (rule iffI)
  assume step: "dim2_dx_input_dim a0 a1 a2"
  show "\<forall>RR. ((\<forall>G a D. G a = Some (D2DValue D) \<longrightarrow> RR G (RILeaf a) D) \<and>
      (\<forall>G e D f. RR G e D \<longrightarrow> RR G f D \<longrightarrow> RR G (RIAdd e f) D) \<and>
      (\<forall>G e D f E. RR G e D \<longrightarrow> RR G f E \<longrightarrow> RR G (RIMul e f) (dim2_old_dim_mul D E)) \<and>
      (\<forall>G e D. RR G e D \<longrightarrow> RR G (RINeg e) D)) \<longrightarrow> RR a0 a1 a2"
  proof (intro allI impI)
    fix RR :: "'b dim2_dx_nctx \<Rightarrow> ri_input \<Rightarrow> 'b dim2_old_dim \<Rightarrow> bool"
    assume closed: "(\<forall>G a D. G a = Some (D2DValue D) \<longrightarrow> RR G (RILeaf a) D) \<and>
      (\<forall>G e D f. RR G e D \<longrightarrow> RR G f D \<longrightarrow> RR G (RIAdd e f) D) \<and>
      (\<forall>G e D f E. RR G e D \<longrightarrow> RR G f E \<longrightarrow> RR G (RIMul e f) (dim2_old_dim_mul D E)) \<and>
      (\<forall>G e D. RR G e D \<longrightarrow> RR G (RINeg e) D)"
    have rule0: "\<And>G a D. G a = Some (D2DValue D) \<Longrightarrow> RR G (RILeaf a) D" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G e D f. RR G e D \<Longrightarrow> RR G f D \<Longrightarrow> RR G (RIAdd e f) D" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G e D f E. RR G e D \<Longrightarrow> RR G f E \<Longrightarrow> RR G (RIMul e f) (dim2_old_dim_mul D E)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G e D. RR G e D \<Longrightarrow> RR G (RINeg e) D" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2"
      apply (induction rule: dim2_dx_input_dim.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G a D. G a = Some (D2DValue D) \<longrightarrow> RR G (RILeaf a) D) \<and>
      (\<forall>G e D f. RR G e D \<longrightarrow> RR G f D \<longrightarrow> RR G (RIAdd e f) D) \<and>
      (\<forall>G e D f E. RR G e D \<longrightarrow> RR G f E \<longrightarrow> RR G (RIMul e f) (dim2_old_dim_mul D E)) \<and>
      (\<forall>G e D. RR G e D \<longrightarrow> RR G (RINeg e) D)) \<longrightarrow> RR a0 a1 a2"
  let ?RR = "dim2_dx_input_dim :: 'b dim2_dx_nctx \<Rightarrow> ri_input \<Rightarrow> 'b dim2_old_dim \<Rightarrow> bool"
  have closed: "(\<forall>G a D. G a = Some (D2DValue D) \<longrightarrow> ?RR G (RILeaf a) D) \<and>
      (\<forall>G e D f. ?RR G e D \<longrightarrow> ?RR G f D \<longrightarrow> ?RR G (RIAdd e f) D) \<and>
      (\<forall>G e D f E. ?RR G e D \<longrightarrow> ?RR G f E \<longrightarrow> ?RR G (RIMul e f) (dim2_old_dim_mul D E)) \<and>
      (\<forall>G e D. ?RR G e D \<longrightarrow> ?RR G (RINeg e) D)"
    apply (intro conjI allI impI)
    apply (rule dim2_dx_input_dim.Leaf; assumption)
    apply (rule dim2_dx_input_dim.Add; assumption)
    apply (rule dim2_dx_input_dim.Mul; assumption)
    apply (rule dim2_dx_input_dim.Neg; assumption)
    done
  show "dim2_dx_input_dim a0 a1 a2"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_old_input_dim_least:
  "dim2_dx_input_dim = (\<lambda>a0 a1 a2. \<forall>RR. ((\<forall>G a D. G a = Some (D2DValue D) \<longrightarrow> RR G (RILeaf a) D) \<and>
      (\<forall>G e D f. RR G e D \<longrightarrow> RR G f D \<longrightarrow> RR G (RIAdd e f) D) \<and>
      (\<forall>G e D f E. RR G e D \<longrightarrow> RR G f E \<longrightarrow> RR G (RIMul e f) (dim2_old_dim_mul D E)) \<and>
      (\<forall>G e D. RR G e D \<longrightarrow> RR G (RINeg e) D)) \<longrightarrow> RR a0 a1 a2)"
  by (intro ext, rule dim2_dx_old_input_dim_least_point)

lemma dim2_dx_new_input_dim_least_point:
  fixes a0 :: "'d::ab_group_add ri_nctx"
    and a1 :: "ri_input"
    and a2 :: "'d::ab_group_add ri_dim"
  shows
  "ri_input_dim a0 a1 a2 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G a D. G a = Some (RIValueKind D) \<longrightarrow> RR G (RILeaf a) D) \<and>
      (\<forall>G e D f. RR G e D \<longrightarrow> RR G f D \<longrightarrow> RR G (RIAdd e f) D) \<and>
      (\<forall>G e D f E. RR G e D \<longrightarrow> RR G f E \<longrightarrow> RR G (RIMul e f) (ri_dim_mul D E)) \<and>
      (\<forall>G e D. RR G e D \<longrightarrow> RR G (RINeg e) D)) \<longrightarrow> RR a0 a1 a2)"
proof (rule iffI)
  assume step: "ri_input_dim a0 a1 a2"
  show "\<forall>RR. ((\<forall>G a D. G a = Some (RIValueKind D) \<longrightarrow> RR G (RILeaf a) D) \<and>
      (\<forall>G e D f. RR G e D \<longrightarrow> RR G f D \<longrightarrow> RR G (RIAdd e f) D) \<and>
      (\<forall>G e D f E. RR G e D \<longrightarrow> RR G f E \<longrightarrow> RR G (RIMul e f) (ri_dim_mul D E)) \<and>
      (\<forall>G e D. RR G e D \<longrightarrow> RR G (RINeg e) D)) \<longrightarrow> RR a0 a1 a2"
  proof (intro allI impI)
    fix RR :: "'d::ab_group_add ri_nctx \<Rightarrow> ri_input \<Rightarrow> 'd::ab_group_add ri_dim \<Rightarrow> bool"
    assume closed: "(\<forall>G a D. G a = Some (RIValueKind D) \<longrightarrow> RR G (RILeaf a) D) \<and>
      (\<forall>G e D f. RR G e D \<longrightarrow> RR G f D \<longrightarrow> RR G (RIAdd e f) D) \<and>
      (\<forall>G e D f E. RR G e D \<longrightarrow> RR G f E \<longrightarrow> RR G (RIMul e f) (ri_dim_mul D E)) \<and>
      (\<forall>G e D. RR G e D \<longrightarrow> RR G (RINeg e) D)"
    have rule0: "\<And>G a D. G a = Some (RIValueKind D) \<Longrightarrow> RR G (RILeaf a) D" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G e D f. RR G e D \<Longrightarrow> RR G f D \<Longrightarrow> RR G (RIAdd e f) D" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G e D f E. RR G e D \<Longrightarrow> RR G f E \<Longrightarrow> RR G (RIMul e f) (ri_dim_mul D E)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G e D. RR G e D \<Longrightarrow> RR G (RINeg e) D" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2"
      apply (induction rule: ri_input_dim.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G a D. G a = Some (RIValueKind D) \<longrightarrow> RR G (RILeaf a) D) \<and>
      (\<forall>G e D f. RR G e D \<longrightarrow> RR G f D \<longrightarrow> RR G (RIAdd e f) D) \<and>
      (\<forall>G e D f E. RR G e D \<longrightarrow> RR G f E \<longrightarrow> RR G (RIMul e f) (ri_dim_mul D E)) \<and>
      (\<forall>G e D. RR G e D \<longrightarrow> RR G (RINeg e) D)) \<longrightarrow> RR a0 a1 a2"
  let ?RR = "ri_input_dim :: 'd::ab_group_add ri_nctx \<Rightarrow> ri_input \<Rightarrow> 'd::ab_group_add ri_dim \<Rightarrow> bool"
  have closed: "(\<forall>G a D. G a = Some (RIValueKind D) \<longrightarrow> ?RR G (RILeaf a) D) \<and>
      (\<forall>G e D f. ?RR G e D \<longrightarrow> ?RR G f D \<longrightarrow> ?RR G (RIAdd e f) D) \<and>
      (\<forall>G e D f E. ?RR G e D \<longrightarrow> ?RR G f E \<longrightarrow> ?RR G (RIMul e f) (ri_dim_mul D E)) \<and>
      (\<forall>G e D. ?RR G e D \<longrightarrow> ?RR G (RINeg e) D)"
    apply (intro conjI allI impI)
    apply (rule ri_input_dim.Leaf; assumption)
    apply (rule ri_input_dim.Add; assumption)
    apply (rule ri_input_dim.Mul; assumption)
    apply (rule ri_input_dim.Neg; assumption)
    done
  show "ri_input_dim a0 a1 a2"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_new_input_dim_least:
  "ri_input_dim = (\<lambda>a0 a1 a2. \<forall>RR. ((\<forall>G a D. G a = Some (RIValueKind D) \<longrightarrow> RR G (RILeaf a) D) \<and>
      (\<forall>G e D f. RR G e D \<longrightarrow> RR G f D \<longrightarrow> RR G (RIAdd e f) D) \<and>
      (\<forall>G e D f E. RR G e D \<longrightarrow> RR G f E \<longrightarrow> RR G (RIMul e f) (ri_dim_mul D E)) \<and>
      (\<forall>G e D. RR G e D \<longrightarrow> RR G (RINeg e) D)) \<longrightarrow> RR a0 a1 a2)"
  by (intro ext, rule dim2_dx_new_input_dim_least_point)

lemma dim2_dx_input_dim_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (=) (rel_fun dim2_dx_dim_rel (=)))) dim2_dx_input_dim ri_input_dim"
  unfolding dim2_dx_old_input_dim_least dim2_dx_new_input_dim_least by transfer_prover


text \<open>Legacy source Calculus/RI_Static_Typing.thy: ri_value_adm.\<close>
inductive dim2_dx_value_adm :: "'b dim2_dx_vctx \<Rightarrow> ri_value_expression \<Rightarrow> 'b dim2_old_dim \<Rightarrow> bool" where
  Var: "T x = Some D \<Longrightarrow> dim2_dx_value_adm T (RI_X x) D"
| Lit: "dim2_dx_value_adm T (RI_C r) D"
| Add: "dim2_dx_value_adm T v D \<Longrightarrow> dim2_dx_value_adm T w D \<Longrightarrow> dim2_dx_value_adm T (RI_Plus v w) D"
| Mul: "dim2_dx_value_adm T v D \<Longrightarrow> dim2_dx_value_adm T w E \<Longrightarrow> dim2_dx_value_adm T (RI_Times v w) (dim2_old_dim_mul D E)"
| Neg: "dim2_dx_value_adm T v D \<Longrightarrow> dim2_dx_value_adm T (RI_Minus v) D"

lemma dim2_dx_old_value_adm_least_point:
  fixes a0 :: "'b dim2_dx_vctx"
    and a1 :: "ri_value_expression"
    and a2 :: "'b dim2_old_dim"
  shows
  "dim2_dx_value_adm a0 a1 a2 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>T x D. T x = Some D \<longrightarrow> RR T (RI_X x) D) \<and>
      (\<forall>T r D. RR T (RI_C r) D) \<and>
      (\<forall>T v D w. RR T v D \<longrightarrow> RR T w D \<longrightarrow> RR T (RI_Plus v w) D) \<and>
      (\<forall>T v D w E. RR T v D \<longrightarrow> RR T w E \<longrightarrow> RR T (RI_Times v w) (dim2_old_dim_mul D E)) \<and>
      (\<forall>T v D. RR T v D \<longrightarrow> RR T (RI_Minus v) D)) \<longrightarrow> RR a0 a1 a2)"
proof (rule iffI)
  assume step: "dim2_dx_value_adm a0 a1 a2"
  show "\<forall>RR. ((\<forall>T x D. T x = Some D \<longrightarrow> RR T (RI_X x) D) \<and>
      (\<forall>T r D. RR T (RI_C r) D) \<and>
      (\<forall>T v D w. RR T v D \<longrightarrow> RR T w D \<longrightarrow> RR T (RI_Plus v w) D) \<and>
      (\<forall>T v D w E. RR T v D \<longrightarrow> RR T w E \<longrightarrow> RR T (RI_Times v w) (dim2_old_dim_mul D E)) \<and>
      (\<forall>T v D. RR T v D \<longrightarrow> RR T (RI_Minus v) D)) \<longrightarrow> RR a0 a1 a2"
  proof (intro allI impI)
    fix RR :: "'b dim2_dx_vctx \<Rightarrow> ri_value_expression \<Rightarrow> 'b dim2_old_dim \<Rightarrow> bool"
    assume closed: "(\<forall>T x D. T x = Some D \<longrightarrow> RR T (RI_X x) D) \<and>
      (\<forall>T r D. RR T (RI_C r) D) \<and>
      (\<forall>T v D w. RR T v D \<longrightarrow> RR T w D \<longrightarrow> RR T (RI_Plus v w) D) \<and>
      (\<forall>T v D w E. RR T v D \<longrightarrow> RR T w E \<longrightarrow> RR T (RI_Times v w) (dim2_old_dim_mul D E)) \<and>
      (\<forall>T v D. RR T v D \<longrightarrow> RR T (RI_Minus v) D)"
    have rule0: "\<And>T x D. T x = Some D \<Longrightarrow> RR T (RI_X x) D" using closed[THEN conjunct1] by blast
    have rule1: "\<And>T r D. RR T (RI_C r) D" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>T v D w. RR T v D \<Longrightarrow> RR T w D \<Longrightarrow> RR T (RI_Plus v w) D" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>T v D w E. RR T v D \<Longrightarrow> RR T w E \<Longrightarrow> RR T (RI_Times v w) (dim2_old_dim_mul D E)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>T v D. RR T v D \<Longrightarrow> RR T (RI_Minus v) D" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2"
      apply (induction rule: dim2_dx_value_adm.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>T x D. T x = Some D \<longrightarrow> RR T (RI_X x) D) \<and>
      (\<forall>T r D. RR T (RI_C r) D) \<and>
      (\<forall>T v D w. RR T v D \<longrightarrow> RR T w D \<longrightarrow> RR T (RI_Plus v w) D) \<and>
      (\<forall>T v D w E. RR T v D \<longrightarrow> RR T w E \<longrightarrow> RR T (RI_Times v w) (dim2_old_dim_mul D E)) \<and>
      (\<forall>T v D. RR T v D \<longrightarrow> RR T (RI_Minus v) D)) \<longrightarrow> RR a0 a1 a2"
  let ?RR = "dim2_dx_value_adm :: 'b dim2_dx_vctx \<Rightarrow> ri_value_expression \<Rightarrow> 'b dim2_old_dim \<Rightarrow> bool"
  have closed: "(\<forall>T x D. T x = Some D \<longrightarrow> ?RR T (RI_X x) D) \<and>
      (\<forall>T r D. ?RR T (RI_C r) D) \<and>
      (\<forall>T v D w. ?RR T v D \<longrightarrow> ?RR T w D \<longrightarrow> ?RR T (RI_Plus v w) D) \<and>
      (\<forall>T v D w E. ?RR T v D \<longrightarrow> ?RR T w E \<longrightarrow> ?RR T (RI_Times v w) (dim2_old_dim_mul D E)) \<and>
      (\<forall>T v D. ?RR T v D \<longrightarrow> ?RR T (RI_Minus v) D)"
    apply (intro conjI allI impI)
    apply (rule dim2_dx_value_adm.Var; assumption)
    apply (rule dim2_dx_value_adm.Lit; assumption)
    apply (rule dim2_dx_value_adm.Add; assumption)
    apply (rule dim2_dx_value_adm.Mul; assumption)
    apply (rule dim2_dx_value_adm.Neg; assumption)
    done
  show "dim2_dx_value_adm a0 a1 a2"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_old_value_adm_least:
  "dim2_dx_value_adm = (\<lambda>a0 a1 a2. \<forall>RR. ((\<forall>T x D. T x = Some D \<longrightarrow> RR T (RI_X x) D) \<and>
      (\<forall>T r D. RR T (RI_C r) D) \<and>
      (\<forall>T v D w. RR T v D \<longrightarrow> RR T w D \<longrightarrow> RR T (RI_Plus v w) D) \<and>
      (\<forall>T v D w E. RR T v D \<longrightarrow> RR T w E \<longrightarrow> RR T (RI_Times v w) (dim2_old_dim_mul D E)) \<and>
      (\<forall>T v D. RR T v D \<longrightarrow> RR T (RI_Minus v) D)) \<longrightarrow> RR a0 a1 a2)"
  by (intro ext, rule dim2_dx_old_value_adm_least_point)

lemma dim2_dx_new_value_adm_least_point:
  fixes a0 :: "'d::ab_group_add ri_vctx"
    and a1 :: "ri_value_expression"
    and a2 :: "'d::ab_group_add ri_dim"
  shows
  "ri_value_adm a0 a1 a2 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>T x D. T x = Some D \<longrightarrow> RR T (RI_X x) D) \<and>
      (\<forall>T r D. RR T (RI_C r) D) \<and>
      (\<forall>T v D w. RR T v D \<longrightarrow> RR T w D \<longrightarrow> RR T (RI_Plus v w) D) \<and>
      (\<forall>T v D w E. RR T v D \<longrightarrow> RR T w E \<longrightarrow> RR T (RI_Times v w) (ri_dim_mul D E)) \<and>
      (\<forall>T v D. RR T v D \<longrightarrow> RR T (RI_Minus v) D)) \<longrightarrow> RR a0 a1 a2)"
proof (rule iffI)
  assume step: "ri_value_adm a0 a1 a2"
  show "\<forall>RR. ((\<forall>T x D. T x = Some D \<longrightarrow> RR T (RI_X x) D) \<and>
      (\<forall>T r D. RR T (RI_C r) D) \<and>
      (\<forall>T v D w. RR T v D \<longrightarrow> RR T w D \<longrightarrow> RR T (RI_Plus v w) D) \<and>
      (\<forall>T v D w E. RR T v D \<longrightarrow> RR T w E \<longrightarrow> RR T (RI_Times v w) (ri_dim_mul D E)) \<and>
      (\<forall>T v D. RR T v D \<longrightarrow> RR T (RI_Minus v) D)) \<longrightarrow> RR a0 a1 a2"
  proof (intro allI impI)
    fix RR :: "'d::ab_group_add ri_vctx \<Rightarrow> ri_value_expression \<Rightarrow> 'd::ab_group_add ri_dim \<Rightarrow> bool"
    assume closed: "(\<forall>T x D. T x = Some D \<longrightarrow> RR T (RI_X x) D) \<and>
      (\<forall>T r D. RR T (RI_C r) D) \<and>
      (\<forall>T v D w. RR T v D \<longrightarrow> RR T w D \<longrightarrow> RR T (RI_Plus v w) D) \<and>
      (\<forall>T v D w E. RR T v D \<longrightarrow> RR T w E \<longrightarrow> RR T (RI_Times v w) (ri_dim_mul D E)) \<and>
      (\<forall>T v D. RR T v D \<longrightarrow> RR T (RI_Minus v) D)"
    have rule0: "\<And>T x D. T x = Some D \<Longrightarrow> RR T (RI_X x) D" using closed[THEN conjunct1] by blast
    have rule1: "\<And>T r D. RR T (RI_C r) D" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>T v D w. RR T v D \<Longrightarrow> RR T w D \<Longrightarrow> RR T (RI_Plus v w) D" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>T v D w E. RR T v D \<Longrightarrow> RR T w E \<Longrightarrow> RR T (RI_Times v w) (ri_dim_mul D E)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>T v D. RR T v D \<Longrightarrow> RR T (RI_Minus v) D" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2"
      apply (induction rule: ri_value_adm.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>T x D. T x = Some D \<longrightarrow> RR T (RI_X x) D) \<and>
      (\<forall>T r D. RR T (RI_C r) D) \<and>
      (\<forall>T v D w. RR T v D \<longrightarrow> RR T w D \<longrightarrow> RR T (RI_Plus v w) D) \<and>
      (\<forall>T v D w E. RR T v D \<longrightarrow> RR T w E \<longrightarrow> RR T (RI_Times v w) (ri_dim_mul D E)) \<and>
      (\<forall>T v D. RR T v D \<longrightarrow> RR T (RI_Minus v) D)) \<longrightarrow> RR a0 a1 a2"
  let ?RR = "ri_value_adm :: 'd::ab_group_add ri_vctx \<Rightarrow> ri_value_expression \<Rightarrow> 'd::ab_group_add ri_dim \<Rightarrow> bool"
  have closed: "(\<forall>T x D. T x = Some D \<longrightarrow> ?RR T (RI_X x) D) \<and>
      (\<forall>T r D. ?RR T (RI_C r) D) \<and>
      (\<forall>T v D w. ?RR T v D \<longrightarrow> ?RR T w D \<longrightarrow> ?RR T (RI_Plus v w) D) \<and>
      (\<forall>T v D w E. ?RR T v D \<longrightarrow> ?RR T w E \<longrightarrow> ?RR T (RI_Times v w) (ri_dim_mul D E)) \<and>
      (\<forall>T v D. ?RR T v D \<longrightarrow> ?RR T (RI_Minus v) D)"
    apply (intro conjI allI impI)
    apply (rule ri_value_adm.Var; assumption)
    apply (rule ri_value_adm.Lit; assumption)
    apply (rule ri_value_adm.Add; assumption)
    apply (rule ri_value_adm.Mul; assumption)
    apply (rule ri_value_adm.Neg; assumption)
    done
  show "ri_value_adm a0 a1 a2"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_new_value_adm_least:
  "ri_value_adm = (\<lambda>a0 a1 a2. \<forall>RR. ((\<forall>T x D. T x = Some D \<longrightarrow> RR T (RI_X x) D) \<and>
      (\<forall>T r D. RR T (RI_C r) D) \<and>
      (\<forall>T v D w. RR T v D \<longrightarrow> RR T w D \<longrightarrow> RR T (RI_Plus v w) D) \<and>
      (\<forall>T v D w E. RR T v D \<longrightarrow> RR T w E \<longrightarrow> RR T (RI_Times v w) (ri_dim_mul D E)) \<and>
      (\<forall>T v D. RR T v D \<longrightarrow> RR T (RI_Minus v) D)) \<longrightarrow> RR a0 a1 a2)"
  by (intro ext, rule dim2_dx_new_value_adm_least_point)

lemma dim2_dx_value_adm_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun dim2_dx_dim_rel (=)))) dim2_dx_value_adm ri_value_adm"
  unfolding dim2_dx_old_value_adm_least dim2_dx_new_value_adm_least by transfer_prover


text \<open>Legacy source Calculus/RI_Static_Typing.thy: ri_typed_vsubst.\<close>
definition dim2_dx_typed_vsubst :: "'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> bool" where
  "dim2_dx_typed_vsubst T U s \<longleftrightarrow> finite (dom T) \<and> finite (dom U) \<and>
    (\<forall>x D. T x = Some D \<longrightarrow> dim2_dx_value_adm U (s x) D)"

lemma dim2_dx_typed_vsubst_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=))) dim2_dx_typed_vsubst ri_typed_vsubst"
  unfolding dim2_dx_typed_vsubst_def ri_typed_vsubst_def by transfer_prover


text \<open>Legacy source Foundations/RI_Value_Equality.thy: ri_value_eq.\<close>
definition dim2_dx_value_eq :: "'b dim2_dx_vctx \<Rightarrow> 'b dim2_old_dim \<Rightarrow> ri_value_expression \<Rightarrow> ri_value_expression \<Rightarrow> bool" where
  "dim2_dx_value_eq T D v w \<longleftrightarrow>
    dim2_dx_value_adm T v D \<and> dim2_dx_value_adm T w D \<and> ri_poly_eq v w"

lemma dim2_dx_value_eq_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_dim_rel (=))) dim2_dx_value_eq ri_value_eq"
  unfolding dim2_dx_value_eq_def ri_value_eq_def by transfer_prover


text \<open>Legacy source Calculus/RI_Guard_Syntax.thy: ri_vatom_wf.\<close>
fun dim2_dx_vatom_wf :: "'b dim2_dx_vctx \<Rightarrow> ri_vatom \<Rightarrow> bool" where
  "dim2_dx_vatom_wf T (b,(v,w)) = (\<exists>D. dim2_dx_value_adm T v D \<and> dim2_dx_value_adm T w D)"

lemma dim2_dx_old_vatom_wf_point: "dim2_dx_vatom_wf T zz = (case zz of (b,(v,w)) \<Rightarrow> (\<exists>D. dim2_dx_value_adm T v D \<and> dim2_dx_value_adm T w D))"
proof -
  obtain b v w where z: "zz = (b,(v,w))"
    by (cases zz) (auto split: prod.splits)
  show ?thesis by (simp add: z)
qed
lemma dim2_dx_old_vatom_wf_normal: "dim2_dx_vatom_wf = (\<lambda>T zz. (case zz of (b,(v,w)) \<Rightarrow> (\<exists>D. dim2_dx_value_adm T v D \<and> dim2_dx_value_adm T w D)))"
  by (rule ext, rule ext, rule dim2_dx_old_vatom_wf_point)

lemma dim2_dx_new_vatom_wf_point: "ri_vatom_wf T zz = (case zz of (b,(v,w)) \<Rightarrow> (\<exists>D. ri_value_adm T v D \<and> ri_value_adm T w D))"
proof -
  obtain b v w where z: "zz = (b,(v,w))"
    by (cases zz) (auto split: prod.splits)
  show ?thesis by (simp add: z)
qed
lemma dim2_dx_new_vatom_wf_normal: "ri_vatom_wf = (\<lambda>T zz. (case zz of (b,(v,w)) \<Rightarrow> (\<exists>D. ri_value_adm T v D \<and> ri_value_adm T w D)))"
  by (rule ext, rule ext, rule dim2_dx_new_vatom_wf_point)

lemma dim2_dx_vatom_wf_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=)) dim2_dx_vatom_wf ri_vatom_wf"
  unfolding dim2_dx_old_vatom_wf_normal dim2_dx_new_vatom_wf_normal by transfer_prover


text \<open>Legacy source Calculus/RI_Guard_Syntax.thy: ri_vcond_wf.\<close>
definition dim2_dx_vcond_wf :: "'b dim2_dx_vctx \<Rightarrow> ri_vcond \<Rightarrow> bool" where
  "dim2_dx_vcond_wf T c \<longleftrightarrow> (\<forall>a\<in>ri_guard_atoms c. dim2_dx_vatom_wf T a)"

lemma dim2_dx_vcond_wf_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=)) dim2_dx_vcond_wf ri_vcond_wf"
  unfolding dim2_dx_vcond_wf_def ri_vcond_wf_def by transfer_prover


text \<open>Legacy source Calculus/RI_Guard_Semantics.thy: ri_vverdict.\<close>
definition dim2_dx_vverdict :: "'b dim2_dx_vctx \<Rightarrow> ri_vcond \<Rightarrow> ri_verdict" where
  "dim2_dx_vverdict T c =
    (if (\<forall>s. dim2_dx_typed_vsubst T Map.empty s \<longrightarrow> ri_vsat s c) then RITrue
     else if (\<forall>s. dim2_dx_typed_vsubst T Map.empty s \<longrightarrow> \<not> ri_vsat s c) then RIFalse
     else RIUnknown)"

lemma dim2_dx_vverdict_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=)) dim2_dx_vverdict ri_vverdict"
  unfolding dim2_dx_vverdict_def ri_vverdict_def by transfer_prover


text \<open>Legacy source Calculus/RI_Guard_Semantics.thy: ri_nverdict.\<close>
definition dim2_dx_nverdict :: "'b dim2_dx_nctx \<Rightarrow> ri_ncond \<Rightarrow> ri_verdict" where
  "dim2_dx_nverdict G c = (if ri_nsat id c then RITrue else RIFalse)"

lemma dim2_dx_nverdict_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (=)) dim2_dx_nverdict ri_nverdict"
  unfolding dim2_dx_nverdict_def ri_nverdict_def by transfer_prover


text \<open>Legacy source Calculus/RI_Guard_Semantics.thy: ri_vcond_eq.\<close>
definition dim2_dx_vcond_eq :: "'b dim2_dx_vctx \<Rightarrow> ri_vcond \<Rightarrow> ri_vcond \<Rightarrow> bool" where
  "dim2_dx_vcond_eq T c d \<longleftrightarrow> dim2_dx_vcond_wf T c \<and> dim2_dx_vcond_wf T d \<and>
   (\<forall>s. dim2_dx_typed_vsubst T Map.empty s \<longrightarrow> ri_vsat s c = ri_vsat s d)"

lemma dim2_dx_vcond_eq_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=)) dim2_dx_vcond_eq ri_vcond_eq"
  unfolding dim2_dx_vcond_eq_def ri_vcond_eq_def by transfer_prover


text \<open>Legacy source Calculus/RI_Process_Syntax.thy: ri_proc_names.\<close>
definition dim2_dx_proc_names :: "'b::fs dim2_dx_proc \<Rightarrow> ri_name set" where
  "dim2_dx_proc_names P = atom -` supp P"

lemma dim2_dx_proc_names_transfer [transfer_rule]:
  "(rel_fun dim2_dx_graph (=)) dim2_dx_proc_names ri_proc_names"
  unfolding dim2_dx_proc_names_def ri_proc_names_def by transfer_prover


text \<open>Legacy source Calculus/RI_Process_Syntax.thy: ri_proc_vars.\<close>
definition dim2_dx_proc_vars :: "'b::fs dim2_dx_proc \<Rightarrow> ri_vvar set" where
  "dim2_dx_proc_vars P = atom -` supp P"

lemma dim2_dx_proc_vars_transfer [transfer_rule]:
  "(rel_fun dim2_dx_graph (=)) dim2_dx_proc_vars ri_proc_vars"
  unfolding dim2_dx_proc_vars_def ri_proc_vars_def by transfer_prover


text \<open>Legacy source Calculus/RI_Process_Substitution_Typing.thy: ri_subst_pair.\<close>
definition dim2_dx_subst_pair :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> bool" where
  "dim2_dx_subst_pair G T H U g s \<longleftrightarrow> dim2_dx_typed_map G H g \<and> dim2_dx_typed_vsubst T U s"

lemma dim2_dx_subst_pair_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=))))) dim2_dx_subst_pair ri_subst_pair"
  unfolding dim2_dx_subst_pair_def ri_subst_pair_def by transfer_prover


text \<open>Legacy source Calculus/RI_Typed_Aggregation.thy: ri_payload_resources.\<close>
definition dim2_dx_payload_resources :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_discipline \<Rightarrow> ri_input \<Rightarrow> (ri_role set \<Rightarrow> ri_value_expression) \<Rightarrow> bool" where
  "dim2_dx_payload_resources G T k e u \<longleftrightarrow>
    (\<forall>r\<in>ri_resources k e. \<exists>E. G (ri_rho e r) = Some (D2DValue E) \<and>
       dim2_dx_value_adm T (u r) E)"

lemma dim2_dx_payload_resources_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=))) dim2_dx_payload_resources ri_payload_resources"
  unfolding dim2_dx_payload_resources_def ri_payload_resources_def by transfer_prover


text \<open>Legacy source Reduction/RI_Weak_Contextual_Equivalence.thy: ri_output_on.\<close>
definition dim2_dx_output_on :: "ri_name \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_output_on a L \<longleftrightarrow> (\<exists>m. L = DXNOut a m) \<or> (\<exists>v. L = DXVOut a v)"

lemma dim2_dx_output_on_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (dim2_dx_graph :: 'b::fs dim2_dx_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool) (=))) dim2_dx_output_on ri_output_on"
proof (rule rel_funI, rule rel_funI)
  fix a b :: ri_name and L :: "'b dim2_dx_proc" and M :: "'b dim2_free_grade ri_proc"
  assume ab: "a = b" and lm: "dim2_dx_graph L M"
  have nout: "\<And>m. (L = DXNOut a m) = (M = RIPNOut b m)"
  proof -
    fix m :: ri_name
    have g: "dim2_dx_graph (DXNOut a m) (RIPNOut b m)"
      unfolding ab by (rule dim2_dx_graph.GNOut)
    show "(L = DXNOut a m) = (M = RIPNOut b m)"
    proof (rule iffI)
      assume e: "L = DXNOut a m"
      have lm': "dim2_dx_graph (DXNOut a m) M" using lm unfolding e .
      show "M = RIPNOut b m" by (rule dim2_dx_graph_right_unique[OF lm' g])
    next
      assume e: "M = RIPNOut b m"
      have lm': "dim2_dx_graph L (RIPNOut b m)" using lm unfolding e .
      show "L = DXNOut a m" by (rule dim2_dx_graph_left_unique[OF lm' g])
    qed
  qed
  have vout: "\<And>v. (L = DXVOut a v) = (M = RIPVOut b v)"
  proof -
    fix v :: ri_value_expression
    have g: "dim2_dx_graph (DXVOut a v) (RIPVOut b v)"
      unfolding ab by (rule dim2_dx_graph.GVOut)
    show "(L = DXVOut a v) = (M = RIPVOut b v)"
    proof (rule iffI)
      assume e: "L = DXVOut a v"
      have lm': "dim2_dx_graph (DXVOut a v) M" using lm unfolding e .
      show "M = RIPVOut b v" by (rule dim2_dx_graph_right_unique[OF lm' g])
    next
      assume e: "M = RIPVOut b v"
      have lm': "dim2_dx_graph L (RIPVOut b v)" using lm unfolding e .
      show "L = DXVOut a v" by (rule dim2_dx_graph_left_unique[OF lm' g])
    qed
  qed
  show "dim2_dx_output_on a L = ri_output_on b M"
    unfolding dim2_dx_output_on_def ri_output_on_def
    by (simp only: nout vout)
qed


text \<open>Legacy source Labelled_Semantics/RI_Process_Actions.thy: ri_value_dim_at.\<close>
definition dim2_dx_value_dim_at :: "'b dim2_dx_nctx \<Rightarrow> ri_name \<Rightarrow> 'b dim2_old_dim option" where
  "dim2_dx_value_dim_at G a = (case G a of Some (D2DValue D) \<Rightarrow> Some D | _ \<Rightarrow> None)"

lemma dim2_dx_value_dim_at_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option (dim2_dx_kind_rel :: 'b dim2_d_old_kind \<Rightarrow> 'b dim2_free_grade ri_kind \<Rightarrow> bool))) (rel_fun (=) (rel_option dim2_dx_dim_rel))) dim2_dx_value_dim_at ri_value_dim_at"
proof (rule rel_funI, rule rel_funI)
  fix G :: "'b dim2_dx_nctx" and H :: "'b dim2_free_grade ri_nctx"
    and a b :: ri_name
  assume gh: "rel_fun (=) (rel_option dim2_dx_kind_rel) G H" and ab: "a = b"
  have at: "rel_option dim2_dx_kind_rel (G a) (H b)"
    by (rule rel_funD[OF gh ab])
  have eq: "H b = map_option dim2_d_encode_kind (G a)"
    by (rule dim2_dx_kind_option_encode[OF at])
  show "rel_option dim2_dx_dim_rel (dim2_dx_value_dim_at G a) (ri_value_dim_at H b)"
    unfolding dim2_dx_value_dim_at_def ri_value_dim_at_def eq
    by (cases "G a") (auto simp: dim2_dx_dim_rel_def split: dim2_d_old_kind.splits)
qed


text \<open>Legacy source Labelled_Semantics/RI_Process_Actions.thy: ri_demand_ok.\<close>
definition dim2_dx_demand_ok :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_demand \<Rightarrow> bool" where
  "dim2_dx_demand_ok G T d \<longleftrightarrow>
    finite (dom d) \<and> dom d \<inter> dom T = {} \<and>
    (\<forall>z a. d z = Some a \<longrightarrow> (\<exists>D. G a = Some (D2DValue D)))"

lemma dim2_dx_demand_ok_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=))) dim2_dx_demand_ok ri_demand_ok"
  unfolding dim2_dx_demand_ok_def ri_demand_ok_def by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Actions.thy: ri_demand_target.\<close>
definition dim2_dx_demand_target :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_demand \<Rightarrow> 'b dim2_dx_vctx" where
  "dim2_dx_demand_target G T d = (\<lambda>z. case d z of None \<Rightarrow> T z | Some a \<Rightarrow> dim2_dx_value_dim_at G a)"

lemma dim2_dx_demand_target_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (=) (rel_option dim2_dx_dim_rel))))) dim2_dx_demand_target ri_demand_target"
  unfolding dim2_dx_demand_target_def ri_demand_target_def by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Actions.thy: ri_demand_assignment.\<close>
definition dim2_dx_demand_assignment :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_demand \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> bool" where
  "dim2_dx_demand_assignment G T d u \<longleftrightarrow>
    (\<forall>z a. d z = Some a \<longrightarrow>
      (\<exists>D. G a = Some (D2DValue D) \<and> dim2_dx_value_adm T (u z) D))"

lemma dim2_dx_demand_assignment_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=))) dim2_dx_demand_assignment ri_demand_assignment"
  unfolding dim2_dx_demand_assignment_def ri_demand_assignment_def by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Actions.thy: ri_action_names.\<close>
fun dim2_dx_action_names :: "'b dim2_dx_action \<Rightarrow> ri_name set" where
  "dim2_dx_action_names DXATau = {}"
| "dim2_dx_action_names (DXANIn a n K) = {a,n}"
| "dim2_dx_action_names (DXADemand d) = ri_demand_subjects d"
| "dim2_dx_action_names (DXAVOut a v) = {a}"
| "dim2_dx_action_names (DXANOut a b) = {a,b}"
| "dim2_dx_action_names (DXABOut a b K) = {a,b}"

lemma dim2_dx_old_action_names_point: "dim2_dx_action_names zz = (case zz of DXATau \<Rightarrow> {} | DXANIn a n K \<Rightarrow> {a,n} | DXADemand d \<Rightarrow> ri_demand_subjects d | DXAVOut a v \<Rightarrow> {a} | DXANOut a b \<Rightarrow> {a,b} | DXABOut a b K \<Rightarrow> {a,b})"
  by (cases zz) simp_all
lemma dim2_dx_old_action_names_normal: "dim2_dx_action_names = (\<lambda>zz. (case zz of DXATau \<Rightarrow> {} | DXANIn a n K \<Rightarrow> {a,n} | DXADemand d \<Rightarrow> ri_demand_subjects d | DXAVOut a v \<Rightarrow> {a} | DXANOut a b \<Rightarrow> {a,b} | DXABOut a b K \<Rightarrow> {a,b}))"
  by (rule ext, rule dim2_dx_old_action_names_point)

lemma dim2_dx_new_action_names_point: "ri_action_names zz = (case zz of RITau \<Rightarrow> {} | RIANIn a n K \<Rightarrow> {a,n} | RIADemand d \<Rightarrow> ri_demand_subjects d | RIAVOut a v \<Rightarrow> {a} | RIANOut a b \<Rightarrow> {a,b} | RIABOut a b K \<Rightarrow> {a,b})"
  by (cases zz) simp_all
lemma dim2_dx_new_action_names_normal: "ri_action_names = (\<lambda>zz. (case zz of RITau \<Rightarrow> {} | RIANIn a n K \<Rightarrow> {a,n} | RIADemand d \<Rightarrow> ri_demand_subjects d | RIAVOut a v \<Rightarrow> {a} | RIANOut a b \<Rightarrow> {a,b} | RIABOut a b K \<Rightarrow> {a,b}))"
  by (rule ext, rule dim2_dx_new_action_names_point)

lemma dim2_dx_action_names_transfer [transfer_rule]:
  "(rel_fun dim2_dx_action_rel (=)) dim2_dx_action_names ri_action_names"
  unfolding dim2_dx_old_action_names_normal dim2_dx_new_action_names_normal by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Actions.thy: ri_action_vctx.\<close>
fun dim2_dx_action_vctx :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_action \<Rightarrow> 'b dim2_dx_vctx" where
  "dim2_dx_action_vctx G T (DXADemand d) = dim2_dx_demand_target G T d"
| "dim2_dx_action_vctx G T _ = T"

lemma dim2_dx_old_action_vctx_point: "dim2_dx_action_vctx G T zz = (case zz of DXADemand d \<Rightarrow> dim2_dx_demand_target G T d | _ \<Rightarrow> T)"
  by (cases zz) simp_all
lemma dim2_dx_old_action_vctx_normal: "dim2_dx_action_vctx = (\<lambda>G T zz. (case zz of DXADemand d \<Rightarrow> dim2_dx_demand_target G T d | _ \<Rightarrow> T))"
  by (rule ext, rule ext, rule ext, rule dim2_dx_old_action_vctx_point)

lemma dim2_dx_new_action_vctx_point: "ri_action_vctx G T zz = (case zz of RIADemand d \<Rightarrow> ri_demand_target G T d | _ \<Rightarrow> T)"
  by (cases zz) simp_all
lemma dim2_dx_new_action_vctx_normal: "ri_action_vctx = (\<lambda>G T zz. (case zz of RIADemand d \<Rightarrow> ri_demand_target G T d | _ \<Rightarrow> T))"
  by (rule ext, rule ext, rule ext, rule dim2_dx_new_action_vctx_point)

lemma dim2_dx_action_vctx_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_action_rel (rel_fun (=) (rel_option dim2_dx_dim_rel))))) dim2_dx_action_vctx ri_action_vctx"
  unfolding dim2_dx_old_action_vctx_normal dim2_dx_new_action_vctx_normal by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Actions.thy: ri_action_wf.\<close>
fun dim2_dx_action_wf :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_action \<Rightarrow> bool" where
  "dim2_dx_action_wf G T DXATau = True"
| "dim2_dx_action_wf G T (DXANIn a n K) = (G a = Some D2DName \<and> n \<notin> dom G)"
| "dim2_dx_action_wf G T (DXADemand d) = (dim2_dx_demand_ok G T d \<and> dom d \<noteq> {})"
| "dim2_dx_action_wf G T (DXAVOut a v) = (\<exists>D. G a = Some (D2DValue D) \<and> dim2_dx_value_adm T v D)"
| "dim2_dx_action_wf G T (DXANOut a b) = (G a = Some D2DName \<and> b \<in> dom G)"
| "dim2_dx_action_wf G T (DXABOut a b K) = (G a = Some D2DName \<and> b \<notin> dom G)"

lemma dim2_dx_old_action_wf_point: "dim2_dx_action_wf G T zz = (case zz of DXATau \<Rightarrow> True | DXANIn a n K \<Rightarrow> (G a = Some D2DName \<and> n \<notin> dom G) | DXADemand d \<Rightarrow> (dim2_dx_demand_ok G T d \<and> dom d \<noteq> {}) | DXAVOut a v \<Rightarrow> (\<exists>D. G a = Some (D2DValue D) \<and> dim2_dx_value_adm T v D) | DXANOut a b \<Rightarrow> (G a = Some D2DName \<and> b \<in> dom G) | DXABOut a b K \<Rightarrow> (G a = Some D2DName \<and> b \<notin> dom G))"
  by (cases zz) simp_all
lemma dim2_dx_old_action_wf_normal: "dim2_dx_action_wf = (\<lambda>G T zz. (case zz of DXATau \<Rightarrow> True | DXANIn a n K \<Rightarrow> (G a = Some D2DName \<and> n \<notin> dom G) | DXADemand d \<Rightarrow> (dim2_dx_demand_ok G T d \<and> dom d \<noteq> {}) | DXAVOut a v \<Rightarrow> (\<exists>D. G a = Some (D2DValue D) \<and> dim2_dx_value_adm T v D) | DXANOut a b \<Rightarrow> (G a = Some D2DName \<and> b \<in> dom G) | DXABOut a b K \<Rightarrow> (G a = Some D2DName \<and> b \<notin> dom G)))"
  by (rule ext, rule ext, rule ext, rule dim2_dx_old_action_wf_point)

lemma dim2_dx_new_action_wf_point: "ri_action_wf G T zz = (case zz of RITau \<Rightarrow> True | RIANIn a n K \<Rightarrow> (G a = Some RINameKind \<and> n \<notin> dom G) | RIADemand d \<Rightarrow> (ri_demand_ok G T d \<and> dom d \<noteq> {}) | RIAVOut a v \<Rightarrow> (\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T v D) | RIANOut a b \<Rightarrow> (G a = Some RINameKind \<and> b \<in> dom G) | RIABOut a b K \<Rightarrow> (G a = Some RINameKind \<and> b \<notin> dom G))"
  by (cases zz) simp_all
lemma dim2_dx_new_action_wf_normal: "ri_action_wf = (\<lambda>G T zz. (case zz of RITau \<Rightarrow> True | RIANIn a n K \<Rightarrow> (G a = Some RINameKind \<and> n \<notin> dom G) | RIADemand d \<Rightarrow> (ri_demand_ok G T d \<and> dom d \<noteq> {}) | RIAVOut a v \<Rightarrow> (\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T v D) | RIANOut a b \<Rightarrow> (G a = Some RINameKind \<and> b \<in> dom G) | RIABOut a b K \<Rightarrow> (G a = Some RINameKind \<and> b \<notin> dom G)))"
  by (rule ext, rule ext, rule ext, rule dim2_dx_new_action_wf_point)

lemma dim2_dx_action_wf_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_action_rel (=)))) dim2_dx_action_wf ri_action_wf"
  unfolding dim2_dx_old_action_wf_normal dim2_dx_new_action_wf_normal by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Residual_Alpha.thy: ri_action_move.\<close>
fun dim2_dx_action_move :: "perm \<Rightarrow> 'b dim2_dx_action \<Rightarrow> 'b dim2_dx_action" where
  "dim2_dx_action_move p DXATau = DXATau"
| "dim2_dx_action_move p (DXANIn a n K) = DXANIn (p \<bullet> a) (p \<bullet> n) K"
| "dim2_dx_action_move p (DXADemand d) = DXADemand (ri_demand_move p d)"
| "dim2_dx_action_move p (DXAVOut a v) = DXAVOut (p \<bullet> a) (p \<bullet> v)"
| "dim2_dx_action_move p (DXANOut a b) = DXANOut (p \<bullet> a) (p \<bullet> b)"
| "dim2_dx_action_move p (DXABOut a b K) = DXABOut (p \<bullet> a) (p \<bullet> b) K"

lemma dim2_dx_old_action_move_point: "dim2_dx_action_move p zz = (case zz of DXATau \<Rightarrow> DXATau | DXANIn a n K \<Rightarrow> DXANIn (p \<bullet> a) (p \<bullet> n) K | DXADemand d \<Rightarrow> DXADemand (ri_demand_move p d) | DXAVOut a v \<Rightarrow> DXAVOut (p \<bullet> a) (p \<bullet> v) | DXANOut a b \<Rightarrow> DXANOut (p \<bullet> a) (p \<bullet> b) | DXABOut a b K \<Rightarrow> DXABOut (p \<bullet> a) (p \<bullet> b) K)"
  by (cases zz) simp_all
lemma dim2_dx_old_action_move_normal: "dim2_dx_action_move = (\<lambda>p zz. (case zz of DXATau \<Rightarrow> DXATau | DXANIn a n K \<Rightarrow> DXANIn (p \<bullet> a) (p \<bullet> n) K | DXADemand d \<Rightarrow> DXADemand (ri_demand_move p d) | DXAVOut a v \<Rightarrow> DXAVOut (p \<bullet> a) (p \<bullet> v) | DXANOut a b \<Rightarrow> DXANOut (p \<bullet> a) (p \<bullet> b) | DXABOut a b K \<Rightarrow> DXABOut (p \<bullet> a) (p \<bullet> b) K))"
  by (rule ext, rule ext, rule dim2_dx_old_action_move_point)

lemma dim2_dx_new_action_move_point: "ri_action_move p zz = (case zz of RITau \<Rightarrow> RITau | RIANIn a n K \<Rightarrow> RIANIn (p \<bullet> a) (p \<bullet> n) K | RIADemand d \<Rightarrow> RIADemand (ri_demand_move p d) | RIAVOut a v \<Rightarrow> RIAVOut (p \<bullet> a) (p \<bullet> v) | RIANOut a b \<Rightarrow> RIANOut (p \<bullet> a) (p \<bullet> b) | RIABOut a b K \<Rightarrow> RIABOut (p \<bullet> a) (p \<bullet> b) K)"
  by (cases zz) simp_all
lemma dim2_dx_new_action_move_normal: "ri_action_move = (\<lambda>p zz. (case zz of RITau \<Rightarrow> RITau | RIANIn a n K \<Rightarrow> RIANIn (p \<bullet> a) (p \<bullet> n) K | RIADemand d \<Rightarrow> RIADemand (ri_demand_move p d) | RIAVOut a v \<Rightarrow> RIAVOut (p \<bullet> a) (p \<bullet> v) | RIANOut a b \<Rightarrow> RIANOut (p \<bullet> a) (p \<bullet> b) | RIABOut a b K \<Rightarrow> RIABOut (p \<bullet> a) (p \<bullet> b) K))"
  by (rule ext, rule ext, rule dim2_dx_new_action_move_point)

lemma dim2_dx_action_move_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun dim2_dx_action_rel dim2_dx_action_rel)) dim2_dx_action_move ri_action_move"
  unfolding dim2_dx_old_action_move_normal dim2_dx_new_action_move_normal by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Residual_Alpha.thy: ri_base_fixes.\<close>
definition dim2_dx_base_fixes :: "perm \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> bool" where
  "dim2_dx_base_fixes p G T \<longleftrightarrow> (\<forall>a\<in>dom G. p \<bullet> a = a) \<and> (\<forall>x\<in>dom T. p \<bullet> x = x)"

lemma dim2_dx_base_fixes_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=)))) dim2_dx_base_fixes ri_base_fixes"
  unfolding dim2_dx_base_fixes_def ri_base_fixes_def by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Residual_Alpha.thy: ri_residual_alpha.\<close>
definition dim2_dx_residual_alpha :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_action \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_action \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_residual_alpha G T l Q m R \<longleftrightarrow> (\<exists>p. dim2_dx_base_fixes p G T \<and> m = dim2_dx_action_move p l \<and> R = p \<bullet> Q)"

lemma dim2_dx_residual_alpha_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (=))))))) dim2_dx_residual_alpha ri_residual_alpha"
  unfolding dim2_dx_residual_alpha_def ri_residual_alpha_def by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Residual_Alpha.thy: ri_residual_class.\<close>
definition dim2_dx_residual_class :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_action \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> ('b dim2_dx_action \<times> 'b dim2_dx_proc) set" where
  "dim2_dx_residual_class G T l Q = {(m,R). dim2_dx_residual_alpha G T l Q m R}"

lemma dim2_dx_residual_class_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_action_rel (rel_fun dim2_dx_graph (rel_set (rel_prod dim2_dx_action_rel dim2_dx_graph)))))) dim2_dx_residual_class ri_residual_class"
  unfolding dim2_dx_residual_class_def ri_residual_class_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Handle_Worlds.thy: ri_world_wf.\<close>
definition dim2_dx_world_wf :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> bool" where
  "dim2_dx_world_wf G H T \<longleftrightarrow> finite (dom G) \<and> finite (dom H) \<and> finite (dom T)"

lemma dim2_dx_world_wf_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=)))) dim2_dx_world_wf ri_world_wf"
  unfolding dim2_dx_world_wf_def ri_world_wf_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Handle_Worlds.thy: ri_refs.\<close>
definition dim2_dx_refs :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> ri_reference set" where
  "dim2_dx_refs G H = RIPublic ` dom G \<union> RIHandle ` dom H"

lemma dim2_dx_refs_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (=))) dim2_dx_refs ri_refs"
  unfolding dim2_dx_refs_def ri_refs_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Handle_Worlds.thy: ri_chart_ok.\<close>
definition dim2_dx_chart_ok :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> ri_chart \<Rightarrow> bool" where
  "dim2_dx_chart_ok G H c \<longleftrightarrow> inj_on c (dom H) \<and> c ` dom H \<inter> dom G = {}"

lemma dim2_dx_chart_ok_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (=))) dim2_dx_chart_ok ri_chart_ok"
  unfolding dim2_dx_chart_ok_def ri_chart_ok_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Handle_Worlds.thy: ri_chart_env.\<close>
definition dim2_dx_chart_env :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_nctx" where
  "dim2_dx_chart_env G H c a = (if a \<in> dom G then G a
    else if a \<in> c ` dom H then H (inv_into (dom H) c a) else None)"

lemma dim2_dx_chart_env_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (=) (rel_fun (=) (rel_option dim2_dx_kind_rel))))) dim2_dx_chart_env ri_chart_env"
  unfolding dim2_dx_chart_env_def ri_chart_env_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Demand_Orbit.thy: ri_chart_refresh.\<close>
definition dim2_dx_chart_refresh :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_chart \<Rightarrow> ri_chart \<Rightarrow> perm \<Rightarrow> bool" where
  "dim2_dx_chart_refresh G H T c d p \<longleftrightarrow>
    dim2_dx_base_fixes p G T \<and> (\<forall>h\<in>dom H. p \<bullet> c h = d h) \<and> ri_name_only_perm p"

lemma dim2_dx_chart_refresh_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=)))) dim2_dx_chart_refresh ri_chart_refresh"
  unfolding dim2_dx_chart_refresh_def ri_chart_refresh_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_World_Demand_Action.thy: ri_world_iso.\<close>
definition dim2_dx_world_iso :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow> bool" where
  "dim2_dx_world_iso G H J L f g \<longleftrightarrow>
    bij_betw f (dom G) (dom J) \<and> bij_betw g (dom H) (dom L) \<and>
    (\<forall>a\<in>dom G. J (f a) = G a) \<and> (\<forall>h\<in>dom H. L (g h) = H h)"

lemma dim2_dx_world_iso_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (=))))) dim2_dx_world_iso ri_world_iso"
  unfolding dim2_dx_world_iso_def ri_world_iso_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_World_Demand_Action.thy: ri_iso_realizes.\<close>
definition dim2_dx_iso_realizes :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow>
    ri_chart \<Rightarrow> ri_chart \<Rightarrow> perm \<Rightarrow> bool" where
  "dim2_dx_iso_realizes G H f g c d p \<longleftrightarrow> ri_name_only_perm p \<and>
    (\<forall>u\<in>dim2_dx_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u))"

lemma dim2_dx_iso_realizes_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (=))) dim2_dx_iso_realizes ri_iso_realizes"
  unfolding dim2_dx_iso_realizes_def ri_iso_realizes_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Residual_Coordinates.thy: ri_nb_realize.\<close>
fun dim2_dx_nb_realize :: "ri_chart \<Rightarrow> ri_sem_nb \<Rightarrow> 'b dim2_dx_action" where
  "dim2_dx_nb_realize c RISNTau = DXATau"
| "dim2_dx_nb_realize c (RISNVOut u v) = DXAVOut (ri_realize_ref c u) v"
| "dim2_dx_nb_realize c (RISNNOut u w) = DXANOut (ri_realize_ref c u) (ri_realize_ref c w)"
| "dim2_dx_nb_realize c (RISNDemand delta) = DXADemand (ri_realize_demand c delta)"

lemma dim2_dx_old_nb_realize_point: "dim2_dx_nb_realize c zz = (case zz of RISNTau \<Rightarrow> DXATau | RISNVOut u v \<Rightarrow> DXAVOut (ri_realize_ref c u) v | RISNNOut u w \<Rightarrow> DXANOut (ri_realize_ref c u) (ri_realize_ref c w) | RISNDemand delta \<Rightarrow> DXADemand (ri_realize_demand c delta))"
  by (cases zz) simp_all
lemma dim2_dx_old_nb_realize_normal: "dim2_dx_nb_realize = (\<lambda>c zz. (case zz of RISNTau \<Rightarrow> DXATau | RISNVOut u v \<Rightarrow> DXAVOut (ri_realize_ref c u) v | RISNNOut u w \<Rightarrow> DXANOut (ri_realize_ref c u) (ri_realize_ref c w) | RISNDemand delta \<Rightarrow> DXADemand (ri_realize_demand c delta)))"
  by (rule ext, rule ext, rule dim2_dx_old_nb_realize_point)

lemma dim2_dx_new_nb_realize_point: "ri_nb_realize c zz = (case zz of RISNTau \<Rightarrow> RITau | RISNVOut u v \<Rightarrow> RIAVOut (ri_realize_ref c u) v | RISNNOut u w \<Rightarrow> RIANOut (ri_realize_ref c u) (ri_realize_ref c w) | RISNDemand delta \<Rightarrow> RIADemand (ri_realize_demand c delta))"
  by (cases zz) simp_all
lemma dim2_dx_new_nb_realize_normal: "ri_nb_realize = (\<lambda>c zz. (case zz of RISNTau \<Rightarrow> RITau | RISNVOut u v \<Rightarrow> RIAVOut (ri_realize_ref c u) v | RISNNOut u w \<Rightarrow> RIANOut (ri_realize_ref c u) (ri_realize_ref c w) | RISNDemand delta \<Rightarrow> RIADemand (ri_realize_demand c delta)))"
  by (rule ext, rule ext, rule dim2_dx_new_nb_realize_point)

lemma dim2_dx_nb_realize_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (=) dim2_dx_action_rel)) dim2_dx_nb_realize ri_nb_realize"
proof (rule rel_funI, rule rel_funI)
  fix c c' :: ri_chart and l l' :: ri_sem_nb
  assume cc: "c = c'" and ll: "l = l'"
  show "dim2_dx_action_rel (dim2_dx_nb_realize c l) (ri_nb_realize c' l')"
    unfolding cc ll
    by (cases l') (simp_all add: dim2_dx_action_rel_def)
qed


text \<open>Legacy source Nominal_Semantics/RI_Name_Residual.thy: ri_name_res_open.\<close>
definition dim2_dx_name_res_open :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> 'b dim2_dx_name_res_class_type \<Rightarrow> ri_name \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_name_res_open G H T K C b Y \<longleftrightarrow> (b,Y) \<in> C"

lemma dim2_dx_name_res_open_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_kind_rel (rel_fun (rel_set (rel_prod (=) (rel_set (rel_prod (=) dim2_dx_graph)))) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_name_res_open ri_name_res_open"
  unfolding dim2_dx_name_res_open_def ri_name_res_open_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Handle_Residual.thy: ri_handle_res_open.\<close>
definition dim2_dx_handle_res_open :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> 'b dim2_dx_handle_res_class_type \<Rightarrow> ri_handle \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_handle_res_open G H T K C b Y \<longleftrightarrow> (b,Y) \<in> C"

lemma dim2_dx_handle_res_open_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_kind_rel (rel_fun (rel_set (rel_prod (=) (rel_set (rel_prod (=) dim2_dx_graph)))) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_handle_res_open ri_handle_res_open"
  unfolding dim2_dx_handle_res_open_def ri_handle_res_open_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Demand_Alpha_Discharge.thy: ri_demand_joint_move.\<close>
definition dim2_dx_demand_joint_move :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> ri_chart \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> ri_sem_demand \<Rightarrow> perm \<Rightarrow> bool" where
  "dim2_dx_demand_joint_move G H T c d b e p \<longleftrightarrow>
    p \<bullet> dim2_dx_chart_env G H c = dim2_dx_chart_env G H b \<and>
    (\<forall>x\<in>dom T. p \<bullet> x = x) \<and>
    (\<forall>u\<in>dim2_dx_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u) \<and>
    (\<forall>z. e (p \<bullet> z) = d z)"

lemma dim2_dx_demand_joint_move_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (=)))) dim2_dx_demand_joint_move ri_demand_joint_move"
  unfolding dim2_dx_demand_joint_move_def ri_demand_joint_move_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Promotion_NB.thy: ri_handle_seal_raw.\<close>
definition dim2_dx_handle_seal_raw :: "ri_handle \<Rightarrow> 'b::fs dim2_d_old_kind \<Rightarrow> ri_chart \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_handle_seal_raw h K c P R \<longleftrightarrow> R = DXNew (c h) K P"

lemma dim2_dx_handle_seal_raw_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (=) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=)))))) dim2_dx_handle_seal_raw ri_handle_seal_raw"
  unfolding dim2_dx_handle_seal_raw_def ri_handle_seal_raw_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Demand_Challenge.thy: ri_known_challenge_raw.\<close>
definition dim2_dx_known_challenge_raw :: "ri_reference \<Rightarrow> ri_reference \<Rightarrow> ri_chart \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_known_challenge_raw u v c P R \<longleftrightarrow> R = DXPar (DXNOut (ri_realize_ref c u) (ri_realize_ref c v)) P"

lemma dim2_dx_known_challenge_raw_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=)))))) dim2_dx_known_challenge_raw ri_known_challenge_raw"
  unfolding dim2_dx_known_challenge_raw_def ri_known_challenge_raw_def by transfer_prover


text \<open>Legacy source Bisimilarity/RI_NWSS_Greatest.thy: ri_nwss_union.\<close>
definition dim2_dx_nwss_union :: "('b dim2_dx_nwss_family) set \<Rightarrow> 'b dim2_dx_nwss_family" where
  "dim2_dx_nwss_union A G H T X Y \<longleftrightarrow> (\<exists>R\<in>A. R G H T X Y)"

text \<open>Pointwise evaluation of related sets of functions. The proof has no
  dependence on the arity or type of NWSS families.\<close>
lemma dim2_dx_rel_set_eval:
  fixes A :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
    and B :: "'c \<Rightarrow> 'd \<Rightarrow> bool"
    and F :: "('a \<Rightarrow> 'c) set" and J :: "('b \<Rightarrow> 'd) set"
  assumes fj: "rel_set (rel_fun A B) F J" and xy: "A x y"
  shows "rel_set B ((\<lambda>f. f x) ` F) ((\<lambda>g. g y) ` J)"
  using fj xy unfolding rel_set_def rel_fun_def image_iff by blast

lemma dim2_dx_rel_set_truth:
  assumes ab: "rel_set (=) (A :: bool set) B"
  shows "(True \<in> A) = (True \<in> B)"
  using ab unfolding rel_set_def by blast

abbreviation dim2_dx_nwss_family_rel ::
  "'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nwss_family \<Rightarrow> bool"
where
  "dim2_dx_nwss_family_rel \<equiv> (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))"

lemma dim2_dx_nwss_family_total:
  "bi_total (dim2_dx_nwss_family_rel ::
    'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nwss_family \<Rightarrow> bool)"
  by (intro bi_total_fun bi_unique_fun bi_total_eq bi_unique_eq
      option.bi_unique_rel prod.bi_unique_rel bi_unique_rel_set
      dim2_dx_kind_unique dim2_dx_dim_unique dim2_dx_graph_bi_unique)

lemma dim2_dx_related_collect:
  fixes A :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
  assumes total: "bi_total A" and pred: "rel_fun A (=) P Q"
  shows "rel_set A {x. P x} {y. Q y}"
  using total pred unfolding bi_total_def rel_fun_def rel_set_def by blast

lemma dim2_dx_nwss_union_transfer [transfer_rule]:
  "(rel_fun (rel_set (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) (dim2_dx_graph :: 'b::fs dim2_dx_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool))) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))) dim2_dx_nwss_union ri_nwss_union"
proof (rule rel_funI, rule rel_funI, rule rel_funI, rule rel_funI, rule rel_funI, rule rel_funI)
  fix A :: "('b::fs dim2_dx_nwss_family) set" and B :: "('b dim2_free_grade ri_nwss_family) set"
    and G :: "'b dim2_dx_nctx" and G' :: "'b dim2_free_grade ri_nctx"
    and H :: "'b dim2_dx_hctx" and H' :: "'b dim2_free_grade ri_hctx"
    and T :: "'b dim2_dx_vctx" and T' :: "'b dim2_free_grade ri_vctx"
    and X Y :: "'b dim2_dx_conf_class" and X' Y' :: "'b dim2_free_grade ri_conf_class"
  assume ab: "rel_set (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))) A B"
    and gg: "rel_fun (=) (rel_option dim2_dx_kind_rel) G G'"
    and hh: "rel_fun (=) (rel_option dim2_dx_kind_rel) H H'"
    and tt: "rel_fun (=) (rel_option dim2_dx_dim_rel) T T'"
    and xx: "rel_set (rel_prod (=) dim2_dx_graph) X X'"
    and yy: "rel_set (rel_prod (=) dim2_dx_graph) Y Y'"
  let ?grel = "rel_fun (=) (rel_option dim2_dx_kind_rel) ::
    'b dim2_dx_nctx \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> bool"
  let ?hrel = "rel_fun (=) (rel_option dim2_dx_kind_rel) ::
    'b dim2_dx_hctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> bool"
  let ?trel = "rel_fun (=) (rel_option dim2_dx_dim_rel) ::
    'b dim2_dx_vctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> bool"
  let ?crel = "rel_set (rel_prod (=) dim2_dx_graph) ::
    'b dim2_dx_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool"
  let ?brel = "(=) :: bool \<Rightarrow> bool \<Rightarrow> bool"
  let ?r4 = "rel_fun ?crel ?brel"
  let ?r3 = "rel_fun ?crel ?r4"
  let ?r2 = "rel_fun ?trel ?r3"
  let ?r1 = "rel_fun ?hrel ?r2"
  let ?A1 = "(\<lambda>R. R G) ` A"
  let ?B1 = "(\<lambda>S. S G') ` B"
  let ?A2 = "(\<lambda>R. R H) ` ?A1"
  let ?B2 = "(\<lambda>S. S H') ` ?B1"
  let ?A3 = "(\<lambda>R. R T) ` ?A2"
  let ?B3 = "(\<lambda>S. S T') ` ?B2"
  let ?A4 = "(\<lambda>R. R X) ` ?A3"
  let ?B4 = "(\<lambda>S. S X') ` ?B3"
  let ?A5 = "(\<lambda>R. R Y) ` ?A4"
  let ?B5 = "(\<lambda>S. S Y') ` ?B4"
  have s1: "rel_set ?r1 ?A1 ?B1"
    by (rule dim2_dx_rel_set_eval[where A="?grel" and B="?r1"
          and F=A and J=B and x=G and y=G'], rule ab, rule gg)
  have s2: "rel_set ?r2 ?A2 ?B2"
    by (rule dim2_dx_rel_set_eval[where A="?hrel" and B="?r2"
          and F="?A1" and J="?B1" and x=H and y=H'], rule s1, rule hh)
  have s3: "rel_set ?r3 ?A3 ?B3"
    by (rule dim2_dx_rel_set_eval[where A="?trel" and B="?r3"
          and F="?A2" and J="?B2" and x=T and y=T'], rule s2, rule tt)
  have s4: "rel_set ?r4 ?A4 ?B4"
    by (rule dim2_dx_rel_set_eval[where A="?crel" and B="?r4"
          and F="?A3" and J="?B3" and x=X and y=X'], rule s3, rule xx)
  have s5: "rel_set ?brel ?A5 ?B5"
    by (rule dim2_dx_rel_set_eval[where A="?crel" and B="?brel"
          and F="?A4" and J="?B4" and x=Y and y=Y'], rule s4, rule yy)
  have truth0: "(True \<in> ?A5) = (True \<in> ?B5)"
    by (rule dim2_dx_rel_set_truth, rule s5)
  have truth:
    "(True \<in> ((\<lambda>R. R G H T X Y) ` A)) =
     (True \<in> ((\<lambda>S. S G' H' T' X' Y') ` B))"
    using truth0 by (simp only: image_image comp_def)
  show "dim2_dx_nwss_union A G H T X Y = ri_nwss_union B G' H' T' X' Y'"
    using truth unfolding dim2_dx_nwss_union_def ri_nwss_union_def
    by (simp add: image_iff conj_commute)
qed

text \<open>Legacy source Reduction/RI_Reduction_Exposure.thy: ri_act_plug.\<close>
fun dim2_dx_act_plug :: "('b::fs dim2_dx_proc, 'b dim2_d_old_kind) ri_act_frame list \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc" where
  "dim2_dx_act_plug [] P = P"
| "dim2_dx_act_plug (RIAParL R # A) P = DXPar (dim2_dx_act_plug A P) R"
| "dim2_dx_act_plug (RIAParR R # A) P = DXPar R (dim2_dx_act_plug A P)"
| "dim2_dx_act_plug (RIANew n K # A) P = DXNew n K (dim2_dx_act_plug A P)"

lemma dim2_dx_old_act_plug_point: "dim2_dx_act_plug xs P = foldr (\<lambda>f Q. case f of RIAParL R \<Rightarrow> DXPar Q R | RIAParR R \<Rightarrow> DXPar R Q | RIANew n K \<Rightarrow> DXNew n K Q) xs P"
  by (induction xs) (auto split: ri_act_frame.split)
lemma dim2_dx_old_act_plug_normal: "dim2_dx_act_plug = (\<lambda>xs P. foldr (\<lambda>f Q. case f of RIAParL R \<Rightarrow> DXPar Q R | RIAParR R \<Rightarrow> DXPar R Q | RIANew n K \<Rightarrow> DXNew n K Q) xs P)"
  by (rule ext, rule ext, rule dim2_dx_old_act_plug_point)

lemma dim2_dx_new_act_plug_point: "ri_act_plug xs P = foldr (\<lambda>f Q. case f of RIAParL R \<Rightarrow> RIPPar Q R | RIAParR R \<Rightarrow> RIPPar R Q | RIANew n K \<Rightarrow> RIPNew n K Q) xs P"
  by (induction xs) (auto split: ri_act_frame.split)
lemma dim2_dx_new_act_plug_normal: "ri_act_plug = (\<lambda>xs P. foldr (\<lambda>f Q. case f of RIAParL R \<Rightarrow> RIPPar Q R | RIAParR R \<Rightarrow> RIPPar R Q | RIANew n K \<Rightarrow> RIPNew n K Q) xs P)"
  by (rule ext, rule ext, rule dim2_dx_new_act_plug_point)

lemma dim2_dx_act_plug_transfer [transfer_rule]:
  "(rel_fun (list_all2 (rel_ri_act_frame dim2_dx_graph dim2_dx_kind_rel)) (rel_fun dim2_dx_graph dim2_dx_graph)) dim2_dx_act_plug ri_act_plug"
  unfolding dim2_dx_old_act_plug_normal dim2_dx_new_act_plug_normal by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Actions.thy: ri_action_bn.\<close>
fun dim2_dx_action_bn :: "'b dim2_dx_action \<Rightarrow> ri_name set" where
  "dim2_dx_action_bn (DXANIn a n K) = {n}"
| "dim2_dx_action_bn (DXABOut a n K) = {n}"
| "dim2_dx_action_bn _ = {}"

lemma dim2_dx_old_action_bn_point: "dim2_dx_action_bn zz = (case zz of DXANIn a n K \<Rightarrow> {n} | DXABOut a n K \<Rightarrow> {n} | _ \<Rightarrow> {})"
  by (cases zz) simp_all
lemma dim2_dx_old_action_bn_normal: "dim2_dx_action_bn = (\<lambda>zz. (case zz of DXANIn a n K \<Rightarrow> {n} | DXABOut a n K \<Rightarrow> {n} | _ \<Rightarrow> {}))"
  by (rule ext, rule dim2_dx_old_action_bn_point)

lemma dim2_dx_new_action_bn_point: "ri_action_bn zz = (case zz of RIANIn a n K \<Rightarrow> {n} | RIABOut a n K \<Rightarrow> {n} | _ \<Rightarrow> {})"
  by (cases zz) simp_all
lemma dim2_dx_new_action_bn_normal: "ri_action_bn = (\<lambda>zz. (case zz of RIANIn a n K \<Rightarrow> {n} | RIABOut a n K \<Rightarrow> {n} | _ \<Rightarrow> {}))"
  by (rule ext, rule dim2_dx_new_action_bn_point)

lemma dim2_dx_action_bn_transfer [transfer_rule]:
  "(rel_fun dim2_dx_action_rel (=)) dim2_dx_action_bn ri_action_bn"
  unfolding dim2_dx_old_action_bn_normal dim2_dx_new_action_bn_normal by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Actions.thy: ri_action_bv.\<close>
fun dim2_dx_action_bv :: "'b dim2_dx_action \<Rightarrow> ri_vvar set" where
  "dim2_dx_action_bv (DXADemand d) = dom d"
| "dim2_dx_action_bv _ = {}"

lemma dim2_dx_old_action_bv_point: "dim2_dx_action_bv zz = (case zz of DXADemand d \<Rightarrow> dom d | _ \<Rightarrow> {})"
  by (cases zz) simp_all
lemma dim2_dx_old_action_bv_normal: "dim2_dx_action_bv = (\<lambda>zz. (case zz of DXADemand d \<Rightarrow> dom d | _ \<Rightarrow> {}))"
  by (rule ext, rule dim2_dx_old_action_bv_point)

lemma dim2_dx_new_action_bv_point: "ri_action_bv zz = (case zz of RIADemand d \<Rightarrow> dom d | _ \<Rightarrow> {})"
  by (cases zz) simp_all
lemma dim2_dx_new_action_bv_normal: "ri_action_bv = (\<lambda>zz. (case zz of RIADemand d \<Rightarrow> dom d | _ \<Rightarrow> {}))"
  by (rule ext, rule dim2_dx_new_action_bv_point)

lemma dim2_dx_action_bv_transfer [transfer_rule]:
  "(rel_fun dim2_dx_action_rel (=)) dim2_dx_action_bv ri_action_bv"
  unfolding dim2_dx_old_action_bv_normal dim2_dx_new_action_bv_normal by transfer_prover


text \<open>Legacy source Labelled_Semantics/RI_Process_Actions.thy: ri_action_nctx.\<close>
fun dim2_dx_action_nctx :: "'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_action \<Rightarrow> 'b dim2_dx_nctx" where
  "dim2_dx_action_nctx G (DXANIn a n K) = G(n := Some K)"
| "dim2_dx_action_nctx G (DXABOut a n K) = G(n := Some K)"
| "dim2_dx_action_nctx G _ = G"

lemma dim2_dx_old_action_nctx_point: "dim2_dx_action_nctx G zz = (case zz of DXANIn a n K \<Rightarrow> G(n := Some K) | DXABOut a n K \<Rightarrow> G(n := Some K) | _ \<Rightarrow> G)"
  by (cases zz) simp_all
lemma dim2_dx_old_action_nctx_normal: "dim2_dx_action_nctx = (\<lambda>G zz. (case zz of DXANIn a n K \<Rightarrow> G(n := Some K) | DXABOut a n K \<Rightarrow> G(n := Some K) | _ \<Rightarrow> G))"
  by (rule ext, rule ext, rule dim2_dx_old_action_nctx_point)

lemma dim2_dx_new_action_nctx_point: "ri_action_nctx G zz = (case zz of RIANIn a n K \<Rightarrow> G(n := Some K) | RIABOut a n K \<Rightarrow> G(n := Some K) | _ \<Rightarrow> G)"
  by (cases zz) simp_all
lemma dim2_dx_new_action_nctx_normal: "ri_action_nctx = (\<lambda>G zz. (case zz of RIANIn a n K \<Rightarrow> G(n := Some K) | RIABOut a n K \<Rightarrow> G(n := Some K) | _ \<Rightarrow> G))"
  by (rule ext, rule ext, rule dim2_dx_new_action_nctx_point)

lemma dim2_dx_action_nctx_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (dim2_dx_action_rel :: 'b dim2_dx_action \<Rightarrow> 'b dim2_free_grade ri_action \<Rightarrow> bool) (rel_fun (=) (rel_option dim2_dx_kind_rel)))) dim2_dx_action_nctx ri_action_nctx"
proof (rule rel_funI, rule rel_funI)
  fix G :: "'b dim2_dx_nctx" and H :: "'b dim2_free_grade ri_nctx"
    and l :: "'b dim2_dx_action" and m :: "'b dim2_free_grade ri_action"
  assume gh: "rel_fun (=) (rel_option dim2_dx_kind_rel) G H"
    and lm: "dim2_dx_action_rel l m"
  have eq: "m = dim2_dx_encode_action l"
    using lm unfolding dim2_dx_action_rel_def by (rule sym)
  have core: "rel_fun (=) (rel_option dim2_dx_kind_rel)
    (dim2_dx_action_nctx G l) (ri_action_nctx H (dim2_dx_encode_action l))"
  proof (cases l)
    case DXATau
    with gh show ?thesis by simp
  next
    case (DXANIn a n K)
    have upd: "rel_fun (=) (rel_option dim2_dx_kind_rel)
      (G(n := Some K)) (H(n := Some (dim2_d_encode_kind K)))"
      using gh by (auto simp: rel_fun_def dim2_dx_kind_rel_def)
    from DXANIn upd show ?thesis by simp
  next
    case (DXADemand d)
    with gh show ?thesis by simp
  next
    case (DXAVOut a v)
    with gh show ?thesis by simp
  next
    case (DXANOut a n)
    with gh show ?thesis by simp
  next
    case (DXABOut a n K)
    have upd: "rel_fun (=) (rel_option dim2_dx_kind_rel)
      (G(n := Some K)) (H(n := Some (dim2_d_encode_kind K)))"
      using gh by (auto simp: rel_fun_def dim2_dx_kind_rel_def)
    from DXABOut upd show ?thesis by simp
  qed
  show "rel_fun (=) (rel_option dim2_dx_kind_rel)
    (dim2_dx_action_nctx G l) (ri_action_nctx H m)"
    unfolding eq by (rule core)
qed


text \<open>Legacy source Reduction/RI_Weak_Contextual_Equivalence.thy: ri_ctx_plug.\<close>
fun dim2_dx_ctx_plug :: "('b::fs dim2_dx_proc, 'b dim2_d_old_kind) ri_ctx_frame list \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc" where
  "dim2_dx_ctx_plug [] P = P"
| "dim2_dx_ctx_plug (RICLeft R # C) P = DXPar (dim2_dx_ctx_plug C P) R"
| "dim2_dx_ctx_plug (RICRight R # C) P = DXPar R (dim2_dx_ctx_plug C P)"
| "dim2_dx_ctx_plug (RICRep # C) P = DXRep (dim2_dx_ctx_plug C P)"
| "dim2_dx_ctx_plug (RICNew n K # C) P = DXNew n K (dim2_dx_ctx_plug C P)"
| "dim2_dx_ctx_plug (RICNIn a n K # C) P = DXNIn a n K (dim2_dx_ctx_plug C P)"
| "dim2_dx_ctx_plug (RICVIn e x # C) P = DXVIn e x (dim2_dx_ctx_plug C P)"
| "dim2_dx_ctx_plug (RICNG c # C) P = DXNGuard c (dim2_dx_ctx_plug C P)"
| "dim2_dx_ctx_plug (RICVG c # C) P = DXVGuard c (dim2_dx_ctx_plug C P)"

lemma dim2_dx_old_ctx_plug_point: "dim2_dx_ctx_plug xs P = foldr (\<lambda>f Q. case f of RICLeft R \<Rightarrow> DXPar Q R | RICRight R \<Rightarrow> DXPar R Q | RICRep \<Rightarrow> DXRep Q | RICNew n K \<Rightarrow> DXNew n K Q | RICNIn a n K \<Rightarrow> DXNIn a n K Q | RICVIn e x \<Rightarrow> DXVIn e x Q | RICNG c \<Rightarrow> DXNGuard c Q | RICVG c \<Rightarrow> DXVGuard c Q) xs P"
  by (induction xs) (auto split: ri_ctx_frame.split)
lemma dim2_dx_old_ctx_plug_normal: "dim2_dx_ctx_plug = (\<lambda>xs P. foldr (\<lambda>f Q. case f of RICLeft R \<Rightarrow> DXPar Q R | RICRight R \<Rightarrow> DXPar R Q | RICRep \<Rightarrow> DXRep Q | RICNew n K \<Rightarrow> DXNew n K Q | RICNIn a n K \<Rightarrow> DXNIn a n K Q | RICVIn e x \<Rightarrow> DXVIn e x Q | RICNG c \<Rightarrow> DXNGuard c Q | RICVG c \<Rightarrow> DXVGuard c Q) xs P)"
  by (rule ext, rule ext, rule dim2_dx_old_ctx_plug_point)

lemma dim2_dx_new_ctx_plug_point: "ri_ctx_plug xs P = foldr (\<lambda>f Q. case f of RICLeft R \<Rightarrow> RIPPar Q R | RICRight R \<Rightarrow> RIPPar R Q | RICRep \<Rightarrow> RIPRep Q | RICNew n K \<Rightarrow> RIPNew n K Q | RICNIn a n K \<Rightarrow> RIPNIn a n K Q | RICVIn e x \<Rightarrow> RIPVIn e x Q | RICNG c \<Rightarrow> RIPNGuard c Q | RICVG c \<Rightarrow> RIPVGuard c Q) xs P"
  by (induction xs) (auto split: ri_ctx_frame.split)
lemma dim2_dx_new_ctx_plug_normal: "ri_ctx_plug = (\<lambda>xs P. foldr (\<lambda>f Q. case f of RICLeft R \<Rightarrow> RIPPar Q R | RICRight R \<Rightarrow> RIPPar R Q | RICRep \<Rightarrow> RIPRep Q | RICNew n K \<Rightarrow> RIPNew n K Q | RICNIn a n K \<Rightarrow> RIPNIn a n K Q | RICVIn e x \<Rightarrow> RIPVIn e x Q | RICNG c \<Rightarrow> RIPNGuard c Q | RICVG c \<Rightarrow> RIPVGuard c Q) xs P)"
  by (rule ext, rule ext, rule dim2_dx_new_ctx_plug_point)

lemma dim2_dx_ctx_plug_transfer [transfer_rule]:
  "(rel_fun (list_all2 (rel_ri_ctx_frame dim2_dx_graph dim2_dx_kind_rel)) (rel_fun dim2_dx_graph dim2_dx_graph)) dim2_dx_ctx_plug ri_ctx_plug"
  unfolding dim2_dx_old_ctx_plug_normal dim2_dx_new_ctx_plug_normal by transfer_prover


text \<open>Legacy source Calculus/RI_Guard_Syntax.thy: ri_natom_wf.\<close>
fun dim2_dx_natom_wf :: "'b dim2_dx_nctx \<Rightarrow> (ri_name \<times> ri_name) \<Rightarrow> bool" where
  "dim2_dx_natom_wf G (a,b) = (\<exists>K. G a = Some K \<and> G b = Some K)"

lemma dim2_dx_old_natom_wf_point: "dim2_dx_natom_wf G zz = (case zz of (a,b) \<Rightarrow> (\<exists>K. G a = Some K \<and> G b = Some K))"
  by (cases zz) simp_all
lemma dim2_dx_old_natom_wf_normal: "dim2_dx_natom_wf = (\<lambda>G zz. (case zz of (a,b) \<Rightarrow> (\<exists>K. G a = Some K \<and> G b = Some K)))"
  by (rule ext, rule ext, rule dim2_dx_old_natom_wf_point)

lemma dim2_dx_new_natom_wf_point: "ri_natom_wf G zz = (case zz of (a,b) \<Rightarrow> (\<exists>K. G a = Some K \<and> G b = Some K))"
  by (cases zz) simp_all
lemma dim2_dx_new_natom_wf_normal: "ri_natom_wf = (\<lambda>G zz. (case zz of (a,b) \<Rightarrow> (\<exists>K. G a = Some K \<and> G b = Some K)))"
  by (rule ext, rule ext, rule dim2_dx_new_natom_wf_point)

lemma dim2_dx_natom_wf_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (=)) dim2_dx_natom_wf ri_natom_wf"
  unfolding dim2_dx_old_natom_wf_normal dim2_dx_new_natom_wf_normal by transfer_prover


text \<open>Legacy source Calculus/RI_Guard_Syntax.thy: ri_ncond_wf.\<close>
definition dim2_dx_ncond_wf :: "'b dim2_dx_nctx \<Rightarrow> ri_ncond \<Rightarrow> bool" where
  "dim2_dx_ncond_wf G c \<longleftrightarrow> (\<forall>a\<in>ri_guard_atoms c. dim2_dx_natom_wf G a)"

lemma dim2_dx_ncond_wf_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (=)) dim2_dx_ncond_wf ri_ncond_wf"
  unfolding dim2_dx_ncond_wf_def ri_ncond_wf_def by transfer_prover


text \<open>Legacy source Calculus/RI_Guard_Semantics.thy: ri_ncond_eq.\<close>
definition dim2_dx_ncond_eq :: "'b dim2_dx_nctx \<Rightarrow> ri_ncond \<Rightarrow> ri_ncond \<Rightarrow> bool" where
  "dim2_dx_ncond_eq G c d \<longleftrightarrow>
   dim2_dx_ncond_wf G c \<and> dim2_dx_ncond_wf G d \<and> ri_ncond_names c = ri_ncond_names d \<and>
   (\<forall>H g. dim2_dx_typed_map G H g \<longrightarrow> ri_nsat g c = ri_nsat g d)"

lemma dim2_dx_ncond_eq_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (=)) dim2_dx_ncond_eq ri_ncond_eq"
  unfolding dim2_dx_ncond_eq_def ri_ncond_eq_def by transfer_prover


text \<open>Legacy source Calculus/RI_Process_Typing.thy: ri_proc_wf.\<close>
inductive dim2_dx_proc_wf :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  WFZero: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_proc_wf G T DXZero"
| WFPar: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_proc_wf G T Q \<Longrightarrow> dim2_dx_proc_wf G T (DXPar P Q)"
| WFRep: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_proc_wf G T (DXRep P)"
| WFNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    dim2_dx_proc_wf (G(n := Some K)) T P \<Longrightarrow> dim2_dx_proc_wf G T (DXNew n K P)"
| WFNIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    G a = Some D2DName \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    dim2_dx_proc_wf (G(n := Some K)) T P \<Longrightarrow> dim2_dx_proc_wf G T (DXNIn a n K P)"
| WFNOut: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    G a = Some D2DName \<Longrightarrow> G n = Some K \<Longrightarrow> dim2_dx_proc_wf G T (DXNOut a n)"
| WFVIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    dim2_dx_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow>
    dim2_dx_proc_wf G (T(x := Some D)) P \<Longrightarrow> dim2_dx_proc_wf G T (DXVIn e x P)"
| WFVOut: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    G a = Some (D2DValue D) \<Longrightarrow> dim2_dx_value_adm T v D \<Longrightarrow>
    dim2_dx_proc_wf G T (DXVOut a v)"
| WFNGuard: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    dim2_dx_ncond_wf G c \<Longrightarrow> dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_proc_wf G T (DXNGuard c P)"
| WFVGuard: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    dim2_dx_vcond_wf T c \<Longrightarrow> dim2_dx_proc_wf G T P \<Longrightarrow> dim2_dx_proc_wf G T (DXVGuard c P)"

lemma dim2_dx_old_proc_wf_least_point:
  fixes a0 :: "'b::fs dim2_dx_nctx"
    and a1 :: "'b::fs dim2_dx_vctx"
    and a2 :: "'b::fs dim2_dx_proc"
  shows
  "dim2_dx_proc_wf a0 a1 a2 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T DXZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (DXPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> RR G T (DXNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (DXVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> RR G T (DXVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXVGuard c P))) \<longrightarrow> RR a0 a1 a2)"
proof (rule iffI)
  assume step: "dim2_dx_proc_wf a0 a1 a2"
  show "\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T DXZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (DXPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> RR G T (DXNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (DXVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> RR G T (DXVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXVGuard c P))) \<longrightarrow> RR a0 a1 a2"
  proof (intro allI impI)
    fix RR :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
    assume closed: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T DXZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (DXPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> RR G T (DXNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (DXVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> RR G T (DXVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXVGuard c P))"
    have rule0: "\<And>G T. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T DXZero" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G T P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T P \<Longrightarrow> RR G T Q \<Longrightarrow> RR G T (DXPar P Q)" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G T P. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T P \<Longrightarrow> RR G T (DXRep P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G T n K P. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR (G(n := Some K)) T P \<Longrightarrow> RR G T (DXNew n K P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>G T a n K P. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some D2DName \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR (G(n := Some K)) T P \<Longrightarrow> RR G T (DXNIn a n K P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule5: "\<And>G T a n K. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some D2DName \<Longrightarrow> G n = Some K \<Longrightarrow> RR G T (DXNOut a n)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule6: "\<And>G T e D x P. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> RR G (T(x := Some D)) P \<Longrightarrow> RR G T (DXVIn e x P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule7: "\<And>G T a D v. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some (D2DValue D) \<Longrightarrow> dim2_dx_value_adm T v D \<Longrightarrow> RR G T (DXVOut a v)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule8: "\<And>G T c P. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_ncond_wf G c \<Longrightarrow> RR G T P \<Longrightarrow> RR G T (DXNGuard c P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule9: "\<And>G T c P. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_dx_vcond_wf T c \<Longrightarrow> RR G T P \<Longrightarrow> RR G T (DXVGuard c P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2"
      apply (induction rule: dim2_dx_proc_wf.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      apply (rule rule5; assumption)
      apply (rule rule6; assumption)
      apply (rule rule7; assumption)
      apply (rule rule8; assumption)
      apply (rule rule9; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T DXZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (DXPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> RR G T (DXNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (DXVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> RR G T (DXVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXVGuard c P))) \<longrightarrow> RR a0 a1 a2"
  let ?RR = "dim2_dx_proc_wf :: 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
  have closed: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T DXZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T P \<longrightarrow> ?RR G T Q \<longrightarrow> ?RR G T (DXPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T P \<longrightarrow> ?RR G T (DXRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR (G(n := Some K)) T P \<longrightarrow> ?RR G T (DXNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR (G(n := Some K)) T P \<longrightarrow> ?RR G T (DXNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> ?RR G T (DXNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> ?RR G (T(x := Some D)) P \<longrightarrow> ?RR G T (DXVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> ?RR G T (DXVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> ?RR G T P \<longrightarrow> ?RR G T (DXNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> ?RR G T P \<longrightarrow> ?RR G T (DXVGuard c P))"
    apply (intro conjI allI impI)
    apply (rule dim2_dx_proc_wf.WFZero; assumption)
    apply (rule dim2_dx_proc_wf.WFPar; assumption)
    apply (rule dim2_dx_proc_wf.WFRep; assumption)
    apply (rule dim2_dx_proc_wf.WFNew; assumption)
    apply (rule dim2_dx_proc_wf.WFNIn; assumption)
    apply (rule dim2_dx_proc_wf.WFNOut; assumption)
    apply (rule dim2_dx_proc_wf.WFVIn; assumption)
    apply (rule dim2_dx_proc_wf.WFVOut; assumption)
    apply (rule dim2_dx_proc_wf.WFNGuard; assumption)
    apply (rule dim2_dx_proc_wf.WFVGuard; assumption)
    done
  show "dim2_dx_proc_wf a0 a1 a2"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_old_proc_wf_least:
  "dim2_dx_proc_wf = (\<lambda>a0 a1 a2. \<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T DXZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (DXPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> RR G T (DXNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (DXVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> RR G T (DXVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXVGuard c P))) \<longrightarrow> RR a0 a1 a2)"
  by (intro ext, rule dim2_dx_old_proc_wf_least_point)

lemma dim2_dx_new_proc_wf_least_point:
  fixes a0 :: "'d::{fs,ab_group_add} ri_nctx"
    and a1 :: "'d::{fs,ab_group_add} ri_vctx"
    and a2 :: "'d::{fs,ab_group_add} ri_proc"
  shows
  "ri_proc_wf a0 a1 a2 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T RIPZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (RIPPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> RR G T (RIPNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (RIPVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> RR G T (RIPVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPVGuard c P))) \<longrightarrow> RR a0 a1 a2)"
proof (rule iffI)
  assume step: "ri_proc_wf a0 a1 a2"
  show "\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T RIPZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (RIPPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> RR G T (RIPNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (RIPVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> RR G T (RIPVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPVGuard c P))) \<longrightarrow> RR a0 a1 a2"
  proof (intro allI impI)
    fix RR :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool"
    assume closed: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T RIPZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (RIPPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> RR G T (RIPNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (RIPVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> RR G T (RIPVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPVGuard c P))"
    have rule0: "\<And>G T. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T RIPZero" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G T P Q. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T P \<Longrightarrow> RR G T Q \<Longrightarrow> RR G T (RIPPar P Q)" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G T P. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> RR G T P \<Longrightarrow> RR G T (RIPRep P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G T n K P. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR (G(n := Some K)) T P \<Longrightarrow> RR G T (RIPNew n K P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>G T a n K P. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some RINameKind \<Longrightarrow> n \<notin> dom G \<Longrightarrow> RR (G(n := Some K)) T P \<Longrightarrow> RR G T (RIPNIn a n K P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule5: "\<And>G T a n K. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some RINameKind \<Longrightarrow> G n = Some K \<Longrightarrow> RR G T (RIPNOut a n)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule6: "\<And>G T e D x P. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> RR G (T(x := Some D)) P \<Longrightarrow> RR G T (RIPVIn e x P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule7: "\<And>G T a D v. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some (RIValueKind D) \<Longrightarrow> ri_value_adm T v D \<Longrightarrow> RR G T (RIPVOut a v)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule8: "\<And>G T c P. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_ncond_wf G c \<Longrightarrow> RR G T P \<Longrightarrow> RR G T (RIPNGuard c P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule9: "\<And>G T c P. finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_vcond_wf T c \<Longrightarrow> RR G T P \<Longrightarrow> RR G T (RIPVGuard c P)" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2"
      apply (induction rule: ri_proc_wf.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      apply (rule rule5; assumption)
      apply (rule rule6; assumption)
      apply (rule rule7; assumption)
      apply (rule rule8; assumption)
      apply (rule rule9; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T RIPZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (RIPPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> RR G T (RIPNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (RIPVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> RR G T (RIPVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPVGuard c P))) \<longrightarrow> RR a0 a1 a2"
  let ?RR = "ri_proc_wf :: 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool"
  have closed: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T RIPZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T P \<longrightarrow> ?RR G T Q \<longrightarrow> ?RR G T (RIPPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ?RR G T P \<longrightarrow> ?RR G T (RIPRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR (G(n := Some K)) T P \<longrightarrow> ?RR G T (RIPNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> ?RR (G(n := Some K)) T P \<longrightarrow> ?RR G T (RIPNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> ?RR G T (RIPNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> ?RR G (T(x := Some D)) P \<longrightarrow> ?RR G T (RIPVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> ?RR G T (RIPVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> ?RR G T P \<longrightarrow> ?RR G T (RIPNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> ?RR G T P \<longrightarrow> ?RR G T (RIPVGuard c P))"
    apply (intro conjI allI impI)
    apply (rule ri_proc_wf.WFZero; assumption)
    apply (rule ri_proc_wf.WFPar; assumption)
    apply (rule ri_proc_wf.WFRep; assumption)
    apply (rule ri_proc_wf.WFNew; assumption)
    apply (rule ri_proc_wf.WFNIn; assumption)
    apply (rule ri_proc_wf.WFNOut; assumption)
    apply (rule ri_proc_wf.WFVIn; assumption)
    apply (rule ri_proc_wf.WFVOut; assumption)
    apply (rule ri_proc_wf.WFNGuard; assumption)
    apply (rule ri_proc_wf.WFVGuard; assumption)
    done
  show "ri_proc_wf a0 a1 a2"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_new_proc_wf_least:
  "ri_proc_wf = (\<lambda>a0 a1 a2. \<forall>RR. ((\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T RIPZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (RIPPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> RR G T (RIPNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (RIPVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> RR G T (RIPVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPVGuard c P))) \<longrightarrow> RR a0 a1 a2)"
  by (intro ext, rule dim2_dx_new_proc_wf_least_point)

definition dim2_dx_proc_wf_old_closed :: "('b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool) \<Rightarrow> bool" where
  "dim2_dx_proc_wf_old_closed RR \<longleftrightarrow> (\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T DXZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (DXPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> RR G T (DXNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (DXVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> RR G T (DXVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXVGuard c P))"

lemma dim2_dx_proc_wf_old_least_closed:
  "dim2_dx_proc_wf = (\<lambda>a0 a1 a2. \<forall>RR. dim2_dx_proc_wf_old_closed RR \<longrightarrow> RR a0 a1 a2)"
  unfolding dim2_dx_proc_wf_old_closed_def by (rule dim2_dx_old_proc_wf_least)

definition dim2_dx_proc_wf_new_closed :: "('d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool) \<Rightarrow> bool" where
  "dim2_dx_proc_wf_new_closed RR \<longleftrightarrow> (\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T RIPZero) \<and>
      (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (RIPPar P Q)) \<and>
      (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPRep P)) \<and>
      (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNew n K P)) \<and>
      (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNIn a n K P)) \<and>
      (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> RR G T (RIPNOut a n)) \<and>
      (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (RIPVIn e x P)) \<and>
      (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> RR G T (RIPVOut a v)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPNGuard c P)) \<and>
      (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPVGuard c P))"

lemma dim2_dx_proc_wf_new_least_closed:
  "ri_proc_wf = (\<lambda>a0 a1 a2. \<forall>RR. dim2_dx_proc_wf_new_closed RR \<longrightarrow> RR a0 a1 a2)"
  unfolding dim2_dx_proc_wf_new_closed_def by (rule dim2_dx_new_proc_wf_least)

lemma dim2_dx_proc_wf_rule0_transfer:
  "rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) (=)
    (\<lambda>RR. (\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T DXZero))
    (\<lambda>RR. (\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T RIPZero))"
  by transfer_prover

lemma dim2_dx_proc_wf_rule1_transfer:
  "rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) (=)
    (\<lambda>RR. (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (DXPar P Q)))
    (\<lambda>RR. (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T Q \<longrightarrow> RR G T (RIPPar P Q)))"
  by transfer_prover

lemma dim2_dx_proc_wf_rule2_transfer:
  "rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) (=)
    (\<lambda>RR. (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXRep P)))
    (\<lambda>RR. (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPRep P)))"
  by transfer_prover

lemma dim2_dx_proc_wf_rule3_transfer:
  "rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) (=)
    (\<lambda>RR. (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNew n K P)))
    (\<lambda>RR. (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNew n K P)))"
  by transfer_prover

lemma dim2_dx_proc_wf_rule4_transfer:
  "rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) (=)
    (\<lambda>RR. (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (DXNIn a n K P)))
    (\<lambda>RR. (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> RR (G(n := Some K)) T P \<longrightarrow> RR G T (RIPNIn a n K P)))"
  by transfer_prover

lemma dim2_dx_proc_wf_rule5_transfer:
  "rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) (=)
    (\<lambda>RR. (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> RR G T (DXNOut a n)))
    (\<lambda>RR. (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> RR G T (RIPNOut a n)))"
  by transfer_prover

lemma dim2_dx_proc_wf_rule6_transfer:
  "rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) (=)
    (\<lambda>RR. (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (DXVIn e x P)))
    (\<lambda>RR. (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> RR G (T(x := Some D)) P \<longrightarrow> RR G T (RIPVIn e x P)))"
  by transfer_prover

lemma dim2_dx_proc_wf_rule7_transfer:
  "rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) (=)
    (\<lambda>RR. (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> RR G T (DXVOut a v)))
    (\<lambda>RR. (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> RR G T (RIPVOut a v)))"
  by transfer_prover

lemma dim2_dx_proc_wf_rule8_transfer:
  "rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) (=)
    (\<lambda>RR. (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXNGuard c P)))
    (\<lambda>RR. (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPNGuard c P)))"
  by transfer_prover

lemma dim2_dx_proc_wf_rule9_transfer:
  "rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) (=)
    (\<lambda>RR. (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (DXVGuard c P)))
    (\<lambda>RR. (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T P \<longrightarrow> RR G T (RIPVGuard c P)))"
  by transfer_prover

lemma dim2_dx_proc_wf_closed_transfer [transfer_rule]:
  "rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) (=) dim2_dx_proc_wf_old_closed dim2_dx_proc_wf_new_closed"
proof (rule rel_funI)
  fix R :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
    and S :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool"
  assume rs: "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) R S"

  have r0: "(\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> R G T DXZero) = (\<forall>G T. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> S G T RIPZero)"
    by (rule dim2_dx_proc_wf_rule0_transfer[THEN rel_funD, of R S], rule rs)
  have r1: "(\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> R G T P \<longrightarrow> R G T Q \<longrightarrow> R G T (DXPar P Q)) = (\<forall>G T P Q. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> S G T P \<longrightarrow> S G T Q \<longrightarrow> S G T (RIPPar P Q))"
    by (rule dim2_dx_proc_wf_rule1_transfer[THEN rel_funD, of R S], rule rs)
  have r2: "(\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> R G T P \<longrightarrow> R G T (DXRep P)) = (\<forall>G T P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> S G T P \<longrightarrow> S G T (RIPRep P))"
    by (rule dim2_dx_proc_wf_rule2_transfer[THEN rel_funD, of R S], rule rs)
  have r3: "(\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> R (G(n := Some K)) T P \<longrightarrow> R G T (DXNew n K P)) = (\<forall>G T n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> n \<notin> dom G \<longrightarrow> S (G(n := Some K)) T P \<longrightarrow> S G T (RIPNew n K P))"
    by (rule dim2_dx_proc_wf_rule3_transfer[THEN rel_funD, of R S], rule rs)
  have r4: "(\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> R (G(n := Some K)) T P \<longrightarrow> R G T (DXNIn a n K P)) = (\<forall>G T a n K P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> S (G(n := Some K)) T P \<longrightarrow> S G T (RIPNIn a n K P))"
    by (rule dim2_dx_proc_wf_rule4_transfer[THEN rel_funD, of R S], rule rs)
  have r5: "(\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> R G T (DXNOut a n)) = (\<forall>G T a n K. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> S G T (RIPNOut a n))"
    by (rule dim2_dx_proc_wf_rule5_transfer[THEN rel_funD, of R S], rule rs)
  have r6: "(\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> R G (T(x := Some D)) P \<longrightarrow> R G T (DXVIn e x P)) = (\<forall>G T e D x P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> S G (T(x := Some D)) P \<longrightarrow> S G T (RIPVIn e x P))"
    by (rule dim2_dx_proc_wf_rule6_transfer[THEN rel_funD, of R S], rule rs)
  have r7: "(\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> R G T (DXVOut a v)) = (\<forall>G T a D v. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> S G T (RIPVOut a v))"
    by (rule dim2_dx_proc_wf_rule7_transfer[THEN rel_funD, of R S], rule rs)
  have r8: "(\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> R G T P \<longrightarrow> R G T (DXNGuard c P)) = (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_ncond_wf G c \<longrightarrow> S G T P \<longrightarrow> S G T (RIPNGuard c P))"
    by (rule dim2_dx_proc_wf_rule8_transfer[THEN rel_funD, of R S], rule rs)
  have r9: "(\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> R G T P \<longrightarrow> R G T (DXVGuard c P)) = (\<forall>G T c P. finite (dom G) \<longrightarrow> finite (dom T) \<longrightarrow> ri_vcond_wf T c \<longrightarrow> S G T P \<longrightarrow> S G T (RIPVGuard c P))"
    by (rule dim2_dx_proc_wf_rule9_transfer[THEN rel_funD, of R S], rule rs)
  show "dim2_dx_proc_wf_old_closed R = dim2_dx_proc_wf_new_closed S"
    unfolding dim2_dx_proc_wf_old_closed_def dim2_dx_proc_wf_new_closed_def
    by (simp only: r0 r1 r2 r3 r4 r5 r6 r7 r8 r9)
qed

lemma dim2_dx_proc_wf_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (=)))) dim2_dx_proc_wf ri_proc_wf"
  unfolding dim2_dx_proc_wf_old_least_closed dim2_dx_proc_wf_new_least_closed by transfer_prover


text \<open>Legacy source Calculus/RI_Process_Substitution_Typing.thy: ri_proc_subst.\<close>
inductive dim2_dx_proc_subst :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow>
    'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  PSZero: "dim2_dx_subst_pair G T H U g s \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s DXZero DXZero"
| PSPar: "dim2_dx_subst_pair G T H U g s \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s P P' \<Longrightarrow> dim2_dx_proc_subst G T H U g s Q Q' \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s (DXPar P Q) (DXPar P' Q')"
| PSRep: "dim2_dx_subst_pair G T H U g s \<Longrightarrow> dim2_dx_proc_subst G T H U g s P P' \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s (DXRep P) (DXRep P')"
| PSNew: "dim2_dx_subst_pair G T H U g s \<Longrightarrow> a \<notin> dom G \<Longrightarrow> b \<notin> dom H \<Longrightarrow>
    dim2_dx_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s (DXNew a K P) (DXNew b K P')"
| PSNIn: "dim2_dx_subst_pair G T H U g s \<Longrightarrow> G a = Some D2DName \<Longrightarrow>
    n \<notin> dom G \<Longrightarrow> m \<notin> dom H \<Longrightarrow>
    dim2_dx_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s (DXNIn a n K P) (DXNIn (g a) m K P')"
| PSNOut: "dim2_dx_subst_pair G T H U g s \<Longrightarrow> G a = Some D2DName \<Longrightarrow> G n = Some K \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s (DXNOut a n) (DXNOut (g a) (g n))"
| PSVIn: "dim2_dx_subst_pair G T H U g s \<Longrightarrow> dim2_dx_input_dim G e D \<Longrightarrow>
    x \<notin> dom T \<Longrightarrow> y \<notin> dom U \<Longrightarrow>
    dim2_dx_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s (DXVIn e x P) (DXVIn (ri_rename g e) y P')"
| PSVOut: "dim2_dx_subst_pair G T H U g s \<Longrightarrow> G a = Some (D2DValue D) \<Longrightarrow>
    dim2_dx_value_adm T v D \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s (DXVOut a v) (DXVOut (g a) (ri_subst_expr s id v))"
| PSNGuard: "dim2_dx_subst_pair G T H U g s \<Longrightarrow> dim2_dx_ncond_wf G c \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s P P' \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s (DXNGuard c P) (DXNGuard (ri_ncond_rename g c) P')"
| PSVGuard: "dim2_dx_subst_pair G T H U g s \<Longrightarrow> dim2_dx_vcond_wf T c \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s P P' \<Longrightarrow>
    dim2_dx_proc_subst G T H U g s (DXVGuard c P) (DXVGuard (ri_vcond_subst s c) P')"

lemma dim2_dx_old_proc_subst_least_point:
  fixes a0 :: "'b::fs dim2_dx_nctx"
    and a1 :: "'b::fs dim2_dx_vctx"
    and a2 :: "'b::fs dim2_dx_nctx"
    and a3 :: "'b::fs dim2_dx_vctx"
    and a4 :: "(ri_name \<Rightarrow> ri_name)"
    and a5 :: "(ri_vvar \<Rightarrow> ri_value_expression)"
    and a6 :: "'b::fs dim2_dx_proc"
    and a7 :: "'b::fs dim2_dx_proc"
  shows
  "dim2_dx_proc_subst a0 a1 a2 a3 a4 a5 a6 a7 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G T H U g s. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s DXZero DXZero) \<and>
      (\<forall>G T H U g s P P' Q Q'. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s Q Q' \<longrightarrow> RR G T H U g s (DXPar P Q) (DXPar P' Q')) \<and>
      (\<forall>G T H U g s P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXRep P) (DXRep P')) \<and>
      (\<forall>G T H U g s a b K P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> a \<notin> dom G \<longrightarrow> b \<notin> dom H \<longrightarrow> RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<longrightarrow> RR G T H U g s (DXNew a K P) (DXNew b K P')) \<and>
      (\<forall>G T H U g s a n m K P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> m \<notin> dom H \<longrightarrow> RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<longrightarrow> RR G T H U g s (DXNIn a n K P) (DXNIn (g a) m K P')) \<and>
      (\<forall>G T H U g s a n K. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> RR G T H U g s (DXNOut a n) (DXNOut (g a) (g n))) \<and>
      (\<forall>G T H U g s e D x y P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> y \<notin> dom U \<longrightarrow> RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<longrightarrow> RR G T H U g s (DXVIn e x P) (DXVIn (ri_rename g e) y P')) \<and>
      (\<forall>G T H U g s a D v. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> RR G T H U g s (DXVOut a v) (DXVOut (g a) (ri_subst_expr s id v))) \<and>
      (\<forall>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXNGuard c P) (DXNGuard (ri_ncond_rename g c) P')) \<and>
      (\<forall>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXVGuard c P) (DXVGuard (ri_vcond_subst s c) P'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5 a6 a7)"
proof (rule iffI)
  assume step: "dim2_dx_proc_subst a0 a1 a2 a3 a4 a5 a6 a7"
  show "\<forall>RR. ((\<forall>G T H U g s. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s DXZero DXZero) \<and>
      (\<forall>G T H U g s P P' Q Q'. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s Q Q' \<longrightarrow> RR G T H U g s (DXPar P Q) (DXPar P' Q')) \<and>
      (\<forall>G T H U g s P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXRep P) (DXRep P')) \<and>
      (\<forall>G T H U g s a b K P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> a \<notin> dom G \<longrightarrow> b \<notin> dom H \<longrightarrow> RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<longrightarrow> RR G T H U g s (DXNew a K P) (DXNew b K P')) \<and>
      (\<forall>G T H U g s a n m K P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> m \<notin> dom H \<longrightarrow> RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<longrightarrow> RR G T H U g s (DXNIn a n K P) (DXNIn (g a) m K P')) \<and>
      (\<forall>G T H U g s a n K. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> RR G T H U g s (DXNOut a n) (DXNOut (g a) (g n))) \<and>
      (\<forall>G T H U g s e D x y P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> y \<notin> dom U \<longrightarrow> RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<longrightarrow> RR G T H U g s (DXVIn e x P) (DXVIn (ri_rename g e) y P')) \<and>
      (\<forall>G T H U g s a D v. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> RR G T H U g s (DXVOut a v) (DXVOut (g a) (ri_subst_expr s id v))) \<and>
      (\<forall>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXNGuard c P) (DXNGuard (ri_ncond_rename g c) P')) \<and>
      (\<forall>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXVGuard c P) (DXVGuard (ri_vcond_subst s c) P'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5 a6 a7"
  proof (intro allI impI)
    fix RR :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
    assume closed: "(\<forall>G T H U g s. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s DXZero DXZero) \<and>
      (\<forall>G T H U g s P P' Q Q'. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s Q Q' \<longrightarrow> RR G T H U g s (DXPar P Q) (DXPar P' Q')) \<and>
      (\<forall>G T H U g s P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXRep P) (DXRep P')) \<and>
      (\<forall>G T H U g s a b K P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> a \<notin> dom G \<longrightarrow> b \<notin> dom H \<longrightarrow> RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<longrightarrow> RR G T H U g s (DXNew a K P) (DXNew b K P')) \<and>
      (\<forall>G T H U g s a n m K P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> m \<notin> dom H \<longrightarrow> RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<longrightarrow> RR G T H U g s (DXNIn a n K P) (DXNIn (g a) m K P')) \<and>
      (\<forall>G T H U g s a n K. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> RR G T H U g s (DXNOut a n) (DXNOut (g a) (g n))) \<and>
      (\<forall>G T H U g s e D x y P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> y \<notin> dom U \<longrightarrow> RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<longrightarrow> RR G T H U g s (DXVIn e x P) (DXVIn (ri_rename g e) y P')) \<and>
      (\<forall>G T H U g s a D v. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> RR G T H U g s (DXVOut a v) (DXVOut (g a) (ri_subst_expr s id v))) \<and>
      (\<forall>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXNGuard c P) (DXNGuard (ri_ncond_rename g c) P')) \<and>
      (\<forall>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXVGuard c P) (DXVGuard (ri_vcond_subst s c) P'))"
    have rule0: "\<And>G T H U g s. dim2_dx_subst_pair G T H U g s \<Longrightarrow> RR G T H U g s DXZero DXZero" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G T H U g s P P' Q Q'. dim2_dx_subst_pair G T H U g s \<Longrightarrow> RR G T H U g s P P' \<Longrightarrow> RR G T H U g s Q Q' \<Longrightarrow> RR G T H U g s (DXPar P Q) (DXPar P' Q')" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G T H U g s P P'. dim2_dx_subst_pair G T H U g s \<Longrightarrow> RR G T H U g s P P' \<Longrightarrow> RR G T H U g s (DXRep P) (DXRep P')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G T H U g s a b K P P'. dim2_dx_subst_pair G T H U g s \<Longrightarrow> a \<notin> dom G \<Longrightarrow> b \<notin> dom H \<Longrightarrow> RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<Longrightarrow> RR G T H U g s (DXNew a K P) (DXNew b K P')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>G T H U g s a n m K P P'. dim2_dx_subst_pair G T H U g s \<Longrightarrow> G a = Some D2DName \<Longrightarrow> n \<notin> dom G \<Longrightarrow> m \<notin> dom H \<Longrightarrow> RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<Longrightarrow> RR G T H U g s (DXNIn a n K P) (DXNIn (g a) m K P')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule5: "\<And>G T H U g s a n K. dim2_dx_subst_pair G T H U g s \<Longrightarrow> G a = Some D2DName \<Longrightarrow> G n = Some K \<Longrightarrow> RR G T H U g s (DXNOut a n) (DXNOut (g a) (g n))" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule6: "\<And>G T H U g s e D x y P P'. dim2_dx_subst_pair G T H U g s \<Longrightarrow> dim2_dx_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> y \<notin> dom U \<Longrightarrow> RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<Longrightarrow> RR G T H U g s (DXVIn e x P) (DXVIn (ri_rename g e) y P')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule7: "\<And>G T H U g s a D v. dim2_dx_subst_pair G T H U g s \<Longrightarrow> G a = Some (D2DValue D) \<Longrightarrow> dim2_dx_value_adm T v D \<Longrightarrow> RR G T H U g s (DXVOut a v) (DXVOut (g a) (ri_subst_expr s id v))" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule8: "\<And>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<Longrightarrow> dim2_dx_ncond_wf G c \<Longrightarrow> RR G T H U g s P P' \<Longrightarrow> RR G T H U g s (DXNGuard c P) (DXNGuard (ri_ncond_rename g c) P')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule9: "\<And>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<Longrightarrow> dim2_dx_vcond_wf T c \<Longrightarrow> RR G T H U g s P P' \<Longrightarrow> RR G T H U g s (DXVGuard c P) (DXVGuard (ri_vcond_subst s c) P')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2 a3 a4 a5 a6 a7"
      apply (induction rule: dim2_dx_proc_subst.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      apply (rule rule5; assumption)
      apply (rule rule6; assumption)
      apply (rule rule7; assumption)
      apply (rule rule8; assumption)
      apply (rule rule9; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G T H U g s. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s DXZero DXZero) \<and>
      (\<forall>G T H U g s P P' Q Q'. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s Q Q' \<longrightarrow> RR G T H U g s (DXPar P Q) (DXPar P' Q')) \<and>
      (\<forall>G T H U g s P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXRep P) (DXRep P')) \<and>
      (\<forall>G T H U g s a b K P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> a \<notin> dom G \<longrightarrow> b \<notin> dom H \<longrightarrow> RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<longrightarrow> RR G T H U g s (DXNew a K P) (DXNew b K P')) \<and>
      (\<forall>G T H U g s a n m K P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> m \<notin> dom H \<longrightarrow> RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<longrightarrow> RR G T H U g s (DXNIn a n K P) (DXNIn (g a) m K P')) \<and>
      (\<forall>G T H U g s a n K. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> RR G T H U g s (DXNOut a n) (DXNOut (g a) (g n))) \<and>
      (\<forall>G T H U g s e D x y P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> y \<notin> dom U \<longrightarrow> RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<longrightarrow> RR G T H U g s (DXVIn e x P) (DXVIn (ri_rename g e) y P')) \<and>
      (\<forall>G T H U g s a D v. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> RR G T H U g s (DXVOut a v) (DXVOut (g a) (ri_subst_expr s id v))) \<and>
      (\<forall>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXNGuard c P) (DXNGuard (ri_ncond_rename g c) P')) \<and>
      (\<forall>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXVGuard c P) (DXVGuard (ri_vcond_subst s c) P'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5 a6 a7"
  let ?RR = "dim2_dx_proc_subst :: 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b::fs dim2_dx_vctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> 'b::fs dim2_dx_proc \<Rightarrow> bool"
  have closed: "(\<forall>G T H U g s. dim2_dx_subst_pair G T H U g s \<longrightarrow> ?RR G T H U g s DXZero DXZero) \<and>
      (\<forall>G T H U g s P P' Q Q'. dim2_dx_subst_pair G T H U g s \<longrightarrow> ?RR G T H U g s P P' \<longrightarrow> ?RR G T H U g s Q Q' \<longrightarrow> ?RR G T H U g s (DXPar P Q) (DXPar P' Q')) \<and>
      (\<forall>G T H U g s P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> ?RR G T H U g s P P' \<longrightarrow> ?RR G T H U g s (DXRep P) (DXRep P')) \<and>
      (\<forall>G T H U g s a b K P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> a \<notin> dom G \<longrightarrow> b \<notin> dom H \<longrightarrow> ?RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<longrightarrow> ?RR G T H U g s (DXNew a K P) (DXNew b K P')) \<and>
      (\<forall>G T H U g s a n m K P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> m \<notin> dom H \<longrightarrow> ?RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<longrightarrow> ?RR G T H U g s (DXNIn a n K P) (DXNIn (g a) m K P')) \<and>
      (\<forall>G T H U g s a n K. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> ?RR G T H U g s (DXNOut a n) (DXNOut (g a) (g n))) \<and>
      (\<forall>G T H U g s e D x y P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> y \<notin> dom U \<longrightarrow> ?RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<longrightarrow> ?RR G T H U g s (DXVIn e x P) (DXVIn (ri_rename g e) y P')) \<and>
      (\<forall>G T H U g s a D v. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> ?RR G T H U g s (DXVOut a v) (DXVOut (g a) (ri_subst_expr s id v))) \<and>
      (\<forall>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> ?RR G T H U g s P P' \<longrightarrow> ?RR G T H U g s (DXNGuard c P) (DXNGuard (ri_ncond_rename g c) P')) \<and>
      (\<forall>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> ?RR G T H U g s P P' \<longrightarrow> ?RR G T H U g s (DXVGuard c P) (DXVGuard (ri_vcond_subst s c) P'))"
    apply (intro conjI allI impI)
    apply (rule dim2_dx_proc_subst.PSZero; assumption)
    apply (rule dim2_dx_proc_subst.PSPar; assumption)
    apply (rule dim2_dx_proc_subst.PSRep; assumption)
    apply (rule dim2_dx_proc_subst.PSNew; assumption)
    apply (rule dim2_dx_proc_subst.PSNIn; assumption)
    apply (rule dim2_dx_proc_subst.PSNOut; assumption)
    apply (rule dim2_dx_proc_subst.PSVIn; assumption)
    apply (rule dim2_dx_proc_subst.PSVOut; assumption)
    apply (rule dim2_dx_proc_subst.PSNGuard; assumption)
    apply (rule dim2_dx_proc_subst.PSVGuard; assumption)
    done
  show "dim2_dx_proc_subst a0 a1 a2 a3 a4 a5 a6 a7"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_old_proc_subst_least:
  "dim2_dx_proc_subst = (\<lambda>a0 a1 a2 a3 a4 a5 a6 a7. \<forall>RR. ((\<forall>G T H U g s. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s DXZero DXZero) \<and>
      (\<forall>G T H U g s P P' Q Q'. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s Q Q' \<longrightarrow> RR G T H U g s (DXPar P Q) (DXPar P' Q')) \<and>
      (\<forall>G T H U g s P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXRep P) (DXRep P')) \<and>
      (\<forall>G T H U g s a b K P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> a \<notin> dom G \<longrightarrow> b \<notin> dom H \<longrightarrow> RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<longrightarrow> RR G T H U g s (DXNew a K P) (DXNew b K P')) \<and>
      (\<forall>G T H U g s a n m K P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some D2DName \<longrightarrow> n \<notin> dom G \<longrightarrow> m \<notin> dom H \<longrightarrow> RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<longrightarrow> RR G T H U g s (DXNIn a n K P) (DXNIn (g a) m K P')) \<and>
      (\<forall>G T H U g s a n K. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some D2DName \<longrightarrow> G n = Some K \<longrightarrow> RR G T H U g s (DXNOut a n) (DXNOut (g a) (g n))) \<and>
      (\<forall>G T H U g s e D x y P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> y \<notin> dom U \<longrightarrow> RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<longrightarrow> RR G T H U g s (DXVIn e x P) (DXVIn (ri_rename g e) y P')) \<and>
      (\<forall>G T H U g s a D v. dim2_dx_subst_pair G T H U g s \<longrightarrow> G a = Some (D2DValue D) \<longrightarrow> dim2_dx_value_adm T v D \<longrightarrow> RR G T H U g s (DXVOut a v) (DXVOut (g a) (ri_subst_expr s id v))) \<and>
      (\<forall>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_ncond_wf G c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXNGuard c P) (DXNGuard (ri_ncond_rename g c) P')) \<and>
      (\<forall>G T H U g s c P P'. dim2_dx_subst_pair G T H U g s \<longrightarrow> dim2_dx_vcond_wf T c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (DXVGuard c P) (DXVGuard (ri_vcond_subst s c) P'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5 a6 a7)"
  by (intro ext, rule dim2_dx_old_proc_subst_least_point)

lemma dim2_dx_new_proc_subst_least_point:
  fixes a0 :: "'d::{fs,ab_group_add} ri_nctx"
    and a1 :: "'d::{fs,ab_group_add} ri_vctx"
    and a2 :: "'d::{fs,ab_group_add} ri_nctx"
    and a3 :: "'d::{fs,ab_group_add} ri_vctx"
    and a4 :: "(ri_name \<Rightarrow> ri_name)"
    and a5 :: "(ri_vvar \<Rightarrow> ri_value_expression)"
    and a6 :: "'d::{fs,ab_group_add} ri_proc"
    and a7 :: "'d::{fs,ab_group_add} ri_proc"
  shows
  "ri_proc_subst a0 a1 a2 a3 a4 a5 a6 a7 \<longleftrightarrow>
    (\<forall>RR. ((\<forall>G T H U g s. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s RIPZero RIPZero) \<and>
      (\<forall>G T H U g s P P' Q Q'. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s Q Q' \<longrightarrow> RR G T H U g s (RIPPar P Q) (RIPPar P' Q')) \<and>
      (\<forall>G T H U g s P P'. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPRep P) (RIPRep P')) \<and>
      (\<forall>G T H U g s a b K P P'. ri_subst_pair G T H U g s \<longrightarrow> a \<notin> dom G \<longrightarrow> b \<notin> dom H \<longrightarrow> RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<longrightarrow> RR G T H U g s (RIPNew a K P) (RIPNew b K P')) \<and>
      (\<forall>G T H U g s a n m K P P'. ri_subst_pair G T H U g s \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> m \<notin> dom H \<longrightarrow> RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<longrightarrow> RR G T H U g s (RIPNIn a n K P) (RIPNIn (g a) m K P')) \<and>
      (\<forall>G T H U g s a n K. ri_subst_pair G T H U g s \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> RR G T H U g s (RIPNOut a n) (RIPNOut (g a) (g n))) \<and>
      (\<forall>G T H U g s e D x y P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> y \<notin> dom U \<longrightarrow> RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<longrightarrow> RR G T H U g s (RIPVIn e x P) (RIPVIn (ri_rename g e) y P')) \<and>
      (\<forall>G T H U g s a D v. ri_subst_pair G T H U g s \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> RR G T H U g s (RIPVOut a v) (RIPVOut (g a) (ri_subst_expr s id v))) \<and>
      (\<forall>G T H U g s c P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPNGuard c P) (RIPNGuard (ri_ncond_rename g c) P')) \<and>
      (\<forall>G T H U g s c P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPVGuard c P) (RIPVGuard (ri_vcond_subst s c) P'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5 a6 a7)"
proof (rule iffI)
  assume step: "ri_proc_subst a0 a1 a2 a3 a4 a5 a6 a7"
  show "\<forall>RR. ((\<forall>G T H U g s. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s RIPZero RIPZero) \<and>
      (\<forall>G T H U g s P P' Q Q'. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s Q Q' \<longrightarrow> RR G T H U g s (RIPPar P Q) (RIPPar P' Q')) \<and>
      (\<forall>G T H U g s P P'. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPRep P) (RIPRep P')) \<and>
      (\<forall>G T H U g s a b K P P'. ri_subst_pair G T H U g s \<longrightarrow> a \<notin> dom G \<longrightarrow> b \<notin> dom H \<longrightarrow> RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<longrightarrow> RR G T H U g s (RIPNew a K P) (RIPNew b K P')) \<and>
      (\<forall>G T H U g s a n m K P P'. ri_subst_pair G T H U g s \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> m \<notin> dom H \<longrightarrow> RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<longrightarrow> RR G T H U g s (RIPNIn a n K P) (RIPNIn (g a) m K P')) \<and>
      (\<forall>G T H U g s a n K. ri_subst_pair G T H U g s \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> RR G T H U g s (RIPNOut a n) (RIPNOut (g a) (g n))) \<and>
      (\<forall>G T H U g s e D x y P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> y \<notin> dom U \<longrightarrow> RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<longrightarrow> RR G T H U g s (RIPVIn e x P) (RIPVIn (ri_rename g e) y P')) \<and>
      (\<forall>G T H U g s a D v. ri_subst_pair G T H U g s \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> RR G T H U g s (RIPVOut a v) (RIPVOut (g a) (ri_subst_expr s id v))) \<and>
      (\<forall>G T H U g s c P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPNGuard c P) (RIPNGuard (ri_ncond_rename g c) P')) \<and>
      (\<forall>G T H U g s c P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPVGuard c P) (RIPVGuard (ri_vcond_subst s c) P'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5 a6 a7"
  proof (intro allI impI)
    fix RR :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool"
    assume closed: "(\<forall>G T H U g s. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s RIPZero RIPZero) \<and>
      (\<forall>G T H U g s P P' Q Q'. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s Q Q' \<longrightarrow> RR G T H U g s (RIPPar P Q) (RIPPar P' Q')) \<and>
      (\<forall>G T H U g s P P'. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPRep P) (RIPRep P')) \<and>
      (\<forall>G T H U g s a b K P P'. ri_subst_pair G T H U g s \<longrightarrow> a \<notin> dom G \<longrightarrow> b \<notin> dom H \<longrightarrow> RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<longrightarrow> RR G T H U g s (RIPNew a K P) (RIPNew b K P')) \<and>
      (\<forall>G T H U g s a n m K P P'. ri_subst_pair G T H U g s \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> m \<notin> dom H \<longrightarrow> RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<longrightarrow> RR G T H U g s (RIPNIn a n K P) (RIPNIn (g a) m K P')) \<and>
      (\<forall>G T H U g s a n K. ri_subst_pair G T H U g s \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> RR G T H U g s (RIPNOut a n) (RIPNOut (g a) (g n))) \<and>
      (\<forall>G T H U g s e D x y P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> y \<notin> dom U \<longrightarrow> RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<longrightarrow> RR G T H U g s (RIPVIn e x P) (RIPVIn (ri_rename g e) y P')) \<and>
      (\<forall>G T H U g s a D v. ri_subst_pair G T H U g s \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> RR G T H U g s (RIPVOut a v) (RIPVOut (g a) (ri_subst_expr s id v))) \<and>
      (\<forall>G T H U g s c P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPNGuard c P) (RIPNGuard (ri_ncond_rename g c) P')) \<and>
      (\<forall>G T H U g s c P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPVGuard c P) (RIPVGuard (ri_vcond_subst s c) P'))"
    have rule0: "\<And>G T H U g s. ri_subst_pair G T H U g s \<Longrightarrow> RR G T H U g s RIPZero RIPZero" using closed[THEN conjunct1] by blast
    have rule1: "\<And>G T H U g s P P' Q Q'. ri_subst_pair G T H U g s \<Longrightarrow> RR G T H U g s P P' \<Longrightarrow> RR G T H U g s Q Q' \<Longrightarrow> RR G T H U g s (RIPPar P Q) (RIPPar P' Q')" using closed[THEN conjunct2, THEN conjunct1] by blast
    have rule2: "\<And>G T H U g s P P'. ri_subst_pair G T H U g s \<Longrightarrow> RR G T H U g s P P' \<Longrightarrow> RR G T H U g s (RIPRep P) (RIPRep P')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule3: "\<And>G T H U g s a b K P P'. ri_subst_pair G T H U g s \<Longrightarrow> a \<notin> dom G \<Longrightarrow> b \<notin> dom H \<Longrightarrow> RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<Longrightarrow> RR G T H U g s (RIPNew a K P) (RIPNew b K P')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule4: "\<And>G T H U g s a n m K P P'. ri_subst_pair G T H U g s \<Longrightarrow> G a = Some RINameKind \<Longrightarrow> n \<notin> dom G \<Longrightarrow> m \<notin> dom H \<Longrightarrow> RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<Longrightarrow> RR G T H U g s (RIPNIn a n K P) (RIPNIn (g a) m K P')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule5: "\<And>G T H U g s a n K. ri_subst_pair G T H U g s \<Longrightarrow> G a = Some RINameKind \<Longrightarrow> G n = Some K \<Longrightarrow> RR G T H U g s (RIPNOut a n) (RIPNOut (g a) (g n))" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule6: "\<And>G T H U g s e D x y P P'. ri_subst_pair G T H U g s \<Longrightarrow> ri_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> y \<notin> dom U \<Longrightarrow> RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<Longrightarrow> RR G T H U g s (RIPVIn e x P) (RIPVIn (ri_rename g e) y P')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule7: "\<And>G T H U g s a D v. ri_subst_pair G T H U g s \<Longrightarrow> G a = Some (RIValueKind D) \<Longrightarrow> ri_value_adm T v D \<Longrightarrow> RR G T H U g s (RIPVOut a v) (RIPVOut (g a) (ri_subst_expr s id v))" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule8: "\<And>G T H U g s c P P'. ri_subst_pair G T H U g s \<Longrightarrow> ri_ncond_wf G c \<Longrightarrow> RR G T H U g s P P' \<Longrightarrow> RR G T H U g s (RIPNGuard c P) (RIPNGuard (ri_ncond_rename g c) P')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1] by blast
    have rule9: "\<And>G T H U g s c P P'. ri_subst_pair G T H U g s \<Longrightarrow> ri_vcond_wf T c \<Longrightarrow> RR G T H U g s P P' \<Longrightarrow> RR G T H U g s (RIPVGuard c P) (RIPVGuard (ri_vcond_subst s c) P')" using closed[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
    from step show "RR a0 a1 a2 a3 a4 a5 a6 a7"
      apply (induction rule: ri_proc_subst.induct)
      apply (rule rule0; assumption)
      apply (rule rule1; assumption)
      apply (rule rule2; assumption)
      apply (rule rule3; assumption)
      apply (rule rule4; assumption)
      apply (rule rule5; assumption)
      apply (rule rule6; assumption)
      apply (rule rule7; assumption)
      apply (rule rule8; assumption)
      apply (rule rule9; assumption)
      done
  qed
next
  assume h: "\<forall>RR. ((\<forall>G T H U g s. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s RIPZero RIPZero) \<and>
      (\<forall>G T H U g s P P' Q Q'. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s Q Q' \<longrightarrow> RR G T H U g s (RIPPar P Q) (RIPPar P' Q')) \<and>
      (\<forall>G T H U g s P P'. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPRep P) (RIPRep P')) \<and>
      (\<forall>G T H U g s a b K P P'. ri_subst_pair G T H U g s \<longrightarrow> a \<notin> dom G \<longrightarrow> b \<notin> dom H \<longrightarrow> RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<longrightarrow> RR G T H U g s (RIPNew a K P) (RIPNew b K P')) \<and>
      (\<forall>G T H U g s a n m K P P'. ri_subst_pair G T H U g s \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> m \<notin> dom H \<longrightarrow> RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<longrightarrow> RR G T H U g s (RIPNIn a n K P) (RIPNIn (g a) m K P')) \<and>
      (\<forall>G T H U g s a n K. ri_subst_pair G T H U g s \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> RR G T H U g s (RIPNOut a n) (RIPNOut (g a) (g n))) \<and>
      (\<forall>G T H U g s e D x y P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> y \<notin> dom U \<longrightarrow> RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<longrightarrow> RR G T H U g s (RIPVIn e x P) (RIPVIn (ri_rename g e) y P')) \<and>
      (\<forall>G T H U g s a D v. ri_subst_pair G T H U g s \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> RR G T H U g s (RIPVOut a v) (RIPVOut (g a) (ri_subst_expr s id v))) \<and>
      (\<forall>G T H U g s c P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPNGuard c P) (RIPNGuard (ri_ncond_rename g c) P')) \<and>
      (\<forall>G T H U g s c P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPVGuard c P) (RIPVGuard (ri_vcond_subst s c) P'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5 a6 a7"
  let ?RR = "ri_proc_subst :: 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd::{fs,ab_group_add} ri_vctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> 'd::{fs,ab_group_add} ri_proc \<Rightarrow> bool"
  have closed: "(\<forall>G T H U g s. ri_subst_pair G T H U g s \<longrightarrow> ?RR G T H U g s RIPZero RIPZero) \<and>
      (\<forall>G T H U g s P P' Q Q'. ri_subst_pair G T H U g s \<longrightarrow> ?RR G T H U g s P P' \<longrightarrow> ?RR G T H U g s Q Q' \<longrightarrow> ?RR G T H U g s (RIPPar P Q) (RIPPar P' Q')) \<and>
      (\<forall>G T H U g s P P'. ri_subst_pair G T H U g s \<longrightarrow> ?RR G T H U g s P P' \<longrightarrow> ?RR G T H U g s (RIPRep P) (RIPRep P')) \<and>
      (\<forall>G T H U g s a b K P P'. ri_subst_pair G T H U g s \<longrightarrow> a \<notin> dom G \<longrightarrow> b \<notin> dom H \<longrightarrow> ?RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<longrightarrow> ?RR G T H U g s (RIPNew a K P) (RIPNew b K P')) \<and>
      (\<forall>G T H U g s a n m K P P'. ri_subst_pair G T H U g s \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> m \<notin> dom H \<longrightarrow> ?RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<longrightarrow> ?RR G T H U g s (RIPNIn a n K P) (RIPNIn (g a) m K P')) \<and>
      (\<forall>G T H U g s a n K. ri_subst_pair G T H U g s \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> ?RR G T H U g s (RIPNOut a n) (RIPNOut (g a) (g n))) \<and>
      (\<forall>G T H U g s e D x y P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> y \<notin> dom U \<longrightarrow> ?RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<longrightarrow> ?RR G T H U g s (RIPVIn e x P) (RIPVIn (ri_rename g e) y P')) \<and>
      (\<forall>G T H U g s a D v. ri_subst_pair G T H U g s \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> ?RR G T H U g s (RIPVOut a v) (RIPVOut (g a) (ri_subst_expr s id v))) \<and>
      (\<forall>G T H U g s c P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_ncond_wf G c \<longrightarrow> ?RR G T H U g s P P' \<longrightarrow> ?RR G T H U g s (RIPNGuard c P) (RIPNGuard (ri_ncond_rename g c) P')) \<and>
      (\<forall>G T H U g s c P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_vcond_wf T c \<longrightarrow> ?RR G T H U g s P P' \<longrightarrow> ?RR G T H U g s (RIPVGuard c P) (RIPVGuard (ri_vcond_subst s c) P'))"
    apply (intro conjI allI impI)
    apply (rule ri_proc_subst.PSZero; assumption)
    apply (rule ri_proc_subst.PSPar; assumption)
    apply (rule ri_proc_subst.PSRep; assumption)
    apply (rule ri_proc_subst.PSNew; assumption)
    apply (rule ri_proc_subst.PSNIn; assumption)
    apply (rule ri_proc_subst.PSNOut; assumption)
    apply (rule ri_proc_subst.PSVIn; assumption)
    apply (rule ri_proc_subst.PSVOut; assumption)
    apply (rule ri_proc_subst.PSNGuard; assumption)
    apply (rule ri_proc_subst.PSVGuard; assumption)
    done
  show "ri_proc_subst a0 a1 a2 a3 a4 a5 a6 a7"
    by (rule mp, rule spec[OF h, where x="?RR"], rule closed)
qed
lemma dim2_dx_new_proc_subst_least:
  "ri_proc_subst = (\<lambda>a0 a1 a2 a3 a4 a5 a6 a7. \<forall>RR. ((\<forall>G T H U g s. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s RIPZero RIPZero) \<and>
      (\<forall>G T H U g s P P' Q Q'. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s Q Q' \<longrightarrow> RR G T H U g s (RIPPar P Q) (RIPPar P' Q')) \<and>
      (\<forall>G T H U g s P P'. ri_subst_pair G T H U g s \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPRep P) (RIPRep P')) \<and>
      (\<forall>G T H U g s a b K P P'. ri_subst_pair G T H U g s \<longrightarrow> a \<notin> dom G \<longrightarrow> b \<notin> dom H \<longrightarrow> RR (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<longrightarrow> RR G T H U g s (RIPNew a K P) (RIPNew b K P')) \<and>
      (\<forall>G T H U g s a n m K P P'. ri_subst_pair G T H U g s \<longrightarrow> G a = Some RINameKind \<longrightarrow> n \<notin> dom G \<longrightarrow> m \<notin> dom H \<longrightarrow> RR (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<longrightarrow> RR G T H U g s (RIPNIn a n K P) (RIPNIn (g a) m K P')) \<and>
      (\<forall>G T H U g s a n K. ri_subst_pair G T H U g s \<longrightarrow> G a = Some RINameKind \<longrightarrow> G n = Some K \<longrightarrow> RR G T H U g s (RIPNOut a n) (RIPNOut (g a) (g n))) \<and>
      (\<forall>G T H U g s e D x y P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_input_dim G e D \<longrightarrow> x \<notin> dom T \<longrightarrow> y \<notin> dom U \<longrightarrow> RR G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<longrightarrow> RR G T H U g s (RIPVIn e x P) (RIPVIn (ri_rename g e) y P')) \<and>
      (\<forall>G T H U g s a D v. ri_subst_pair G T H U g s \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_adm T v D \<longrightarrow> RR G T H U g s (RIPVOut a v) (RIPVOut (g a) (ri_subst_expr s id v))) \<and>
      (\<forall>G T H U g s c P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_ncond_wf G c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPNGuard c P) (RIPNGuard (ri_ncond_rename g c) P')) \<and>
      (\<forall>G T H U g s c P P'. ri_subst_pair G T H U g s \<longrightarrow> ri_vcond_wf T c \<longrightarrow> RR G T H U g s P P' \<longrightarrow> RR G T H U g s (RIPVGuard c P) (RIPVGuard (ri_vcond_subst s c) P'))) \<longrightarrow> RR a0 a1 a2 a3 a4 a5 a6 a7)"
  by (intro ext, rule dim2_dx_new_proc_subst_least_point)

lemma dim2_dx_proc_subst_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (=) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=))))))))) dim2_dx_proc_subst ri_proc_subst"
  unfolding dim2_dx_old_proc_subst_least dim2_dx_new_proc_subst_least by transfer_prover


end
