theory RI_IF9C_R16_Static
  imports "DIM2_D_group.DIM2_Free_Group" "DIM2_D_group.RI_Process_Typing"
begin

section \<open>Kind representatives and finite partial contexts\<close>

datatype 'd ri_raw_kind = RIRawNameKind | RIRawValueKind "'d ri_raw_dim"

fun ri_raw_kind_eval :: "'d ri_raw_kind \<Rightarrow> 'd dim2_free_grade ri_kind" where
  "ri_raw_kind_eval RIRawNameKind = RINameKind"
| "ri_raw_kind_eval (RIRawValueKind d) = RIValueKind (dim2_to_grade (ri_raw_dim_eval d))"

fun ri_raw_kind_cong :: "'d ri_raw_kind \<Rightarrow> 'd ri_raw_kind \<Rightarrow> bool" where
  "ri_raw_kind_cong RIRawNameKind RIRawNameKind = True"
| "ri_raw_kind_cong (RIRawValueKind d) (RIRawValueKind e) = ri_dim_cong d e"
| "ri_raw_kind_cong _ _ = False"

lemma ri_if8_kind_cong_iff:
  "ri_raw_kind_cong K L \<longleftrightarrow> ri_raw_kind_eval K = ri_raw_kind_eval L"
  by (cases K; cases L; simp add: dim2_raw_new_cong_iff)

lemma ri_if8_kind_eval_surj:
  "surj (ri_raw_kind_eval :: 'd ri_raw_kind \<Rightarrow> 'd dim2_free_grade ri_kind)"
  unfolding surj_def
proof (rule allI)
  fix K :: "'d dim2_free_grade ri_kind"
  show "\<exists>L::'d ri_raw_kind. K = ri_raw_kind_eval L"
  proof (cases K)
    case RINameKind
    show ?thesis unfolding RINameKind by (rule exI[where x=RIRawNameKind]) simp
  next
    case (RIValueKind D)
    have surj: "surj (ri_raw_dim_eval :: 'd ri_raw_dim \<Rightarrow> 'd dim2_old_dim)"
      by (rule ri_raw_dim_eval_surj)
    obtain d :: "'d ri_raw_dim" where d: "dim2_from_grade D = ri_raw_dim_eval d"
      using surj unfolding surj_def by blast
    have eq: "D = dim2_to_grade (ri_raw_dim_eval d)"
      using d dim2_to_from[of D] by metis
    show ?thesis unfolding RIValueKind eq by (rule exI[where x="RIRawValueKind d"]) simp
  qed
qed

text \<open>A finite partial map is represented by a total option-valued
  function. Translation acts on the declared values only. In particular,
  it preserves domains and disjoint extension exactly.\<close>

definition ri_translate_ctx :: "('b \<Rightarrow> 'c) \<Rightarrow> ('a \<Rightarrow> 'b option) \<Rightarrow> ('a \<Rightarrow> 'c option)" where
  "ri_translate_ctx F C = (\<lambda>a. map_option F (C a))"

lemma ri_if8_translate_ctx_at [simp]:
  "ri_translate_ctx F C a = map_option F (C a)"
  unfolding ri_translate_ctx_def by simp

lemma ri_if8_translate_ctx_dom [simp]:
  "dom (ri_translate_ctx F C) = dom C"
  by (rule set_eqI) (simp add: dom_def split: option.splits)

lemma ri_if8_translate_ctx_update:
  "ri_translate_ctx F (C(a := Some K)) = (ri_translate_ctx F C)(a := Some (F K))"
  by (rule ext) (simp add: fun_upd_def)

lemma ri_if8_translate_ctx_decl:
  "ri_translate_ctx F C a = Some L \<longleftrightarrow> (\<exists>K. C a = Some K \<and> F K = L)"
  by (cases "C a") auto

lemma ri_if8_ctx_equiv_iff:
  "ri_translate_ctx F C = ri_translate_ctx F E \<longleftrightarrow>
    (\<forall>a. (C a = None \<and> E a = None) \<or>
       (\<exists>K L. C a = Some K \<and> E a = Some L \<and> F K = F L))"
proof
  assume eq: "ri_translate_ctx F C = ri_translate_ctx F E"
  show "\<forall>a. (C a = None \<and> E a = None) \<or>
       (\<exists>K L. C a = Some K \<and> E a = Some L \<and> F K = F L)"
  proof (rule allI)
    fix a
    have at: "ri_translate_ctx F C a = ri_translate_ctx F E a" using eq by simp
    show "(C a = None \<and> E a = None) \<or>
       (\<exists>K L. C a = Some K \<and> E a = Some L \<and> F K = F L)"
      using at by (cases "C a"; cases "E a"; simp)
  qed
next
  assume at: "\<forall>a. (C a = None \<and> E a = None) \<or>
       (\<exists>K L. C a = Some K \<and> E a = Some L \<and> F K = F L)"
  show "ri_translate_ctx F C = ri_translate_ctx F E"
  proof (rule ext)
    fix a
    show "ri_translate_ctx F C a = ri_translate_ctx F E a"
      using at[rule_format, of a] by auto
  qed
qed

theorem ri_if8_typed_replacement_iff:
  "ri_typed_map (ri_translate_ctx ri_raw_kind_eval C) (ri_translate_ctx ri_raw_kind_eval E) g
    \<longleftrightarrow> finite (dom C) \<and> finite (dom E) \<and>
    (\<forall>a K. C a = Some K \<longrightarrow> (\<exists>L. E (g a) = Some L \<and> ri_raw_kind_cong K L))"
proof
  assume typed: "ri_typed_map (ri_translate_ctx ri_raw_kind_eval C)
    (ri_translate_ctx ri_raw_kind_eval E) g"
  have facts: "finite (dom C) \<and> finite (dom E) \<and>
    (\<forall>a K. ri_translate_ctx ri_raw_kind_eval C a = Some K \<longrightarrow>
      ri_translate_ctx ri_raw_kind_eval E (g a) = Some K)"
    using typed unfolding ri_typed_map_def ri_if8_translate_ctx_dom .
  have fc: "finite (dom C)" by (rule facts[THEN conjunct1])
  have fe: "finite (dom E)" by (rule facts[THEN conjunct2, THEN conjunct1])
  have preserve: "\<forall>a K. C a = Some K \<longrightarrow>
    (\<exists>L. E (g a) = Some L \<and> ri_raw_kind_cong K L)"
  proof (intro allI impI)
    fix a K
    assume raw: "C a = Some K"
    have src: "ri_translate_ctx ri_raw_kind_eval C a = Some (ri_raw_kind_eval K)"
      by (simp add: raw)
    have dst: "ri_translate_ctx ri_raw_kind_eval E (g a) = Some (ri_raw_kind_eval K)"
      by (rule ri_typed_map_kind[OF typed src])
    obtain L where e: "E (g a) = Some L" and eq: "ri_raw_kind_eval L = ri_raw_kind_eval K"
      using dst[THEN ri_if8_translate_ctx_decl[THEN iffD1]] by blast
    have cong: "ri_raw_kind_cong K L"
      by (rule ri_if8_kind_cong_iff[THEN iffD2], rule sym[OF eq])
    show "\<exists>L. E (g a) = Some L \<and> ri_raw_kind_cong K L"
      by (rule exI[where x=L], rule conjI[OF e cong])
  qed
  show "finite (dom C) \<and> finite (dom E) \<and>
    (\<forall>a K. C a = Some K \<longrightarrow> (\<exists>L. E (g a) = Some L \<and> ri_raw_kind_cong K L))"
    by (rule conjI[OF fc conjI[OF fe preserve]])
next
  assume raw: "finite (dom C) \<and> finite (dom E) \<and>
    (\<forall>a K. C a = Some K \<longrightarrow> (\<exists>L. E (g a) = Some L \<and> ri_raw_kind_cong K L))"
  have fc: "finite (dom C)" by (rule raw[THEN conjunct1])
  have fe: "finite (dom E)" by (rule raw[THEN conjunct2, THEN conjunct1])
  have preserve: "\<forall>a M. ri_translate_ctx ri_raw_kind_eval C a = Some M \<longrightarrow>
    ri_translate_ctx ri_raw_kind_eval E (g a) = Some M"
  proof (intro allI impI)
    fix a M
    assume src: "ri_translate_ctx ri_raw_kind_eval C a = Some M"
    obtain K where c: "C a = Some K" and km: "ri_raw_kind_eval K = M"
      using src[THEN ri_if8_translate_ctx_decl[THEN iffD1]] by blast
    obtain L where e: "E (g a) = Some L" and cong: "ri_raw_kind_cong K L"
      using raw c by blast
    have kl: "ri_raw_kind_eval K = ri_raw_kind_eval L"
      by (rule ri_if8_kind_cong_iff[THEN iffD1, OF cong])
    have lm: "ri_raw_kind_eval L = M" by (rule trans[OF sym[OF kl] km])
    show "ri_translate_ctx ri_raw_kind_eval E (g a) = Some M"
      by (simp add: e lm)
  qed
  show "ri_typed_map (ri_translate_ctx ri_raw_kind_eval C) (ri_translate_ctx ri_raw_kind_eval E) g"
    unfolding ri_typed_map_def ri_if8_translate_ctx_dom
    by (rule conjI[OF fc conjI[OF fe preserve]])
qed

text \<open>The paper's conversion rules are equality transport on the
  existing semantic judgements; these are not extra operational rules.\<close>

lemma ri_if8_input_dimension_conversion:
  assumes "ri_dim_cong d e" and "ri_input_dim G i (dim2_to_grade (ri_raw_dim_eval d))"
  shows "ri_input_dim G i (dim2_to_grade (ri_raw_dim_eval e))"
  using assms(2) ri_raw_dim_eval_sound[OF assms(1)] by simp

lemma ri_if8_value_dimension_conversion:
  assumes "ri_dim_cong d e" and "ri_value_adm T v (dim2_to_grade (ri_raw_dim_eval d))"
  shows "ri_value_adm T v (dim2_to_grade (ri_raw_dim_eval e))"
  using assms(2) ri_raw_dim_eval_sound[OF assms(1)] by simp

thm_oracles ri_if8_restricted_dimension_range
thm_oracles ri_if8_typed_replacement_iff


text \<open>The full trivial grade type is not a quotient of observations in
  a larger calculus. The constant map to it preserves the group operations
  but need not reflect kind equality.\<close>
fun ri_if9c_r16_collapse_kind :: "'g ri_kind \<Rightarrow> dim2_empty_grade ri_kind" where
  "ri_if9c_r16_collapse_kind RINameKind = RINameKind"
| "ri_if9c_r16_collapse_kind (RIValueKind D) = RIValueKind ri_dim_one"

lemma ri_if9c_r16_collapse_not_reflecting:
  "RIValueKind (dim2_to_grade (dim2_old_dim_base b)) \<noteq>
     RIValueKind (dim2_to_grade dim2_old_dim_one) \<and>
   ri_if9c_r16_collapse_kind (RIValueKind (dim2_to_grade (dim2_old_dim_base b))) =
   ri_if9c_r16_collapse_kind (RIValueKind (dim2_to_grade dim2_old_dim_one))"
proof -
  have ne: "dim2_old_dim_base b \<noteq> dim2_old_dim_one"
  proof
    assume eq: "dim2_old_dim_base b = dim2_old_dim_one"
    have "dim2_old_exponents (dim2_old_dim_base b) b = dim2_old_exponents dim2_old_dim_one b"
      by (simp only: eq)
    then show False by simp
  qed
  have ne': "dim2_to_grade (dim2_old_dim_base b) \<noteq> dim2_to_grade dim2_old_dim_one"
    using ne by (metis dim2_from_to)
  show ?thesis using ne' by simp
qed

lemmas ri_if9c_r16_dimension_representation = ri_raw_dim_cong_iff
  ri_dim_class_eval_bij dim2_to_grade_bij dim2_raw_new_cong_iff
  dim2_restricted_raw_range dim2_restricted_grade_bij dim2_empty_carrier_iso
  dim2_free_extension_unique_on

end
