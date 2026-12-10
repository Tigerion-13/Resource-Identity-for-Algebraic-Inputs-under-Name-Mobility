theory DIM2_Free_Group
  imports DIM2_Restricted_Vectors DIM2_Grade_Instances
begin

section \<open>Universal property of the original vector group\<close>

fun dim2_group_eval :: "('b \<Rightarrow> 'g::ab_group_add) \<Rightarrow> 'b ri_raw_dim \<Rightarrow> 'g" where
  "dim2_group_eval f RIDimOne = 0"
| "dim2_group_eval f (RIDimBase b) = f b"
| "dim2_group_eval f (RIDimMul s t) = dim2_group_eval f s + dim2_group_eval f t"
| "dim2_group_eval f (RIDimInv t) = - dim2_group_eval f t"

lemma dim2_group_eval_sound:
  assumes "ri_dim_cong s t"
  shows "dim2_group_eval f s = dim2_group_eval f t"
  using assms by (induction rule: ri_dim_cong.induct) (auto simp: algebra_simps)

definition dim2_extend :: "('b \<Rightarrow> 'g::ab_group_add) \<Rightarrow> 'b dim2_old_dim \<Rightarrow> 'g" where
  "dim2_extend f D = dim2_group_eval f (SOME t. ri_raw_dim_eval t = D)"

lemma dim2_extend_eval [simp]:
  "dim2_extend f (ri_raw_dim_eval t) = dim2_group_eval f t"
proof -
  have eq: "ri_raw_dim_eval (SOME s. ri_raw_dim_eval s = ri_raw_dim_eval t) = ri_raw_dim_eval t"
    by (rule someI[where x=t]) (rule refl)
  have cong: "ri_dim_cong (SOME s. ri_raw_dim_eval s = ri_raw_dim_eval t) t"
    by (rule ri_raw_dim_cong_iff[THEN iffD2, OF eq])
  show ?thesis unfolding dim2_extend_def by (rule dim2_group_eval_sound[OF cong])
qed

lemma dim2_extend_zero [simp]: "dim2_extend f 0 = 0"
  using dim2_extend_eval[of f RIDimOne]
  by (simp only: ri_raw_dim_eval.simps dim2_group_eval.simps zero_dim2_old_dim_def)
lemma dim2_extend_base [simp]: "dim2_extend f (dim2_old_dim_base b) = f b"
  using dim2_extend_eval[of f "RIDimBase b"]
  by (simp only: ri_raw_dim_eval.simps dim2_group_eval.simps)
lemma dim2_extend_add [simp]: "dim2_extend f (D + E) = dim2_extend f D + dim2_extend f E"
proof -
  obtain s where s: "D = ri_raw_dim_eval s" using ri_raw_dim_eval_surj unfolding surj_def by blast
  obtain t where t: "E = ri_raw_dim_eval t" using ri_raw_dim_eval_surj unfolding surj_def by blast
  have eq: "D + E = ri_raw_dim_eval (RIDimMul s t)"
    by (simp add: s t plus_dim2_old_dim_def)
  have "dim2_extend f (D + E) = dim2_group_eval f (RIDimMul s t)"
    by (simp only: eq dim2_extend_eval)
  also have "... = dim2_extend f D + dim2_extend f E"
    by (simp only: s t dim2_extend_eval dim2_group_eval.simps)
  finally show ?thesis .
qed
lemma dim2_extend_neg [simp]: "dim2_extend f (- D) = - dim2_extend f D"
proof -
  obtain t where t: "D = ri_raw_dim_eval t" using ri_raw_dim_eval_surj unfolding surj_def by blast
  have eq: "- D = ri_raw_dim_eval (RIDimInv t)"
    by (simp add: t uminus_dim2_old_dim_def)
  have "dim2_extend f (- D) = dim2_group_eval f (RIDimInv t)"
    by (simp only: eq dim2_extend_eval)
  also have "... = - dim2_extend f D"
    by (simp only: t dim2_extend_eval dim2_group_eval.simps)
  finally show ?thesis .
qed

definition dim2_old_carrier :: "'b set \<Rightarrow> 'b dim2_old_dim set" where
  "dim2_old_carrier B = {D. \<forall>b. b \<notin> B \<longrightarrow> dim2_old_exponents D b = 0}"

lemma dim2_old_carrier_range:
  "ri_raw_dim_eval ` {t. ri_raw_dim_bases t \<subseteq> B} = dim2_old_carrier B"
  unfolding dim2_old_carrier_def by (rule ri_if8_restricted_dimension_range)
lemma dim2_old_carrier_zero [simp]: "0 \<in> dim2_old_carrier B"
  by (simp add: dim2_old_carrier_def zero_dim2_old_dim_def)
lemma dim2_old_carrier_base [simp]: "b \<in> B \<Longrightarrow> dim2_old_dim_base b \<in> dim2_old_carrier B"
  by (auto simp: dim2_old_carrier_def)
lemma dim2_old_carrier_add:
  "D \<in> dim2_old_carrier B \<Longrightarrow> E \<in> dim2_old_carrier B \<Longrightarrow> D + E \<in> dim2_old_carrier B"
  by (auto simp: dim2_old_carrier_def plus_dim2_old_dim_def)
lemma dim2_old_carrier_neg:
  "D \<in> dim2_old_carrier B \<Longrightarrow> - D \<in> dim2_old_carrier B"
  by (auto simp: dim2_old_carrier_def uminus_dim2_old_dim_def)
lemma dim2_old_carrier_empty: "dim2_old_carrier {} = {0}"
proof (rule set_eqI)
  fix D
  show "(D \<in> dim2_old_carrier {}) = (D \<in> {0})"
  proof
    assume h: "D \<in> dim2_old_carrier {}"
    have "D = 0" by (rule dim2_old_dim_ext) (use h in \<open>simp add: dim2_old_carrier_def zero_dim2_old_dim_def\<close>)
    then show "D \<in> {0}" by simp
  next
    assume "D \<in> {0}"
    then show "D \<in> dim2_old_carrier {}" by simp
  qed
qed

text \<open>Uniqueness is on the restricted carrier, not on arbitrary extensions
  of a function outside that carrier. The generator set can be empty.\<close>
theorem dim2_free_extension_unique_on:
  fixes h :: "'b dim2_old_dim \<Rightarrow> 'g::ab_group_add"
  assumes z: "h 0 = 0"
    and b: "\<And>a. a \<in> B \<Longrightarrow> h (dim2_old_dim_base a) = f a"
    and m: "\<And>D E. D \<in> dim2_old_carrier B \<Longrightarrow> E \<in> dim2_old_carrier B \<Longrightarrow> h (D + E) = h D + h E"
    and n: "\<And>D. D \<in> dim2_old_carrier B \<Longrightarrow> h (- D) = - h D"
    and d: "D \<in> dim2_old_carrier B"
  shows "h D = dim2_extend f D"
proof -
  have eval: "ri_raw_dim_bases t \<subseteq> B \<Longrightarrow> h (ri_raw_dim_eval t) = dim2_group_eval f t" for t
  proof (induction t)
    case RIDimOne
    show ?case using z by (simp add: zero_dim2_old_dim_def)
  next
    case (RIDimBase a)
    then show ?case by (auto intro: b)
  next
    case (RIDimMul s t)
    have sb: "ri_raw_dim_bases s \<subseteq> B" and tb: "ri_raw_dim_bases t \<subseteq> B" using RIDimMul.prems by auto
    have sc: "ri_raw_dim_eval s \<in> dim2_old_carrier B" and tc: "ri_raw_dim_eval t \<in> dim2_old_carrier B"
      using sb tb dim2_old_carrier_range[of B] by auto
    show ?case using m[OF sc tc] RIDimMul.IH(1)[OF sb] RIDimMul.IH(2)[OF tb]
      by (simp add: plus_dim2_old_dim_def)
  next
    case (RIDimInv t)
    have tb: "ri_raw_dim_bases t \<subseteq> B" using RIDimInv.prems by simp
    have tc: "ri_raw_dim_eval t \<in> dim2_old_carrier B" using tb dim2_old_carrier_range[of B] by auto
    show ?case using n[OF tc] RIDimInv.IH[OF tb] by (simp add: uminus_dim2_old_dim_def)
  qed
  obtain t where tb: "ri_raw_dim_bases t \<subseteq> B" and td: "D = ri_raw_dim_eval t"
    using d dim2_old_carrier_range[of B] by blast
  show ?thesis using eval[OF tb] by (simp add: td)
qed

section \<open>Bijective adapter into the actual abstract RI dimension type\<close>

type_synonym 'b dim2_free_grade = "'b dim2_old_dim dim2_pure"

definition dim2_to_grade :: "'b dim2_old_dim \<Rightarrow> 'b dim2_free_grade ri_dim" where
  "dim2_to_grade D = RI_Grade (DIM2_PureDim D)"
definition dim2_from_grade :: "'b dim2_free_grade ri_dim \<Rightarrow> 'b dim2_old_dim" where
  "dim2_from_grade D = dim2_unpure (ri_grade D)"

lemma dim2_from_to [simp]: "dim2_from_grade (dim2_to_grade D) = D"
  by (simp add: dim2_from_grade_def dim2_to_grade_def DIM2_PureDim_inverse)
lemma dim2_to_from [simp]: "dim2_to_grade (dim2_from_grade D) = D"
  by (simp add: dim2_from_grade_def dim2_to_grade_def dim2_unpure_inverse)
lemma dim2_to_grade_inj: "inj dim2_to_grade"
  by (rule injI) (metis dim2_from_to)
lemma dim2_to_grade_bij: "bij dim2_to_grade"
  by (rule bijI[OF dim2_to_grade_inj]) (metis surjI dim2_to_from)

lemma dim2_from_grade_zero [simp]: "dim2_from_grade (ri_dim_one :: 'b dim2_free_grade ri_dim) = 0"
  by (simp add: dim2_from_grade_def zero_dim2_pure.rep_eq)
lemma dim2_from_grade_add [simp]: "dim2_from_grade (ri_dim_mul D E) = dim2_from_grade D + dim2_from_grade E"
  by (simp add: dim2_from_grade_def plus_dim2_pure.rep_eq)
lemma dim2_from_grade_neg [simp]: "dim2_from_grade (ri_dim_inv D) = - dim2_from_grade D"
  by (simp add: dim2_from_grade_def uminus_dim2_pure.rep_eq)
lemma dim2_to_grade_one [simp]: "dim2_to_grade (dim2_old_dim_one :: 'b dim2_old_dim) = ri_dim_one"
  by (metis dim2_from_grade_zero dim2_to_from zero_dim2_old_dim_def)
lemma dim2_to_grade_mul [simp]: "dim2_to_grade (dim2_old_dim_mul D E) = ri_dim_mul (dim2_to_grade D) (dim2_to_grade E)"
  by (metis dim2_from_grade_add dim2_from_to dim2_to_from plus_dim2_old_dim_def)
lemma dim2_to_grade_inv [simp]: "dim2_to_grade (dim2_old_dim_inv D) = ri_dim_inv (dim2_to_grade D)"
  by (metis dim2_from_grade_neg dim2_from_to dim2_to_from uminus_dim2_old_dim_def)

lemma dim2_free_generator_inj:
  "inj (\<lambda>b. dim2_to_grade (dim2_old_dim_base b))"
  by (rule injI) (metis dim2_from_to dim2_old_dim_base_inj)

lemma dim2_raw_new_cong_iff:
  "ri_dim_cong s t \<longleftrightarrow> dim2_to_grade (ri_raw_dim_eval s) = dim2_to_grade (ri_raw_dim_eval t)"
  by (metis ri_raw_dim_cong_iff dim2_from_to)

definition dim2_grade_carrier :: "'b set \<Rightarrow> 'b dim2_free_grade ri_dim set" where
  "dim2_grade_carrier B = dim2_to_grade ` dim2_old_carrier B"
lemma dim2_grade_carrier_empty: "dim2_grade_carrier {} = {ri_dim_one}"
  by (simp add: dim2_grade_carrier_def dim2_old_carrier_empty zero_dim2_old_dim_def)
lemma dim2_grade_carrier_full: "dim2_grade_carrier UNIV = UNIV"
proof -
  have carrier: "dim2_old_carrier (UNIV :: 'b set) = UNIV"
    by (simp add: dim2_old_carrier_def)
  have onto: "surj (dim2_to_grade :: 'b dim2_old_dim \<Rightarrow> 'b dim2_free_grade ri_dim)"
    using dim2_to_grade_bij unfolding bij_def by blast
  show ?thesis unfolding dim2_grade_carrier_def carrier using onto by simp
qed
lemma dim2_restricted_grade_bij:
  "bij_betw dim2_to_grade (dim2_old_carrier B) (dim2_grade_carrier B)"
  unfolding dim2_grade_carrier_def bij_betw_def
proof (rule conjI)
  show "inj_on dim2_to_grade (dim2_old_carrier B)"
    by (rule inj_onI) (metis dim2_from_to)
  show "dim2_to_grade ` dim2_old_carrier B = dim2_to_grade ` dim2_old_carrier B"
    by (rule refl)
qed
lemma dim2_restricted_raw_range:
  "(dim2_to_grade \<circ> ri_raw_dim_eval) ` {t. ri_raw_dim_bases t \<subseteq> B} = dim2_grade_carrier B"
  unfolding dim2_grade_carrier_def dim2_old_carrier_range[symmetric]
  by (simp add: image_image comp_def)

lemma dim2_grade_carrier_one [simp]: "ri_dim_one \<in> dim2_grade_carrier B"
  unfolding dim2_grade_carrier_def using dim2_old_carrier_zero[of B] by (metis imageI zero_dim2_old_dim_def dim2_to_grade_one)
lemma dim2_grade_carrier_mul:
  assumes d: "D \<in> dim2_grade_carrier B"
    and e: "E \<in> dim2_grade_carrier B"
  shows "ri_dim_mul D E \<in> dim2_grade_carrier B"
proof -
  obtain x where x: "x \<in> dim2_old_carrier B"
    and dx: "D = dim2_to_grade x"
    using d unfolding dim2_grade_carrier_def by blast
  obtain y where y: "y \<in> dim2_old_carrier B"
    and ey: "E = dim2_to_grade y"
    using e unfolding dim2_grade_carrier_def by blast
  have xy: "x + y \<in> dim2_old_carrier B"
    by (rule dim2_old_carrier_add[OF x y])
  have eq: "ri_dim_mul D E = dim2_to_grade (x + y)"
    by (simp only: dx ey plus_dim2_old_dim_def
        dim2_to_grade_mul)
  show ?thesis
    unfolding eq dim2_grade_carrier_def
    by (rule imageI[OF xy])
qed

lemma dim2_grade_carrier_inv:
  assumes d: "D \<in> dim2_grade_carrier B"
  shows "ri_dim_inv D \<in> dim2_grade_carrier B"
proof -
  obtain x where x: "x \<in> dim2_old_carrier B"
    and dx: "D = dim2_to_grade x"
    using d unfolding dim2_grade_carrier_def by blast
  have nx: "- x \<in> dim2_old_carrier B"
    by (rule dim2_old_carrier_neg[OF x])
  have eq: "ri_dim_inv D = dim2_to_grade (- x)"
    by (simp only: dx uminus_dim2_old_dim_def
        dim2_to_grade_inv)
  show ?thesis
    unfolding eq dim2_grade_carrier_def
    by (rule imageI[OF nx])
qed

lemma dim2_empty_carrier_iso:
  "bij_betw (\<lambda>D::'b dim2_free_grade ri_dim. ri_dim_one :: dim2_empty_grade ri_dim)
    (dim2_grade_carrier {}) UNIV"
  unfolding dim2_grade_carrier_empty bij_betw_def inj_on_def
  using dim2_empty_dim_all by auto

end
