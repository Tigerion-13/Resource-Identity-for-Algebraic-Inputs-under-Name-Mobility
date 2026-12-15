theory DIM2_Restricted_Vectors
  imports RI_Dimension_Correspondence
begin

section \<open>Restricted sets of dimension generators\<close>

text \<open>The paper permits an arbitrary set of base dimensions, including
  the empty set. The HOL type itself is nonempty. A set B within that type
  therefore specifies the generators, and the corresponding semantic
  dimensions have all nonzero exponents in B. This restriction does not
  modify the existing dimension type.\<close>

lemma ri_if8_word_bases:
  "ri_raw_dim_bases (ri_word_raw xs) = fst ` set xs"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  show ?case using Cons.IH by (simp add: ri_dim_letter_def split: if_splits)
qed

lemma ri_if8_power_bases:
  "ri_raw_dim_bases (ri_raw_dim_power b z) \<subseteq> {b}"
proof -
  have aux: "fst ` set (replicate n (b,s)) \<subseteq> {b}" for n s
    by (induction n) auto
  show ?thesis unfolding ri_raw_dim_power_def ri_if8_word_bases by (rule aux)
qed

lemma ri_if8_finite_expression_bases:
  fixes f :: "'d \<Rightarrow> int"
  assumes "finite S"
  shows "\<exists>t. ri_raw_dim_bases t \<subseteq> S \<and>
    (\<forall>b. dim2_old_exponents (ri_raw_dim_eval t) b = (if b \<in> S then f b else 0))"
  using assms
proof (induction S rule: finite_induct)
  case empty
  show ?case by (rule exI[where x=RIDimOne]) simp
next
  case (insert a S)
  obtain t where base: "ri_raw_dim_bases t \<subseteq> S" and
    exps: "\<forall>b. dim2_old_exponents (ri_raw_dim_eval t) b = (if b \<in> S then f b else 0)"
    using insert.IH by blast
  show ?case
  proof (rule exI[where x="RIDimMul (ri_raw_dim_power a (f a)) t"], rule conjI)
    show "ri_raw_dim_bases (RIDimMul (ri_raw_dim_power a (f a)) t) \<subseteq> insert a S"
      using base ri_if8_power_bases[of a "f a"] by auto
  next
    show "\<forall>b. dim2_old_exponents (ri_raw_dim_eval (RIDimMul (ri_raw_dim_power a (f a)) t)) b =
      (if b \<in> insert a S then f b else 0)"
    proof (rule allI)
      fix b
      show "dim2_old_exponents (ri_raw_dim_eval (RIDimMul (ri_raw_dim_power a (f a)) t)) b =
        (if b \<in> insert a S then f b else 0)"
        using exps[rule_format, of b] insert.hyps by (cases "a=b") auto
    qed
  qed
qed

theorem ri_if8_restricted_dimension_range:
  "ri_raw_dim_eval ` {t. ri_raw_dim_bases t \<subseteq> B} =
    {D. \<forall>b. b \<notin> B \<longrightarrow> dim2_old_exponents D b = 0}"
proof (rule equalityI)
  show "ri_raw_dim_eval ` {t. ri_raw_dim_bases t \<subseteq> B} \<subseteq>
    {D. \<forall>b. b \<notin> B \<longrightarrow> dim2_old_exponents D b = 0}"
  proof (rule subsetI)
    fix D
    assume "D \<in> ri_raw_dim_eval ` {t. ri_raw_dim_bases t \<subseteq> B}"
    then obtain t where bases: "ri_raw_dim_bases t \<subseteq> B" and D: "D = ri_raw_dim_eval t" by blast
    show "D \<in> {D. \<forall>b. b \<notin> B \<longrightarrow> dim2_old_exponents D b = 0}"
      using bases unfolding D by (auto intro: ri_raw_dim_exponents_outside)
  qed
next
  show "{D. \<forall>b. b \<notin> B \<longrightarrow> dim2_old_exponents D b = 0} \<subseteq>
    ri_raw_dim_eval ` {t. ri_raw_dim_bases t \<subseteq> B}"
  proof (rule subsetI)
    fix D
    assume support: "D \<in> {D. \<forall>b. b \<notin> B \<longrightarrow> dim2_old_exponents D b = 0}"
    let ?S = "{a. dim2_old_exponents D a \<noteq> 0}"
    have sub: "?S \<subseteq> B" using support by auto
    have fin: "finite ?S" by (rule dim2_old_exponents_finite)
    obtain t where bases: "ri_raw_dim_bases t \<subseteq> ?S" and
      exps: "\<forall>b. dim2_old_exponents (ri_raw_dim_eval t) b = (if b \<in> ?S then dim2_old_exponents D b else 0)"
      using ri_if8_finite_expression_bases[OF fin, of "dim2_old_exponents D"] by blast
    have ev: "ri_raw_dim_eval t = D"
    proof (rule dim2_old_dim_ext)
      fix b
      show "dim2_old_exponents (ri_raw_dim_eval t) b = dim2_old_exponents D b"
        using exps[rule_format, of b] by (cases "dim2_old_exponents D b = 0") simp_all
    qed
    have "t \<in> {t. ri_raw_dim_bases t \<subseteq> B}" using bases sub by auto
    then have "ri_raw_dim_eval t \<in> ri_raw_dim_eval ` {t. ri_raw_dim_bases t \<subseteq> B}" by (rule imageI)
    then show "D \<in> ri_raw_dim_eval ` {t. ri_raw_dim_bases t \<subseteq> B}" by (simp only: ev)
  qed
qed

end
