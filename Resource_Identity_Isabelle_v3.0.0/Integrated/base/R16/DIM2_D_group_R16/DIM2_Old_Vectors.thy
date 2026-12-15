theory DIM2_Old_Vectors
  imports RI_Atoms
begin

text \<open>FV157 A.1: dimensions are finite integer exponent vectors.
  The base type is arbitrary. This is a semantic representation, not a raw
  dimension syntax. The free-group universal property is a separate task.\<close>

typedef 'd dim2_old_dim = "{f :: 'd \<Rightarrow> int. finite {a. f a \<noteq> 0}}"
  morphisms dim2_old_exponents DIM2_Old_Dim
proof
  show "(\<lambda>a. 0) \<in> {f :: 'd \<Rightarrow> int. finite {a. f a \<noteq> 0}}" by simp
qed

lemma dim2_old_exponents_finite: "finite {a. dim2_old_exponents D a \<noteq> 0}"
  using dim2_old_exponents[of D] by simp

lemma dim2_old_dim_ext:
  assumes "\<And>a. dim2_old_exponents D a = dim2_old_exponents E a"
  shows "D = E"
proof -
  have "dim2_old_exponents D = dim2_old_exponents E" by (rule ext, rule assms)
  then show ?thesis by (simp only: dim2_old_exponents_inject)
qed

definition dim2_old_dim_one :: "'d dim2_old_dim" where
  "dim2_old_dim_one = DIM2_Old_Dim (\<lambda>a. 0)"

definition dim2_old_dim_base :: "'d \<Rightarrow> 'd dim2_old_dim" where
  "dim2_old_dim_base b = DIM2_Old_Dim (\<lambda>a. if a = b then 1 else 0)"

definition dim2_old_dim_mul :: "'d dim2_old_dim \<Rightarrow> 'd dim2_old_dim \<Rightarrow> 'd dim2_old_dim" where
  "dim2_old_dim_mul D E = DIM2_Old_Dim (\<lambda>a. dim2_old_exponents D a + dim2_old_exponents E a)"

definition dim2_old_dim_inv :: "'d dim2_old_dim \<Rightarrow> 'd dim2_old_dim" where
  "dim2_old_dim_inv D = DIM2_Old_Dim (\<lambda>a. - dim2_old_exponents D a)"

lemma dim2_old_exponents_one [simp]: "dim2_old_exponents dim2_old_dim_one a = 0"
  unfolding dim2_old_dim_one_def by (subst DIM2_Old_Dim_inverse) simp_all

lemma dim2_old_exponents_base [simp]:
  "dim2_old_exponents (dim2_old_dim_base b) a = (if a = b then 1 else 0)"
  unfolding dim2_old_dim_base_def by (subst DIM2_Old_Dim_inverse) simp_all

lemma dim2_old_exponents_mul [simp]:
  "dim2_old_exponents (dim2_old_dim_mul D E) a = dim2_old_exponents D a + dim2_old_exponents E a"
proof -
  have sub: "{b. dim2_old_exponents D b + dim2_old_exponents E b \<noteq> 0} \<subseteq>
      {b. dim2_old_exponents D b \<noteq> 0} \<union> {b. dim2_old_exponents E b \<noteq> 0}"
    by auto
  have fin: "finite ({b. dim2_old_exponents D b \<noteq> 0} \<union> {b. dim2_old_exponents E b \<noteq> 0})"
    by (simp add: dim2_old_exponents_finite)
  have "finite {b. dim2_old_exponents D b + dim2_old_exponents E b \<noteq> 0}"
    by (rule finite_subset[OF sub fin])
  then show ?thesis unfolding dim2_old_dim_mul_def by (subst DIM2_Old_Dim_inverse) simp_all
qed

lemma dim2_old_exponents_inv [simp]:
  "dim2_old_exponents (dim2_old_dim_inv D) a = - dim2_old_exponents D a"
  unfolding dim2_old_dim_inv_def by (subst DIM2_Old_Dim_inverse) (simp_all add: dim2_old_exponents_finite)

lemma dim2_old_dim_mul_assoc: "dim2_old_dim_mul (dim2_old_dim_mul D E) F = dim2_old_dim_mul D (dim2_old_dim_mul E F)"
  by (rule dim2_old_dim_ext) (simp add: add.assoc)
lemma dim2_old_dim_mul_comm: "dim2_old_dim_mul D E = dim2_old_dim_mul E D"
  by (rule dim2_old_dim_ext) (simp add: add.commute)
lemma dim2_old_dim_mul_one [simp]: "dim2_old_dim_mul D dim2_old_dim_one = D"
  by (rule dim2_old_dim_ext) simp
lemma dim2_old_dim_one_mul [simp]: "dim2_old_dim_mul dim2_old_dim_one D = D"
  by (rule dim2_old_dim_ext) simp
lemma dim2_old_dim_mul_inv [simp]: "dim2_old_dim_mul D (dim2_old_dim_inv D) = dim2_old_dim_one"
  by (rule dim2_old_dim_ext) simp
lemma dim2_old_dim_inv_mul [simp]: "dim2_old_dim_mul (dim2_old_dim_inv D) D = dim2_old_dim_one"
  by (rule dim2_old_dim_ext) simp
lemma dim2_old_dim_inv_inv [simp]: "dim2_old_dim_inv (dim2_old_dim_inv D) = D"
  by (rule dim2_old_dim_ext) simp
lemma dim2_old_dim_base_inj:
  assumes eq: "dim2_old_dim_base a = dim2_old_dim_base b"
  shows "a = b"
proof (rule ccontr)
  assume ne: "a \<noteq> b"
  have "dim2_old_exponents (dim2_old_dim_base a) a = dim2_old_exponents (dim2_old_dim_base b) a" by (simp only: eq)
  then show False using ne by simp
qed


text \<open>Original exponent-vector carrier, with the old operations now
  supplying the additive group instance. The new calculus never imports
  this theory as a prerequisite of its generic proofs.\<close>
instantiation dim2_old_dim :: (type) ab_group_add
begin
definition zero_dim2_old_dim :: "'b dim2_old_dim" where
  "zero_dim2_old_dim = dim2_old_dim_one"
definition plus_dim2_old_dim :: "'b dim2_old_dim \<Rightarrow> 'b dim2_old_dim \<Rightarrow> 'b dim2_old_dim" where
  "plus_dim2_old_dim x y = dim2_old_dim_mul x y"
definition uminus_dim2_old_dim :: "'b dim2_old_dim \<Rightarrow> 'b dim2_old_dim" where
  "uminus_dim2_old_dim x = dim2_old_dim_inv x"
definition minus_dim2_old_dim :: "'b dim2_old_dim \<Rightarrow> 'b dim2_old_dim \<Rightarrow> 'b dim2_old_dim" where
  "minus_dim2_old_dim x y = dim2_old_dim_mul x (dim2_old_dim_inv y)"
instance
proof standard
  fix a b c :: "'b dim2_old_dim"
  show "(a + b) + c = a + (b + c)"
    unfolding plus_dim2_old_dim_def by (rule dim2_old_dim_mul_assoc)
  show "a + b = b + a"
    unfolding plus_dim2_old_dim_def by (rule dim2_old_dim_mul_comm)
  show "0 + a = a"
    unfolding zero_dim2_old_dim_def plus_dim2_old_dim_def by (rule dim2_old_dim_one_mul)
  show "- a + a = 0"
    unfolding zero_dim2_old_dim_def plus_dim2_old_dim_def uminus_dim2_old_dim_def
    by (rule dim2_old_dim_inv_mul)
  show "a - b = a + - b"
    unfolding minus_dim2_old_dim_def plus_dim2_old_dim_def uminus_dim2_old_dim_def ..
qed
end

end
