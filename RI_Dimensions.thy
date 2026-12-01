theory RI_Dimensions
  imports RI_Atoms
begin

text \<open>FV157 A.1: dimensions are finite integer exponent vectors.
  The base type is arbitrary. This is a semantic representation, not a raw
  dimension syntax. The free-group universal property is a separate task.\<close>

typedef 'd ri_dim = "{f :: 'd \<Rightarrow> int. finite {a. f a \<noteq> 0}}"
  morphisms ri_exponents RI_Dim
proof
  show "(\<lambda>a. 0) \<in> {f :: 'd \<Rightarrow> int. finite {a. f a \<noteq> 0}}" by simp
qed

lemma ri_exponents_finite: "finite {a. ri_exponents D a \<noteq> 0}"
  using ri_exponents[of D] by simp

lemma ri_dim_ext:
  assumes "\<And>a. ri_exponents D a = ri_exponents E a"
  shows "D = E"
proof -
  have "ri_exponents D = ri_exponents E" by (rule ext, rule assms)
  then show ?thesis by (simp only: ri_exponents_inject)
qed

definition ri_dim_one :: "'d ri_dim" where
  "ri_dim_one = RI_Dim (\<lambda>a. 0)"

definition ri_dim_base :: "'d \<Rightarrow> 'd ri_dim" where
  "ri_dim_base b = RI_Dim (\<lambda>a. if a = b then 1 else 0)"

definition ri_dim_mul :: "'d ri_dim \<Rightarrow> 'd ri_dim \<Rightarrow> 'd ri_dim" where
  "ri_dim_mul D E = RI_Dim (\<lambda>a. ri_exponents D a + ri_exponents E a)"

definition ri_dim_inv :: "'d ri_dim \<Rightarrow> 'd ri_dim" where
  "ri_dim_inv D = RI_Dim (\<lambda>a. - ri_exponents D a)"

lemma ri_exponents_one [simp]: "ri_exponents ri_dim_one a = 0"
  unfolding ri_dim_one_def by (subst RI_Dim_inverse) simp_all

lemma ri_exponents_base [simp]:
  "ri_exponents (ri_dim_base b) a = (if a = b then 1 else 0)"
  unfolding ri_dim_base_def by (subst RI_Dim_inverse) simp_all

lemma ri_exponents_mul [simp]:
  "ri_exponents (ri_dim_mul D E) a = ri_exponents D a + ri_exponents E a"
proof -
  have sub: "{b. ri_exponents D b + ri_exponents E b \<noteq> 0} \<subseteq>
      {b. ri_exponents D b \<noteq> 0} \<union> {b. ri_exponents E b \<noteq> 0}"
    by auto
  have fin: "finite ({b. ri_exponents D b \<noteq> 0} \<union> {b. ri_exponents E b \<noteq> 0})"
    by (simp add: ri_exponents_finite)
  have "finite {b. ri_exponents D b + ri_exponents E b \<noteq> 0}"
    by (rule finite_subset[OF sub fin])
  then show ?thesis unfolding ri_dim_mul_def by (subst RI_Dim_inverse) simp_all
qed

lemma ri_exponents_inv [simp]:
  "ri_exponents (ri_dim_inv D) a = - ri_exponents D a"
  unfolding ri_dim_inv_def by (subst RI_Dim_inverse) (simp_all add: ri_exponents_finite)

lemma ri_dim_mul_assoc: "ri_dim_mul (ri_dim_mul D E) F = ri_dim_mul D (ri_dim_mul E F)"
  by (rule ri_dim_ext) (simp add: add.assoc)
lemma ri_dim_mul_comm: "ri_dim_mul D E = ri_dim_mul E D"
  by (rule ri_dim_ext) (simp add: add.commute)
lemma ri_dim_mul_one [simp]: "ri_dim_mul D ri_dim_one = D"
  by (rule ri_dim_ext) simp
lemma ri_dim_one_mul [simp]: "ri_dim_mul ri_dim_one D = D"
  by (rule ri_dim_ext) simp
lemma ri_dim_mul_inv [simp]: "ri_dim_mul D (ri_dim_inv D) = ri_dim_one"
  by (rule ri_dim_ext) simp
lemma ri_dim_inv_mul [simp]: "ri_dim_mul (ri_dim_inv D) D = ri_dim_one"
  by (rule ri_dim_ext) simp
lemma ri_dim_inv_inv [simp]: "ri_dim_inv (ri_dim_inv D) = D"
  by (rule ri_dim_ext) simp
lemma ri_dim_base_inj:
  assumes eq: "ri_dim_base a = ri_dim_base b"
  shows "a = b"
proof (rule ccontr)
  assume ne: "a \<noteq> b"
  have "ri_exponents (ri_dim_base a) a = ri_exponents (ri_dim_base b) a" by (simp only: eq)
  then show False using ne by simp
qed

datatype 'd ri_kind = RINameKind | RIValueKind "'d ri_dim"
type_synonym 'd ri_nctx = "ri_name \<Rightarrow> 'd ri_kind option"
type_synonym 'd ri_vctx = "ri_vvar \<Rightarrow> 'd ri_dim option"

definition ri_typed_map :: "'d ri_nctx \<Rightarrow> 'd ri_nctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> bool" where
  "ri_typed_map G H g \<longleftrightarrow> finite (dom G) \<and> finite (dom H) \<and>
     (\<forall>a K. G a = Some K \<longrightarrow> H (g a) = Some K)"

lemma ri_typed_map_kind:
  "ri_typed_map G H g \<Longrightarrow> G a = Some K \<Longrightarrow> H (g a) = Some K"
  unfolding ri_typed_map_def by blast
lemma ri_typed_map_id: "finite (dom G) \<Longrightarrow> ri_typed_map G G id"
  unfolding ri_typed_map_def by simp
lemma ri_typed_map_comp:
  assumes "ri_typed_map G H g" "ri_typed_map H J h"
  shows "ri_typed_map G J (h \<circ> g)"
  using assms unfolding ri_typed_map_def by auto

end
