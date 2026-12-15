theory DIM2_Abstract_Grade
  imports Main
begin

text \<open>The parameter is a semantic grade carrier, not a set of base
  generators. This is a bijective type copy, not a quotient or a restriction
  of grades. The old ri_dim / ri_dim_mul API is retained for migration.
  The nominal instances remain in RI_Nominal_Static.\<close>

typedef 'd ri_dim = "UNIV :: 'd set"
  morphisms ri_grade RI_Grade
  by simp

lemma ri_grade_RI_Grade [simp]: "ri_grade (RI_Grade d) = d"
  by (rule RI_Grade_inverse) simp
lemma RI_Grade_ri_grade [simp]: "RI_Grade (ri_grade D) = D"
  by (rule ri_grade_inverse)
lemma ri_dim_eqI:
  assumes "ri_grade D = ri_grade E"
  shows "D = E"
  using assms by (simp only: ri_grade_inject)
lemma ri_grade_bij: "bij (ri_grade :: 'd ri_dim \<Rightarrow> 'd)"
proof (rule bijI)
  show "inj (ri_grade :: 'd ri_dim \<Rightarrow> 'd)"
    by (rule injI) (simp only: ri_grade_inject)
  show "surj (ri_grade :: 'd ri_dim \<Rightarrow> 'd)"
    unfolding surj_def
  proof (intro allI)
    fix d :: 'd
    show "\<exists>D. d = ri_grade D"
      by (rule exI[where x="RI_Grade d"]) simp
  qed
qed

definition ri_dim_one :: "'d::zero ri_dim" where
  "ri_dim_one = RI_Grade 0"
definition ri_dim_mul :: "'d::plus ri_dim \<Rightarrow> 'd ri_dim \<Rightarrow> 'd ri_dim" where
  "ri_dim_mul D E = RI_Grade (ri_grade D + ri_grade E)"
definition ri_dim_inv :: "'d::uminus ri_dim \<Rightarrow> 'd ri_dim" where
  "ri_dim_inv D = RI_Grade (- ri_grade D)"

lemma ri_grade_one [simp]: "ri_grade ri_dim_one = 0"
  by (simp add: ri_dim_one_def)
lemma ri_grade_mul [simp]: "ri_grade (ri_dim_mul D E) = ri_grade D + ri_grade E"
  by (simp add: ri_dim_mul_def)
lemma ri_grade_inv [simp]: "ri_grade (ri_dim_inv D) = - ri_grade D"
  by (simp add: ri_dim_inv_def)

text \<open>Compatibility facts. Each law has its own sort. None is assumed
  by the wrapper, and the multiplication operation itself requires only plus.\<close>
lemma ri_dim_mul_assoc:
  fixes D E F :: "'d::semigroup_add ri_dim"
  shows "ri_dim_mul (ri_dim_mul D E) F = ri_dim_mul D (ri_dim_mul E F)"
  by (rule ri_dim_eqI) (simp add: add.assoc)
lemma ri_dim_mul_comm:
  fixes D E :: "'d::ab_semigroup_add ri_dim"
  shows "ri_dim_mul D E = ri_dim_mul E D"
  by (rule ri_dim_eqI) (simp add: add.commute)
lemma ri_dim_mul_one [simp]:
  fixes D :: "'d::monoid_add ri_dim"
  shows "ri_dim_mul D ri_dim_one = D"
  by (rule ri_dim_eqI) simp
lemma ri_dim_one_mul [simp]:
  fixes D :: "'d::monoid_add ri_dim"
  shows "ri_dim_mul ri_dim_one D = D"
  by (rule ri_dim_eqI) simp
lemma ri_dim_mul_inv [simp]:
  fixes D :: "'d::group_add ri_dim"
  shows "ri_dim_mul D (ri_dim_inv D) = ri_dim_one"
  by (rule ri_dim_eqI) simp
lemma ri_dim_inv_mul [simp]:
  fixes D :: "'d::group_add ri_dim"
  shows "ri_dim_mul (ri_dim_inv D) D = ri_dim_one"
  by (rule ri_dim_eqI) simp
lemma ri_dim_inv_inv [simp]:
  fixes D :: "'d::group_add ri_dim"
  shows "ri_dim_inv (ri_dim_inv D) = D"
  by (rule ri_dim_eqI) simp

end
