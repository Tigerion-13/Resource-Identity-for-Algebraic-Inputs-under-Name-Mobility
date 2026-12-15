theory DIM2_Grade_Instances
  imports RI_Nominal_Static
begin

text \<open>Adapter for arbitrary HOL groups, including types with a nontrivial
  pre-existing nominal action. The bodies below are copied from the frozen
  DIM1-R3 prototypes with systematic identifier renaming.\<close>

typedef 'a dim2_pure = "UNIV :: 'a set" morphisms dim2_unpure DIM2_PureDim by simp
setup_lifting type_definition_dim2_pure

instantiation dim2_pure :: (type) pt
begin
definition "p \<bullet> (d::'a dim2_pure) = d"
instance by standard (simp_all add: permute_dim2_pure_def)
end
instance dim2_pure :: (type) pure
  by standard (rule permute_dim2_pure_def)

instantiation dim2_pure :: (ab_group_add) ab_group_add
begin
lift_definition zero_dim2_pure :: "'a dim2_pure" is "0::'a" .
lift_definition plus_dim2_pure :: "'a dim2_pure \<Rightarrow> 'a dim2_pure \<Rightarrow> 'a dim2_pure" is "(+)::'a \<Rightarrow> 'a \<Rightarrow> 'a" .
lift_definition uminus_dim2_pure :: "'a dim2_pure \<Rightarrow> 'a dim2_pure" is "uminus::'a \<Rightarrow> 'a" .
lift_definition minus_dim2_pure :: "'a dim2_pure \<Rightarrow> 'a dim2_pure \<Rightarrow> 'a dim2_pure" is "(-)::'a \<Rightarrow> 'a \<Rightarrow> 'a" .
instance by standard (transfer; simp add: algebra_simps)+
end

typedef dim2_trivial = "{0::int}" by auto
setup_lifting type_definition_dim2_trivial

instantiation dim2_trivial :: ab_group_add
begin
lift_definition zero_dim2_trivial :: dim2_trivial is "0::int" by simp
lift_definition plus_dim2_trivial :: "dim2_trivial \<Rightarrow> dim2_trivial \<Rightarrow> dim2_trivial" is "(+)::int \<Rightarrow> int \<Rightarrow> int" by simp
lift_definition uminus_dim2_trivial :: "dim2_trivial \<Rightarrow> dim2_trivial" is "uminus::int \<Rightarrow> int" by simp
lift_definition minus_dim2_trivial :: "dim2_trivial \<Rightarrow> dim2_trivial \<Rightarrow> dim2_trivial" is "(-)::int \<Rightarrow> int \<Rightarrow> int" by simp
instance by standard (transfer; simp add: algebra_simps)+
end

lemma dim2_trivial_all: "(D::dim2_trivial) = 0"
  by transfer simp

type_synonym dim2_empty_grade = "dim2_trivial dim2_pure"
lemma dim2_empty_grade_all: "(D::dim2_empty_grade) = 0"
  by transfer (rule dim2_trivial_all)
lemma dim2_empty_dim_all: "(D::dim2_empty_grade ri_dim) = ri_dim_one"
  by (rule ri_dim_eqI) (simp only: ri_grade_one dim2_empty_grade_all)
lemma dim2_empty_kind_all:
  "(K::dim2_empty_grade ri_kind) = RINameKind \<or> K = RIValueKind ri_dim_one"
  by (cases K) (simp_all add: dim2_empty_dim_all)
lemma dim2_abstract_grade_action: "p \<bullet> (D::'d ri_dim) = D"
  by (rule permute_pure)
lemma dim2_abstract_grade_support: "supp (D::'d ri_dim) = {}"
  by (rule pure_supp)
lemma dim2_kind_support: "supp (K::'d ri_kind) = {}"
  by (rule pure_supp)
lemma dim2_empty_context_lookup:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes "G a = Some K"
  shows "K = RINameKind \<or> K = RIValueKind ri_dim_one"
  by (rule dim2_empty_kind_all)

end
