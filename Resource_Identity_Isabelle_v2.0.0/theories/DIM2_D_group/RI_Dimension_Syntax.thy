theory RI_Dimension_Syntax
  imports DIM2_Old_Vectors
begin

section \<open>Raw dimension syntax and the abelian-group congruence\<close>

text \<open>The syntactic congruence is defined independently of the existing
  exponent-vector representation. Both unit and inverse laws are included
  explicitly; no evaluation-based equality rule is used.\<close>

datatype 'd ri_raw_dim =
    RIDimOne
  | RIDimBase 'd
  | RIDimMul "'d ri_raw_dim" "'d ri_raw_dim"
  | RIDimInv "'d ri_raw_dim"

inductive ri_dim_cong :: "'d ri_raw_dim \<Rightarrow> 'd ri_raw_dim \<Rightarrow> bool"
  where
    dc_refl: "ri_dim_cong x x"
  | dc_sym: "ri_dim_cong x y \<Longrightarrow> ri_dim_cong y x"
  | dc_trans: "ri_dim_cong x y \<Longrightarrow> ri_dim_cong y z \<Longrightarrow> ri_dim_cong x z"
  | dc_mul: "ri_dim_cong x y \<Longrightarrow> ri_dim_cong u v \<Longrightarrow>
      ri_dim_cong (RIDimMul x u) (RIDimMul y v)"
  | dc_inv: "ri_dim_cong x y \<Longrightarrow> ri_dim_cong (RIDimInv x) (RIDimInv y)"
  | dc_assoc: "ri_dim_cong (RIDimMul (RIDimMul x y) z) (RIDimMul x (RIDimMul y z))"
  | dc_comm: "ri_dim_cong (RIDimMul x y) (RIDimMul y x)"
  | dc_unit_l: "ri_dim_cong (RIDimMul RIDimOne x) x"
  | dc_unit_r: "ri_dim_cong (RIDimMul x RIDimOne) x"
  | dc_inverse_l: "ri_dim_cong (RIDimMul (RIDimInv x) x) RIDimOne"
  | dc_inverse_r: "ri_dim_cong (RIDimMul x (RIDimInv x)) RIDimOne"

lemmas ri_dc = ri_dim_cong.intros

declare ri_dim_cong.dc_trans [trans]

lemma ri_dim_cong_equivp: "equivp (ri_dim_cong :: 'd ri_raw_dim \<Rightarrow> 'd ri_raw_dim \<Rightarrow> bool)"
proof (rule equivpI)
  show "reflp (ri_dim_cong :: 'd ri_raw_dim \<Rightarrow> 'd ri_raw_dim \<Rightarrow> bool)"
    by (rule reflpI, rule ri_dim_cong.dc_refl)
  show "symp (ri_dim_cong :: 'd ri_raw_dim \<Rightarrow> 'd ri_raw_dim \<Rightarrow> bool)"
    by (rule sympI, erule ri_dim_cong.dc_sym)
  show "transp (ri_dim_cong :: 'd ri_raw_dim \<Rightarrow> 'd ri_raw_dim \<Rightarrow> bool)"
    by (rule transpI, rule ri_dim_cong.dc_trans, assumption, assumption)
qed

lemma ri_dim_cong_inverse_unique:
  assumes "ri_dim_cong (RIDimMul x y) RIDimOne"
  shows "ri_dim_cong y (RIDimInv x)"
proof -
  have "ri_dim_cong y (RIDimMul RIDimOne y)"
    by (rule ri_dim_cong.dc_sym, rule ri_dim_cong.dc_unit_l)
  also have "ri_dim_cong (RIDimMul RIDimOne y) (RIDimMul (RIDimMul (RIDimInv x) x) y)"
    by (rule ri_dim_cong.dc_mul, rule ri_dim_cong.dc_sym,
        rule ri_dim_cong.dc_inverse_l, rule ri_dim_cong.dc_refl)
  also have "ri_dim_cong (RIDimMul (RIDimMul (RIDimInv x) x) y) (RIDimMul (RIDimInv x) (RIDimMul x y))"
    by (rule ri_dim_cong.dc_assoc)
  also have "ri_dim_cong (RIDimMul (RIDimInv x) (RIDimMul x y)) (RIDimMul (RIDimInv x) RIDimOne)"
    by (intro ri_dim_cong.dc_mul ri_dim_cong.dc_refl assms)
  also have "ri_dim_cong (RIDimMul (RIDimInv x) RIDimOne) (RIDimInv x)"
    by (rule ri_dim_cong.dc_unit_r)
  finally show ?thesis .
qed

lemma ri_dim_cong_inv_one: "ri_dim_cong (RIDimInv RIDimOne) RIDimOne"
  by (rule ri_dim_cong.dc_sym, rule ri_dim_cong_inverse_unique, rule ri_dim_cong.dc_unit_l)

lemma ri_dim_cong_inv_inv: "ri_dim_cong (RIDimInv (RIDimInv x)) x"
  by (rule ri_dim_cong.dc_sym, rule ri_dim_cong_inverse_unique, rule ri_dim_cong.dc_inverse_l)

lemma ri_dim_cong_swap:
  "ri_dim_cong (RIDimMul x (RIDimMul y z)) (RIDimMul y (RIDimMul x z))"
proof -
  have "ri_dim_cong (RIDimMul x (RIDimMul y z)) (RIDimMul (RIDimMul x y) z)"
    by (rule ri_dim_cong.dc_sym, rule ri_dim_cong.dc_assoc)
  also have "ri_dim_cong (RIDimMul (RIDimMul x y) z) (RIDimMul (RIDimMul y x) z)"
    by (intro ri_dim_cong.dc_mul ri_dim_cong.dc_comm ri_dim_cong.dc_refl)
  also have "ri_dim_cong (RIDimMul (RIDimMul y x) z) (RIDimMul y (RIDimMul x z))"
    by (rule ri_dim_cong.dc_assoc)
  finally show ?thesis .
qed

lemma ri_dim_cong_inv_mul:
  "ri_dim_cong (RIDimInv (RIDimMul x y)) (RIDimMul (RIDimInv x) (RIDimInv y))"
proof (rule ri_dim_cong.dc_sym, rule ri_dim_cong_inverse_unique)
  have "ri_dim_cong (RIDimMul (RIDimMul x y) (RIDimMul (RIDimInv x) (RIDimInv y)))
      (RIDimMul x (RIDimMul y (RIDimMul (RIDimInv x) (RIDimInv y))))"
    by (rule ri_dim_cong.dc_assoc)
  also have "ri_dim_cong (RIDimMul x (RIDimMul y (RIDimMul (RIDimInv x) (RIDimInv y))))
      (RIDimMul x (RIDimMul (RIDimInv x) (RIDimMul y (RIDimInv y))))"
    by (intro ri_dim_cong.dc_mul ri_dim_cong.dc_refl ri_dim_cong_swap)
  also have "ri_dim_cong (RIDimMul x (RIDimMul (RIDimInv x) (RIDimMul y (RIDimInv y))))
      (RIDimMul (RIDimMul x (RIDimInv x)) (RIDimMul y (RIDimInv y)))"
    by (rule ri_dim_cong.dc_sym, rule ri_dim_cong.dc_assoc)
  also have "ri_dim_cong (RIDimMul (RIDimMul x (RIDimInv x)) (RIDimMul y (RIDimInv y)))
      (RIDimMul RIDimOne RIDimOne)"
    by (intro ri_dim_cong.dc_mul ri_dim_cong.dc_inverse_r)
  also have "ri_dim_cong (RIDimMul RIDimOne RIDimOne) RIDimOne"
    by (rule ri_dim_cong.dc_unit_l)
  finally show "ri_dim_cong (RIDimMul (RIDimMul x y) (RIDimMul (RIDimInv x) (RIDimInv y))) RIDimOne" .
qed

section \<open>Evaluation into the existing semantic dimension type\<close>

fun ri_raw_dim_eval :: "'d ri_raw_dim \<Rightarrow> 'd dim2_old_dim" where
  "ri_raw_dim_eval RIDimOne = dim2_old_dim_one"
| "ri_raw_dim_eval (RIDimBase b) = dim2_old_dim_base b"
| "ri_raw_dim_eval (RIDimMul x y) = dim2_old_dim_mul (ri_raw_dim_eval x) (ri_raw_dim_eval y)"
| "ri_raw_dim_eval (RIDimInv x) = dim2_old_dim_inv (ri_raw_dim_eval x)"

lemma ri_raw_dim_eval_sound:
  assumes "ri_dim_cong x y"
  shows "ri_raw_dim_eval x = ri_raw_dim_eval y"
  using assms
proof (induction rule: ri_dim_cong.induct)
  case dc_refl
  show ?case by (rule refl)
next
  case dc_sym
  show ?case by (rule sym[OF dc_sym.IH])
next
  case dc_trans
  show ?case by (rule trans[OF dc_trans.IH(1) dc_trans.IH(2)])
next
  case dc_mul
  show ?case by (simp only: ri_raw_dim_eval.simps dc_mul.IH)
next
  case dc_inv
  show ?case by (simp only: ri_raw_dim_eval.simps dc_inv.IH)
next
  case dc_assoc
  show ?case unfolding ri_raw_dim_eval.simps by (rule dim2_old_dim_mul_assoc)
next
  case dc_comm
  show ?case unfolding ri_raw_dim_eval.simps by (rule dim2_old_dim_mul_comm)
next
  case dc_unit_l
  show ?case by (simp only: ri_raw_dim_eval.simps dim2_old_dim_one_mul)
next
  case dc_unit_r
  show ?case by (simp only: ri_raw_dim_eval.simps dim2_old_dim_mul_one)
next
  case dc_inverse_l
  show ?case by (simp only: ri_raw_dim_eval.simps dim2_old_dim_inv_mul)
next
  case dc_inverse_r
  show ?case by (simp only: ri_raw_dim_eval.simps dim2_old_dim_mul_inv)
qed

end
