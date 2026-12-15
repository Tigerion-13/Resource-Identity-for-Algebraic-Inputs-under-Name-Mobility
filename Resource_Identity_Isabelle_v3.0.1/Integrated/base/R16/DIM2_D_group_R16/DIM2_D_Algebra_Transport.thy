theory DIM2_D_Algebra_Transport
  imports DIM2_Free_Group
begin

section \<open>Operations from the original vector implementation\<close>

definition dim2_d_vector_one :: "'b dim2_free_grade ri_dim" where
  "dim2_d_vector_one = dim2_to_grade dim2_old_dim_one"
definition dim2_d_vector_mul :: "'b dim2_free_grade ri_dim \<Rightarrow> 'b dim2_free_grade ri_dim \<Rightarrow> 'b dim2_free_grade ri_dim" where
  "dim2_d_vector_mul D E = dim2_to_grade (dim2_old_dim_mul (dim2_from_grade D) (dim2_from_grade E))"
definition dim2_d_vector_inv :: "'b dim2_free_grade ri_dim \<Rightarrow> 'b dim2_free_grade ri_dim" where
  "dim2_d_vector_inv D = dim2_to_grade (dim2_old_dim_inv (dim2_from_grade D))"

lemma dim2_d_vector_one_eq: "dim2_d_vector_one = (ri_dim_one :: 'b dim2_free_grade ri_dim)"
  unfolding dim2_d_vector_one_def by (rule dim2_to_grade_one)
lemma dim2_d_vector_mul_eq: "dim2_d_vector_mul = (ri_dim_mul :: 'b dim2_free_grade ri_dim \<Rightarrow> 'b dim2_free_grade ri_dim \<Rightarrow> 'b dim2_free_grade ri_dim)"
  by (intro ext) (simp only: dim2_d_vector_mul_def dim2_to_grade_mul dim2_to_from)
lemma dim2_d_vector_inv_eq: "dim2_d_vector_inv = (ri_dim_inv :: 'b dim2_free_grade ri_dim \<Rightarrow> 'b dim2_free_grade ri_dim)"
  by (intro ext) (simp only: dim2_d_vector_inv_def dim2_to_grade_inv dim2_to_from)

section \<open>Independent vector kinds and full context bijections\<close>

datatype 'b dim2_d_old_kind = D2DName | D2DValue "'b dim2_old_dim"

fun dim2_d_encode_kind :: "'b dim2_d_old_kind \<Rightarrow> 'b dim2_free_grade ri_kind" where
  "dim2_d_encode_kind D2DName = RINameKind"
| "dim2_d_encode_kind (D2DValue D) = RIValueKind (dim2_to_grade D)"
fun dim2_d_decode_kind :: "'b dim2_free_grade ri_kind \<Rightarrow> 'b dim2_d_old_kind" where
  "dim2_d_decode_kind RINameKind = D2DName"
| "dim2_d_decode_kind (RIValueKind D) = D2DValue (dim2_from_grade D)"

lemma dim2_d_kind_decode_encode [simp]: "dim2_d_decode_kind (dim2_d_encode_kind K) = K"
  by (cases K) simp_all
lemma dim2_d_kind_encode_decode [simp]: "dim2_d_encode_kind (dim2_d_decode_kind K) = K"
  by (cases K) simp_all
lemma dim2_d_kind_bij: "bij (dim2_d_encode_kind :: 'b dim2_d_old_kind \<Rightarrow> 'b dim2_free_grade ri_kind)"
proof (rule bijI)
  show "inj (dim2_d_encode_kind :: 'b dim2_d_old_kind \<Rightarrow> 'b dim2_free_grade ri_kind)"
  proof (rule injI)
    fix x y :: "'b dim2_d_old_kind"
    assume eq: "dim2_d_encode_kind x = dim2_d_encode_kind y"
    have "dim2_d_decode_kind (dim2_d_encode_kind x) = dim2_d_decode_kind (dim2_d_encode_kind y)"
      by (rule arg_cong[OF eq])
    then show "x = y" by (simp only: dim2_d_kind_decode_encode)
  qed
  show "surj (dim2_d_encode_kind :: 'b dim2_d_old_kind \<Rightarrow> 'b dim2_free_grade ri_kind)"
    unfolding surj_def
  proof (rule allI)
    fix y :: "'b dim2_free_grade ri_kind"
    show "\<exists>x. y = dim2_d_encode_kind x"
      by (rule exI[where x="dim2_d_decode_kind y"]) simp
  qed
qed

text \<open>Generic domain-preserving maps: instantiate 'a with ri_name,
ri_handle or ri_vvar. No restriction to a finite subset of the grade type.\<close>
definition dim2_d_encode_kctx :: "('a \<Rightarrow> 'b dim2_d_old_kind option) \<Rightarrow> 'a \<Rightarrow> 'b dim2_free_grade ri_kind option" where
  "dim2_d_encode_kctx G a = map_option dim2_d_encode_kind (G a)"
definition dim2_d_decode_kctx :: "('a \<Rightarrow> 'b dim2_free_grade ri_kind option) \<Rightarrow> 'a \<Rightarrow> 'b dim2_d_old_kind option" where
  "dim2_d_decode_kctx G a = map_option dim2_d_decode_kind (G a)"
definition dim2_d_encode_vctx :: "('a \<Rightarrow> 'b dim2_old_dim option) \<Rightarrow> 'a \<Rightarrow> 'b dim2_free_grade ri_dim option" where
  "dim2_d_encode_vctx T x = map_option dim2_to_grade (T x)"
definition dim2_d_decode_vctx :: "('a \<Rightarrow> 'b dim2_free_grade ri_dim option) \<Rightarrow> 'a \<Rightarrow> 'b dim2_old_dim option" where
  "dim2_d_decode_vctx T x = map_option dim2_from_grade (T x)"

lemma dim2_d_kctx_decode_encode [simp]: "dim2_d_decode_kctx (dim2_d_encode_kctx G) = G"
proof (rule ext)
  fix a
  show "dim2_d_decode_kctx (dim2_d_encode_kctx G) a = G a"
    by (cases "G a") (simp_all add: dim2_d_decode_kctx_def dim2_d_encode_kctx_def)
qed
lemma dim2_d_kctx_encode_decode [simp]: "dim2_d_encode_kctx (dim2_d_decode_kctx G) = G"
proof (rule ext)
  fix a
  show "dim2_d_encode_kctx (dim2_d_decode_kctx G) a = G a"
    by (cases "G a") (simp_all add: dim2_d_decode_kctx_def dim2_d_encode_kctx_def)
qed
lemma dim2_d_vctx_decode_encode [simp]: "dim2_d_decode_vctx (dim2_d_encode_vctx T) = T"
proof (rule ext)
  fix a
  show "dim2_d_decode_vctx (dim2_d_encode_vctx T) a = T a"
    by (cases "T a") (simp_all add: dim2_d_decode_vctx_def dim2_d_encode_vctx_def)
qed
lemma dim2_d_vctx_encode_decode [simp]: "dim2_d_encode_vctx (dim2_d_decode_vctx T) = T"
proof (rule ext)
  fix a
  show "dim2_d_encode_vctx (dim2_d_decode_vctx T) a = T a"
    by (cases "T a") (simp_all add: dim2_d_decode_vctx_def dim2_d_encode_vctx_def)
qed

lemma dim2_d_kctx_bij: "bij (dim2_d_encode_kctx :: ('a \<Rightarrow> 'b dim2_d_old_kind option) \<Rightarrow> 'a \<Rightarrow> 'b dim2_free_grade ri_kind option)"
proof (rule bijI)
  show "inj (dim2_d_encode_kctx :: ('a \<Rightarrow> 'b dim2_d_old_kind option) \<Rightarrow> 'a \<Rightarrow> 'b dim2_free_grade ri_kind option)"
  proof (rule injI)
    fix x y :: "'a \<Rightarrow> 'b dim2_d_old_kind option"
    assume eq: "dim2_d_encode_kctx x = dim2_d_encode_kctx y"
    have "dim2_d_decode_kctx (dim2_d_encode_kctx x) = dim2_d_decode_kctx (dim2_d_encode_kctx y)"
      by (rule arg_cong[OF eq])
    then show "x = y" by (simp only: dim2_d_kctx_decode_encode)
  qed
  show "surj (dim2_d_encode_kctx :: ('a \<Rightarrow> 'b dim2_d_old_kind option) \<Rightarrow> 'a \<Rightarrow> 'b dim2_free_grade ri_kind option)"
    unfolding surj_def
  proof (rule allI)
    fix y :: "'a \<Rightarrow> 'b dim2_free_grade ri_kind option"
    show "\<exists>x. y = dim2_d_encode_kctx x"
      by (rule exI[where x="dim2_d_decode_kctx y"]) simp
  qed
qed
lemma dim2_d_vctx_bij: "bij (dim2_d_encode_vctx :: ('a \<Rightarrow> 'b dim2_old_dim option) \<Rightarrow> 'a \<Rightarrow> 'b dim2_free_grade ri_dim option)"
proof (rule bijI)
  show "inj (dim2_d_encode_vctx :: ('a \<Rightarrow> 'b dim2_old_dim option) \<Rightarrow> 'a \<Rightarrow> 'b dim2_free_grade ri_dim option)"
  proof (rule injI)
    fix x y :: "'a \<Rightarrow> 'b dim2_old_dim option"
    assume eq: "dim2_d_encode_vctx x = dim2_d_encode_vctx y"
    have "dim2_d_decode_vctx (dim2_d_encode_vctx x) = dim2_d_decode_vctx (dim2_d_encode_vctx y)"
      by (rule arg_cong[OF eq])
    then show "x = y" by (simp only: dim2_d_vctx_decode_encode)
  qed
  show "surj (dim2_d_encode_vctx :: ('a \<Rightarrow> 'b dim2_old_dim option) \<Rightarrow> 'a \<Rightarrow> 'b dim2_free_grade ri_dim option)"
    unfolding surj_def
  proof (rule allI)
    fix y :: "'a \<Rightarrow> 'b dim2_free_grade ri_dim option"
    show "\<exists>x. y = dim2_d_encode_vctx x"
      by (rule exI[where x="dim2_d_decode_vctx y"]) simp
  qed
qed

lemma dim2_d_kctx_dom [simp]: "dom (dim2_d_encode_kctx G) = dom G"
proof (rule set_eqI)
  fix a
  show "(a \<in> dom (dim2_d_encode_kctx G)) = (a \<in> dom G)"
    by (cases "G a") (simp_all add: dim2_d_encode_kctx_def dom_def)
qed
lemma dim2_d_vctx_dom [simp]: "dom (dim2_d_encode_vctx T) = dom T"
proof (rule set_eqI)
  fix a
  show "(a \<in> dom (dim2_d_encode_vctx T)) = (a \<in> dom T)"
    by (cases "T a") (simp_all add: dim2_d_encode_vctx_def dom_def)
qed
lemma dim2_d_kctx_update [simp]:
  "dim2_d_encode_kctx (G(a := K)) = (dim2_d_encode_kctx G)(a := map_option dim2_d_encode_kind K)"
  by (rule ext) (simp add: dim2_d_encode_kctx_def)
lemma dim2_d_vctx_update [simp]:
  "dim2_d_encode_vctx (T(x := D)) = (dim2_d_encode_vctx T)(x := map_option dim2_to_grade D)"
  by (rule ext) (simp add: dim2_d_encode_vctx_def)

section \<open>Actual static rule transport between distinct coordinate types\<close>

inductive dim2_d_old_input_dim :: "(ri_name \<Rightarrow> 'b dim2_d_old_kind option) \<Rightarrow> ri_input \<Rightarrow> 'b dim2_old_dim \<Rightarrow> bool" where
  Leaf: "G a = Some (D2DValue D) \<Longrightarrow> dim2_d_old_input_dim G (RILeaf a) D"
| Add: "dim2_d_old_input_dim G e D \<Longrightarrow> dim2_d_old_input_dim G f D \<Longrightarrow> dim2_d_old_input_dim G (RIAdd e f) D"
| Mul: "dim2_d_old_input_dim G e D \<Longrightarrow> dim2_d_old_input_dim G f E \<Longrightarrow> dim2_d_old_input_dim G (RIMul e f) (dim2_old_dim_mul D E)"
| Neg: "dim2_d_old_input_dim G e D \<Longrightarrow> dim2_d_old_input_dim G (RINeg e) D"

inductive dim2_d_old_value_adm :: "(ri_vvar \<Rightarrow> 'b dim2_old_dim option) \<Rightarrow> ri_value_expression \<Rightarrow> 'b dim2_old_dim \<Rightarrow> bool" where
  Var: "T x = Some D \<Longrightarrow> dim2_d_old_value_adm T (RI_X x) D"
| Lit: "dim2_d_old_value_adm T (RI_C r) D"
| Add: "dim2_d_old_value_adm T v D \<Longrightarrow> dim2_d_old_value_adm T w D \<Longrightarrow> dim2_d_old_value_adm T (RI_Plus v w) D"
| Mul: "dim2_d_old_value_adm T v D \<Longrightarrow> dim2_d_old_value_adm T w E \<Longrightarrow> dim2_d_old_value_adm T (RI_Times v w) (dim2_old_dim_mul D E)"
| Neg: "dim2_d_old_value_adm T v D \<Longrightarrow> dim2_d_old_value_adm T (RI_Minus v) D"

lemma dim2_d_input_forward:
  assumes "dim2_d_old_input_dim G e D"
  shows "ri_input_dim (dim2_d_encode_kctx G) e (dim2_to_grade D)"
  using assms
  by (induction rule: dim2_d_old_input_dim.induct)
     (auto simp: dim2_d_encode_kctx_def intro: ri_input_dim.intros)
lemma dim2_d_input_backward:
  fixes G :: "'b dim2_free_grade ri_nctx"
  assumes "ri_input_dim G e D"
  shows "dim2_d_old_input_dim (dim2_d_decode_kctx G) e (dim2_from_grade D)"
  using assms
  by (induction rule: ri_input_dim.induct)
     (auto simp: dim2_d_decode_kctx_def plus_dim2_old_dim_def intro: dim2_d_old_input_dim.intros)
lemma dim2_d_input_transport:
  "dim2_d_old_input_dim G e D \<longleftrightarrow> ri_input_dim (dim2_d_encode_kctx G) e (dim2_to_grade D)"
proof (rule iffI)
  assume "dim2_d_old_input_dim G e D"
  then show "ri_input_dim (dim2_d_encode_kctx G) e (dim2_to_grade D)" by (rule dim2_d_input_forward)
next
  assume h: "ri_input_dim (dim2_d_encode_kctx G) e (dim2_to_grade D)"
  show "dim2_d_old_input_dim G e D" using dim2_d_input_backward[OF h] by simp
qed

lemma dim2_d_value_forward:
  assumes "dim2_d_old_value_adm T v D"
  shows "ri_value_adm (dim2_d_encode_vctx T) v (dim2_to_grade D)"
  using assms
  by (induction rule: dim2_d_old_value_adm.induct)
     (auto simp: dim2_d_encode_vctx_def intro: ri_value_adm.intros)
lemma dim2_d_value_backward:
  fixes T :: "'b dim2_free_grade ri_vctx"
  assumes "ri_value_adm T v D"
  shows "dim2_d_old_value_adm (dim2_d_decode_vctx T) v (dim2_from_grade D)"
  using assms
  by (induction rule: ri_value_adm.induct)
     (auto simp: dim2_d_decode_vctx_def plus_dim2_old_dim_def intro: dim2_d_old_value_adm.intros)
lemma dim2_d_value_transport:
  "dim2_d_old_value_adm T v D \<longleftrightarrow> ri_value_adm (dim2_d_encode_vctx T) v (dim2_to_grade D)"
proof (rule iffI)
  assume "dim2_d_old_value_adm T v D"
  then show "ri_value_adm (dim2_d_encode_vctx T) v (dim2_to_grade D)" by (rule dim2_d_value_forward)
next
  assume h: "ri_value_adm (dim2_d_encode_vctx T) v (dim2_to_grade D)"
  show "dim2_d_old_value_adm T v D" using dim2_d_value_backward[OF h] by simp
qed

end
