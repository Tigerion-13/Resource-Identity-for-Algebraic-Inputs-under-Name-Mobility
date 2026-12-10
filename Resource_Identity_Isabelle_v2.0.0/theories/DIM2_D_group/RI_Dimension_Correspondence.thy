theory RI_Dimension_Correspondence
  imports RI_Dimension_Syntax
begin

section \<open>Signed words for the completeness proof\<close>

text \<open>Words are auxiliary proof objects only. A positive letter is a
  base dimension and a negative letter its inverse. The group congruence
  is not defined by words or by exponents.\<close>

definition ri_dim_letter :: "'d \<times> bool \<Rightarrow> 'd ri_raw_dim" where
  "ri_dim_letter x = (if snd x then RIDimBase (fst x) else RIDimInv (RIDimBase (fst x)))"

definition ri_dim_flip :: "'d \<times> bool \<Rightarrow> 'd \<times> bool" where
  "ri_dim_flip x = (fst x, \<not> snd x)"

fun ri_word_raw :: "('d \<times> bool) list \<Rightarrow> 'd ri_raw_dim" where
  "ri_word_raw [] = RIDimOne"
| "ri_word_raw (x # xs) = RIDimMul (ri_dim_letter x) (ri_word_raw xs)"

fun ri_dim_word :: "'d ri_raw_dim \<Rightarrow> ('d \<times> bool) list" where
  "ri_dim_word RIDimOne = []"
| "ri_dim_word (RIDimBase a) = [(a, True)]"
| "ri_dim_word (RIDimMul x y) = ri_dim_word x @ ri_dim_word y"
| "ri_dim_word (RIDimInv x) = map ri_dim_flip (ri_dim_word x)"

fun ri_word_exp :: "'d \<Rightarrow> ('d \<times> bool) list \<Rightarrow> int" where
  "ri_word_exp a [] = 0"
| "ri_word_exp a (x # xs) = (if fst x = a then (if snd x then 1 else -1) else 0) + ri_word_exp a xs"

lemma ri_word_exp_append [simp]:
  "ri_word_exp a (xs @ ys) = ri_word_exp a xs + ri_word_exp a ys"
  by (induction xs) (simp_all add: add.assoc)

lemma ri_word_raw_exponents [simp]:
  "dim2_old_exponents (ri_raw_dim_eval (ri_word_raw xs)) a = ri_word_exp a xs"
  by (induction xs) (simp_all add: ri_dim_letter_def split: if_splits)

lemma ri_word_raw_append:
  "ri_dim_cong (ri_word_raw (xs @ ys)) (RIDimMul (ri_word_raw xs) (ri_word_raw ys))"
proof (induction xs)
  case Nil
  show ?case by simp (rule ri_dim_cong.dc_sym, rule ri_dim_cong.dc_unit_l)
next
  case (Cons x xs)
  have "ri_dim_cong (ri_word_raw ((x # xs) @ ys))
      (RIDimMul (ri_dim_letter x) (RIDimMul (ri_word_raw xs) (ri_word_raw ys)))"
    by simp (intro ri_dim_cong.dc_mul ri_dim_cong.dc_refl Cons.IH)
  also have "ri_dim_cong (RIDimMul (ri_dim_letter x) (RIDimMul (ri_word_raw xs) (ri_word_raw ys)))
      (RIDimMul (ri_word_raw (x # xs)) (ri_word_raw ys))"
    by simp (rule ri_dim_cong.dc_sym, rule ri_dim_cong.dc_assoc)
  finally show ?case .
qed

lemma ri_dim_flip_inv:
  "ri_dim_cong (ri_dim_letter (ri_dim_flip x)) (RIDimInv (ri_dim_letter x))"
proof -
  obtain a b where x: "x = (a,b)" by (cases x) auto
  have inv_rev: "ri_dim_cong (RIDimBase a) (RIDimInv (RIDimInv (RIDimBase a)))"
    by (rule ri_dim_cong.dc_sym, rule ri_dim_cong_inv_inv)
  show ?thesis
    by (cases b) (simp_all add: x ri_dim_letter_def ri_dim_flip_def ri_dim_cong.dc_refl inv_rev)
qed

lemma ri_word_raw_flip:
  "ri_dim_cong (ri_word_raw (map ri_dim_flip xs)) (RIDimInv (ri_word_raw xs))"
proof (induction xs)
  case Nil
  show ?case by simp (rule ri_dim_cong.dc_sym, rule ri_dim_cong_inv_one)
next
  case (Cons x xs)
  have "ri_dim_cong (ri_word_raw (map ri_dim_flip (x # xs)))
      (RIDimMul (RIDimInv (ri_dim_letter x)) (RIDimInv (ri_word_raw xs)))"
    by simp (intro ri_dim_cong.dc_mul ri_dim_flip_inv Cons.IH)
  also have "ri_dim_cong (RIDimMul (RIDimInv (ri_dim_letter x)) (RIDimInv (ri_word_raw xs)))
      (RIDimInv (ri_word_raw (x # xs)))"
    by simp (rule ri_dim_cong.dc_sym, rule ri_dim_cong_inv_mul)
  finally show ?case .
qed

lemma ri_raw_dim_word_cong:
  "ri_dim_cong (ri_word_raw (ri_dim_word t)) t"
proof (induction t)
  case RIDimOne
  show ?case by simp (rule ri_dim_cong.dc_refl)
next
  case (RIDimBase a)
  show ?case by (simp add: ri_dim_letter_def) (rule ri_dim_cong.dc_unit_r)
next
  case (RIDimMul x y)
  have "ri_dim_cong (ri_word_raw (ri_dim_word (RIDimMul x y)))
      (RIDimMul (ri_word_raw (ri_dim_word x)) (ri_word_raw (ri_dim_word y)))"
    by simp (rule ri_word_raw_append)
  also have "ri_dim_cong (RIDimMul (ri_word_raw (ri_dim_word x)) (ri_word_raw (ri_dim_word y))) (RIDimMul x y)"
    by (intro ri_dim_cong.dc_mul RIDimMul.IH)
  finally show ?case .
next
  case (RIDimInv x)
  have "ri_dim_cong (ri_word_raw (ri_dim_word (RIDimInv x))) (RIDimInv (ri_word_raw (ri_dim_word x)))"
    by simp (rule ri_word_raw_flip)
  also have "ri_dim_cong (RIDimInv (ri_word_raw (ri_dim_word x))) (RIDimInv x)"
    by (rule ri_dim_cong.dc_inv[OF RIDimInv.IH])
  finally show ?case .
qed

lemma ri_word_exp_nonneg:
  assumes "(a, False) \<notin> set xs"
  shows "0 \<le> ri_word_exp a xs"
  using assms
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  obtain b v where x: "x = (b,v)" by (cases x) auto
  have tail: "(a, False) \<notin> set xs" using Cons.prems by simp
  have ih: "0 \<le> ri_word_exp a xs" by (rule Cons.IH[OF tail])
  have head: "(a, False) \<noteq> (b,v)" using Cons.prems by (auto simp: x)
  have coeff: "0 \<le> (if b = a then (if v then 1 else -1) else 0 :: int)"
    using head by (cases v; cases "b = a") simp_all
  have step: "ri_word_exp a (x # xs) =
      (if b = a then (if v then 1 else -1) else 0) + ri_word_exp a xs"
    by (simp only: x ri_word_exp.simps prod.sel)
  show ?case unfolding step using add_mono[OF coeff ih] by simp
qed

lemma ri_word_exp_nonpos:
  assumes "(a, True) \<notin> set xs"
  shows "ri_word_exp a xs \<le> 0"
  using assms
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  obtain b v where x: "x = (b,v)" by (cases x) auto
  have tail: "(a, True) \<notin> set xs" using Cons.prems by simp
  have ih: "ri_word_exp a xs \<le> 0" by (rule Cons.IH[OF tail])
  have head: "(a, True) \<noteq> (b,v)" using Cons.prems by (auto simp: x)
  have coeff: "(if b = a then (if v then 1 else -1) else 0 :: int) \<le> 0"
    using head by (cases v; cases "b = a") simp_all
  have step: "ri_word_exp a (x # xs) =
      (if b = a then (if v then 1 else -1) else 0) + ri_word_exp a xs"
    by (simp only: x ri_word_exp.simps prod.sel)
  show ?case unfolding step using add_mono[OF coeff ih] by simp
qed

lemma ri_word_raw_extract:
  "ri_dim_cong (ri_word_raw (us @ x # vs)) (RIDimMul (ri_dim_letter x) (ri_word_raw (us @ vs)))"
proof (induction us)
  case Nil
  show ?case by simp (rule ri_dim_cong.dc_refl)
next
  case (Cons u us)
  have "ri_dim_cong (ri_word_raw ((u # us) @ x # vs))
      (RIDimMul (ri_dim_letter u) (RIDimMul (ri_dim_letter x) (ri_word_raw (us @ vs))))"
    by simp (intro ri_dim_cong.dc_mul ri_dim_cong.dc_refl Cons.IH)
  also have "ri_dim_cong (RIDimMul (ri_dim_letter u) (RIDimMul (ri_dim_letter x) (ri_word_raw (us @ vs))))
      (RIDimMul (ri_dim_letter x) (ri_word_raw ((u # us) @ vs)))"
    by simp (rule ri_dim_cong_swap)
  finally show ?case .
qed

lemma ri_word_cancel_head:
  "ri_dim_cong (ri_word_raw ((a,b) # us @ (a,\<not>b) # vs)) (ri_word_raw (us @ vs))"
proof -
  have c: "ri_dim_cong (RIDimMul (ri_dim_letter (a,b)) (ri_dim_letter (a,\<not>b))) RIDimOne"
    by (cases b) (simp_all add: ri_dim_letter_def ri_dim_cong.dc_inverse_l ri_dim_cong.dc_inverse_r)
  have "ri_dim_cong (ri_word_raw ((a,b) # us @ (a,\<not>b) # vs))
      (RIDimMul (ri_dim_letter (a,b)) (RIDimMul (ri_dim_letter (a,\<not>b)) (ri_word_raw (us @ vs))))"
    by simp (intro ri_dim_cong.dc_mul ri_dim_cong.dc_refl ri_word_raw_extract)
  also have "ri_dim_cong (RIDimMul (ri_dim_letter (a,b)) (RIDimMul (ri_dim_letter (a,\<not>b)) (ri_word_raw (us @ vs))))
      (RIDimMul (RIDimMul (ri_dim_letter (a,b)) (ri_dim_letter (a,\<not>b))) (ri_word_raw (us @ vs)))"
    by (rule ri_dim_cong.dc_sym, rule ri_dim_cong.dc_assoc)
  also have "ri_dim_cong (RIDimMul (RIDimMul (ri_dim_letter (a,b)) (ri_dim_letter (a,\<not>b))) (ri_word_raw (us @ vs)))
      (RIDimMul RIDimOne (ri_word_raw (us @ vs)))"
    by (intro ri_dim_cong.dc_mul c ri_dim_cong.dc_refl)
  also have "ri_dim_cong (RIDimMul RIDimOne (ri_word_raw (us @ vs))) (ri_word_raw (us @ vs))"
    by (rule ri_dim_cong.dc_unit_l)
  finally show ?thesis .
qed

lemma ri_word_zero_aux:
  fixes xs :: "('d \<times> bool) list"
  assumes "length xs = n" "\<forall>a. ri_word_exp a xs = 0"
  shows "ri_dim_cong (ri_word_raw xs) RIDimOne"
  using assms
proof (induction n arbitrary: xs rule: less_induct)
  case (less n)
  show ?case
  proof (cases "xs = []")
    case True
    show "ri_dim_cong (ri_word_raw xs) RIDimOne"
      unfolding True ri_word_raw.simps by (rule ri_dim_cong.dc_refl)
  next
    case False
    obtain hd ys where cons: "xs = hd # ys"
      using False by (cases xs) auto
    obtain a b where head: "hd = (a,b)" by (cases hd) auto
    have shape: "xs = (a,b) # ys" using cons head by simp
    have at0: "ri_word_exp a xs = 0"
      by (rule less.prems(2)[rule_format])
    have at: "ri_word_exp a ((a,b) # ys) = 0"
      using at0 by (simp only: shape)
    have opp: "(a,\<not>b) \<in> set ys"
    proof (rule ccontr)
      assume no: "\<not> ((a,\<not>b) \<in> set ys)"
      show False
      proof (cases b)
        case True
        have absent: "(a,False) \<notin> set ys" using no True by simp
        have nn: "0 \<le> ri_word_exp a ys"
          by (rule ri_word_exp_nonneg[OF absent])
        have sum: "1 + ri_word_exp a ys = 0" using at True by simp
        from nn sum show False by linarith
      next
        case False
        have absent: "(a,True) \<notin> set ys" using no False by simp
        have np: "ri_word_exp a ys \<le> 0"
          by (rule ri_word_exp_nonpos[OF absent])
        have sum: "-1 + ri_word_exp a ys = 0" using at False by simp
        from np sum show False by linarith
      qed
    qed
    obtain us vs where decomp: "ys = us @ (a,\<not>b) # vs"
      using split_list[OF opp] by blast
    have shape2: "xs = (a,b) # (us @ (a,\<not>b) # vs)"
      using shape decomp by simp
    have len: "n = Suc (Suc (length (us @ vs)))"
      using less.prems(1) by (simp add: shape2)
    have short: "length (us @ vs) < n" by (simp add: len)
    have zero: "\<forall>c. ri_word_exp c (us @ vs) = 0"
    proof (rule allI)
      fix c
      have atc: "ri_word_exp c xs = 0"
        by (rule less.prems(2)[rule_format])
      have eqc: "ri_word_exp c ((a,b) # (us @ (a,\<not>b) # vs)) = 0"
        using atc by (simp only: shape2)
      have expanded:
        "ri_word_exp c ((a,b) # (us @ (a,\<not>b) # vs)) =
          (if a = c then (if b then 1 else -1) else 0) +
          (ri_word_exp c us +
            ((if a = c then (if \<not>b then 1 else -1) else 0) +
              ri_word_exp c vs))"
        by (simp only: ri_word_exp.simps ri_word_exp_append prod.sel)
      have cancel:
        "ri_word_exp c ((a,b) # (us @ (a,\<not>b) # vs)) =
          ri_word_exp c (us @ vs)"
        unfolding expanded ri_word_exp_append
        by (cases b; cases "a = c"; simp add: algebra_simps; linarith)
      show "ri_word_exp c (us @ vs) = 0" using eqc
        by (simp only: cancel)
    qed
    have smaller: "ri_dim_cong (ri_word_raw (us @ vs)) RIDimOne"
    proof (rule less.IH[OF short])
      show "length (us @ vs) = length (us @ vs)" by (rule refl)
      show "\<forall>c. ri_word_exp c (us @ vs) = 0" by (rule zero)
    qed
    have cut: "ri_dim_cong (ri_word_raw xs) (ri_word_raw (us @ vs))"
      unfolding shape2 by (rule ri_word_cancel_head)
    show "ri_dim_cong (ri_word_raw xs) RIDimOne"
      by (rule ri_dim_cong.dc_trans[OF cut smaller])
  qed
qed

lemma ri_raw_dim_zero:
  assumes "ri_raw_dim_eval t = dim2_old_dim_one"
  shows "ri_dim_cong t RIDimOne"
proof -
  have ev: "ri_raw_dim_eval (ri_word_raw (ri_dim_word t)) = dim2_old_dim_one"
    by (rule trans[OF ri_raw_dim_eval_sound[OF ri_raw_dim_word_cong[of t]] assms])
  have zero: "\<forall>a. ri_word_exp a (ri_dim_word t) = 0"
  proof
    fix a
    have "dim2_old_exponents (ri_raw_dim_eval (ri_word_raw (ri_dim_word t))) a = dim2_old_exponents dim2_old_dim_one a"
      by (rule arg_cong[OF ev, where f="\<lambda>D. dim2_old_exponents D a"])
    then show "ri_word_exp a (ri_dim_word t) = 0"
      by (simp only: ri_word_raw_exponents dim2_old_exponents_one)
  qed
  have "ri_dim_cong t (ri_word_raw (ri_dim_word t))"
    by (rule ri_dim_cong.dc_sym, rule ri_raw_dim_word_cong)
  also have "ri_dim_cong (ri_word_raw (ri_dim_word t)) RIDimOne"
    by (rule ri_word_zero_aux[OF refl zero])
  finally show ?thesis .
qed

section \<open>Soundness, completeness, and representability\<close>

lemma ri_raw_dim_eval_complete:
  assumes "ri_raw_dim_eval s = ri_raw_dim_eval t"
  shows "ri_dim_cong s t"
proof -
  have zero: "ri_raw_dim_eval (RIDimMul s (RIDimInv t)) = dim2_old_dim_one" using assms by simp
  have c: "ri_dim_cong (RIDimMul s (RIDimInv t)) RIDimOne" by (rule ri_raw_dim_zero[OF zero])
  have "ri_dim_cong s (RIDimMul s RIDimOne)"
    by (rule ri_dim_cong.dc_sym, rule ri_dim_cong.dc_unit_r)
  also have "ri_dim_cong (RIDimMul s RIDimOne) (RIDimMul s (RIDimMul (RIDimInv t) t))"
    by (rule ri_dim_cong.dc_mul, rule ri_dim_cong.dc_refl,
        rule ri_dim_cong.dc_sym, rule ri_dim_cong.dc_inverse_l)
  also have "ri_dim_cong (RIDimMul s (RIDimMul (RIDimInv t) t)) (RIDimMul (RIDimMul s (RIDimInv t)) t)"
    by (rule ri_dim_cong.dc_sym, rule ri_dim_cong.dc_assoc)
  also have "ri_dim_cong (RIDimMul (RIDimMul s (RIDimInv t)) t) (RIDimMul RIDimOne t)"
    by (intro ri_dim_cong.dc_mul c ri_dim_cong.dc_refl)
  also have "ri_dim_cong (RIDimMul RIDimOne t) t" by (rule ri_dim_cong.dc_unit_l)
  finally show ?thesis .
qed

theorem ri_raw_dim_cong_iff:
  "ri_dim_cong s t \<longleftrightarrow> ri_raw_dim_eval s = ri_raw_dim_eval t"
  using ri_raw_dim_eval_sound ri_raw_dim_eval_complete by blast

lemma ri_word_exp_replicate:
  "ri_word_exp a (replicate n (b,s)) = (if b = a then (if s then int n else - int n) else 0)"
  by (induction n) (simp_all add: algebra_simps)

definition ri_raw_dim_power :: "'d \<Rightarrow> int \<Rightarrow> 'd ri_raw_dim" where
  "ri_raw_dim_power b z = ri_word_raw (replicate (nat (abs z)) (b, 0 \<le> z))"

lemma ri_raw_dim_power_exp [simp]:
  "dim2_old_exponents (ri_raw_dim_eval (ri_raw_dim_power b z)) a = (if b = a then z else 0)"
  unfolding ri_raw_dim_power_def
  by (cases "0 \<le> z") (simp_all add: ri_word_exp_replicate abs_if)

lemma ri_raw_dim_finite_expression:
  fixes f :: "'d \<Rightarrow> int"
  assumes "finite S"
  shows "\<exists>t. \<forall>b. dim2_old_exponents (ri_raw_dim_eval t) b = (if b \<in> S then f b else 0)"
  using assms
proof (induction S rule: finite_induct)
  case empty
  show ?case by (rule exI[of _ RIDimOne]) simp
next
  case (insert a S)
  obtain t where t: "\<forall>b. dim2_old_exponents (ri_raw_dim_eval t) b = (if b \<in> S then f b else 0)"
    using insert.IH by blast
  show ?case
  proof (rule exI[of _ "RIDimMul (ri_raw_dim_power a (f a)) t"], rule allI)
    fix b
    show "dim2_old_exponents (ri_raw_dim_eval (RIDimMul (ri_raw_dim_power a (f a)) t)) b =
        (if b \<in> insert a S then f b else 0)"
      using t[rule_format, of b] insert.hyps by (cases "a=b") auto
  qed
qed

theorem ri_raw_dim_eval_surj: "surj (ri_raw_dim_eval :: 'd ri_raw_dim \<Rightarrow> 'd dim2_old_dim)"
  unfolding surj_def
proof (rule allI)
  fix D :: "'d dim2_old_dim"
  have ex: "\<exists>t::'d ri_raw_dim. \<forall>b. dim2_old_exponents (ri_raw_dim_eval t) b =
      (if b \<in> {a. dim2_old_exponents D a \<noteq> 0} then dim2_old_exponents D b else 0)"
    by (rule ri_raw_dim_finite_expression, rule dim2_old_exponents_finite)
  obtain t :: "'d ri_raw_dim" where t:
    "\<forall>b. dim2_old_exponents (ri_raw_dim_eval t) b =
      (if b \<in> {a. dim2_old_exponents D a \<noteq> 0} then dim2_old_exponents D b else 0)"
    using ex by blast
  have ev: "ri_raw_dim_eval t = D"
  proof (rule dim2_old_dim_ext)
    fix b :: 'd
    have at: "dim2_old_exponents (ri_raw_dim_eval t) b =
      (if b \<in> {a. dim2_old_exponents D a \<noteq> 0} then dim2_old_exponents D b else 0)"
      by (rule t[rule_format])
    show "dim2_old_exponents (ri_raw_dim_eval t) b = dim2_old_exponents D b"
      using at by (cases "dim2_old_exponents D b = 0") simp_all
  qed
  show "\<exists>x::'d ri_raw_dim. D = ri_raw_dim_eval x"
    by (rule exI[of _ t], rule sym[OF ev])
qed

section \<open>Quotient classes and the induced bijection\<close>

text \<open>Use explicit equivalence classes to match the paper's set-level
  quotient. The existing type dim2_old_dim and its operations are unchanged.\<close>

definition ri_dim_class :: "'d ri_raw_dim \<Rightarrow> 'd ri_raw_dim set" where
  "ri_dim_class t = {u. ri_dim_cong t u}"

definition ri_dim_classes :: "'d ri_raw_dim set set" where
  "ri_dim_classes = range ri_dim_class"

lemma ri_dim_class_eq:
  "ri_dim_class s = ri_dim_class t \<longleftrightarrow> ri_dim_cong s t"
proof
  assume eq: "ri_dim_class s = ri_dim_class t"
  have "t \<in> ri_dim_class t" unfolding ri_dim_class_def by (simp add: ri_dim_cong.dc_refl)
  then have "t \<in> ri_dim_class s" using eq by simp
  then show "ri_dim_cong s t" unfolding ri_dim_class_def by simp
next
  assume c: "ri_dim_cong s t"
  have d: "ri_dim_cong t s" by (rule ri_dim_cong.dc_sym[OF c])
  show "ri_dim_class s = ri_dim_class t"
  proof (rule set_eqI)
    fix u
    show "(u \<in> ri_dim_class s) = (u \<in> ri_dim_class t)"
    proof
      assume "u \<in> ri_dim_class s"
      then have su: "ri_dim_cong s u" by (simp only: ri_dim_class_def mem_Collect_eq)
      have tu: "ri_dim_cong t u" by (rule ri_dim_cong.dc_trans[OF d su])
      then show "u \<in> ri_dim_class t" by (simp only: ri_dim_class_def mem_Collect_eq)
    next
      assume "u \<in> ri_dim_class t"
      then have tu: "ri_dim_cong t u" by (simp only: ri_dim_class_def mem_Collect_eq)
      have su: "ri_dim_cong s u" by (rule ri_dim_cong.dc_trans[OF c tu])
      then show "u \<in> ri_dim_class s" by (simp only: ri_dim_class_def mem_Collect_eq)
    qed
  qed
qed

definition ri_dim_class_eval :: "'d ri_raw_dim set \<Rightarrow> 'd dim2_old_dim" where
  "ri_dim_class_eval C = (THE D. \<exists>t. ri_dim_class t = C \<and> ri_raw_dim_eval t = D)"

lemma ri_dim_class_eval_class [simp]:
  "ri_dim_class_eval (ri_dim_class t) = ri_raw_dim_eval t"
  unfolding ri_dim_class_eval_def
proof (rule the_equality)
  show "\<exists>u. ri_dim_class u = ri_dim_class t \<and> ri_raw_dim_eval u = ri_raw_dim_eval t" by blast
next
  fix D
  assume "\<exists>u. ri_dim_class u = ri_dim_class t \<and> ri_raw_dim_eval u = D"
  then show "D = ri_raw_dim_eval t" using ri_dim_class_eq ri_raw_dim_eval_sound by blast
qed

theorem ri_dim_class_eval_bij:
  "bij_betw (ri_dim_class_eval :: 'd ri_raw_dim set \<Rightarrow> 'd dim2_old_dim) ri_dim_classes UNIV"
proof (rule bij_betw_imageI)
  show "inj_on (ri_dim_class_eval :: 'd ri_raw_dim set \<Rightarrow> 'd dim2_old_dim) ri_dim_classes"
  proof (rule inj_onI)
    fix C E :: "'d ri_raw_dim set"
    assume C: "C \<in> ri_dim_classes"
      and E: "E \<in> ri_dim_classes"
      and eq: "ri_dim_class_eval C = ri_dim_class_eval E"
    obtain s :: "'d ri_raw_dim" where s: "C = ri_dim_class s"
      using C unfolding ri_dim_classes_def by blast
    obtain t :: "'d ri_raw_dim" where t: "E = ri_dim_class t"
      using E unfolding ri_dim_classes_def by blast
    have ev: "ri_raw_dim_eval s = ri_raw_dim_eval t"
      using eq by (simp only: s t ri_dim_class_eval_class)
    have cong: "ri_dim_cong s t"
      by (rule ri_raw_dim_eval_complete[OF ev])
    have classes: "ri_dim_class s = ri_dim_class t"
      by (rule iffD2[OF ri_dim_class_eq cong])
    show "C = E" unfolding s t by (rule classes)
  qed
next
  show "ri_dim_class_eval ` (ri_dim_classes :: 'd ri_raw_dim set set) = (UNIV :: 'd dim2_old_dim set)"
  proof (rule equalityI)
    show "ri_dim_class_eval ` (ri_dim_classes :: 'd ri_raw_dim set set) \<subseteq> (UNIV :: 'd dim2_old_dim set)"
      by (rule subset_UNIV)
  next
    show "(UNIV :: 'd dim2_old_dim set) \<subseteq> ri_dim_class_eval ` (ri_dim_classes :: 'd ri_raw_dim set set)"
    proof (rule subsetI)
      fix D :: "'d dim2_old_dim"
      assume "D \<in> (UNIV :: 'd dim2_old_dim set)"
      have surj: "surj (ri_raw_dim_eval :: 'd ri_raw_dim \<Rightarrow> 'd dim2_old_dim)"
        by (rule ri_raw_dim_eval_surj)
      have ex: "\<exists>t::'d ri_raw_dim. D = ri_raw_dim_eval t"
        by (rule surjD[OF surj])
      obtain t :: "'d ri_raw_dim" where t: "D = ri_raw_dim_eval t"
        using ex by blast
      have member: "ri_dim_class t \<in> (ri_dim_classes :: 'd ri_raw_dim set set)"
        unfolding ri_dim_classes_def by (rule rangeI)
      have ev: "ri_dim_class_eval (ri_dim_class t) = D"
        by (rule trans[OF ri_dim_class_eval_class sym[OF t]])
      have img: "ri_dim_class_eval (ri_dim_class t) \<in> ri_dim_class_eval ` (ri_dim_classes :: 'd ri_raw_dim set set)"
        by (rule imageI[OF member])
      show "D \<in> ri_dim_class_eval ` (ri_dim_classes :: 'd ri_raw_dim set set)"
        using img by (simp only: ev)
    qed
  qed
qed

definition ri_dim_class_mul :: "'d ri_raw_dim set \<Rightarrow> 'd ri_raw_dim set \<Rightarrow> 'd ri_raw_dim set" where
  "ri_dim_class_mul C E = {z. \<exists>x\<in>C. \<exists>y\<in>E. ri_dim_cong (RIDimMul x y) z}"

definition ri_dim_class_inv :: "'d ri_raw_dim set \<Rightarrow> 'd ri_raw_dim set" where
  "ri_dim_class_inv C = {z. \<exists>x\<in>C. ri_dim_cong (RIDimInv x) z}"

lemma ri_dim_class_mul_rep [simp]:
  "ri_dim_class_mul (ri_dim_class s) (ri_dim_class t) = ri_dim_class (RIDimMul s t)"
proof (rule set_eqI)
  fix z
  show "(z \<in> ri_dim_class_mul (ri_dim_class s) (ri_dim_class t)) = (z \<in> ri_dim_class (RIDimMul s t))"
  proof
    assume "z \<in> ri_dim_class_mul (ri_dim_class s) (ri_dim_class t)"
    then obtain x y where x: "ri_dim_cong s x" and y: "ri_dim_cong t y"
      and z: "ri_dim_cong (RIDimMul x y) z"
      unfolding ri_dim_class_mul_def ri_dim_class_def by blast
    have "ri_dim_cong (RIDimMul s t) (RIDimMul x y)" by (rule ri_dim_cong.dc_mul[OF x y])
    also have "ri_dim_cong (RIDimMul x y) z" by (rule z)
    finally have "ri_dim_cong (RIDimMul s t) z" .
    then show "z \<in> ri_dim_class (RIDimMul s t)" unfolding ri_dim_class_def by simp
  next
    assume "z \<in> ri_dim_class (RIDimMul s t)"
    then have z: "ri_dim_cong (RIDimMul s t) z" unfolding ri_dim_class_def by simp
    show "z \<in> ri_dim_class_mul (ri_dim_class s) (ri_dim_class t)"
      unfolding ri_dim_class_mul_def ri_dim_class_def
      using z ri_dim_cong.dc_refl[of s] ri_dim_cong.dc_refl[of t] by blast
  qed
qed

lemma ri_dim_class_inv_rep [simp]:
  "ri_dim_class_inv (ri_dim_class t) = ri_dim_class (RIDimInv t)"
proof (rule set_eqI)
  fix z
  show "(z \<in> ri_dim_class_inv (ri_dim_class t)) = (z \<in> ri_dim_class (RIDimInv t))"
  proof
    assume "z \<in> ri_dim_class_inv (ri_dim_class t)"
    then obtain x where x: "ri_dim_cong t x" and z: "ri_dim_cong (RIDimInv x) z"
      unfolding ri_dim_class_inv_def ri_dim_class_def by blast
    have "ri_dim_cong (RIDimInv t) (RIDimInv x)" by (rule ri_dim_cong.dc_inv[OF x])
    also have "ri_dim_cong (RIDimInv x) z" by (rule z)
    finally have "ri_dim_cong (RIDimInv t) z" .
    then show "z \<in> ri_dim_class (RIDimInv t)" unfolding ri_dim_class_def by simp
  next
    assume "z \<in> ri_dim_class (RIDimInv t)"
    then have z: "ri_dim_cong (RIDimInv t) z" unfolding ri_dim_class_def by simp
    show "z \<in> ri_dim_class_inv (ri_dim_class t)"
      unfolding ri_dim_class_inv_def ri_dim_class_def using z ri_dim_cong.dc_refl[of t] by blast
  qed
qed

theorem ri_dim_class_eval_mul:
  assumes "C \<in> ri_dim_classes" "E \<in> ri_dim_classes"
  shows "ri_dim_class_mul C E \<in> ri_dim_classes"
    "ri_dim_class_eval (ri_dim_class_mul C E) = dim2_old_dim_mul (ri_dim_class_eval C) (ri_dim_class_eval E)"
  using assms unfolding ri_dim_classes_def by auto

theorem ri_dim_class_eval_inv:
  assumes "C \<in> ri_dim_classes"
  shows "ri_dim_class_inv C \<in> ri_dim_classes"
    "ri_dim_class_eval (ri_dim_class_inv C) = dim2_old_dim_inv (ri_dim_class_eval C)"
  using assms unfolding ri_dim_classes_def by auto

lemma ri_dim_class_eval_unit: "ri_dim_class_eval (ri_dim_class RIDimOne) = dim2_old_dim_one" by simp
lemma ri_dim_class_eval_base: "ri_dim_class_eval (ri_dim_class (RIDimBase b)) = dim2_old_dim_base b" by simp

section \<open>Empty base set within a nonempty HOL carrier\<close>

fun ri_raw_dim_bases :: "'d ri_raw_dim \<Rightarrow> 'd set" where
  "ri_raw_dim_bases RIDimOne = {}"
| "ri_raw_dim_bases (RIDimBase b) = {b}"
| "ri_raw_dim_bases (RIDimMul s t) = ri_raw_dim_bases s \<union> ri_raw_dim_bases t"
| "ri_raw_dim_bases (RIDimInv t) = ri_raw_dim_bases t"

lemma ri_raw_dim_exponents_outside:
  assumes "b \<notin> ri_raw_dim_bases t"
  shows "dim2_old_exponents (ri_raw_dim_eval t) b = 0"
  using assms by (induction t) auto

lemma ri_raw_dim_empty_base:
  assumes "ri_raw_dim_bases t = {}"
  shows "ri_dim_cong t RIDimOne"
proof (rule ri_raw_dim_zero, rule dim2_old_dim_ext)
  fix b
  show "dim2_old_exponents (ri_raw_dim_eval t) b = dim2_old_exponents dim2_old_dim_one b"
    using ri_raw_dim_exponents_outside[of b t] assms by simp
qed

thm_oracles ri_raw_dim_cong_iff
thm_oracles ri_raw_dim_eval_surj
thm_oracles ri_dim_class_eval_bij
thm_oracles ri_dim_class_eval_mul
thm_oracles ri_dim_class_eval_inv

end
