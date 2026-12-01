theory RI_Poly_Slices
  imports RI_Poly_Evaluation "HOL-Computational_Algebra.Polynomial"
begin

text \<open>Coefficient extraction in one variable from the existing signed
  expansion lists. The residual monomial deletes that variable, but retains
  all other multiplicities. No injective encoding of variable names is used.\<close>

definition ri_drop where
  "ri_drop x m = filter_mset (\<lambda>y. y \<noteq> x) m"

lemma ri_drop_count [simp]:
  "count (ri_drop x m) y = (if y = x then 0 else count m y)"
  by (simp add: ri_drop_def count_filter_mset)

lemma ri_drop_support:
  "set_mset (ri_drop x m) = set_mset m - {x}"
  by (auto simp: ri_drop_def)

lemma ri_drop_reconstruct:
  "(count m x = count n x \<and> ri_drop x m = ri_drop x n) \<longleftrightarrow> m = n"
proof
  assume h: "count m x = count n x \<and> ri_drop x m = ri_drop x n"
  show "m = n"
  proof (rule multiset_eqI)
    fix y
    show "count m y = count n y"
    proof (cases "y = x")
      case True
      have cx: "count m x = count n x" by (rule conjunct1[OF h])
      show ?thesis using cx True by simp
    next
      case False
      have drops: "ri_drop x m = ri_drop x n" by (rule conjunct2[OF h])
      have d: "count (ri_drop x m) y = count (ri_drop x n) y"
        by (simp only: drops)
      from d show ?thesis by (simp only: ri_drop_count False if_False)
    qed
  qed
next
  assume "m = n"
  then show "count m x = count n x \<and> ri_drop x m = ri_drop x n" by simp
qed

lemma ri_monomial_update:
  "ri_monomial_eval (u(x := t)) m =
     t ^ count m x * ri_monomial_eval u (ri_drop x m)"
proof (induction m)
  case empty
  show ?case by (simp add: ri_monomial_eval_def ri_drop_def)
next
  case (add a m)
  show ?case using add.IH
    by (cases "a = x") (simp_all add: ri_monomial_eval_def ri_drop_def power_Suc algebra_simps)
qed

fun ri_slice :: "'v \<Rightarrow> nat \<Rightarrow> ('v multiset \<times> 'c) list \<Rightarrow>
    ('v multiset \<times> 'c) list" where
  "ri_slice x n [] = []"
| "ri_slice x n (z # zs) =
     (if count (fst z) x = n then (ri_drop x (fst z), snd z) # ri_slice x n zs
      else ri_slice x n zs)"

lemma ri_slice_lcoeff:
  "ri_lcoeff (ri_slice x (count m x) xs) (ri_drop x m) = ri_lcoeff xs m"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons z zs)
  have key: "(count (fst z) x = count m x \<and> ri_drop x (fst z) = ri_drop x m)
      \<longleftrightarrow> fst z = m"
    by (rule ri_drop_reconstruct)
  show ?case using key
    by (cases "count (fst z) x = count m x"; cases "ri_drop x (fst z) = ri_drop x m")
       (simp_all add: Cons.IH)
qed

definition ri_list_on where
  "ri_list_on A xs \<longleftrightarrow> (\<forall>z\<in>set xs. set_mset (fst z) \<subseteq> A)"

lemma ri_slice_on:
  assumes "ri_list_on (insert x A) xs"
  shows "ri_list_on A (ri_slice x n xs)"
  using assms by (induction xs) (auto simp: ri_list_on_def ri_drop_support)

lemma ri_weight_empty_vars:
  assumes on: "ri_list_on {} xs"
  shows "ri_weight w xs = ri_lcoeff xs {#} * w {#}"
proof -
  have sub: "fst ` set xs \<subseteq> {{#}}"
  proof
    fix m assume "m \<in> fst ` set xs"
    then obtain z where z: "z \<in> set xs" and m: "m = fst z" by blast
    have "set_mset (fst z) \<subseteq> {}" using on z unfolding ri_list_on_def by blast
    then have "fst z = {#}" by simp
    then show "m \<in> {{#}}" using m by simp
  qed
  have "ri_weight w xs = (\<Sum>m\<in>{{#}}. ri_lcoeff xs m * w m)"
    by (rule ri_weight_group[OF _ sub]) simp
  then show ?thesis by simp
qed

text \<open>Specialization of all variables except x yields an ordinary HOL
  univariate polynomial. Its nth coefficient is the evaluation of the nth
  residual slice, including all cancellations within that slice.\<close>

fun ri_univar :: "'v \<Rightarrow> ('v \<Rightarrow> 'c::comm_ring_1) \<Rightarrow>
    ('v multiset \<times> 'c) list \<Rightarrow> 'c poly" where
  "ri_univar x u [] = 0"
| "ri_univar x u (z # zs) =
     monom (snd z * ri_monomial_eval u (ri_drop x (fst z))) (count (fst z) x)
     + ri_univar x u zs"

lemma ri_univar_coeff:
  "coeff (ri_univar x u xs) n = ri_weight (ri_monomial_eval u) (ri_slice x n xs)"
  by (induction xs) (simp_all add: coeff_monom)

lemma ri_univar_eval:
  "poly (ri_univar x u xs) t = ri_weight (ri_monomial_eval (u(x := t))) xs"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons a xs)
  have upd: "ri_monomial_eval (u(x := t)) (fst a) =
      t ^ count (fst a) x * ri_monomial_eval u (ri_drop x (fst a))"
    by (rule ri_monomial_update)
  have "poly (ri_univar x u (a # xs)) t =
      (snd a * ri_monomial_eval u (ri_drop x (fst a))) * t ^ count (fst a) x
      + poly (ri_univar x u xs) t"
    by (simp only: ri_univar.simps poly_add poly_monom)
  also have "... = snd a * (t ^ count (fst a) x * ri_monomial_eval u (ri_drop x (fst a)))
      + ri_weight (ri_monomial_eval (u(x := t))) xs"
    by (simp only: Cons.IH mult.assoc mult.left_commute mult.commute)
  also have "... = ri_weight (ri_monomial_eval (u(x := t))) (a # xs)"
    by (simp only: ri_weight_Cons upd)
  finally show ?case .
qed

end
