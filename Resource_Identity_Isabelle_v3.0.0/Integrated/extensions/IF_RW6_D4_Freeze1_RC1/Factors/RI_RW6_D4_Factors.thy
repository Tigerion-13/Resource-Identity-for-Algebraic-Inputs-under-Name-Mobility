theory RI_RW6_D4_Factors
  imports "RI_RW6_D4_Align.RI_RW6_D4_Align"
begin

text \<open>Nonempty chains over the actual polynomial datatype. The list of
  pairs retains the monomial chosen in each factor. No expansion of a unit or
  empty input is added to RI.\<close>
fun rw4_pchain :: "('a,int) ri_expr \<Rightarrow> ('a,int) ri_expr list \<Rightarrow> ('a,int) ri_expr" where
  "rw4_pchain p [] = p"
| "rw4_pchain p (q#qs) = RI_Times p (rw4_pchain q qs)"

lemma rw4_pchain_vars:
  "ri_expr_vars (rw4_pchain p ps) = ri_expr_vars p \<union> \<Union>(ri_expr_vars ` set ps)"
  by (induction ps arbitrary: p) auto

lemma rw4_pchain_linear_tail:
  assumes "rw3_linear (rw4_pchain p ps)" "q \<in> set (p#ps)"
  shows "rw3_linear q"
  using assms by (induction ps arbitrary: p) auto

lemma rw4_pchain_coeff:
  assumes lin: "rw3_linear (rw4_pchain p (map fst xs))"
    and nz: "ri_coeff p m \<noteq> 0"
    and rest: "\<forall>(q,n)\<in>set xs. ri_coeff q n \<noteq> 0"
  shows "ri_coeff (rw4_pchain p (map fst xs)) (m + sum_list (map snd xs)) =
      ri_coeff p m * prod_list (map (\<lambda>(q,n). ri_coeff q n) xs) \<and>
      ri_coeff (rw4_pchain p (map fst xs)) (m + sum_list (map snd xs)) \<noteq> 0"
  using lin nz rest
proof (induction xs arbitrary: p m)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  obtain q n where a: "a=(q,n)" by (cases a) auto
  have l: "rw3_linear (RI_Times p (rw4_pchain q (map fst xs)))"
    using Cons.prems(1) by (simp only: a list.map fst_conv rw4_pchain.simps)
  have lq: "rw3_linear (rw4_pchain q (map fst xs))" using l by simp
  have nq: "ri_coeff q n \<noteq> 0" using Cons.prems(3) unfolding a by simp
  have rr: "\<forall>(r,k)\<in>set xs. ri_coeff r k \<noteq> 0" using Cons.prems(3) by simp
  note ih = Cons.IH[OF lq nq rr]
  have tail: "ri_coeff (rw4_pchain q (map fst xs)) (n + sum_list (map snd xs)) =
      ri_coeff q n * prod_list (map (\<lambda>(r,k). ri_coeff r k) xs)"
    by (rule conjunct1[OF ih])
  have tn: "ri_coeff (rw4_pchain q (map fst xs)) (n + sum_list (map snd xs)) \<noteq> 0"
    by (rule conjunct2[OF ih])
  have coeff_step: "ri_coeff (RI_Times p (rw4_pchain q (map fst xs))) (m + (n + sum_list (map snd xs))) =
      ri_coeff p m * ri_coeff (rw4_pchain q (map fst xs)) (n + sum_list (map snd xs))"
    by (rule rw3_product_coeff_factor[OF l Cons.prems(2) tn])
  have nonzero: "ri_coeff p m * ri_coeff (rw4_pchain q (map fst xs)) (n + sum_list (map snd xs)) \<noteq> 0"
    using Cons.prems(2) tn by simp
  show ?case using coeff_step tail nonzero by (simp add: a)
qed

fun rw4_support_chain :: "'a set set \<Rightarrow> 'a set set list \<Rightarrow> 'a set set" where
  "rw4_support_chain A [] = A"
| "rw4_support_chain A (B#Bs) = rw3_join_support A (rw4_support_chain B Bs)"

lemma rw4_pchain_support:
  assumes "rw3_linear (rw4_pchain p ps)"
  shows "rw3_support (rw4_pchain p ps) = rw4_support_chain (rw3_support p) (map rw3_support ps)"
  using assms
proof (induction ps arbitrary: p)
  case Nil
  show ?case by simp
next
  case (Cons q qs)
  have l: "rw3_linear (RI_Times p (rw4_pchain q qs))" using Cons.prems by simp
  have t: "rw3_linear (rw4_pchain q qs)" using l by simp
  show ?case by (simp only: rw4_pchain.simps rw3_support_times[OF l] Cons.IH[OF t] list.map rw4_support_chain.simps)
qed

(* Projection onto one block of a product of two nonempty disjoint support
   families is the actual B04 theorem. This version makes the chain interface explicit. *)
lemma rw4_pchain_project_head:
  assumes lin: "rw3_linear (rw4_pchain p (q#qs))"
  shows "(\<lambda>M. M \<inter> ri_expr_vars p) ` rw3_support (rw4_pchain p (q#qs)) = rw3_support p"
proof -
  have l: "rw3_linear (RI_Times p (rw4_pchain q qs))" using lin by simp
  have a: "rw3_linear p" and b: "rw3_linear (rw4_pchain q qs)" and d: "ri_expr_vars p \<inter> ri_expr_vars (rw4_pchain q qs) = {}" using l by simp_all
  have sa: "\<Union>(rw3_support p) = ri_expr_vars p" by (rule rw3_support_carrier[OF a])
  have sb: "\<Union>(rw3_support (rw4_pchain q qs)) = ri_expr_vars (rw4_pchain q qs)" by (rule rw3_support_carrier[OF b])
  show ?thesis unfolding rw4_pchain.simps rw3_support_times[OF l]
    apply (rule rw3_project_join)
    using d sa sb rw3_support_nonempty[OF b] by auto
qed


(* The product chain really represents the flattened input's polynomial, not
   just an unrelated list. The factor polynomials use the parent's role labels. *)
definition rw4_factor_polys where
  "rw4_factor_polys b g e = map (\<lambda>(p,t). ri_reindex (g \<circ> (\<lambda>r. p@r)) (ri_occ_expr t)) (rw4_flat b e)"

lemma rw4_factor_polys_nonempty: "rw4_factor_polys b g e \<noteq> []"
  unfolding rw4_factor_polys_def by (simp add: rw4_flat_nonempty)

lemma rw4_factor_polys_prefix:
  "map (\<lambda>(p,t). ri_reindex (g \<circ> (\<lambda>r. p@r)) (ri_occ_expr t))
    (map (\<lambda>(p,t). (a#p,t)) xs) =
    map (\<lambda>(p,t). ri_reindex ((g \<circ> Cons a) \<circ> (\<lambda>r. p@r)) (ri_occ_expr t)) xs"
  by (induction xs) (auto simp: comp_def split: prod.splits)

lemma rw4_flat_eval:
  fixes g :: "bool list \<Rightarrow> 'a" and v :: "'a \<Rightarrow> int"
  shows "ri_eval v (ri_reindex g (ri_occ_expr e)) =
     (if b then sum_list (map (ri_eval v) (rw4_factor_polys b g e))
      else prod_list (map (ri_eval v) (rw4_factor_polys b g e)))"
proof -
  have prod_append: "prod_list (xs@ys) = prod_list xs * prod_list ys"
    for xs ys :: "int list"
    by (induction xs) (simp_all add: mult.assoc)
  (* Keep the factor-polynomial list abstract during the input induction.
     The existing prefix lemma rewrites the nested maps before map_map or
     comp_def can turn them into nested product case expressions. *)
  have leaf: "rw4_factor_polys c h (RILeaf a) =
      [ri_reindex h (ri_occ_expr (RILeaf a))]"
    for c :: bool and h :: "bool list \<Rightarrow> 'a" and a :: ri_name
    by (simp add: rw4_factor_polys_def comp_def)
  have neg: "rw4_factor_polys c h (RINeg t) =
      [ri_reindex h (ri_occ_expr (RINeg t))]"
    for c :: bool and h :: "bool list \<Rightarrow> 'a" and t :: ri_input
    by (simp add: rw4_factor_polys_def comp_def)
  have add_yes: "rw4_factor_polys True h (RIAdd t u) =
      rw4_factor_polys True (h \<circ> Cons False) t @
      rw4_factor_polys True (h \<circ> Cons True) u"
    for h :: "bool list \<Rightarrow> 'a" and t u :: ri_input
    by (simp only: rw4_factor_polys_def rw4_flat_simps if_True map_append
        rw4_factor_polys_prefix)
  have add_no: "rw4_factor_polys False h (RIAdd t u) =
      [ri_reindex h (ri_occ_expr (RIAdd t u))]"
    for h :: "bool list \<Rightarrow> 'a" and t u :: ri_input
    by (simp add: rw4_factor_polys_def comp_def)
  have mul_yes: "rw4_factor_polys True h (RIMul t u) =
      [ri_reindex h (ri_occ_expr (RIMul t u))]"
    for h :: "bool list \<Rightarrow> 'a" and t u :: ri_input
    by (simp add: rw4_factor_polys_def comp_def)
  have mul_no: "rw4_factor_polys False h (RIMul t u) =
      rw4_factor_polys False (h \<circ> Cons False) t @
      rw4_factor_polys False (h \<circ> Cons True) u"
    for h :: "bool list \<Rightarrow> 'a" and t u :: ri_input
    by (simp only: rw4_factor_polys_def rw4_flat_simps if_False map_append
        rw4_factor_polys_prefix)
  have sums: "ri_eval v (ri_reindex g (ri_occ_expr e)) =
      sum_list (map (ri_eval v) (rw4_factor_polys True g e))"
    by (nominal_induct e arbitrary: g rule: ri_input.strong_induct)
       (simp_all add: leaf neg add_yes mul_yes ri_reindex_comp)
  have prods: "ri_eval v (ri_reindex g (ri_occ_expr e)) =
      prod_list (map (ri_eval v) (rw4_factor_polys False g e))"
    by (nominal_induct e arbitrary: g rule: ri_input.strong_induct)
       (simp_all add: leaf neg add_no mul_no ri_reindex_comp prod_append)
  show ?thesis using sums prods by (cases b) simp_all
qed

lemma rw4_pchain_eval:
  "ri_eval v (rw4_pchain p ps) = ri_eval v p * prod_list (map (ri_eval v) ps)"
  by (induction ps arbitrary: p) simp_all

lemma rw4_flat_product_poly:
  fixes g :: "bool list \<Rightarrow> 'a" and e :: ri_input
    and ps :: "('a,int) ri_expr list"
  defines "ps \<equiv> rw4_factor_polys False g e"
  shows "ri_poly_eq (ri_reindex g (ri_occ_expr e)) (rw4_pchain (hd ps) (tl ps))"
proof -
  have ne: "ps \<noteq> []" unfolding ps_def by (rule rw4_factor_polys_nonempty)
  obtain p qs where ps: "ps=p#qs" using ne by (cases ps) auto
  show ?thesis unfolding rw6_int_poly_eval_iff
  proof (rule allI)
    fix v
    have eq: "ri_eval v (ri_reindex g (ri_occ_expr e)) = prod_list (map (ri_eval v) ps)"
    proof -
      have ev: "ri_eval v (ri_reindex g (ri_occ_expr e)) =
          prod_list (map (ri_eval v) (rw4_factor_polys False g e))"
        by (rule rw4_flat_eval[where b=False, unfolded if_False])
      show ?thesis unfolding ps_def by (fact ev)
    qed
    show "ri_eval v (ri_reindex g (ri_occ_expr e)) = ri_eval v (rw4_pchain (hd ps) (tl ps))"
      using eq by (simp add: ps rw4_pchain_eval)
  qed
qed

(* Uniform factor-sign result, strengthened from support-only to all actual
   multiset coefficients. The total-product premise remains explicit. *)
lemma rw4_coeff_sign_ratio:
  fixes P Q :: "'i \<Rightarrow> ('a,int) ri_expr"
  assumes fin: "finite I"
    and pl: "\<And>i. i\<in>I \<Longrightarrow> rw3_linear (P i)"
    and ql: "\<And>i. i\<in>I \<Longrightarrow> rw3_linear (Q i)"
    and sup: "\<And>i m. i\<in>I \<Longrightarrow> (ri_coeff (P i) m \<noteq> 0) = (ri_coeff (Q i) m \<noteq> 0)"
    and total: "\<And>u. (\<forall>i\<in>I. ri_coeff (P i) (u i) \<noteq> 0) \<Longrightarrow>
       (\<Prod>i\<in>I. ri_coeff (P i) (u i)) = (\<Prod>i\<in>I. ri_coeff (Q i) (u i))"
  shows "\<exists>eps::'i\<Rightarrow>int. (\<forall>i\<in>I. eps i=1 \<or> eps i= -1) \<and>
    (\<Prod>i\<in>I. eps i)=1 \<and>
    (\<forall>i\<in>I. \<forall>m. ri_coeff (P i) m = eps i * ri_coeff (Q i) m)"
proof -
  let ?S = "\<lambda>i. {m. ri_coeff (P i) m \<noteq> 0}"
  have nonempty: "?S i \<noteq> {}" if i: "i\<in>I" for i
    using rw3_linear_nonzero[OF pl[OF i]] by blast
  have ps: "ri_coeff (P i) m=1 \<or> ri_coeff (P i) m= -1"
    if i: "i\<in>I" and m: "m\<in>?S i" for i m
    using rw3_linear_coeff_properties[OF pl[OF i]] m by blast
  have qs: "ri_coeff (Q i) m=1 \<or> ri_coeff (Q i) m= -1"
    if i: "i\<in>I" and m: "m\<in>?S i" for i m
  proof -
    have nz: "ri_coeff (P i) m \<noteq> 0" using m by simp
    have nq: "ri_coeff (Q i) m \<noteq> 0" by (fact nz[unfolded sup[OF i, of m]])
    show ?thesis using rw3_linear_coeff_properties[OF ql[OF i] nq] by blast
  qed
  have prod: "(\<Prod>i\<in>I. ri_coeff (P i) (u i)) = (\<Prod>i\<in>I. ri_coeff (Q i) (u i))"
    if "\<forall>i\<in>I. u i\<in>?S i" for u
    proof (rule total)
    show "\<forall>i\<in>I. ri_coeff (P i) (u i) \<noteq> 0" using that by simp
  qed
  have ratio: "\<exists>eps::'i\<Rightarrow>int. (\<forall>i\<in>I. eps i=1 \<or> eps i= -1) \<and>
    (\<Prod>i\<in>I. eps i)=1 \<and>
    (\<forall>i\<in>I. \<forall>m\<in>?S i. ri_coeff (P i) m=eps i * ri_coeff (Q i) m)"
  proof (rule rw3_product_sign_ratio[where I=I and S="?S" and P="\<lambda>i m. ri_coeff (P i) m" and Q="\<lambda>i m. ri_coeff (Q i) m"])
    show "finite I" by (rule fin)
  next
    fix i assume i: "i\<in>I"
    show "?S i \<noteq> {}" by (rule nonempty[OF i])
  next
    fix i m assume i: "i\<in>I" and m: "m\<in>?S i"
    show "ri_coeff (P i) m=1 \<or> ri_coeff (P i) m= -1" by (rule ps[OF i m])
  next
    fix i m assume i: "i\<in>I" and m: "m\<in>?S i"
    show "ri_coeff (Q i) m=1 \<or> ri_coeff (Q i) m= -1" by (rule qs[OF i m])
  next
    fix u assume u: "\<forall>i\<in>I. u i\<in>?S i"
    show "(\<Prod>i\<in>I. ri_coeff (P i) (u i)) = (\<Prod>i\<in>I. ri_coeff (Q i) (u i))"
      by (rule prod[OF u])
  qed
  from ratio obtain eps where es: "\<forall>i\<in>I. eps i=1 \<or> eps i= -1"
    and ep: "(\<Prod>i\<in>I. eps i)=1"
    and ec: "\<forall>i\<in>I. \<forall>m\<in>?S i. ri_coeff (P i) m=eps i * ri_coeff (Q i) m"
    by (elim exE conjE) (rule that; assumption)
  have all: "\<forall>i\<in>I. \<forall>m. ri_coeff (P i) m=eps i * ri_coeff (Q i) m"
  proof (intro ballI allI)
    fix i m assume i: "i\<in>I"
    show "ri_coeff (P i) m=eps i * ri_coeff (Q i) m"
    proof (cases "m\<in>?S i")
      case True
      have at: "\<forall>m\<in>?S i. ri_coeff (P i) m=eps i * ri_coeff (Q i) m" by (rule bspec[OF ec i])
      show ?thesis by (rule bspec[OF at True])
    next
      case False
      have p0: "ri_coeff (P i) m=0" using False by simp
      have q0: "ri_coeff (Q i) m=0" using sup[OF i, of m] p0 by simp
      show ?thesis by (simp only: p0 q0 mult_zero_right)
    qed
  qed
  show ?thesis by (rule exI[where x=eps], rule conjI[OF es], rule conjI[OF ep all])
qed


lemma rw4_join_comm:
  "rw3_join_support M N = rw3_join_support N M"
  unfolding rw3_join_support_def by (auto simp: Un_commute)

lemma rw4_pchain_project_tail:
  assumes lin: "rw3_linear (rw4_pchain p (q#qs))"
  shows "(\<lambda>M. M \<inter> ri_expr_vars (rw4_pchain q qs)) ` rw3_support (rw4_pchain p (q#qs)) = rw3_support (rw4_pchain q qs)"
proof -
  have l: "rw3_linear (RI_Times p (rw4_pchain q qs))" using lin by simp
  have a: "rw3_linear p" and b: "rw3_linear (rw4_pchain q qs)"
    and d: "ri_expr_vars p \<inter> ri_expr_vars (rw4_pchain q qs) = {}" using l by simp_all
  have sa: "\<Union>(rw3_support p) = ri_expr_vars p" by (rule rw3_support_carrier[OF a])
  have sb: "\<Union>(rw3_support (rw4_pchain q qs)) = ri_expr_vars (rw4_pchain q qs)" by (rule rw3_support_carrier[OF b])
  have proj: "(\<lambda>M. M \<inter> ri_expr_vars (rw4_pchain q qs)) `
    rw3_join_support (rw3_support (rw4_pchain q qs)) (rw3_support p) = rw3_support (rw4_pchain q qs)"
  proof (rule rw3_project_join)
    show "\<Union>(rw3_support (rw4_pchain q qs)) \<subseteq> ri_expr_vars (rw4_pchain q qs)" unfolding sb by (rule subset_refl)
    show "\<Union>(rw3_support p) \<inter> ri_expr_vars (rw4_pchain q qs) = {}" unfolding sa by (fact d)
    show "rw3_support p \<noteq> {}" by (rule rw3_support_nonempty[OF a])
  qed
  show ?thesis unfolding rw4_pchain.simps rw3_support_times[OF l]
    by (fact proj[unfolded rw4_join_comm[of "rw3_support (rw4_pchain q qs)" "rw3_support p"]])
qed

lemma rw4_pchain_factor_vars:
  assumes "r\<in>set (p#ps)"
  shows "ri_expr_vars r \<subseteq> ri_expr_vars (rw4_pchain p ps)"
  using assms unfolding rw4_pchain_vars by auto

lemma rw4_project_comp:
  assumes "A\<subseteq>B"
  shows "(\<lambda>M. M\<inter>A) ` ((\<lambda>M. M\<inter>B) ` S) = (\<lambda>M. M\<inter>A) ` S"
proof -
  have ba: "B\<inter>A=A"
  proof (rule set_eqI, rule iffI)
    fix x assume hit: "x\<in>B\<inter>A"
    show "x\<in>A" by (rule IntD2[OF hit])
  next
    fix x assume hit: "x\<in>A"
    have xb: "x\<in>B" by (rule subsetD[OF assms hit])
    show "x\<in>B\<inter>A" by (rule IntI[OF xb hit])
  qed
  show ?thesis unfolding image_image
  proof (rule image_cong)
    show "S=S" by (rule refl)
    fix M assume "M\<in>S"
    show "(M\<inter>B)\<inter>A=M\<inter>A"
    proof -
      have "(M\<inter>B)\<inter>A=M\<inter>(B\<inter>A)" by (rule Int_assoc)
      also have "...=M\<inter>A" by (simp only: ba)
      finally show ?thesis .
    qed
  qed
qed

lemma rw4_pchain_project_factor:
  assumes lin: "rw3_linear (rw4_pchain p ps)" and mem: "r\<in>set (p#ps)"
  shows "(\<lambda>M. M\<inter>ri_expr_vars r) ` rw3_support (rw4_pchain p ps) = rw3_support r"
  using lin mem
proof (induction ps arbitrary: p)
  case Nil
  have rp: "r=p" using Nil.prems(2) by simp
  have lp: "rw3_linear p" using Nil.prems(1) by simp
  have eq: "M\<inter>ri_expr_vars p=M" if "M\<in>rw3_support p" for M
    using rw3_support_member[OF lp that] by auto
  show ?case unfolding rw4_pchain.simps rp using eq by auto
next
  case (Cons q qs)
  show ?case
  proof (cases "r=p")
    case True
    show ?thesis unfolding True by (rule rw4_pchain_project_head[OF Cons.prems(1)])
  next
    case False
    have mem: "r\<in>set (q#qs)" using Cons.prems(2) False by simp
    have lin: "rw3_linear (rw4_pchain q qs)" using Cons.prems(1) by simp
    have sub: "ri_expr_vars r \<subseteq> ri_expr_vars (rw4_pchain q qs)"
      by (rule rw4_pchain_factor_vars[OF mem])
    have a: "(\<lambda>M. M\<inter>ri_expr_vars r) ` rw3_support (rw4_pchain q qs) = rw3_support r"
      by (rule Cons.IH[OF lin mem])
    have b: "(\<lambda>M. M\<inter>ri_expr_vars (rw4_pchain q qs)) ` rw3_support (rw4_pchain p (q#qs)) = rw3_support (rw4_pchain q qs)"
      by (rule rw4_pchain_project_tail[OF Cons.prems(1)])
    have c: "(\<lambda>M. M\<inter>ri_expr_vars r) ` ((\<lambda>M. M\<inter>ri_expr_vars (rw4_pchain q qs)) ` rw3_support (rw4_pchain p (q#qs))) = rw3_support r"
      unfolding b by (fact a)
    show ?thesis by (fact c[unfolded rw4_project_comp[OF sub]])
  qed
qed

lemma rw4_squarefree_mset_unique:
  assumes a: "\<forall>x. count m x\<le>1" and b: "\<forall>x. count n x\<le>1" and eq: "set_mset m=set_mset n"
  shows "m=n"
proof (rule multiset_eqI)
  fix x
  have m: "count m x\<le>1" by (rule spec[OF a])
  have n: "count n x\<le>1" by (rule spec[OF b])
  have mem: "(x\<in>set_mset m) = (x\<in>set_mset n)" unfolding eq by (rule refl)
  have z: "(count m x=0) = (count n x=0)" using mem by (simp add: count_eq_zero_iff)
  show "count m x=count n x" using m n z by arith
qed

lemma rw4_support_nonzero_transport:
  assumes p: "rw3_linear p" and q: "rw3_linear q" and sup: "rw3_support p=rw3_support q"
    and nz: "ri_coeff p m\<noteq>0"
  shows "ri_coeff q m\<noteq>0"
proof -
  have s: "set_mset m\<in>rw3_support p" using nz unfolding rw3_support_def by blast
  have sq: "set_mset m\<in>rw3_support q" by (fact s[unfolded sup])
  obtain n where n: "ri_coeff q n\<noteq>0" and eq: "set_mset m=set_mset n"
    using sq unfolding rw3_support_def by blast
  have a: "\<forall>x. count m x\<le>1" using rw3_linear_coeff_properties[OF p nz] by blast
  have b: "\<forall>x. count n x\<le>1" using rw3_linear_coeff_properties[OF q n] by blast
  have mn: "m=n" by (rule rw4_squarefree_mset_unique[OF a b eq])
  show ?thesis unfolding mn by (fact n)
qed

lemma rw4_support_coeff_iff:
  assumes p: "rw3_linear p" and q: "rw3_linear q" and sup: "rw3_support p=rw3_support q"
  shows "(ri_coeff p m\<noteq>0) = (ri_coeff q m\<noteq>0)"
  by (rule iffI, rule rw4_support_nonzero_transport[OF p q sup], assumption,
      rule rw4_support_nonzero_transport[OF q p sup[symmetric]], assumption)

lemma rw4_prod_list_set:
  fixes f :: "'i\<Rightarrow>int"
  assumes "distinct xs"
  shows "prod_list (map f xs) = (\<Prod>i\<in>set xs. f i)"
  using assms by (induction xs) simp_all

lemma rw4_pchain_index_coeff:
  fixes P :: "'i\<Rightarrow>('a,int) ri_expr" and u :: "'i\<Rightarrow>'a multiset"
  assumes lin: "rw3_linear (rw4_pchain (P i) (map P is))"
    and nz: "\<forall>j\<in>set (i#is). ri_coeff (P j) (u j)\<noteq>0"
  shows "ri_coeff (rw4_pchain (P i) (map P is)) (sum_list (map u (i#is))) =
         prod_list (map (\<lambda>j. ri_coeff (P j) (u j)) (i#is))"
proof -
  let ?xs = "map (\<lambda>j. (P j,u j)) is"
  have fst: "map fst ?xs=map P is" by (simp add: map_map comp_def)
  have snd: "map snd ?xs=map u is" by (simp add: map_map comp_def)
  have co: "map (\<lambda>(q,n). ri_coeff q n) ?xs=map (\<lambda>j. ri_coeff (P j) (u j)) is"
    by (simp add: map_map comp_def)
  have l: "rw3_linear (rw4_pchain (P i) (map fst ?xs))" unfolding fst by (fact lin)
  have h: "ri_coeff (P i) (u i)\<noteq>0" using nz by simp
  have t: "\<forall>(q,n)\<in>set ?xs. ri_coeff q n\<noteq>0" using nz by auto
  have cc: "ri_coeff (rw4_pchain (P i) (map fst ?xs)) (u i + sum_list (map snd ?xs)) =
    ri_coeff (P i) (u i) * prod_list (map (\<lambda>(q,n). ri_coeff q n) ?xs)"
    by (rule conjunct1[OF rw4_pchain_coeff[OF l h t]])
  show ?thesis using cc by (simp only: fst snd co list.map sum_list.Cons prod_list.Cons)
qed

(* This discharges the total-product premise of the B04 sign theorem for
   nonempty aligned lists of actual linear RI expressions. It does not yet
   build the ordered list of aligned input factors from the graph partition. *)
lemma rw4_aligned_product_signs:
  fixes P Q :: "'i\<Rightarrow>('a,int) ri_expr"
  assumes distinct: "distinct (i#is)"
    and p: "rw3_linear (rw4_pchain (P i) (map P is))"
    and q: "rw3_linear (rw4_pchain (Q i) (map Q is))"
    and vars: "\<And>j. j\<in>set (i#is) \<Longrightarrow> ri_expr_vars (P j)=ri_expr_vars (Q j)"
    and eq: "ri_poly_eq (rw4_pchain (P i) (map P is)) (rw4_pchain (Q i) (map Q is))"
  shows "\<exists>eps::'i\<Rightarrow>int. (\<forall>j\<in>set (i#is). eps j=1 \<or> eps j= -1) \<and>
      (\<Prod>j\<in>set (i#is). eps j)=1 \<and>
      (\<forall>j\<in>set (i#is). \<forall>m. ri_coeff (P j) m=eps j * ri_coeff (Q j) m)"
proof -
  let ?I = "set (i#is)"
  let ?p = "rw4_pchain (P i) (map P is)"
  let ?q = "rw4_pchain (Q i) (map Q is)"
  have sup: "rw3_support ?p=rw3_support ?q" by (rule rw3_equal_poly_same_graph[OF eq])
  have mp: "P j\<in>set (P i#map P is)" if "j\<in>?I" for j using that by auto
  have mq: "Q j\<in>set (Q i#map Q is)" if "j\<in>?I" for j using that by auto
  have pl: "rw3_linear (P j)" if "j\<in>?I" for j by (rule rw4_pchain_linear_tail[OF p mp[OF that]])
  have ql: "rw3_linear (Q j)" if "j\<in>?I" for j by (rule rw4_pchain_linear_tail[OF q mq[OF that]])
  have equal: "rw3_support (P j)=rw3_support (Q j)" if j: "j\<in>?I" for j
  proof -
    have l: "(\<lambda>M. M\<inter>ri_expr_vars (P j)) ` rw3_support ?p = rw3_support (P j)"
      by (rule rw4_pchain_project_factor[OF p mp[OF j]])
    have r: "(\<lambda>M. M\<inter>ri_expr_vars (Q j)) ` rw3_support ?q = rw3_support (Q j)"
      by (rule rw4_pchain_project_factor[OF q mq[OF j]])
    have l': "(\<lambda>M. M\<inter>ri_expr_vars (Q j)) ` rw3_support ?q = rw3_support (P j)"
      by (fact l[unfolded vars[OF j] sup])
    show ?thesis by (rule trans[OF l'[symmetric] r])
  qed
  have supports: "(ri_coeff (P j) m\<noteq>0) = (ri_coeff (Q j) m\<noteq>0)" if j: "j\<in>?I" for j m
    by (rule rw4_support_coeff_iff[OF pl[OF j] ql[OF j] equal[OF j]])
  have total: "(\<Prod>j\<in>?I. ri_coeff (P j) (u j)) = (\<Prod>j\<in>?I. ri_coeff (Q j) (u j))"
    if nz: "\<forall>j\<in>?I. ri_coeff (P j) (u j)\<noteq>0" for u
  proof -
    have nz': "\<forall>j\<in>?I. ri_coeff (Q j) (u j)\<noteq>0"
    proof (rule ballI)
      fix j assume j: "j\<in>?I"
      have n: "ri_coeff (P j) (u j)\<noteq>0" by (rule bspec[OF nz j])
      show "ri_coeff (Q j) (u j)\<noteq>0" by (fact n[unfolded supports[OF j, of "u j"]])
    qed
    have a: "ri_coeff ?p (sum_list (map u (i#is))) = prod_list (map (\<lambda>j. ri_coeff (P j) (u j)) (i#is))"
      by (rule rw4_pchain_index_coeff[OF p nz])
    have b: "ri_coeff ?q (sum_list (map u (i#is))) = prod_list (map (\<lambda>j. ri_coeff (Q j) (u j)) (i#is))"
      by (rule rw4_pchain_index_coeff[OF q nz'])
    have c: "ri_coeff ?p (sum_list (map u (i#is)))=ri_coeff ?q (sum_list (map u (i#is)))"
      using eq unfolding ri_poly_eq_def by (rule spec)
    have d: "prod_list (map (\<lambda>j. ri_coeff (P j) (u j)) (i#is))=prod_list (map (\<lambda>j. ri_coeff (Q j) (u j)) (i#is))"
      by (rule trans[OF a[symmetric] trans[OF c b]])
    show ?thesis by (fact d[unfolded rw4_prod_list_set[OF distinct]])
  qed
  have fin: "finite ?I" by simp
  show ?thesis
  proof (rule rw4_coeff_sign_ratio[where I="?I" and P=P and Q=Q])
    show "finite ?I" by (rule fin)
  next
    fix j assume j: "j\<in>?I"
    show "rw3_linear (P j)" by (rule pl[OF j])
  next
    fix j assume j: "j\<in>?I"
    show "rw3_linear (Q j)" by (rule ql[OF j])
  next
    fix j m assume j: "j\<in>?I"
    show "(ri_coeff (P j) m\<noteq>0) = (ri_coeff (Q j) m\<noteq>0)"
      by (rule supports[OF j])
  next
    fix u assume nz: "\<forall>j\<in>?I. ri_coeff (P j) (u j)\<noteq>0"
    show "(\<Prod>j\<in>?I. ri_coeff (P j) (u j)) = (\<Prod>j\<in>?I. ri_coeff (Q j) (u j))"
      by (rule total[OF nz])
  qed
qed


fun rw4_schain :: "('a,int) ri_expr \<Rightarrow> ('a,int) ri_expr list \<Rightarrow> ('a,int) ri_expr" where
  "rw4_schain p [] = p"
| "rw4_schain p (q#qs) = RI_Plus p (rw4_schain q qs)"

lemma rw4_schain_vars:
  "ri_expr_vars (rw4_schain p ps) = ri_expr_vars p \<union> \<Union>(ri_expr_vars ` set ps)"
  by (induction ps arbitrary: p) auto

lemma rw4_schain_linear_factor:
  assumes "rw3_linear (rw4_schain p ps)" "r\<in>set (p#ps)"
  shows "rw3_linear r"
  using assms by (induction ps arbitrary: p) auto

lemma rw4_schain_factor_vars:
  assumes "r\<in>set (p#ps)"
  shows "ri_expr_vars r \<subseteq> ri_expr_vars (rw4_schain p ps)"
  using assms unfolding rw4_schain_vars by auto

lemma rw4_coeff_zero_disjoint:
  assumes "rw3_linear p" "m\<noteq>{#}" "set_mset m \<subseteq> A" "ri_expr_vars p \<inter> A={}"
  shows "ri_coeff p m=0"
proof (rule ccontr)
  assume nz: "ri_coeff p m\<noteq>0"
  have sub: "set_mset m \<subseteq> ri_expr_vars p" using rw3_linear_coeff_properties[OF assms(1) nz] by blast
  show False by (rule rw3_nonempty_disjoint_support[OF assms(4,2) sub assms(3)])
qed

lemma rw4_schain_coeff_restrict:
  assumes lin: "rw3_linear (rw4_schain p ps)" and mem: "r\<in>set (p#ps)"
    and ne: "m\<noteq>{#}" and sub: "set_mset m \<subseteq> ri_expr_vars r"
  shows "ri_coeff (rw4_schain p ps) m = ri_coeff r m"
  using lin mem
proof (induction ps arbitrary: p)
  case Nil
  then show ?case by simp
next
  case (Cons q qs)
  let ?tail = "rw4_schain q qs"
  have lp: "rw3_linear p" and lt: "rw3_linear ?tail" and dis: "ri_expr_vars p \<inter> ri_expr_vars ?tail={}"
    using Cons.prems(1) by simp_all
  show ?case
  proof (cases "r=p")
    case True
    have d: "ri_expr_vars ?tail \<inter> ri_expr_vars p={}" using dis by (simp only: Int_commute)
    have sp: "set_mset m \<subseteq> ri_expr_vars p" using sub True by simp
    have z: "ri_coeff ?tail m=0" by (rule rw4_coeff_zero_disjoint[OF lt ne sp d])
    show ?thesis by (simp only: True rw4_schain.simps ri_coeff_plus z add_0_right)
  next
    case False
    have r: "r\<in>set (q#qs)" using Cons.prems(2) False by simp
    have st: "ri_expr_vars r \<subseteq> ri_expr_vars ?tail" by (rule rw4_schain_factor_vars[OF r])
    have mt: "set_mset m \<subseteq> ri_expr_vars ?tail" by (rule subset_trans[OF sub st])
    have z: "ri_coeff p m=0" by (rule rw4_coeff_zero_disjoint[OF lp ne mt dis])
    show ?thesis by (simp only: rw4_schain.simps ri_coeff_plus z add_0_left Cons.IH[OF lt r])
  qed
qed

lemma rw4_aligned_sum_factor:
  assumes p: "rw3_linear (rw4_schain p ps)" and q: "rw3_linear (rw4_schain q qs)"
    and a: "a\<in>set (p#ps)" and b: "b\<in>set (q#qs)"
    and vars: "ri_expr_vars a=ri_expr_vars b"
    and eq: "ri_poly_eq (rw4_schain p ps) (rw4_schain q qs)"
  shows "ri_poly_eq a b"
proof -
  have la: "rw3_linear a" by (rule rw4_schain_linear_factor[OF p a])
  have lb: "rw3_linear b" by (rule rw4_schain_linear_factor[OF q b])
  show ?thesis unfolding ri_poly_eq_def
  proof (rule allI)
    fix m
    show "ri_coeff a m=ri_coeff b m"
    proof (cases "ri_coeff a m=0 \<and> ri_coeff b m=0")
      case True
      then show ?thesis by simp
    next
      case False
      note nonzero = False
      have props: "m\<noteq>{#} \<and> set_mset m \<subseteq> ri_expr_vars a"
      proof (cases "ri_coeff a m=0")
        case True
        have nz: "ri_coeff b m\<noteq>0" using True nonzero by blast
        show ?thesis using rw3_linear_coeff_properties[OF lb nz] unfolding vars by blast
      next
        case False
        show ?thesis using rw3_linear_coeff_properties[OF la False] by blast
      qed
      have ne: "m\<noteq>{#}" by (rule conjunct1[OF props])
      have sa: "set_mset m \<subseteq> ri_expr_vars a" by (rule conjunct2[OF props])
      have sb: "set_mset m \<subseteq> ri_expr_vars b" by (fact sa[unfolded vars])
      have ca: "ri_coeff (rw4_schain p ps) m=ri_coeff a m" by (rule rw4_schain_coeff_restrict[OF p a ne sa])
      have cb: "ri_coeff (rw4_schain q qs) m=ri_coeff b m" by (rule rw4_schain_coeff_restrict[OF q b ne sb])
      have ce: "ri_coeff (rw4_schain p ps) m=ri_coeff (rw4_schain q qs) m" using eq unfolding ri_poly_eq_def by (rule spec)
      show ?thesis by (rule trans[OF ca[symmetric] trans[OF ce cb]])
    qed
  qed
qed

lemma rw4_schain_eval:
  "ri_eval v (rw4_schain p ps) = ri_eval v p + sum_list (map (ri_eval v) ps)"
  by (induction ps arbitrary: p) simp_all

lemma rw4_flat_sum_poly:
  fixes g :: "bool list \<Rightarrow> 'a" and e :: ri_input
    and ps :: "('a,int) ri_expr list"
  defines "ps \<equiv> rw4_factor_polys True g e"
  shows "ri_poly_eq (ri_reindex g (ri_occ_expr e)) (rw4_schain (hd ps) (tl ps))"
proof -
  have ne: "ps\<noteq>[]" unfolding ps_def by (rule rw4_factor_polys_nonempty)
  obtain p qs where ps: "ps=p#qs" using ne by (cases ps) auto
  show ?thesis unfolding rw6_int_poly_eval_iff
  proof (rule allI)
    fix v
    have eq: "ri_eval v (ri_reindex g (ri_occ_expr e)) = sum_list (map (ri_eval v) ps)"
    proof -
      have ev: "ri_eval v (ri_reindex g (ri_occ_expr e)) =
          sum_list (map (ri_eval v) (rw4_factor_polys True g e))"
        by (rule rw4_flat_eval[where b=True, unfolded if_True])
      show ?thesis unfolding ps_def by (fact ev)
    qed
    show "ri_eval v (ri_reindex g (ri_occ_expr e)) = ri_eval v (rw4_schain (hd ps) (tl ps))"
      using eq by (simp add: ps rw4_schain_eval)
  qed
qed

end
