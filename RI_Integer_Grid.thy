theory RI_Integer_Grid
  imports RI_Poly_Slices
begin

text \<open>FV157 Appendix A integer-grid nonvanishing. We prove the stronger
  simultaneous statement for a finite family of nonzero coefficient lists.
  It specializes to both int and real and does not assume the multivariate
  polynomial integral-domain property. The only root theorem used here is
  the standard HOL univariate poly_roots_finite.\<close>

lemma ri_univar_integer_roots_finite:
  fixes p :: "'c::{idom,ring_char_0} poly"
  assumes nz: "p \<noteq> 0"
  shows "finite {k::int. poly p (of_int k) = 0}"
proof -
  have roots: "finite {t. poly p t = 0}" by (rule poly_roots_finite[OF nz])
  have inj: "inj (of_int :: int \<Rightarrow> 'c)" by (rule injI) simp
  have "finite ((of_int :: int \<Rightarrow> 'c) -` {t. poly p t = 0})"
    by (rule finite_vimageI[OF roots inj])
  moreover have "(of_int :: int \<Rightarrow> 'c) -` {t. poly p t = 0} = {k::int. poly p (of_int k) = 0}"
    by blast
  ultimately show ?thesis by simp
qed

lemma ri_grid_family_on:
  fixes A :: "'v set" and F :: "('v multiset \<times> 'c::{idom,ring_char_0}) list set"
  assumes finA: "finite A" and finF: "finite F"
      and on: "\<forall>xs\<in>F. ri_list_on A xs"
      and nz: "\<forall>xs\<in>F. \<exists>m. ri_lcoeff xs m \<noteq> 0"
  shows "\<exists>u :: 'v \<Rightarrow> int. \<forall>xs\<in>F.
      ri_weight (ri_monomial_eval (\<lambda>a. of_int (u a))) xs \<noteq> 0"
  using finA finF on nz
proof (induction A arbitrary: F rule: finite_induct)
  case empty
  show ?case
  proof (rule exI[of _ "\<lambda>_::'v. 0::int"], intro ballI)
    fix xs assume xs: "xs \<in> F"
    from empty.prems(3) xs obtain m where nm: "ri_lcoeff xs m \<noteq> 0" by blast
    have mem: "m \<in> fst ` set xs"
    proof (rule ccontr)
      assume absent: "m \<notin> fst ` set xs"
      have zero: "ri_lcoeff xs m = 0"
        by (rule ri_lcoeff_outside[OF absent])
      show False by (rule notE[OF nm zero])
    qed
    then obtain z where z: "z \<in> set xs" and m: "m = fst z" by blast
    have carrier: "ri_list_on {} xs" using empty.prems(2) xs by blast
    have "set_mset (fst z) \<subseteq> {}" using carrier z unfolding ri_list_on_def by blast
    then have "fst z = {#}" by simp
    have ne: "ri_lcoeff xs {#} \<noteq> 0" using nm m \<open>fst z = {#}\<close> by simp
    have eq: "ri_weight (ri_monomial_eval (\<lambda>a. of_int ((\<lambda>_. 0) a))) xs = ri_lcoeff xs {#}"
      by (simp only: ri_weight_empty_vars[OF carrier] ri_monomial_empty mult_1_right)
    show "ri_weight (ri_monomial_eval (\<lambda>a. of_int ((\<lambda>_. 0) a))) xs \<noteq> 0"
    proof (rule notI)
      assume zero: "ri_weight (ri_monomial_eval (\<lambda>a. of_int ((\<lambda>_. 0) a))) xs = 0"
      have "ri_lcoeff xs {#} = 0" by (rule trans[OF eq[symmetric] zero])
      then show False by (rule notE[OF ne])
    qed
  qed
next
  case (insert x A)
  let ?m = "\<lambda>xs :: ('v multiset \<times> 'c) list. SOME m. ri_lcoeff xs m \<noteq> 0"
  let ?slice = "\<lambda>xs. ri_slice x (count (?m xs) x) xs"
  let ?F = "?slice ` F"
  have fin: "finite ?F" using insert.prems(1) by simp
  have selected: "ri_lcoeff xs (?m xs) \<noteq> 0" if "xs \<in> F" for xs
  proof -
    have "\<exists>m. ri_lcoeff xs m \<noteq> 0" using insert.prems(3) that by blast
    then show ?thesis by (rule someI_ex)
  qed
  have slice_on: "ri_list_on A ys" if "ys \<in> ?F" for ys
  proof -
    from that obtain xs where xs: "xs \<in> F" and ys: "ys = ?slice xs" by blast
    have "ri_list_on (insert x A) xs" using insert.prems(2) xs by blast
    then show ?thesis unfolding ys by (rule ri_slice_on)
  qed
  have slice_nz: "\<exists>m. ri_lcoeff ys m \<noteq> 0" if "ys \<in> ?F" for ys
  proof -
    from that obtain xs where xs: "xs \<in> F" and ys: "ys = ?slice xs" by blast
    have "ri_lcoeff ys (ri_drop x (?m xs)) \<noteq> 0"
      unfolding ys ri_slice_lcoeff by (rule selected[OF xs])
    then show ?thesis by blast
  qed
  have on': "\<forall>ys\<in>?F. ri_list_on A ys" using slice_on by blast
  have nz': "\<forall>ys\<in>?F. \<exists>m. ri_lcoeff ys m \<noteq> 0" using slice_nz by blast
  from insert.IH[OF fin on' nz'] obtain u :: "'v \<Rightarrow> int" where
    u: "\<forall>ys\<in>?F. ri_weight (ri_monomial_eval (\<lambda>a. of_int (u a))) ys \<noteq> 0" by blast
  let ?v = "\<lambda>a. of_int (u a) :: 'c"
  have poly_nz: "ri_univar x ?v xs \<noteq> 0" if xs: "xs \<in> F" for xs
  proof -
    have mem: "?slice xs \<in> ?F" by (rule imageI[OF xs])
    have snz: "ri_weight (ri_monomial_eval ?v) (?slice xs) \<noteq> 0" using u mem by blast
    have ceq: "coeff (ri_univar x ?v xs) (count (?m xs) x) =
        ri_weight (ri_monomial_eval ?v) (?slice xs)"
      by (rule ri_univar_coeff)
    have cnz: "coeff (ri_univar x ?v xs) (count (?m xs) x) \<noteq> 0"
    proof (rule notI)
      assume zero: "coeff (ri_univar x ?v xs) (count (?m xs) x) = 0"
      have "ri_weight (ri_monomial_eval ?v) (?slice xs) = 0"
        by (rule trans[OF ceq[symmetric] zero])
      then show False by (rule notE[OF snz])
    qed
    show ?thesis
    proof (rule notI)
      assume zero: "ri_univar x ?v xs = 0"
      have "coeff (ri_univar x ?v xs) (count (?m xs) x) = 0"
        by (simp add: zero)
      then show False by (rule notE[OF cnz])
    qed
  qed
  let ?bad = "\<Union>xs\<in>F. {k::int. poly (ri_univar x ?v xs) (of_int k) = 0}"
  have bad_fin: "finite ?bad"
  proof (rule finite_UN_I[OF insert.prems(1)])
    fix xs assume xs: "xs \<in> F"
    show "finite {k::int. poly (ri_univar x ?v xs) (of_int k) = 0}"
      by (rule ri_univar_integer_roots_finite[OF poly_nz[OF xs]])
  qed
  have "\<exists>k::int. k \<notin> ?bad"
  proof (rule ccontr)
    assume "\<not> (\<exists>k::int. k \<notin> ?bad)"
    then have "?bad = (UNIV :: int set)" by blast
    with bad_fin have "finite (UNIV :: int set)" by simp
    then show False by simp
  qed
  then obtain k :: int where k: "k \<notin> ?bad" by blast
  show ?case
  proof (rule exI[of _ "u(x := k)"], intro ballI)
    fix xs assume xs: "xs \<in> F"
    have ne: "poly (ri_univar x ?v xs) (of_int k) \<noteq> 0" using k xs by blast
    have upd: "(\<lambda>a. of_int ((u(x := k)) a) :: 'c) = (?v(x := of_int k))"
      by (rule ext) (simp add: fun_upd_def)
    have ev: "poly (ri_univar x ?v xs) (of_int k) =
       ri_weight (ri_monomial_eval (?v(x := of_int k))) xs"
      by (rule ri_univar_eval)
    have wne: "ri_weight (ri_monomial_eval (?v(x := of_int k))) xs \<noteq> 0"
    proof (rule notI)
      assume zero: "ri_weight (ri_monomial_eval (?v(x := of_int k))) xs = 0"
      have "poly (ri_univar x ?v xs) (of_int k) = 0"
        by (rule trans[OF ev zero])
      then show False by (rule notE[OF ne])
    qed
    show "ri_weight (ri_monomial_eval (\<lambda>a. of_int ((u(x := k)) a))) xs \<noteq> 0"
      unfolding upd by (rule wne)
  qed
qed

lemma ri_grid_family:
  fixes F :: "('v multiset \<times> 'c::{idom,ring_char_0}) list set"
  assumes fin: "finite F"
      and nz: "\<And>xs. xs \<in> F \<Longrightarrow> \<exists>m. ri_lcoeff xs m \<noteq> 0"
  shows "\<exists>u :: 'v \<Rightarrow> int. \<forall>xs\<in>F.
      ri_weight (ri_monomial_eval (\<lambda>a. of_int (u a))) xs \<noteq> 0"
proof -
  let ?A = "\<Union>xs\<in>F. \<Union>z\<in>set xs. set_mset (fst z)"
  have fA: "finite ?A"
  proof (rule finite_UN_I[OF fin])
    fix xs assume "xs \<in> F"
    show "finite (\<Union>z\<in>set xs. set_mset (fst z))"
      by (rule finite_UN_I) simp_all
  qed
  have on: "\<forall>xs\<in>F. ri_list_on ?A xs"
    unfolding ri_list_on_def by blast
  have nz': "\<forall>xs\<in>F. \<exists>m. ri_lcoeff xs m \<noteq> 0" using nz by blast
  show ?thesis by (rule ri_grid_family_on[OF fA fin on nz'])
qed

lemma ri_integer_grid_nonzero:
  fixes p :: "('v,'c::{idom,ring_char_0}) ri_expr"
  assumes nz: "\<not> ri_poly_eq p (RI_C 0)"
  shows "\<exists>u :: 'v \<Rightarrow> int. ri_eval (\<lambda>a. of_int (u a)) p \<noteq> 0"
proof -
  have n: "\<exists>m. ri_lcoeff (ri_terms p) m \<noteq> 0"
    using nz unfolding ri_poly_eq_def ri_lcoeff_terms by simp
  have nzs: "\<exists>m. ri_lcoeff xs m \<noteq> 0" if "xs \<in> {ri_terms p}" for xs
    using n that by simp
  have fin: "finite {ri_terms p}" by simp
  from ri_grid_family[OF fin nzs] obtain u :: "'v \<Rightarrow> int" where
    "\<forall>xs\<in>{ri_terms p}. ri_weight (ri_monomial_eval (\<lambda>a. of_int (u a))) xs \<noteq> 0" by blast
  then have "ri_eval (\<lambda>a. of_int (u a)) p \<noteq> 0" by (simp add: ri_eval_weight)
  then show ?thesis by blast
qed

end
