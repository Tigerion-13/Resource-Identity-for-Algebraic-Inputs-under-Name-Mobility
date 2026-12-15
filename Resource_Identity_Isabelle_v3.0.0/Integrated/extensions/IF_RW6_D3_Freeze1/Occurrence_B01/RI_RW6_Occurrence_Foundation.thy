theory RI_RW6_Occurrence_Foundation
  imports "RI_RW6_D2_Sharing.RI_RW6_Sharing"
begin

text \<open>Read-once refers to independent occurrence roles, not to interface names.
  All expressions and coefficients below are the existing RI datatypes.\<close>

fun rw3_linear :: "('a,int) ri_expr \<Rightarrow> bool" where
  "rw3_linear (RI_X x) = True"
| "rw3_linear (RI_C c) = False"
| "rw3_linear (RI_Plus p q) = (rw3_linear p \<and> rw3_linear q \<and> ri_expr_vars p \<inter> ri_expr_vars q = {})"
| "rw3_linear (RI_Times p q) = (rw3_linear p \<and> rw3_linear q \<and> ri_expr_vars p \<inter> ri_expr_vars q = {})"
| "rw3_linear (RI_Minus p) = rw3_linear p"

lemma rw3_linear_reindex:
  assumes "rw3_linear p" "inj_on g (ri_expr_vars p)"
  shows "rw3_linear (ri_reindex g p)"
  using assms
  by (induction p) (auto simp: ri_reindex_vars inj_on_def)

lemma rw3_occ_linear: "rw3_linear (ri_occ_expr e)"
  by (nominal_induct e rule: ri_input.strong_induct)
     (auto simp: rw3_linear_reindex ri_reindex_vars inj_on_def)

lemma rw3_linear_vars_nonempty:
  assumes "rw3_linear p"
  shows "ri_expr_vars p \<noteq> {}"
  using assms by (induction p) auto

lemma rw3_res_linear: "rw3_linear (ri_res_expr Occurrence e)"
proof -
  have inj: "inj_on (ri_mu Occurrence e) (ri_roles e)"
    using ri_occ_bij[of e] unfolding bij_betw_def by (rule conjunct1)
  show ?thesis unfolding ri_res_expr_def
    by (rule rw3_linear_reindex, rule rw3_occ_linear, simp only: ri_occ_vars, rule inj)
qed

(* Expansion is not the production decision algorithm. This proof operates on
   the existing ri_terms expansion, including the exact coefficient signs. *)
definition rw3_terms_good :: "'a set \<Rightarrow> ('a multiset \<times> int) list \<Rightarrow> bool" where
  "rw3_terms_good A xs \<longleftrightarrow>
    xs \<noteq> [] \<and> distinct (map fst xs) \<and>
    (\<forall>(m,c)\<in>set xs. m \<noteq> {#} \<and> set_mset m \<subseteq> A \<and>
      (\<forall>x. count m x \<le> 1) \<and> (c = 1 \<or> c = -1)) \<and>
    (\<forall>x\<in>A. \<exists>m c. (m,c) \<in> set xs \<and> x \<in> set_mset m)"

lemma rw3_disjoint_mset_split:
  assumes disj: "A \<inter> B = {}"
    and a: "set_mset m \<subseteq> A" and b: "set_mset n \<subseteq> B"
    and c: "set_mset m' \<subseteq> A" and d: "set_mset n' \<subseteq> B"
    and eq: "m+n = m'+n'"
  shows "m=m' \<and> n=n'"
proof -
  have counts: "count m x + count n x = count m' x + count n' x" for x
    proof -
    have "count (m+n) x = count (m'+n') x" by (simp only: eq)
    then show ?thesis by simp
  qed
  have mc: "count m x = count m' x" for x
  proof (cases "x \<in> A")
    case True
    have outside: "x \<notin> B" using True disj by auto
    have absent_n: "x \<notin> set_mset n"
    proof (rule notI)
      assume "x \<in> set_mset n"
      then have "x \<in> B" by (rule subsetD[OF b])
      with outside show False by contradiction
    qed
    have absent_n': "x \<notin> set_mset n'"
    proof (rule notI)
      assume "x \<in> set_mset n'"
      then have "x \<in> B" by (rule subsetD[OF d])
      with outside show False by contradiction
    qed
    have z1: "count n x = 0" by (rule count_eq_zero_iff[THEN iffD2], rule absent_n)
    have z2: "count n' x = 0" by (rule count_eq_zero_iff[THEN iffD2], rule absent_n')
    note z = z1 z2
    show ?thesis using counts[of x] z by simp
  next
    case False
    have absent_m: "x \<notin> set_mset m"
    proof (rule notI)
      assume "x \<in> set_mset m"
      then have "x \<in> A" by (rule subsetD[OF a])
      with False show False by contradiction
    qed
    have absent_m': "x \<notin> set_mset m'"
    proof (rule notI)
      assume "x \<in> set_mset m'"
      then have "x \<in> A" by (rule subsetD[OF c])
      with False show False by contradiction
    qed
    have z1: "count m x = 0" by (rule count_eq_zero_iff[THEN iffD2], rule absent_m)
    have z2: "count m' x = 0" by (rule count_eq_zero_iff[THEN iffD2], rule absent_m')
    show ?thesis by (simp only: z1 z2)
  qed
  have me: "m=m'" using mc by (simp add: multiset_eq_iff)
  have ne: "n=n'" using eq unfolding me by simp
  show ?thesis by (rule conjI[OF me ne])
qed

(* Keep the product witnesses explicit. The set comprehension is a
   consequence of these two elementary list-induction lemmas. *)
lemma rw3_term_product_memberI:
  assumes x: "x \<in> set xs" and y: "y \<in> set ys"
  shows "(fst x + fst y, snd x * snd y) \<in> set (ri_term_product xs ys)"
  using x
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  show ?case
  proof (cases "x = a")
    case True
    have mem: "(\<lambda>v. (fst a + fst v, snd a * snd v)) y \<in>
        (\<lambda>v. (fst a + fst v, snd a * snd v)) ` set ys"
      by (rule imageI[OF y])
    have "(fst a + fst y, snd a * snd y) \<in>
        set (map (\<lambda>v. (fst a + fst v, snd a * snd v)) ys)"
      using mem by (simp only: set_map)
    then show ?thesis by (simp add: True)
  next
    case False
    have tail: "x \<in> set xs" using Cons.prems False by simp
    have "(fst x + fst y, snd x * snd y) \<in> set (ri_term_product xs ys)"
      by (rule Cons.IH[OF tail])
    then show ?thesis by simp
  qed
qed

lemma rw3_term_product_memberE:
  assumes mem: "z \<in> set (ri_term_product xs ys)"
  shows "\<exists>x y. x \<in> set xs \<and> y \<in> set ys \<and>
      z = (fst x + fst y, snd x * snd y)"
  using mem
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  have split: "z \<in> set (map (\<lambda>v. (fst a + fst v, snd a * snd v)) ys) \<or>
      z \<in> set (ri_term_product xs ys)"
    using Cons.prems by simp
  from split show ?case
  proof
    assume head: "z \<in> set (map (\<lambda>v. (fst a + fst v, snd a * snd v)) ys)"
    have img: "z \<in> (\<lambda>v. (fst a + fst v, snd a * snd v)) ` set ys"
      using head by (simp only: set_map)
    from img obtain y where y: "y \<in> set ys" and z: "z = (fst a + fst y, snd a * snd y)"
      by (elim imageE) (rule that; assumption)
    have a: "a \<in> set (a # xs)" by simp
    show ?thesis by (rule exI[where x=a], rule exI[where x=y], rule conjI[OF a], rule conjI[OF y z])
  next
    assume tail: "z \<in> set (ri_term_product xs ys)"
    from Cons.IH[OF tail] obtain x y where x: "x \<in> set xs" and y: "y \<in> set ys"
      and z: "z = (fst x + fst y, snd x * snd y)"
      by (elim exE conjE) (rule that; assumption)
    have x': "x \<in> set (a # xs)" using x by simp
    show ?thesis by (rule exI[where x=x], rule exI[where x=y], rule conjI[OF x'], rule conjI[OF y z])
  qed
qed

lemma rw3_term_product_set:
  "set (ri_term_product xs ys) =
    {(fst x + fst y, snd x * snd y) |x y. x \<in> set xs \<and> y \<in> set ys}"
proof (rule set_eqI, rule iffI)
  fix z
  assume mem: "z \<in> set (ri_term_product xs ys)"
  from rw3_term_product_memberE[OF mem] obtain x y where x: "x \<in> set xs" and y: "y \<in> set ys"
    and z: "z = (fst x + fst y, snd x * snd y)"
    by (elim exE conjE) (rule that; assumption)
  show "z \<in> {(fst x + fst y, snd x * snd y) |x y. x \<in> set xs \<and> y \<in> set ys}"
    by (rule CollectI, rule exI[where x=x], rule exI[where x=y]) (simp add: z x y)
next
  fix z
  assume mem: "z \<in> {(fst x + fst y, snd x * snd y) |x y. x \<in> set xs \<and> y \<in> set ys}"
  from mem obtain x y where x: "x \<in> set xs" and y: "y \<in> set ys"
    and z: "z = (fst x + fst y, snd x * snd y)"
    by (elim CollectE exE conjE) (rule that; assumption)
  show "z \<in> set (ri_term_product xs ys)" unfolding z
    by (rule rw3_term_product_memberI[OF x y])
qed

lemma rw3_product_distinct:
  fixes xs ys :: "('a multiset \<times> int) list"
  assumes dx: "distinct (map fst xs)" and dy: "distinct (map fst ys)"
    and ax: "\<And>x. x \<in> set xs \<Longrightarrow> set_mset (fst x) \<subseteq> A"
    and bys: "\<And>y. y \<in> set ys \<Longrightarrow> set_mset (fst y) \<subseteq> B"
    and disj: "A \<inter> B = {}"
  shows "distinct (map fst (ri_term_product xs ys))"
  using dx ax
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have tail: "distinct (map fst xs)" using Cons.prems(1) by simp
  have axx: "set_mset (fst x) \<subseteq> A" by (rule Cons.prems(2), simp)
  have axs: "set_mset (fst z) \<subseteq> A" if "z \<in> set xs" for z
    by (rule Cons.prems(2)) (simp add: that)
  have rest: "distinct (map fst (ri_term_product xs ys))" by (rule Cons.IH[OF tail axs])
  have head: "distinct (map (\<lambda>y. fst x + fst y) ys)"
  proof -
    have d: "distinct (map (\<lambda>m. fst x + m) (map fst ys))"
      using dy by (simp add: distinct_map inj_on_def)
    show ?thesis using d by (simp only: map_map comp_def)
  qed
  have separate: "set (map (\<lambda>y. fst x + fst y) ys) \<inter> set (map fst (ri_term_product xs ys)) = {}"
  proof (rule equals0I)
    fix m assume m: "m \<in> set (map (\<lambda>y. fst x + fst y) ys) \<inter> set (map fst (ri_term_product xs ys))"
    have left: "m \<in> set (map (\<lambda>y. fst x + fst y) ys)" using m by (rule IntD1)
    have right: "m \<in> set (map fst (ri_term_product xs ys))" using m by (rule IntD2)
    have li: "m \<in> (\<lambda>y. fst x + fst y) ` set ys" using left by (simp only: set_map)
    have ri: "m \<in> fst ` set (ri_term_product xs ys)" using right by (simp only: set_map)
    from li obtain y where y: "y \<in> set ys" and me: "m = fst x + fst y" by (elim imageE) (rule that; assumption)
    from ri obtain t where t: "t \<in> set (ri_term_product xs ys)" and mt: "m = fst t" by (elim imageE) (rule that; assumption)
    from rw3_term_product_memberE[OF t] obtain z w where z: "z \<in> set xs" and w: "w \<in> set ys"
      and tz: "t = (fst z + fst w, snd z * snd w)" by (elim exE conjE) (rule that; assumption)
    have mt': "m = fst z + fst w" using mt by (simp only: tz fst_conv)
    have eq: "fst x + fst y = fst z + fst w" by (rule trans[OF me[symmetric] mt'])
    have "fst x = fst z \<and> fst y = fst w"
      by (rule rw3_disjoint_mset_split[OF disj axx bys[OF y] axs[OF z] bys[OF w] eq])
    then show False using Cons.prems(1) z by auto
  qed
  show ?case using head rest separate by (simp add: comp_def)
qed

lemma rw3_nonempty_disjoint_support:
  assumes d: "A \<inter> B = {}" and nz: "m \<noteq> {#}"
    and a: "set_mset m \<subseteq> A" and b: "set_mset m \<subseteq> B"
  shows False
proof -
  have absent: "x \<notin> set_mset m" for x
  proof (rule notI)
    assume mem: "x \<in> set_mset m"
    have xa: "x \<in> A" by (rule subsetD[OF a mem])
    have xb: "x \<in> B" by (rule subsetD[OF b mem])
    have "x \<in> A \<inter> B" by (rule IntI[OF xa xb])
    then show False by (simp only: d empty_iff)
  qed
  have counts: "count m x = count {#} x" for x
  proof -
    have "count m x = 0" by (rule count_eq_zero_iff[THEN iffD2], rule absent)
    then show ?thesis by simp
  qed
  have "m = {#}" using counts by (simp add: multiset_eq_iff)
  with nz show False by contradiction
qed

lemma rw3_terms_plus_good:
  assumes p: "rw3_terms_good A xs" and q: "rw3_terms_good B ys" and d: "A \<inter> B = {}"
  shows "rw3_terms_good (A \<union> B) (xs @ ys)"
proof -
  have dis: "set (map fst xs) \<inter> set (map fst ys) = {}"
  proof (rule equals0I)
    fix m assume m: "m \<in> set (map fst xs) \<inter> set (map fst ys)"
    then obtain c c' where "(m,c) \<in> set xs" "(m,c') \<in> set ys" by auto
    then have nz: "m \<noteq> {#}" and ma: "set_mset m \<subseteq> A" and mb: "set_mset m \<subseteq> B"
      using p q unfolding rw3_terms_good_def by auto
    show False by (rule rw3_nonempty_disjoint_support[OF d nz ma mb])
  qed
  have cover: "\<exists>m c. (m,c) \<in> set (xs @ ys) \<and> x \<in> set_mset m"
    if hit: "x \<in> A \<union> B" for x
  proof (cases "x \<in> A")
    case True
    then obtain m c where mc: "(m,c) \<in> set xs" and xm: "x \<in> set_mset m"
      using p unfolding rw3_terms_good_def by auto
    have mem: "(m,c) \<in> set (xs @ ys)" using mc by simp
    show ?thesis by (rule exI[where x=m], rule exI[where x=c], rule conjI[OF mem xm])
  next
    case False
    then have "x \<in> B" using hit by simp
    then obtain m c where mc: "(m,c) \<in> set ys" and xm: "x \<in> set_mset m"
      using q unfolding rw3_terms_good_def by auto
    have mem: "(m,c) \<in> set (xs @ ys)" using mc by simp
    show ?thesis by (rule exI[where x=m], rule exI[where x=c], rule conjI[OF mem xm])
  qed
  show ?thesis using p q dis cover unfolding rw3_terms_good_def by auto
qed

lemma rw3_terms_cover:
  assumes good: "rw3_terms_good A xs" and hit: "x \<in> A"
  shows "\<exists>m c. (m,c) \<in> set xs \<and> x \<in> set_mset m"
proof -
  have all: "\<forall>y\<in>A. \<exists>m c. (m,c) \<in> set xs \<and> y \<in> set_mset m"
    using good unfolding rw3_terms_good_def by (elim conjE) assumption
  show ?thesis by (rule bspec[OF all hit])
qed

lemma rw3_terms_neg_good:
  assumes "rw3_terms_good A xs"
  shows "rw3_terms_good A (map (\<lambda>x. (fst x, - snd x)) xs)"
proof -
  let ?f = "\<lambda>x. (fst x, - snd x)"
  have ne: "map ?f xs \<noteq> []" using assms unfolding rw3_terms_good_def by simp
  have dist: "distinct (map fst (map ?f xs))"
    using assms unfolding rw3_terms_good_def by (simp add: map_map comp_def)
  have properties: "m \<noteq> {#} \<and> set_mset m \<subseteq> A \<and>
      (\<forall>x. count m x \<le> 1) \<and> (c=1 \<or> c= -1)"
    if mem: "(m,c) \<in> set (map ?f xs)" for m c
  proof -
    have img: "(m,c) \<in> ?f ` set xs" using mem by (simp only: set_map)
    from img obtain u where u: "u \<in> set xs" and eq: "(m,c) = ?f u"
      by (elim imageE) (rule that; assumption)
    have props: "fst u \<noteq> {#} \<and> set_mset (fst u) \<subseteq> A \<and>
        (\<forall>x. count (fst u) x \<le> 1) \<and> (snd u=1 \<or> snd u= -1)"
      using assms u by (cases u) (auto simp: rw3_terms_good_def)
    have mc: "m=fst u" "c= -snd u" using eq by simp_all
    show ?thesis using props unfolding mc by auto
  qed
  have cover: "\<exists>m c. (m,c) \<in> set (map ?f xs) \<and> x \<in> set_mset m"
    if "x \<in> A" for x
  proof -
    from rw3_terms_cover[OF assms that]
    obtain m c where mc: "(m,c) \<in> set xs" and xm: "x \<in> set_mset m"
      by (elim exE conjE) (rule that; assumption)
    have img: "?f (m,c) \<in> ?f ` set xs" by (rule imageI[OF mc])
    have mem: "(m,-c) \<in> set (map ?f xs)" using img by (simp only: set_map fst_conv snd_conv)
    show ?thesis by (rule exI[where x=m], rule exI[where x="-c"], rule conjI[OF mem xm])
  qed
  show ?thesis unfolding rw3_terms_good_def
  proof (intro conjI)
    show "map ?f xs \<noteq> []" by (rule ne)
    show "distinct (map fst (map ?f xs))" by (rule dist)
    show "\<forall>(m,c)\<in>set (map ?f xs). m \<noteq> {#} \<and> set_mset m \<subseteq> A \<and>
      (\<forall>x. count m x \<le> 1) \<and> (c=1 \<or> c= -1)"
    proof (rule ballI)
      fix t assume t: "t \<in> set (map ?f xs)"
      obtain m c where pair: "t = (m,c)" by (rule that[of "fst t" "snd t"]) (cases t, simp)
      have mem: "(m,c) \<in> set (map ?f xs)" using t by (simp only: pair)
      show "case t of (m,c) \<Rightarrow> m \<noteq> {#} \<and> set_mset m \<subseteq> A \<and>
        (\<forall>x. count m x \<le> 1) \<and> (c=1 \<or> c= -1)"
        unfolding pair case_prod_conv by (rule properties[OF mem])
    qed
    show "\<forall>x\<in>A. \<exists>m c. (m,c) \<in> set (map ?f xs) \<and> x \<in> set_mset m"
      by (rule ballI, rule cover)
  qed
qed

lemma rw3_terms_times_good:
  assumes p: "rw3_terms_good A xs" and q: "rw3_terms_good B ys" and d: "A \<inter> B = {}"
  shows "rw3_terms_good (A \<union> B) (ri_term_product xs ys)"
proof -
  have dx: "distinct (map fst xs)" and dy: "distinct (map fst ys)"
    using p q unfolding rw3_terms_good_def by auto
  have ax: "set_mset (fst x) \<subseteq> A" if "x \<in> set xs" for x
    using p that by (cases x) (auto simp: rw3_terms_good_def)
  have bys: "set_mset (fst y) \<subseteq> B" if "y \<in> set ys" for y
    using q that by (cases y) (auto simp: rw3_terms_good_def)
  have distinct: "distinct (map fst (ri_term_product xs ys))"
    by (rule rw3_product_distinct[OF dx dy ax bys d])
  have properties: "m \<noteq> {#} \<and> set_mset m \<subseteq> A \<union> B \<and> (\<forall>x. count m x \<le> 1) \<and> (c=1 \<or> c= -1)"
    if mem: "(m,c) \<in> set (ri_term_product xs ys)" for m c
  proof -
    from rw3_term_product_memberE[OF mem] obtain u v where u: "u \<in> set xs" and v: "v \<in> set ys"
      and uv: "(m,c) = (fst u+fst v,snd u*snd v)" by (elim exE conjE) (rule that; assumption)
    have m: "m=fst u+fst v" and c: "c=snd u*snd v" using uv by simp_all
    have unz: "fst u \<noteq> {#}" using p u by (cases u) (auto simp: rw3_terms_good_def)
    have nz: "m \<noteq> {#}"
    proof (rule notI)
      assume empty: "m = {#}"
      have counts: "count (fst u) x = count {#} x" for x
      proof -
        have "count (fst u + fst v) x = count {#} x" using empty by (simp only: m[symmetric])
        then show ?thesis by simp
      qed
      have "fst u = {#}" using counts by (simp add: multiset_eq_iff)
      with unz show False by contradiction
    qed
    have sub: "set_mset m \<subseteq> A \<union> B" using ax[OF u] bys[OF v] unfolding m by auto
    have bound: "count m x \<le> 1" for x
    proof (cases "x \<in> A")
      case True
      have outside: "x \<notin> B" using d True by auto
      have absent: "x \<notin> set_mset (fst v)"
      proof (rule notI)
        assume "x \<in> set_mset (fst v)"
        then have "x \<in> B" by (rule subsetD[OF bys[OF v]])
        with outside show False by contradiction
      qed
      have zero: "count (fst v) x = 0"
        by (rule count_eq_zero_iff[THEN iffD2], rule absent)
      have "count (fst u) x \<le> 1" using p u by (cases u) (auto simp: rw3_terms_good_def)
      then show ?thesis by (simp add: m zero)
    next
      case False
      have absent: "x \<notin> set_mset (fst u)"
      proof (rule notI)
        assume "x \<in> set_mset (fst u)"
        then have "x \<in> A" by (rule subsetD[OF ax[OF u]])
        with False show False by contradiction
      qed
      have zero: "count (fst u) x = 0"
        by (rule count_eq_zero_iff[THEN iffD2], rule absent)
      have "count (fst v) x \<le> 1" using q v by (cases v) (auto simp: rw3_terms_good_def)
      then show ?thesis by (simp add: m zero)
    qed
    have su: "snd u = 1 \<or> snd u = -1" using p u by (cases u) (auto simp: rw3_terms_good_def)
    have sv: "snd v = 1 \<or> snd v = -1" using q v by (cases v) (auto simp: rw3_terms_good_def)
    have sign: "c=1 \<or> c= -1" using su sv unfolding c by auto
    show ?thesis using nz sub bound sign by simp
  qed
  have xne: "set xs \<noteq> {}" and yne: "set ys \<noteq> {}" using p q unfolding rw3_terms_good_def by auto
  obtain u where u: "u \<in> set xs" by (rule that[of "hd xs"], rule hd_in_set) (use xne in simp)
  obtain v where v: "v \<in> set ys" by (rule that[of "hd ys"], rule hd_in_set) (use yne in simp)
  have ne: "ri_term_product xs ys \<noteq> []" using rw3_term_product_memberI[OF u v] by auto
  have cover: "\<exists>m c. (m,c) \<in> set (ri_term_product xs ys) \<and> x \<in> set_mset m" if "x \<in> A \<union> B" for x
  proof (cases "x \<in> A")
    case True
    from rw3_terms_cover[OF p True]
    obtain m c where mc: "(m,c) \<in> set xs" and xm: "x \<in> set_mset m"
      by (elim exE conjE) (rule that; assumption)
    have mem: "(m+fst v,c*snd v) \<in> set (ri_term_product xs ys)"
      using rw3_term_product_memberI[OF mc v] by (simp only: fst_conv snd_conv)
    have hit: "x \<in> set_mset (m+fst v)" using xm by simp
    show ?thesis by (rule exI[where x="m+fst v"], rule exI[where x="c*snd v"], rule conjI[OF mem hit])
  next
    case False
    have xb: "x \<in> B" using False that by simp
    from rw3_terms_cover[OF q xb]
    obtain m c where mc: "(m,c) \<in> set ys" and xm: "x \<in> set_mset m"
      by (elim exE conjE) (rule that; assumption)
    have mem: "(fst u+m,snd u*c) \<in> set (ri_term_product xs ys)"
      using rw3_term_product_memberI[OF u mc] by (simp only: fst_conv snd_conv)
    have hit: "x \<in> set_mset (fst u+m)" using xm by simp
    show ?thesis by (rule exI[where x="fst u+m"], rule exI[where x="snd u*c"], rule conjI[OF mem hit])
  qed
  show ?thesis unfolding rw3_terms_good_def
  proof (intro conjI)
    show "ri_term_product xs ys \<noteq> []" by (rule ne)
    show "distinct (map fst (ri_term_product xs ys))" by (rule distinct)
    show "\<forall>(m,c)\<in>set (ri_term_product xs ys). m \<noteq> {#} \<and> set_mset m \<subseteq> A \<union> B \<and>
      (\<forall>x. count m x \<le> 1) \<and> (c=1 \<or> c= -1)"
    proof (rule ballI)
      fix t assume t: "t \<in> set (ri_term_product xs ys)"
      obtain m c where pair: "t = (m,c)" by (rule that[of "fst t" "snd t"]) (cases t, simp)
      have mem: "(m,c) \<in> set (ri_term_product xs ys)" using t by (simp only: pair)
      show "case t of (m,c) \<Rightarrow> m \<noteq> {#} \<and> set_mset m \<subseteq> A \<union> B \<and>
        (\<forall>x. count m x \<le> 1) \<and> (c=1 \<or> c= -1)"
        unfolding pair case_prod_conv by (rule properties[OF mem])
    qed
    show "\<forall>x\<in>A \<union> B. \<exists>m c. (m,c) \<in> set (ri_term_product xs ys) \<and> x \<in> set_mset m"
      by (rule ballI, rule cover)
  qed
qed

lemma rw3_linear_terms_good:
  assumes "rw3_linear p"
  shows "rw3_terms_good (ri_expr_vars p) (ri_terms p)"
  using assms
  proof (induction p)
  case (RI_X x)
  show ?case by (simp add: rw3_terms_good_def)
next
  case (RI_C c)
  then show ?case by simp
next
  case (RI_Plus p q)
  then show ?case by (simp only: ri_expr_vars.simps ri_terms.simps) (auto intro: rw3_terms_plus_good)
next
  case (RI_Times p q)
  then show ?case by (simp only: ri_expr_vars.simps ri_terms.simps) (auto intro: rw3_terms_times_good)
next
  case (RI_Minus p)
  then show ?case by (simp only: ri_expr_vars.simps ri_terms.simps) (auto intro: rw3_terms_neg_good)
qed

lemma rw3_unique_term_coeff:
  fixes xs :: "('a multiset \<times> int) list"
  assumes "distinct (map fst xs)" "(m,c) \<in> set xs"
  shows "sum_list (map (\<lambda>x. if fst x=m then snd x else 0) xs) = c"
  using assms
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "x=(m,c)")
    case True
    have "m \<notin> fst ` set xs" using Cons.prems(1) True by simp
    then have "sum_list (map (\<lambda>x. if fst x=m then snd x else 0) xs)=0"
      by (induction xs) auto
    then show ?thesis using True by simp
  next
    case False
    have mem: "(m,c) \<in> set xs" using Cons.prems(2) False by simp
    have outside: "fst x \<notin> fst ` set xs" using Cons.prems(1) by simp
    have img: "fst (m,c) \<in> fst ` set xs" by (rule imageI[OF mem])
    have mi: "m \<in> fst ` set xs" using img by (simp only: fst_conv)
    have ne: "fst x \<noteq> m"
    proof (rule notI)
      assume eq: "fst x = m"
      have "fst x \<in> fst ` set xs" using mi by (simp only: eq)
      with outside show False by contradiction
    qed
    have dist: "distinct (map fst xs)" using Cons.prems(1) by simp
    have tail: "sum_list (map (\<lambda>x. if fst x=m then snd x else 0) xs)=c"
      by (rule Cons.IH, rule dist, rule mem)
    show ?thesis by (simp add: ne tail)
  qed
qed

lemma rw3_term_fst_member:
  assumes mem: "m \<in> fst ` set xs"
  shows "\<exists>c. (m,c) \<in> set xs"
proof -
  from mem obtain t where t: "t \<in> set xs" and mt: "m = fst t"
    by (elim imageE) (rule that; assumption)
  have pair: "(m,snd t) = t" unfolding mt by (cases t) simp
  have "(m,snd t) \<in> set xs" by (simp only: pair t)
  then show ?thesis by (rule exI[where x="snd t"])
qed

lemma rw3_linear_coeff_support:
  assumes lin: "rw3_linear p"
  shows "ri_coeff p m \<noteq> 0 \<longleftrightarrow> m \<in> fst ` set (ri_terms p)"
proof
  assume nz: "ri_coeff p m \<noteq> 0"
  show "m \<in> fst ` set (ri_terms p)"
  proof (rule ccontr)
    assume absent: "m \<notin> fst ` set (ri_terms p)"
    have "ri_coeff p m = 0" by (rule ri_coeff_outside, rule absent)
    with nz show False by contradiction
  qed
next
  assume "m \<in> fst ` set (ri_terms p)"
  then have ex: "\<exists>c. (m,c) \<in> set (ri_terms p)" by (rule rw3_term_fst_member)
  from ex obtain c where mem: "(m,c) \<in> set (ri_terms p)" by (elim exE) (rule that; assumption)
  have good: "rw3_terms_good (ri_expr_vars p) (ri_terms p)" by (rule rw3_linear_terms_good[OF lin])
  have dist: "distinct (map fst (ri_terms p))" using good unfolding rw3_terms_good_def by simp
  have all: "\<forall>(n,d)\<in>set (ri_terms p). n \<noteq> {#} \<and> set_mset n \<subseteq> ri_expr_vars p \<and>
      (\<forall>x. count n x \<le> 1) \<and> (d=1 \<or> d= -1)"
    using good unfolding rw3_terms_good_def by (elim conjE) assumption
  have at: "case (m,c) of (n,d) \<Rightarrow> n \<noteq> {#} \<and> set_mset n \<subseteq> ri_expr_vars p \<and>
      (\<forall>x. count n x \<le> 1) \<and> (d=1 \<or> d= -1)"
    by (rule bspec[OF all mem])
  have props: "m \<noteq> {#} \<and> set_mset m \<subseteq> ri_expr_vars p \<and>
      (\<forall>x. count m x \<le> 1) \<and> (c=1 \<or> c= -1)"
    by (fact at[unfolded case_prod_conv])
  have sign: "c=1 \<or> c= -1" using props by (elim conjE) assumption
  have coeff: "ri_coeff p m=c" unfolding ri_coeff_def by (rule rw3_unique_term_coeff[OF dist mem])
  from sign show "ri_coeff p m \<noteq> 0" unfolding coeff by (elim disjE) simp_all
qed

lemma rw3_linear_coeff_properties:
  assumes lin: "rw3_linear p" and nz: "ri_coeff p m \<noteq> 0"
  shows "m \<noteq> {#} \<and> set_mset m \<subseteq> ri_expr_vars p \<and> (\<forall>x. count m x \<le> 1) \<and> (ri_coeff p m=1 \<or> ri_coeff p m= -1)"
proof -
  have good: "rw3_terms_good (ri_expr_vars p) (ri_terms p)" by (rule rw3_linear_terms_good[OF lin])
  have img: "m \<in> fst ` set (ri_terms p)"
    by (rule rw3_linear_coeff_support[OF lin, THEN iffD1], rule nz)
  from rw3_term_fst_member[OF img]
  obtain c where mem: "(m,c) \<in> set (ri_terms p)" by (elim exE) (rule that; assumption)
  have dist: "distinct (map fst (ri_terms p))" using good unfolding rw3_terms_good_def by simp
  have c: "ri_coeff p m=c" unfolding ri_coeff_def by (rule rw3_unique_term_coeff[OF dist mem])
  have all: "\<forall>(n,d)\<in>set (ri_terms p). n \<noteq> {#} \<and> set_mset n \<subseteq> ri_expr_vars p \<and>
      (\<forall>x. count n x \<le> 1) \<and> (d=1 \<or> d= -1)"
    using good unfolding rw3_terms_good_def by (elim conjE) assumption
  have at: "case (m,c) of (n,d) \<Rightarrow> n \<noteq> {#} \<and> set_mset n \<subseteq> ri_expr_vars p \<and>
      (\<forall>x. count n x \<le> 1) \<and> (d=1 \<or> d= -1)"
    by (rule bspec[OF all mem])
  have props: "m \<noteq> {#} \<and> set_mset m \<subseteq> ri_expr_vars p \<and>
      (\<forall>x. count m x \<le> 1) \<and> (c=1 \<or> c= -1)"
    by (fact at[unfolded case_prod_conv])
  show ?thesis unfolding c by (rule props)
qed

lemma rw3_linear_nonzero:
  assumes "rw3_linear p"
  shows "\<exists>m. ri_coeff p m \<noteq> 0"
proof -
  have good: "rw3_terms_good (ri_expr_vars p) (ri_terms p)" by (rule rw3_linear_terms_good[OF assms])
  have ne: "ri_terms p \<noteq> []" using good unfolding rw3_terms_good_def by simp
  obtain t where t: "t \<in> set (ri_terms p)" by (rule that[of "hd (ri_terms p)"], rule hd_in_set, rule ne)
  have mem: "fst t \<in> fst ` set (ri_terms p)" by (rule imageI[OF t])
  have nz: "ri_coeff p (fst t) \<noteq> 0"
    by (rule rw3_linear_coeff_support[OF assms, THEN iffD2], rule mem)
  show ?thesis by (rule exI[where x="fst t"], rule nz)
qed

lemma rw3_linear_essential:
  assumes "rw3_linear p" "x \<in> ri_expr_vars p"
  shows "\<exists>m. ri_coeff p m \<noteq> 0 \<and> x \<in> set_mset m"
proof -
  have good: "rw3_terms_good (ri_expr_vars p) (ri_terms p)" by (rule rw3_linear_terms_good[OF assms(1)])
  from rw3_terms_cover[OF good assms(2)]
  obtain m c where mc: "(m,c) \<in> set (ri_terms p)" and hit: "x \<in> set_mset m"
    by (elim exE conjE) (rule that; assumption)
  have img: "fst (m,c) \<in> fst ` set (ri_terms p)" by (rule imageI[OF mc])
  have mem: "m \<in> fst ` set (ri_terms p)" using img by (simp only: fst_conv)
  have nz: "ri_coeff p m \<noteq> 0" by (rule rw3_linear_coeff_support[OF assms(1), THEN iffD2], rule mem)
  show ?thesis by (rule exI[where x=m], rule conjI[OF nz hit])
qed

lemma rw3_occ_coeff_properties:
  assumes "ri_coeff (ri_occ_expr e) m \<noteq> 0"
  shows "m \<noteq> {#} \<and> set_mset m \<subseteq> ri_roles e \<and> (\<forall>x. count m x \<le> 1) \<and> (ri_coeff (ri_occ_expr e) m=1 \<or> ri_coeff (ri_occ_expr e) m= -1)"
  by (fact rw3_linear_coeff_properties[OF rw3_occ_linear assms, unfolded ri_occ_vars])

lemma rw3_occ_nonzero: "\<exists>m. ri_coeff (ri_occ_expr e) m \<noteq> 0"
  by (rule rw3_linear_nonzero[OF rw3_occ_linear])

lemma rw3_occ_essential:
  assumes "x \<in> ri_roles e"
  shows "\<exists>m. ri_coeff (ri_occ_expr e) m \<noteq> 0 \<and> x \<in> set_mset m"
  by (rule rw3_linear_essential[OF rw3_occ_linear]) (simp only: ri_occ_vars assms)

end
