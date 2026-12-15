theory RI_EXT6_Spectrum
  imports RI_EXT6_Selected
begin

text \<open>Bounds and counting for representative assignments, not for
structural-congruence classes of residual processes. Empty carriers are allowed.\<close>

lemma ext6_prefer:
  assumes onto: "m ` R = S" and sub: "A \<subseteq> R"
  shows "\<exists>j\<in>ext_sections R S m. ext6_internal S A j = m ` A"
proof -
  let ?h = "\<lambda>c. if c \<in> m ` A then inv_into A m c else inv_into R m c"
  let ?j = "\<lambda>c. if c \<in> S then ?h c else undefined"
  have j: "?j \<in> ext_sections R S m"
  proof (rule ext_section_normalize)
    fix c assume c: "c \<in> S"
    have cr: "c \<in> m ` R" by (fact c[unfolded onto[symmetric]])
    show "?h c \<in> R \<and> m (?h c) = c"
    proof (cases "c \<in> m ` A")
      case True
      have a: "inv_into A m c \<in> A" by (rule inv_into_into, fact True)
      have r: "inv_into A m c \<in> R" by (rule subsetD, fact sub, fact a)
      have eq: "m (inv_into A m c) = c" by (rule f_inv_into_f, fact True)
      show ?thesis using r eq True by simp
    next
      case False
      have r: "inv_into R m c \<in> R" by (rule inv_into_into, fact cr)
      have eq: "m (inv_into R m c) = c" by (rule f_inv_into_f, fact cr)
      show ?thesis using r eq False by simp
    qed
  qed
  have eq: "ext6_internal S A ?j = m ` A"
  proof (rule equalityI)
    show "ext6_internal S A ?j \<subseteq> m ` A"
    proof
      fix c assume c: "c \<in> ext6_internal S A ?j"
      have cs: "c \<in> S" and ca: "?j c \<in> A" using c unfolding ext6_internal_def by auto
      have at_c: "?j c \<in> R \<and> m (?j c) = c" by (rule ext_section_at, fact j, fact cs)
      have mc: "m (?j c) = c" by (rule at_c[THEN conjunct2])
      have mem: "m (?j c) \<in> m ` A" by (rule imageI, fact ca)
      show "c \<in> m ` A" by (fact mem[unfolded mc])
    qed
    show "m ` A \<subseteq> ext6_internal S A ?j"
    proof
      fix c assume c: "c \<in> m ` A"
      have cs: "c \<in> S" using c sub onto by auto
      have a: "inv_into A m c \<in> A" by (rule inv_into_into, fact c)
      show "c \<in> ext6_internal S A ?j" using cs c a unfolding ext6_internal_def by auto
    qed
  qed
  show ?thesis by (rule bexI[where x="?j"], fact eq, fact j)
qed

lemma ext6_external_bounds:
  assumes j: "j \<in> ext_sections R S m"
  shows "S - m ` I \<subseteq> ext6_external S I j \<and>
    ext6_external S I j \<subseteq> m ` (R - I)"
proof (rule conjI)
  show "S - m ` I \<subseteq> ext6_external S I j"
  proof
    fix c assume c: "c \<in> S - m ` I"
    have cs: "c \<in> S" and no: "c \<notin> m ` I" using c by auto
    have at_c: "j c \<in> R \<and> m (j c) = c" by (rule ext_section_at, fact j, fact cs)
    have mc: "m (j c) = c" by (rule at_c[THEN conjunct2])
    have ni: "j c \<notin> I"
    proof (rule notI)
      assume ji: "j c \<in> I"
      have mem: "m (j c) \<in> m ` I" by (rule imageI, fact ji)
      show False by (rule notE, fact no, fact mem[unfolded mc])
    qed
    show "c \<in> ext6_external S I j" unfolding ext6_external_mem by (rule conjI, fact cs, fact ni)
  qed
  show "ext6_external S I j \<subseteq> m ` (R - I)"
  proof
    fix c assume c: "c \<in> ext6_external S I j"
    have cs: "c \<in> S" and ni: "j c \<notin> I" using c unfolding ext6_external_mem by auto
    have at_c: "j c \<in> R \<and> m (j c) = c" by (rule ext_section_at, fact j, fact cs)
    have mc: "m (j c) = c" by (rule at_c[THEN conjunct2])
    have jr: "j c \<in> R - I" using at_c ni by auto
    have mem: "m (j c) \<in> m ` (R - I)" by (rule imageI, fact jr)
    show "c \<in> m ` (R - I)" by (fact mem[unfolded mc])
  qed
qed

lemma ext6_minimum_attained:
  assumes onto: "m ` R = S" and sub: "I \<subseteq> R"
  shows "\<exists>j\<in>ext_sections R S m. ext6_external S I j = S - m ` I"
proof -
  have ex: "\<exists>j\<in>ext_sections R S m. ext6_internal S I j = m ` I"
    by (rule ext6_prefer, fact onto, fact sub)
  from ex obtain j where j: "j \<in> ext_sections R S m" and eq: "ext6_internal S I j = m ` I" by (elim bexE)
  have ext: "ext6_external S I j = S - m ` I" unfolding ext6_external_def by (simp only: eq)
  show ?thesis by (rule bexI[where x=j], fact ext, fact j)
qed

lemma ext6_maximum_attained:
  assumes onto: "m ` R = S"
  shows "\<exists>j\<in>ext_sections R S m. ext6_external S I j = m ` (R - I)"
proof -
  have sub: "R - I \<subseteq> R" by auto
  have ex: "\<exists>j\<in>ext_sections R S m. ext6_internal S (R - I) j = m ` (R - I)"
    by (rule ext6_prefer, fact onto, fact sub)
  from ex obtain j where j: "j \<in> ext_sections R S m" and eq: "ext6_internal S (R - I) j = m ` (R - I)" by (elim bexE)
  have ext: "ext6_external S I j = ext6_internal S (R - I) j" by (rule ext6_section_external, fact j)
  have result: "ext6_external S I j = m ` (R - I)" by (rule trans, fact ext, fact eq)
  show ?thesis by (rule bexI[where x=j], fact result, fact j)
qed

lemma ext6_arity_bounds:
  assumes fr: "finite R" and onto: "m ` R = S" and j: "j \<in> ext_sections R S m"
  shows "card (S - m ` I) \<le> card (ext6_external S I j) \<and>
    card (ext6_external S I j) \<le> card (m ` (R - I))"
proof -
  have fiR: "finite (m ` R)" by (rule finite_imageI, fact fr)
  have fs: "finite S" by (fact fiR[unfolded onto])
  have exsub: "ext6_external S I j \<subseteq> S" unfolding ext6_external_def by auto
  have fe: "finite (ext6_external S I j)" by (rule finite_subset, fact exsub, fact fs)
  have fd: "finite (R - I)" using fr by simp
  have fm: "finite (m ` (R - I))" by (rule finite_imageI, fact fd)
  have bounds: "S - m ` I \<subseteq> ext6_external S I j \<and> ext6_external S I j \<subseteq> m ` (R - I)"
    by (rule ext6_external_bounds, fact j)
  show ?thesis by (rule conjI, rule card_mono, fact fe, rule bounds[THEN conjunct1],
    rule card_mono, fact fm, rule bounds[THEN conjunct2])
qed

lemma ext6_fibre_spectrum:
  assumes fr: "finite R" and onto: "m ` R = S" and sub: "I \<subseteq> R"
  shows "card (m ` (R - I)) = card (S - m ` I) + card (m ` I \<inter> m ` (R - I))"
proof -
  let ?L = "S - m ` I"
  let ?M = "m ` I \<inter> m ` (R - I)"
  have fiR: "finite (m ` R)" by (rule finite_imageI, fact fr)
  have fs: "finite S" by (fact fiR[unfolded onto])
  have fi: "finite I" by (rule finite_subset, fact sub, fact fr)
  have fL: "finite ?L" using fs by simp
  have fM: "finite ?M" using fi by simp
  have eq: "?L \<union> ?M = m ` (R - I)" using onto sub by auto
  have dis: "?L \<inter> ?M = {}" by auto
  have c: "card (?L \<union> ?M) = card ?L + card ?M"
    by (rule card_Un_disjoint, fact fL, fact fM, fact dis)
  show ?thesis by (fact c[unfolded eq])
qed

text \<open>Weighted counting over the actual canonically totalized sections.
The generic formula holds over every commutative semiring. The specialization
below uses a formal univariate polynomial via its integer evaluations.\<close>

lemma ext6_sum_rectangle:
  fixes a :: "'a \<Rightarrow> 'v::comm_semiring_1" and b :: "'b \<Rightarrow> 'v"
  assumes fA: "finite A" and fB: "finite B"
  shows "(\<Sum>x\<in>A \<times> B. a (fst x) * b (snd x)) = (\<Sum>x\<in>A. a x) * (\<Sum>y\<in>B. b y)"
  using fA
proof (induction A rule: finite_induct)
  case empty
  show ?case by simp
next
  case (insert x A)
  let ?C = "(\<lambda>y. (x,y)) ` B"
  have fC: "finite ?C" by (rule finite_imageI, fact fB)
  have fAB: "finite (A \<times> B)" using insert.hyps(1) fB by simp
  have dis: "?C \<inter> (A \<times> B) = {}" using insert.hyps(2) by auto
  have eq: "insert x A \<times> B = ?C \<union> (A \<times> B)" by auto
  have inj: "inj_on (\<lambda>y. (x,y)) B" unfolding inj_on_def by auto
  have left: "(\<Sum>p\<in>?C. a (fst p) * b (snd p)) = (\<Sum>y\<in>B. a x * b y)"
    by (simp only: sum.reindex[OF inj] comp_def fst_conv snd_conv)
  have factor: "(\<Sum>y\<in>B. a x * b y) = a x * (\<Sum>y\<in>B. b y)"
    by (simp add: sum_distrib_left)
  have split_sum: "(\<Sum>p\<in>insert x A \<times> B. a (fst p) * b (snd p)) =
    (\<Sum>p\<in>?C. a (fst p) * b (snd p)) + (\<Sum>p\<in>A \<times> B. a (fst p) * b (snd p))"
    unfolding eq by (rule sum.union_disjoint, fact fC, fact fAB, fact dis)
  show ?case using split_sum left factor insert.IH insert.hyps(1,2) by (simp add: algebra_simps)
qed

lemma ext6_weighted_sections:
  fixes w :: "'r \<Rightarrow> 'v::comm_semiring_1" and m :: "'r \<Rightarrow> 's"
  assumes fr: "finite R" and fs: "finite S"
  shows "(\<Sum>j\<in>ext_sections R S m. \<Prod>c\<in>S. w (j c)) =
    (\<Prod>c\<in>S. \<Sum>r\<in>ext_fibre R m c. w r)"
  using fs
proof (induction S rule: finite_induct)
  case empty
  have eq: "ext_sections R ({}::'s set) m = {\<lambda>_::'s. undefined}"
    unfolding ext_sections_def by (auto simp: fun_eq_iff)
  show ?case by (simp add: eq)
next
  case (insert c S)
  let ?A = "ext_sections R S m"
  let ?B = "ext_fibre R m c"
  let ?h = "\<lambda>(j,r). j(c := r)"
  have fA: "finite ?A" by (rule ext_sections_finite, fact fr, fact insert.hyps(1))
  have fB: "finite ?B" using fr by simp
  have bij: "bij_betw ?h (?A \<times> ?B) (ext_sections R (insert c S) m)"
    by (rule ext_sections_insert_bij, fact insert.hyps(2))
  have inj: "inj_on ?h (?A \<times> ?B)" using bij unfolding bij_betw_def by (rule conjunct1)
  have img: "?h ` (?A \<times> ?B) = ext_sections R (insert c S) m"
    using bij unfolding bij_betw_def by (rule conjunct2)
  have reind: "(\<Sum>j\<in>ext_sections R (insert c S) m. \<Prod>d\<in>insert c S. w (j d)) =
    (\<Sum>p\<in>?A \<times> ?B. \<Prod>d\<in>insert c S. w ((?h p) d))"
    unfolding img[symmetric] by (simp only: sum.reindex[OF inj] comp_def)
  have summand_eq: "(\<Prod>d\<in>insert c S. w ((?h p) d)) =
    (\<Prod>d\<in>S. w ((fst p) d)) * w (snd p)" if p: "p \<in> ?A \<times> ?B" for p
  proof -
    obtain j r where eq: "p = (j,r)" by (cases p) auto
    have tail: "(\<Prod>d\<in>S. w ((j(c := r)) d)) = (\<Prod>d\<in>S. w (j d))"
    proof (rule prod.cong, rule refl)
      fix d assume d: "d \<in> S"
      have dc: "d \<noteq> c" using d insert.hyps(2) by auto
      show "w ((j(c := r)) d) = w (j d)" by (simp only: fun_upd_apply dc if_False)
    qed
    have insert_prod: "(\<Prod>d\<in>insert c S. w ((j(c := r)) d)) =
      w ((j(c := r)) c) * (\<Prod>d\<in>S. w ((j(c := r)) d))"
      by (rule prod.insert, fact insert.hyps(1), fact insert.hyps(2))
    have updated_at: "(j(c := r)) c = r" by (rule fun_upd_same)
    have replace_prod: "w ((j(c := r)) c) * (\<Prod>d\<in>S. w ((j(c := r)) d)) =
      w r * (\<Prod>d\<in>S. w (j d))"
      by (simp only: updated_at tail)
    show ?thesis unfolding eq split_conv fst_conv snd_conv
      by (rule trans, fact insert_prod, rule trans, fact replace_prod, rule mult.commute)
  qed
  have terms: "(\<Sum>p\<in>?A \<times> ?B. \<Prod>d\<in>insert c S. w ((?h p) d)) =
    (\<Sum>p\<in>?A \<times> ?B. (\<Prod>d\<in>S. w ((fst p) d)) * w (snd p))"
    by (rule sum.cong, rule refl, rule summand_eq, assumption)
  have rect: "(\<Sum>p\<in>?A \<times> ?B. (\<Prod>d\<in>S. w ((fst p) d)) * w (snd p)) =
    (\<Sum>j\<in>?A. \<Prod>d\<in>S. w (j d)) * (\<Sum>r\<in>?B. w r)"
    by (rule ext6_sum_rectangle[where a="\<lambda>j. \<Prod>d\<in>S. w (j d)" and b=w], fact fA, fact fB)
  have ih_product: "(
    \<Sum>j\<in>?A. \<Prod>d\<in>S. w (j d)) * (\<Sum>r\<in>?B. w r) =
    (\<Prod>d\<in>S. \<Sum>r\<in>ext_fibre R m d. w r) * (\<Sum>r\<in>?B. w r)"
    by (simp only: insert.IH)
  have rhs: "(\<Prod>d\<in>insert c S. \<Sum>r\<in>ext_fibre R m d. w r) =
    (\<Sum>r\<in>?B. w r) * (\<Prod>d\<in>S. \<Sum>r\<in>ext_fibre R m d. w r)"
    by (rule prod.insert, fact insert.hyps(1), fact insert.hyps(2))
  have comm: "(\<Prod>d\<in>S. \<Sum>r\<in>ext_fibre R m d. w r) * (\<Sum>r\<in>?B. w r) =
    (\<Sum>r\<in>?B. w r) * (\<Prod>d\<in>S. \<Sum>r\<in>ext_fibre R m d. w r)"
    by (rule mult.commute)
  show ?case
    by (rule trans, fact reind, rule trans, fact terms, rule trans, fact rect,
        rule trans, fact ih_product, rule trans, fact comm, rule sym, fact rhs)
qed

lemma ext6_weight_fibre:
  fixes X :: "int"
  assumes fF: "finite F"
  shows "(\<Sum>r\<in>F. if r \<in> I then 1 else X) =
    int (card (F \<inter> I)) + int (card (F - I)) * X"
  using fF
proof (induction F rule: finite_induct)
  case empty
  show ?case by simp
next
  case (insert r F)
  have fi: "finite (F \<inter> I)" and fe: "finite (F - I)" using insert.hyps(1) by simp_all
  have ni: "r \<notin> F \<inter> I" and ne: "r \<notin> F - I" using insert.hyps(2) by auto
  show ?case
  proof (cases "r \<in> I")
    case True
    have i: "insert r F \<inter> I = insert r (F \<inter> I)" using True by auto
    have e: "insert r F - I = F - I" using True by auto
    show ?thesis using True insert.hyps(1,2) fi ni by (simp add: i e insert.IH algebra_simps)
  next
    case False
    have i: "insert r F \<inter> I = F \<inter> I" using False by auto
    have e: "insert r F - I = insert r (F - I)" using False by auto
    show ?thesis using False insert.hyps(1,2) fe ne by (simp add: i e insert.IH algebra_simps)
  qed
qed

lemma ext6_weight_section:
  fixes X :: "int"
  assumes fs: "finite S"
  shows "(\<Prod>c\<in>S. if j c \<in> I then 1 else X) = X ^ card (ext6_external S I j)"
  using fs
proof (induction S rule: finite_induct)
  case empty
  show ?case unfolding ext6_external_def ext6_internal_def by simp
next
  case (insert c S)
  have fin: "finite (ext6_external S I j)"
    unfolding ext6_external_def using insert.hyps(1) by simp
  have nc: "c \<notin> ext6_external S I j"
    unfolding ext6_external_mem using insert.hyps(2) by simp
  show ?case
  proof (cases "j c \<in> I")
    case True
    have eq: "ext6_external (insert c S) I j = ext6_external S I j"
      using True by (auto simp: ext6_external_mem)
    show ?thesis using True insert.hyps(1,2) by (simp add: eq insert.IH)
  next
    case False
    have eq: "ext6_external (insert c S) I j = insert c (ext6_external S I j)"
      using False by (auto simp: ext6_external_mem)
    show ?thesis using False insert.hyps(1,2) fin nc by (simp add: eq insert.IH power_Suc mult.commute)
  qed
qed

lemma ext6_generating_evaluation:
  fixes X :: int
  assumes fr: "finite R" and fs: "finite S"
  shows "(\<Sum>j\<in>ext_sections R S m. X ^ card (ext6_external S I j)) =
    (\<Prod>c\<in>S. int (card (ext_fibre R m c \<inter> I)) + int (card (ext_fibre R m c - I)) * X)"
proof -
  let ?w = "\<lambda>r. if r \<in> I then (1::int) else X"
  have section_weight: "(\<Prod>c\<in>S. ?w (j c)) = X ^ card (ext6_external S I j)" for j
    by (rule ext6_weight_section, fact fs)
  have fibre: "(\<Sum>r\<in>ext_fibre R m c. ?w r) =
    int (card (ext_fibre R m c \<inter> I)) + int (card (ext_fibre R m c - I)) * X" for c
  proof (rule ext6_weight_fibre)
    show "finite (ext_fibre R m c)" using fr by simp
  qed
  have weighted: "(\<Sum>j\<in>ext_sections R S m. \<Prod>c\<in>S. ?w (j c)) =
    (\<Prod>c\<in>S. \<Sum>r\<in>ext_fibre R m c. ?w r)"
    by (rule ext6_weighted_sections, fact fr, fact fs)
  show ?thesis by (fact weighted[unfolded section_weight fibre])
qed


lemma ext6_eval_power_expr:
  fixes u :: "unit \<Rightarrow> int"
  shows "ri_eval u (ri_expr_product (replicate n (RI_X ()))) = u () ^ n"
  by (induction n) (simp_all add: power_Suc)

lemma ext6_eval_sum_expr:
  fixes f :: "'a \<Rightarrow> (unit,int) ri_expr" and u :: "unit \<Rightarrow> int"
  assumes d: "distinct xs"
  shows "ri_eval u (foldr RI_Plus (map f xs) (RI_C 0)) = (\<Sum>x\<in>set xs. ri_eval u (f x))"
  using d by (induction xs) simp_all

lemma ext6_eval_product_expr:
  fixes f :: "'a \<Rightarrow> (unit,int) ri_expr" and u :: "unit \<Rightarrow> int"
  assumes d: "distinct xs"
  shows "ri_eval u (ri_expr_product (map f xs)) = (\<Prod>x\<in>set xs. ri_eval u (f x))"
  using d by (induction xs) simp_all

lemma ext6_generating_polynomial:
  assumes fr: "finite R" and fs: "finite S"
    and dj: "distinct js" and sj: "set js = ext_sections R S m"
    and dc: "distinct cs" and sc: "set cs = S"
  shows "ri_poly_eq
    (foldr RI_Plus (map (\<lambda>j. ri_expr_product (replicate (card (ext6_external S I j)) (RI_X ()))) js) (RI_C (0::int)))
    (ri_expr_product (map (\<lambda>c. RI_Plus (RI_C (int (card (ext_fibre R m c \<inter> I))))
      (RI_Times (RI_C (int (card (ext_fibre R m c - I)))) (RI_X ()))) cs))"
proof -
  let ?A = "\<lambda>j. ri_expr_product (replicate (card (ext6_external S I j)) (RI_X ())) :: (unit,int) ri_expr"
  let ?B = "\<lambda>c. RI_Plus (RI_C (int (card (ext_fibre R m c \<inter> I))))
      (RI_Times (RI_C (int (card (ext_fibre R m c - I)))) (RI_X ()))"
  let ?p = "foldr RI_Plus (map ?A js) (RI_C 0)"
  let ?q = "ri_expr_product (map ?B cs)"
  have ev: "\<forall>u::unit \<Rightarrow> int. ri_eval u ?p = ri_eval u ?q"
  proof (rule allI)
    fix u :: "unit \<Rightarrow> int"
    have l: "ri_eval u ?p = (\<Sum>j\<in>set js. ri_eval u (?A j))"
      by (rule ext6_eval_sum_expr, fact dj)
    have r: "ri_eval u ?q = (\<Prod>c\<in>set cs. ri_eval u (?B c))"
      by (rule ext6_eval_product_expr, fact dc)
    have left: "ri_eval u ?p = (\<Sum>j\<in>ext_sections R S m. u () ^ card (ext6_external S I j))"
      by (fact l[unfolded sj ext6_eval_power_expr])
    have right: "ri_eval u ?q = (\<Prod>c\<in>S. int (card (ext_fibre R m c \<inter> I)) + int (card (ext_fibre R m c - I)) * u ())"
      by (fact r[unfolded sc ri_eval.simps])
    have eq: "(\<Sum>j\<in>ext_sections R S m. u () ^ card (ext6_external S I j)) =
      (\<Prod>c\<in>S. int (card (ext_fibre R m c \<inter> I)) + int (card (ext_fibre R m c - I)) * u ())"
      by (rule ext6_generating_evaluation, fact fr, fact fs)
    show "ri_eval u ?p = ri_eval u ?q" by (rule trans, fact left, rule trans, fact eq, rule sym, fact right)
  qed
  show ?thesis by (rule iffD2[OF ri_poly_eq_eval_iff], fact ev)
qed

end
