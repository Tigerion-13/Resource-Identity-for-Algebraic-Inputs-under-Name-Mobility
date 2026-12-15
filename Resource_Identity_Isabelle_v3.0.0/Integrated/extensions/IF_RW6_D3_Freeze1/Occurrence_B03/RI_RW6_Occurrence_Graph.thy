theory RI_RW6_Occurrence_Graph
  imports "RI_RW6_D3_B01.RI_RW6_Occurrence_Foundation"
begin

text \<open>Connectivity via closed cuts: for a finite undirected graph this
  is the usual connectedness, avoiding a library-specific path representation.
  The partition certificate is not assumed to be unique; uniqueness is proved.\<close>

definition rw3_cut :: "'a set \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a set \<Rightarrow> bool" where
  "rw3_cut V E C \<longleftrightarrow> C \<subseteq> V \<and> (\<forall>x\<in>C. \<forall>y\<in>V-C. \<not> E x y)"

definition rw3_connected where
  "rw3_connected V E \<longleftrightarrow> V \<noteq> {} \<and> (\<forall>C. rw3_cut V E C \<longrightarrow> C={} \<or> C=V)"

definition rw3_complement where
  "rw3_complement E x y \<longleftrightarrow> x \<noteq> y \<and> \<not> E x y"

definition rw3_components where
  "rw3_components V E P \<longleftrightarrow> \<Union>P=V \<and> (\<forall>B\<in>P. rw3_connected B E \<and> rw3_cut V E B)"

lemma rw3_connected_singleton: "rw3_connected {x} E"
  unfolding rw3_connected_def rw3_cut_def by auto

lemma rw3_component_overlap:
  assumes p: "rw3_components V E P" and q: "rw3_components V E Q"
    and b: "B \<in> P" and c: "C \<in> Q" and meet: "B \<inter> C \<noteq> {}"
  shows "B=C"
proof -
  have bc: "rw3_connected B E"
    and bcut: "rw3_cut V E B"
    using p b unfolding rw3_components_def by auto
  have cc: "rw3_connected C E"
    and ccut: "rw3_cut V E C"
    using q c unfolding rw3_components_def by auto

  have inter_cut: "rw3_cut X E (X \<inter> Y)"
    if xc: "rw3_cut V E X" and yc: "rw3_cut V E Y" for X Y
  proof -
    have xs: "X \<subseteq> V"
      by (rule conjunct1[OF xc[unfolded rw3_cut_def]])
    have closed: "\<forall>x\<in>Y. \<forall>y\<in>V-Y. \<not> E x y"
      by (rule conjunct2[OF yc[unfolded rw3_cut_def]])
    show ?thesis unfolding rw3_cut_def
    proof (intro conjI)
      show "X \<inter> Y \<subseteq> X" by (rule Int_lower1)
      show "\<forall>x\<in>X \<inter> Y. \<forall>y\<in>X - (X \<inter> Y). \<not> E x y"
      proof (intro ballI)
        fix x y
        assume xm: "x \<in> X \<inter> Y"
          and ym: "y \<in> X - (X \<inter> Y)"
        have xy: "x \<in> Y" by (rule IntD2[OF xm])
        have yx: "y \<in> X" by (rule DiffD1[OF ym])
        have yv: "y \<in> V" by (rule subsetD[OF xs yx])
        have yn: "y \<notin> Y" using ym yx by auto
        have yd: "y \<in> V-Y" by (rule DiffI[OF yv yn])
        have atx: "\<forall>y\<in>V-Y. \<not> E x y"
          by (rule bspec[OF closed xy])
        show "\<not> E x y" by (rule bspec[OF atx yd])
      qed
    qed
  qed
  have cutb: "rw3_cut B E (B \<inter> C)"
    by (rule inter_cut[OF bcut ccut])
  have cutc0: "rw3_cut C E (C \<inter> B)"
    by (rule inter_cut[OF ccut bcut])
  have swap: "C \<inter> B = B \<inter> C" by (rule Int_commute)
  have cutc: "rw3_cut C E (B \<inter> C)"
    by (fact cutc0[unfolded swap])
  have ball: "\<forall>D. rw3_cut B E D \<longrightarrow> D={} \<or> D=B"
    by (rule conjunct2[OF bc[unfolded rw3_connected_def]])
  have call: "\<forall>D. rw3_cut C E D \<longrightarrow> D={} \<or> D=C"
    by (rule conjunct2[OF cc[unfolded rw3_connected_def]])
  have bi: "rw3_cut B E (B \<inter> C) \<longrightarrow> B \<inter> C={} \<or> B \<inter> C=B"
    by (rule spec[OF ball])
  have ci: "rw3_cut C E (B \<inter> C) \<longrightarrow> B \<inter> C={} \<or> B \<inter> C=C"
    by (rule spec[OF call])
  have bd: "B \<inter> C={} \<or> B \<inter> C=B" by (rule mp[OF bi cutb])
  have cd: "B \<inter> C={} \<or> B \<inter> C=C" by (rule mp[OF ci cutc])
  have be: "B \<inter> C=B" using bd meet by auto
  have ce: "B \<inter> C=C" using cd meet by auto
  show ?thesis by (rule trans[OF be[symmetric] ce])
qed

lemma rw3_components_unique:
  assumes p: "rw3_components V E P" and q: "rw3_components V E Q"
  shows "P=Q"
proof (rule equalityI)
  show "P \<subseteq> Q"
  proof (rule subsetI)
    fix B assume b: "B \<in> P"
    then obtain x where x: "x \<in> B" using p unfolding rw3_components_def rw3_connected_def by auto
    have "x \<in> V" using p b x unfolding rw3_components_def by auto
    then obtain C where c: "C \<in> Q" "x \<in> C" using q unfolding rw3_components_def by auto
    have meet: "B \<inter> C \<noteq> {}" using x c(2) by auto
    have "B=C" by (rule rw3_component_overlap[OF p q b c(1) meet])
    then show "B \<in> Q" using c(1) by simp
  qed
next
  show "Q \<subseteq> P"
  proof (rule subsetI)
    fix C assume c: "C \<in> Q"
    then obtain x where x: "x \<in> C" using q unfolding rw3_components_def rw3_connected_def by auto
    have "x \<in> V" using q c x unfolding rw3_components_def by auto
    then obtain B where b: "B \<in> P" "x \<in> B" using p unfolding rw3_components_def by auto
    have meet: "B \<inter> C \<noteq> {}" using x b(2) by auto
    have "B=C" by (rule rw3_component_overlap[OF p q b(1) c meet])
    then show "C \<in> P" using b(1) by simp
  qed
qed

lemma rw3_connected_cong:
  assumes eq: "\<And>x y. x \<in> V \<Longrightarrow> y \<in> V \<Longrightarrow> E x y = F x y"
  shows "rw3_connected V E = rw3_connected V F"
proof -
  have cut_transfer: "rw3_cut V K D"
    if hc: "rw3_cut V H D"
    and agree: "\<And>x y. x \<in> V \<Longrightarrow> y \<in> V \<Longrightarrow> H x y = K x y"
    for H K D
  proof -
    have sub: "D \<subseteq> V"
      by (rule conjunct1[OF hc[unfolded rw3_cut_def]])
    have closed: "\<forall>x\<in>D. \<forall>y\<in>V-D. \<not> H x y"
      by (rule conjunct2[OF hc[unfolded rw3_cut_def]])
    show ?thesis unfolding rw3_cut_def
    proof (intro conjI)
      show "D \<subseteq> V" by (fact sub)
      show "\<forall>x\<in>D. \<forall>y\<in>V-D. \<not> K x y"
      proof (intro ballI)
        fix x y
        assume xd: "x \<in> D" and yd: "y \<in> V-D"
        have xv: "x \<in> V" by (rule subsetD[OF sub xd])
        have yv: "y \<in> V" by (rule DiffD1[OF yd])
        have atx: "\<forall>y\<in>V-D. \<not> H x y"
          by (rule bspec[OF closed xd])
        have nh: "\<not> H x y" by (rule bspec[OF atx yd])
        have same: "H x y = K x y" by (rule agree[OF xv yv])
        show "\<not> K x y" using nh same by simp
      qed
    qed
  qed
  have rev: "F x y = E x y"
    if xv: "x \<in> V" and yv: "y \<in> V" for x y
    by (rule sym[OF eq[OF xv yv]])
  have cuts: "rw3_cut V E D = rw3_cut V F D" for D
  proof (rule iffI)
    assume c: "rw3_cut V E D"
    show "rw3_cut V F D" by (rule cut_transfer[OF c eq])
  next
    assume c: "rw3_cut V F D"
    show "rw3_cut V E D" by (rule cut_transfer[OF c rev])
  qed
  show ?thesis unfolding rw3_connected_def by (simp only: cuts)
qed

lemma rw3_cross_join_connected:
  assumes a: "A \<noteq> {}" and b: "B \<noteq> {}"
    and cross: "\<And>x y. x \<in> A \<Longrightarrow> y \<in> B \<Longrightarrow> E x y"
    and rev: "\<And>x y. x \<in> B \<Longrightarrow> y \<in> A \<Longrightarrow> E x y"
  shows "rw3_connected (A \<union> B) E"
proof -
  obtain u where uA: "u \<in> A" using a by auto
  obtain v where vB: "v \<in> B" using b by auto
  have uU: "u \<in> A \<union> B" by (rule UnI1[OF uA])
  have vU: "v \<in> A \<union> B" by (rule UnI2[OF vB])
  have nonempty: "A \<union> B \<noteq> {}" using uU by auto
  have full: "\<And>C. rw3_cut (A \<union> B) E C \<Longrightarrow> C \<noteq> {} \<Longrightarrow> C = A \<union> B"
  proof -
    fix C
    assume cut: "rw3_cut (A \<union> B) E C" and ne: "C \<noteq> {}"
    have sub: "C \<subseteq> A \<union> B"
      by (rule conjunct1[OF cut[unfolded rw3_cut_def]])
    have no_edge: "\<forall>z\<in>C. \<forall>w\<in>(A \<union> B)-C. \<not> E z w"
      by (rule conjunct2[OF cut[unfolded rw3_cut_def]])
    have closed: "\<And>z w. z \<in> C \<Longrightarrow> w \<in> A \<union> B \<Longrightarrow> E z w \<Longrightarrow> w \<in> C"
    proof -
      fix z w
      assume zc: "z \<in> C" and wu: "w \<in> A \<union> B" and edge: "E z w"
      show "w \<in> C"
      proof (rule ccontr)
        assume wn: "w \<notin> C"
        have wd: "w \<in> (A \<union> B)-C" by (rule DiffI[OF wu wn])
        have atz: "\<forall>w\<in>(A \<union> B)-C. \<not> E z w"
          by (rule bspec[OF no_edge zc])
        have no: "\<not> E z w" by (rule bspec[OF atz wd])
        show False by (rule notE[OF no edge])
      qed
    qed
    obtain x where xC: "x \<in> C" using ne by auto
    have xU: "x \<in> A \<union> B" by (rule subsetD[OF sub xC])
    have vC: "v \<in> C"
    proof (rule UnE[OF xU])
      assume xA: "x \<in> A"
      have xv: "E x v" by (rule cross[OF xA vB])
      show "v \<in> C" by (rule closed[OF xC vU xv])
    next
      assume xB: "x \<in> B"
      have xu: "E x u" by (rule rev[OF xB uA])
      have uC: "u \<in> C" by (rule closed[OF xC uU xu])
      have uv: "E u v" by (rule cross[OF uA vB])
      show "v \<in> C" by (rule closed[OF uC vU uv])
    qed
    have aC: "A \<subseteq> C"
    proof (rule subsetI)
      fix w assume wA: "w \<in> A"
      have wU: "w \<in> A \<union> B" by (rule UnI1[OF wA])
      have vw: "E v w" by (rule rev[OF vB wA])
      show "w \<in> C" by (rule closed[OF vC wU vw])
    qed
    have uC: "u \<in> C" by (rule subsetD[OF aC uA])
    have bC: "B \<subseteq> C"
    proof (rule subsetI)
      fix w assume wB: "w \<in> B"
      have wU: "w \<in> A \<union> B" by (rule UnI2[OF wB])
      have uw: "E u w" by (rule cross[OF uA wB])
      show "w \<in> C" by (rule closed[OF uC wU uw])
    qed
    have union_sub: "A \<union> B \<subseteq> C" by (rule Un_least[OF aC bC])
    show "C = A \<union> B" by (rule equalityI[OF sub union_sub])
  qed
  show "rw3_connected (A \<union> B) E"
    unfolding rw3_connected_def
  proof (rule conjI)
    show "A \<union> B \<noteq> {}" by (rule nonempty)
    show "\<forall>C. rw3_cut (A \<union> B) E C \<longrightarrow> C = {} \<or> C = A \<union> B"
    proof (intro allI impI)
      fix C assume cut: "rw3_cut (A \<union> B) E C"
      show "C = {} \<or> C = A \<union> B"
      proof (cases "C = {}")
        case True
        show "C = {} \<or> C = A \<union> B" by (rule disjI1[OF True])
      next
        case False
        have eq: "C = A \<union> B" by (rule full[OF cut False])
        show "C = {} \<or> C = A \<union> B" by (rule disjI2[OF eq])
      qed
    qed
  qed
qed

lemma rw3_disconnected_complement:
  assumes sym: "\<And>x y. x \<in> V \<Longrightarrow> y \<in> V \<Longrightarrow> E x y = E y x"
    and cut: "rw3_cut V E C" and nonempty: "C \<noteq> {}" and proper: "C \<noteq> V"
  shows "rw3_connected V (rw3_complement E)"
proof -
  have sub: "C \<subseteq> V" using cut unfolding rw3_cut_def by simp
  have v: "C \<union> (V-C)=V" using sub by auto
  have other: "V-C \<noteq> {}" using proper sub by auto
  have lr: "rw3_complement E x y" if "x \<in> C" "y \<in> V-C" for x y
    using cut that unfolding rw3_cut_def rw3_complement_def by auto
  have rl: "rw3_complement E x y" if "x \<in> V-C" "y \<in> C" for x y
    using lr[OF that(2,1)] sym[of x y] sub that unfolding rw3_complement_def by auto
  have connected_union: "rw3_connected (C \<union> (V-C)) (rw3_complement E)"
  proof (rule rw3_cross_join_connected[where A=C and B="V-C" and E="rw3_complement E"])
    show "C \<noteq> {}" by (rule nonempty)
    show "V-C \<noteq> {}" by (rule other)
    show "\<And>x y. x \<in> C \<Longrightarrow> y \<in> V-C \<Longrightarrow> rw3_complement E x y" by (fact lr)
    show "\<And>x y. x \<in> V-C \<Longrightarrow> y \<in> C \<Longrightarrow> rw3_complement E x y" by (fact rl)
  qed
  show ?thesis by (fact connected_union[unfolded v])
qed

lemma rw3_partition_root_exclusive:
  assumes p: "rw3_components V E P" and two: "B \<in> P" "C \<in> P" "B \<noteq> C"
    and sym: "\<And>x y. x \<in> V \<Longrightarrow> y \<in> V \<Longrightarrow> E x y = E y x"
  shows "rw3_connected V (rw3_complement E)"
proof -
  have bcut: "rw3_cut V E B" and bn: "B \<noteq> {}" using p two(1) unfolding rw3_components_def rw3_connected_def by auto
  have cn: "C \<noteq> {}" and cs: "C \<subseteq> V" using p two(2) unfolding rw3_components_def rw3_connected_def rw3_cut_def by auto
  have proper: "B \<noteq> V"
  proof
    assume "B=V"
    then have meet: "B \<inter> C \<noteq> {}" using cn cs by auto
    have "B=C" by (rule rw3_component_overlap[OF p p two(1,2) meet])
    then show False using two(3) by contradiction
  qed
  show ?thesis
  proof (rule rw3_disconnected_complement[where V=V and E=E and C=B])
    show "\<And>x y. x \<in> V \<Longrightarrow> y \<in> V \<Longrightarrow> E x y = E y x" by (fact sym)
    show "rw3_cut V E B" by (rule bcut)
    show "B \<noteq> {}" by (rule bn)
    show "B \<noteq> V" by (rule proper)
  qed
qed

lemma rw3_connected_only_component:
  assumes con: "rw3_connected V E" and p: "rw3_components V E P"
  shows "P={V}"
proof -
  have single: "rw3_components V E {V}" using con unfolding rw3_components_def rw3_cut_def by simp
  show ?thesis by (rule rw3_components_unique[OF p single])
qed

(* Graph is recovered from actual nonzero coefficient support. *)
definition rw3_support where
  "rw3_support (p::('a,int) ri_expr) = {set_mset m |m. ri_coeff p m \<noteq> 0}"

definition rw3_edges where
  "rw3_edges M x y \<longleftrightarrow> x \<noteq> y \<and> (\<exists>m\<in>M. x \<in> m \<and> y \<in> m)"

definition rw3_join_support where
  "rw3_join_support M N = {m \<union> n |m n. m \<in> M \<and> n \<in> N}"

lemma rw3_support_terms:
  assumes "rw3_linear p"
  shows "rw3_support p = (set_mset \<circ> fst) ` set (ri_terms p)"
  unfolding rw3_support_def using rw3_linear_coeff_support[OF assms] by (auto simp: comp_def)

lemma rw3_support_nonempty:
  assumes "rw3_linear p"
  shows "rw3_support p \<noteq> {}"
  using rw3_linear_nonzero[OF assms] unfolding rw3_support_def by auto

lemma rw3_support_carrier:
  assumes "rw3_linear p"
  shows "\<Union>(rw3_support p)=ri_expr_vars p"
proof (rule equalityI)
  show "\<Union>(rw3_support p) \<subseteq> ri_expr_vars p"
  proof (rule subsetI)
    fix x assume hit: "x \<in> \<Union>(rw3_support p)"
    from hit obtain M where M: "M \<in> rw3_support p" and xM: "x \<in> M"
      by (elim UnionE) (rule that; assumption)
    from M obtain m where eq: "M = set_mset m" and nz: "ri_coeff p m \<noteq> 0"
      unfolding rw3_support_def by (elim CollectE exE conjE) (rule that; assumption)
    have sub: "set_mset m \<subseteq> ri_expr_vars p"
      using rw3_linear_coeff_properties[OF assms nz] by (elim conjE) assumption
    have xm: "x \<in> set_mset m" by (fact xM[unfolded eq])
    show "x \<in> ri_expr_vars p" by (rule subsetD[OF sub xm])
  qed
next
  show "ri_expr_vars p \<subseteq> \<Union>(rw3_support p)"
  proof (rule subsetI)
    fix x assume xv: "x \<in> ri_expr_vars p"
    from rw3_linear_essential[OF assms xv]
    obtain m where nz: "ri_coeff p m \<noteq> 0" and xm: "x \<in> set_mset m"
      by (elim exE conjE) (rule that; assumption)
    have mem: "set_mset m \<in> rw3_support p"
      unfolding rw3_support_def
      by (rule CollectI, rule exI[where x=m], rule conjI, rule refl, rule nz)
    show "x \<in> \<Union>(rw3_support p)" by (rule UnionI[OF mem xm])
  qed
qed

lemma rw3_support_plus:
  assumes "rw3_linear (RI_Plus p q)"
  shows "rw3_support (RI_Plus p q) = rw3_support p \<union> rw3_support q"
proof -
  have p: "rw3_linear p" and q: "rw3_linear q" using assms by simp_all
  show ?thesis by (simp only: rw3_support_terms[OF assms] rw3_support_terms[OF p] rw3_support_terms[OF q] ri_terms.simps set_append image_Un)
qed

lemma rw3_support_times:
  assumes "rw3_linear (RI_Times p q)"
  shows "rw3_support (RI_Times p q) = rw3_join_support (rw3_support p) (rw3_support q)"
proof -
  have p: "rw3_linear p" and q: "rw3_linear q" using assms by simp_all
  have left: "rw3_support (RI_Times p q) = (set_mset \<circ> fst) ` set (ri_term_product (ri_terms p) (ri_terms q))"
    by (simp only: rw3_support_terms[OF assms] ri_terms.simps)
  have right: "rw3_join_support (rw3_support p) (rw3_support q) =
      {m \<union> n |m n. m \<in> (set_mset \<circ> fst) ` set (ri_terms p) \<and> n \<in> (set_mset \<circ> fst) ` set (ri_terms q)}"
    by (simp only: rw3_join_support_def rw3_support_terms[OF p] rw3_support_terms[OF q])
  show ?thesis unfolding left right
  proof (rule set_eqI, rule iffI)
    fix M
    assume mem: "M \<in> (set_mset \<circ> fst) ` set (ri_term_product (ri_terms p) (ri_terms q))"
    from mem obtain t where t: "t \<in> set (ri_term_product (ri_terms p) (ri_terms q))" and M: "M = (set_mset \<circ> fst) t"
      by (elim imageE) (rule that; assumption)
    from rw3_term_product_memberE[OF t] obtain u v where u: "u \<in> set (ri_terms p)" and v: "v \<in> set (ri_terms q)"
      and t': "t = (fst u + fst v, snd u * snd v)" by (elim exE conjE) (rule that; assumption)
    have mu: "(set_mset \<circ> fst) u \<in> (set_mset \<circ> fst) ` set (ri_terms p)" by (rule imageI[OF u])
    have mv: "(set_mset \<circ> fst) v \<in> (set_mset \<circ> fst) ` set (ri_terms q)" by (rule imageI[OF v])
    have eq: "M = (set_mset \<circ> fst) u \<union> (set_mset \<circ> fst) v" by (simp add: M t' comp_def)
    show "M \<in> {m \<union> n |m n. m \<in> (set_mset \<circ> fst) ` set (ri_terms p) \<and> n \<in> (set_mset \<circ> fst) ` set (ri_terms q)}"
      by (rule CollectI, rule exI[where x="(set_mset \<circ> fst) u"],
          rule exI[where x="(set_mset \<circ> fst) v"],
          rule conjI, rule eq, rule conjI, rule mu, rule mv)
  next
    fix M
    assume mem: "M \<in> {m \<union> n |m n. m \<in> (set_mset \<circ> fst) ` set (ri_terms p) \<and> n \<in> (set_mset \<circ> fst) ` set (ri_terms q)}"
    from mem obtain m n where m: "m \<in> (set_mset \<circ> fst) ` set (ri_terms p)" and n: "n \<in> (set_mset \<circ> fst) ` set (ri_terms q)" and M: "M = m \<union> n"
      by (elim CollectE exE conjE) (rule that; assumption)
    from m obtain u where u: "u \<in> set (ri_terms p)" and mu: "m = (set_mset \<circ> fst) u" by (elim imageE) (rule that; assumption)
    from n obtain v where v: "v \<in> set (ri_terms q)" and nv: "n = (set_mset \<circ> fst) v" by (elim imageE) (rule that; assumption)
    have prod: "(fst u + fst v, snd u * snd v) \<in> set (ri_term_product (ri_terms p) (ri_terms q))"
      by (rule rw3_term_product_memberI[OF u v])
    have eq: "M = (set_mset \<circ> fst) (fst u + fst v, snd u * snd v)" by (simp add: M mu nv comp_def)
    show "M \<in> (set_mset \<circ> fst) ` set (ri_term_product (ri_terms p) (ri_terms q))" unfolding eq by (rule imageI[OF prod])
  qed
qed

lemma rw3_support_neg:
  "rw3_support (RI_Minus p) = rw3_support p"
  unfolding rw3_support_def by simp

lemma rw3_edges_sym: "rw3_edges M x y = rw3_edges M y x"
  unfolding rw3_edges_def by auto

lemma rw3_sum_edges: "rw3_edges (M \<union> N) x y = (rw3_edges M x y \<or> rw3_edges N x y)"
  unfolding rw3_edges_def by auto

lemma rw3_product_cross:
  assumes "x \<in> \<Union>M" "y \<in> \<Union>N" "x \<noteq> y"
  shows "rw3_edges (rw3_join_support M N) x y"
proof -
  from assms(1) obtain m where m: "m \<in> M" "x \<in> m"
    by (elim UnionE) (rule that; assumption)
  from assms(2) obtain n where n: "n \<in> N" "y \<in> n"
    by (elim UnionE) (rule that; assumption)
  have mn: "m \<union> n \<in> rw3_join_support M N"
    unfolding rw3_join_support_def
    by (rule CollectI, rule exI[where x=m], rule exI[where x=n],
        rule conjI, rule refl, rule conjI, rule m(1), rule n(1))
  have both: "x \<in> m \<union> n \<and> y \<in> m \<union> n"
    by (rule conjI, rule UnI1[OF m(2)], rule UnI2[OF n(2)])
  have edge: "\<exists>S\<in>rw3_join_support M N. x \<in> S \<and> y \<in> S"
    unfolding Bex_def
    by (rule exI[where x="m \<union> n"], rule conjI, rule mn, rule both)
  show ?thesis unfolding rw3_edges_def
    by (rule conjI[OF assms(3) edge])
qed

lemma rw3_product_internal:
  assumes "\<Union>M \<inter> \<Union>N={}" "N \<noteq> {}" "x \<in> \<Union>M" "y \<in> \<Union>M"
  shows "rw3_edges (rw3_join_support M N) x y = rw3_edges M x y"
  using assms unfolding rw3_edges_def rw3_join_support_def by auto

lemma rw3_product_connected:
  assumes lin: "rw3_linear (RI_Times p q)"
  shows "rw3_connected (ri_expr_vars (RI_Times p q)) (rw3_edges (rw3_support (RI_Times p q)))"
proof -
  have p: "rw3_linear p" and q: "rw3_linear q" and d: "ri_expr_vars p \<inter> ri_expr_vars q={}" using lin by simp_all
  have pa: "ri_expr_vars p \<noteq> {}" by (rule rw3_linear_vars_nonempty[OF p])
  have qa: "ri_expr_vars q \<noteq> {}" by (rule rw3_linear_vars_nonempty[OF q])
  have cross: "rw3_edges (rw3_support (RI_Times p q)) x y" if "x \<in> ri_expr_vars p" "y \<in> ri_expr_vars q" for x y
  proof -
    have ne: "x \<noteq> y" using d that by auto
    have xp: "x \<in> \<Union>(rw3_support p)"
      unfolding rw3_support_carrier[OF p] by (rule that(1))
    have yq: "y \<in> \<Union>(rw3_support q)"
      unfolding rw3_support_carrier[OF q] by (rule that(2))
    show ?thesis unfolding rw3_support_times[OF lin]
      by (rule rw3_product_cross[OF xp yq ne])
  qed
  have rev: "rw3_edges (rw3_support (RI_Times p q)) x y" if "x \<in> ri_expr_vars q" "y \<in> ri_expr_vars p" for x y
    using cross[OF that(2,1)] by (simp only: rw3_edges_sym[of _ y x])
  show ?thesis by (simp only: ri_expr_vars.simps) (rule rw3_cross_join_connected[OF pa qa cross rev])
qed

lemma rw3_sum_complement_connected:
  assumes lin: "rw3_linear (RI_Plus p q)"
  shows "rw3_connected (ri_expr_vars (RI_Plus p q)) (rw3_complement (rw3_edges (rw3_support (RI_Plus p q))))"
proof -
  have p: "rw3_linear p" and q: "rw3_linear q" and d: "ri_expr_vars p \<inter> ri_expr_vars q={}" using lin by simp_all
  have pa: "ri_expr_vars p \<noteq> {}" by (rule rw3_linear_vars_nonempty[OF p])
  have qa: "ri_expr_vars q \<noteq> {}" by (rule rw3_linear_vars_nonempty[OF q])
  have cross: "rw3_complement (rw3_edges (rw3_support (RI_Plus p q))) x y" if "x \<in> ri_expr_vars p" "y \<in> ri_expr_vars q" for x y
    using that d rw3_support_carrier[OF p] rw3_support_carrier[OF q]
    unfolding rw3_support_plus[OF lin] rw3_complement_def rw3_edges_def by auto
  have rev: "rw3_complement (rw3_edges (rw3_support (RI_Plus p q))) x y" if "x \<in> ri_expr_vars q" "y \<in> ri_expr_vars p" for x y
    using cross[OF that(2,1)] unfolding rw3_complement_def by (auto simp: rw3_edges_sym[of _ y x])
  show ?thesis by (simp only: ri_expr_vars.simps) (rule rw3_cross_join_connected[OF pa qa cross rev])
qed

lemma rw3_equal_poly_same_graph:
  assumes "ri_poly_eq (p::('a,int) ri_expr) q"
  shows "rw3_support p=rw3_support q"
  using assms unfolding ri_poly_eq_def rw3_support_def by auto

(* Flatten just the requested operation, treating unary negation as transparent
   for supports. This is not an oriented rewrite system on the typed inputs. *)
fun rw3_sum_partition :: "('a,int) ri_expr \<Rightarrow> 'a set set" where
  "rw3_sum_partition (RI_Plus p q) = rw3_sum_partition p \<union> rw3_sum_partition q"
| "rw3_sum_partition (RI_Minus p) = rw3_sum_partition p"
| "rw3_sum_partition (RI_X x) = {{x}}"
| "rw3_sum_partition (RI_C c) = {{}}"
| "rw3_sum_partition (RI_Times p q) = {ri_expr_vars (RI_Times p q)}"
fun rw3_prod_partition :: "('a,int) ri_expr \<Rightarrow> 'a set set" where
  "rw3_prod_partition (RI_Times p q) = rw3_prod_partition p \<union> rw3_prod_partition q"
| "rw3_prod_partition (RI_Minus p) = rw3_prod_partition p"
| "rw3_prod_partition (RI_X x) = {{x}}"
| "rw3_prod_partition (RI_C c) = {{}}"
| "rw3_prod_partition (RI_Plus p q) = {ri_expr_vars (RI_Plus p q)}"

lemma rw3_components_single:
  assumes "rw3_connected A E"
  shows "rw3_components A E {A}"
  using assms unfolding rw3_components_def rw3_cut_def by simp

lemma rw3_components_merge:
  assumes p: "rw3_components A E P" and q: "rw3_components B F Q"
    and d: "A \<inter> B={}"
    and left: "\<And>x y. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> H x y=E x y"
    and right: "\<And>x y. x \<in> B \<Longrightarrow> y \<in> B \<Longrightarrow> H x y=F x y"
    and cross: "\<And>x y. x \<in> A \<Longrightarrow> y \<in> B \<Longrightarrow> \<not> H x y"
    and rev: "\<And>x y. x \<in> B \<Longrightarrow> y \<in> A \<Longrightarrow> \<not> H x y"
  shows "rw3_components (A \<union> B) H (P \<union> Q)"
proof -
  have cover: "\<Union>(P \<union> Q)=A \<union> B" using p q unfolding rw3_components_def by auto
  have extend_cut: "rw3_cut (X \<union> Y) H C"
    if kc: "rw3_cut X K C"
    and local_agree: "\<And>x y. x \<in> X \<Longrightarrow> y \<in> X \<Longrightarrow> H x y=K x y"
    and across: "\<And>x y. x \<in> X \<Longrightarrow> y \<in> Y \<Longrightarrow> \<not> H x y"
    for X Y K C
  proof -
    have sub: "C \<subseteq> X" by (rule conjunct1[OF kc[unfolded rw3_cut_def]])
    have closed: "\<forall>x\<in>C. \<forall>y\<in>X-C. \<not> K x y"
      by (rule conjunct2[OF kc[unfolded rw3_cut_def]])
    show ?thesis unfolding rw3_cut_def
    proof (intro conjI)
      show "C \<subseteq> X \<union> Y" using sub by auto
      show "\<forall>x\<in>C. \<forall>y\<in>(X \<union> Y)-C. \<not> H x y"
      proof (intro ballI)
        fix x y assume xc: "x \<in> C" and yd: "y \<in> (X \<union> Y)-C"
        have xx: "x \<in> X" by (rule subsetD[OF sub xc])
        have yu: "y \<in> X \<union> Y" by (rule DiffD1[OF yd])
        have yn: "y \<notin> C"
          by (rule conjunct2[OF yd[unfolded Diff_iff]])
        from yu show "\<not> H x y"
        proof (rule UnE)
          assume yx: "y \<in> X"
          have ydiff: "y \<in> X-C" by (rule DiffI[OF yx yn])
          have atx: "\<forall>y\<in>X-C. \<not> K x y" by (rule bspec[OF closed xc])
          have nk: "\<not> K x y" by (rule bspec[OF atx ydiff])
          have eq: "H x y=K x y" by (rule local_agree[OF xx yx])
          show "\<not> H x y" unfolding eq by (rule nk)
        next
          assume yy: "y \<in> Y"
          show "\<not> H x y" by (rule across[OF xx yy])
        qed
      qed
    qed
  qed
  have lp: "rw3_connected C H \<and> rw3_cut (A \<union> B) H C" if "C \<in> P" for C
  proof -
    have con: "rw3_connected C E" and cut: "rw3_cut A E C" using p that unfolding rw3_components_def by auto
    have sub: "C \<subseteq> A" using cut unfolding rw3_cut_def by simp
    have same: "H x y=E x y" if "x \<in> C" "y \<in> C" for x y
      by (rule left[OF subsetD[OF sub that(1)] subsetD[OF sub that(2)]])
    have agree: "rw3_connected C H = rw3_connected C E"
      by (rule rw3_connected_cong[where V=C and E=H and F=E]) (fact same)
    have hc: "rw3_connected C H" unfolding agree by (rule con)
    have hcut: "rw3_cut (A \<union> B) H C"
    proof (rule extend_cut[where X=A and Y=B and K=E])
      show "rw3_cut A E C" by (rule cut)
      show "\<And>x y. x \<in> A \<Longrightarrow> y \<in> A \<Longrightarrow> H x y=E x y" by (fact left)
      show "\<And>x y. x \<in> A \<Longrightarrow> y \<in> B \<Longrightarrow> \<not> H x y" by (fact cross)
    qed
    show ?thesis by (rule conjI[OF hc hcut])
  qed
  have rq: "rw3_connected C H \<and> rw3_cut (A \<union> B) H C" if "C \<in> Q" for C
  proof -
    have con: "rw3_connected C F" and cut: "rw3_cut B F C" using q that unfolding rw3_components_def by auto
    have sub: "C \<subseteq> B" using cut unfolding rw3_cut_def by simp
    have same: "H x y=F x y" if "x \<in> C" "y \<in> C" for x y
      by (rule right[OF subsetD[OF sub that(1)] subsetD[OF sub that(2)]])
    have agree: "rw3_connected C H = rw3_connected C F"
      by (rule rw3_connected_cong[where V=C and E=H and F=F]) (fact same)
    have hc: "rw3_connected C H" unfolding agree by (rule con)
    have hcut0: "rw3_cut (B \<union> A) H C"
    proof (rule extend_cut[where X=B and Y=A and K=F])
      show "rw3_cut B F C" by (rule cut)
      show "\<And>x y. x \<in> B \<Longrightarrow> y \<in> B \<Longrightarrow> H x y=F x y" by (fact right)
      show "\<And>x y. x \<in> B \<Longrightarrow> y \<in> A \<Longrightarrow> \<not> H x y" by (fact rev)
    qed
    have swap: "B \<union> A = A \<union> B" by (rule Un_commute)
    have hcut: "rw3_cut (A \<union> B) H C" by (fact hcut0[unfolded swap])
    show ?thesis by (rule conjI[OF hc hcut])
  qed
  show ?thesis unfolding rw3_components_def
  proof (intro conjI)
    show "\<Union>(P \<union> Q)=A \<union> B" by (rule cover)
    show "\<forall>C\<in>P \<union> Q. rw3_connected C H \<and> rw3_cut (A \<union> B) H C"
    proof (rule ballI)
      fix C assume cu: "C \<in> P \<union> Q"
      from cu show "rw3_connected C H \<and> rw3_cut (A \<union> B) H C"
      proof (rule UnE)
        assume cp: "C \<in> P"
        show ?thesis by (rule lp[OF cp])
      next
        assume cq: "C \<in> Q"
        show ?thesis by (rule rq[OF cq])
      qed
    qed
  qed
qed

lemma rw3_sum_merge_components:
  assumes lin: "rw3_linear (RI_Plus p q)"
    and pc: "rw3_components (ri_expr_vars p) (rw3_edges (rw3_support p)) P"
    and qc: "rw3_components (ri_expr_vars q) (rw3_edges (rw3_support q)) Q"
  shows "rw3_components (ri_expr_vars (RI_Plus p q)) (rw3_edges (rw3_support (RI_Plus p q))) (P \<union> Q)"
proof -
  have p: "rw3_linear p" and q: "rw3_linear q" and d: "ri_expr_vars p \<inter> ri_expr_vars q={}" using lin by simp_all
  have ap: "\<Union>(rw3_support p)=ri_expr_vars p" by (rule rw3_support_carrier[OF p])
  have aq: "\<Union>(rw3_support q)=ri_expr_vars q" by (rule rw3_support_carrier[OF q])
  have endpoint: "x \<in> \<Union>S \<and> y \<in> \<Union>S" if edge: "rw3_edges S x y" for S x y
  proof -
    have ex: "\<exists>m\<in>S. x \<in> m \<and> y \<in> m"
      by (rule conjunct2[OF edge[unfolded rw3_edges_def]])
    from ex obtain m where m: "m \<in> S" and xm: "x \<in> m" and ym: "y \<in> m"
      by (elim bexE conjE) (rule that; assumption)
    show ?thesis by (rule conjI, rule UnionI[OF m xm], rule UnionI[OF m ym])
  qed
  have no_left: "\<not> rw3_edges (rw3_support p) x y" if "x \<in> ri_expr_vars q" for x y
  proof (rule notI)
    assume edge: "rw3_edges (rw3_support p) x y"
    have hit: "x \<in> \<Union>(rw3_support p)" by (rule conjunct1[OF endpoint[OF edge]])
    have xp: "x \<in> ri_expr_vars p" by (fact hit[unfolded ap])
    show False using xp that d by auto
  qed
  have no_right: "\<not> rw3_edges (rw3_support q) x y" if "x \<in> ri_expr_vars p" for x y
  proof (rule notI)
    assume edge: "rw3_edges (rw3_support q) x y"
    have hit: "x \<in> \<Union>(rw3_support q)" by (rule conjunct1[OF endpoint[OF edge]])
    have xq: "x \<in> ri_expr_vars q" by (fact hit[unfolded aq])
    show False using xq that d by auto
  qed
  show ?thesis unfolding ri_expr_vars.simps rw3_support_plus[OF lin]
  proof (rule rw3_components_merge[where H="rw3_edges (rw3_support p \<union> rw3_support q)", OF pc qc d])
    fix x y assume x: "x \<in> ri_expr_vars p" and y: "y \<in> ri_expr_vars p"
    have nr: "\<not> rw3_edges (rw3_support q) x y"
      by (rule no_right[OF x])
    show "rw3_edges (rw3_support p \<union> rw3_support q) x y = rw3_edges (rw3_support p) x y"
      unfolding rw3_sum_edges
    proof (rule iffI)
      assume disj: "rw3_edges (rw3_support p) x y \<or> rw3_edges (rw3_support q) x y"
      from disj show "rw3_edges (rw3_support p) x y"
      proof (rule disjE)
        assume ep: "rw3_edges (rw3_support p) x y"
        show "rw3_edges (rw3_support p) x y" by (fact ep)
      next
        assume eq: "rw3_edges (rw3_support q) x y"
        have bad: False by (rule notE[OF nr eq])
        show "rw3_edges (rw3_support p) x y" by (rule FalseE[OF bad])
      qed
    next
      assume ep: "rw3_edges (rw3_support p) x y"
      show "rw3_edges (rw3_support p) x y \<or> rw3_edges (rw3_support q) x y"
        by (rule disjI1[OF ep])
    qed
  next
    fix x y assume x: "x \<in> ri_expr_vars q" and y: "y \<in> ri_expr_vars q"
    have nl: "\<not> rw3_edges (rw3_support p) x y"
      by (rule no_left[OF x])
    show "rw3_edges (rw3_support p \<union> rw3_support q) x y = rw3_edges (rw3_support q) x y"
      unfolding rw3_sum_edges
    proof (rule iffI)
      assume disj: "rw3_edges (rw3_support p) x y \<or> rw3_edges (rw3_support q) x y"
      from disj show "rw3_edges (rw3_support q) x y"
      proof (rule disjE)
        assume ep: "rw3_edges (rw3_support p) x y"
        have bad: False by (rule notE[OF nl ep])
        show "rw3_edges (rw3_support q) x y" by (rule FalseE[OF bad])
      next
        assume eq: "rw3_edges (rw3_support q) x y"
        show "rw3_edges (rw3_support q) x y" by (fact eq)
      qed
    next
      assume eq: "rw3_edges (rw3_support q) x y"
      show "rw3_edges (rw3_support p) x y \<or> rw3_edges (rw3_support q) x y"
        by (rule disjI2[OF eq])
    qed
  next
    fix x y assume x: "x \<in> ri_expr_vars p" and y: "y \<in> ri_expr_vars q"
    have nl: "\<not> rw3_edges (rw3_support p) x y"
      by (subst rw3_edges_sym[where x=x and y=y], rule no_left[OF y])
    have nr: "\<not> rw3_edges (rw3_support q) x y" by (rule no_right[OF x])
    show "\<not> rw3_edges (rw3_support p \<union> rw3_support q) x y"
      unfolding rw3_sum_edges
    proof (rule notI)
      assume disj: "rw3_edges (rw3_support p) x y \<or> rw3_edges (rw3_support q) x y"
      from disj show False
      proof (rule disjE)
        assume ep: "rw3_edges (rw3_support p) x y"
        show False by (rule notE[OF nl ep])
      next
        assume eq: "rw3_edges (rw3_support q) x y"
        show False by (rule notE[OF nr eq])
      qed
    qed
  next
    fix x y assume x: "x \<in> ri_expr_vars q" and y: "y \<in> ri_expr_vars p"
    have nl: "\<not> rw3_edges (rw3_support p) x y" by (rule no_left[OF x])
    have nr: "\<not> rw3_edges (rw3_support q) x y"
      by (subst rw3_edges_sym[where x=x and y=y], rule no_right[OF y])
    show "\<not> rw3_edges (rw3_support p \<union> rw3_support q) x y"
      unfolding rw3_sum_edges
    proof (rule notI)
      assume disj: "rw3_edges (rw3_support p) x y \<or> rw3_edges (rw3_support q) x y"
      from disj show False
      proof (rule disjE)
        assume ep: "rw3_edges (rw3_support p) x y"
        show False by (rule notE[OF nl ep])
      next
        assume eq: "rw3_edges (rw3_support q) x y"
        show False by (rule notE[OF nr eq])
      qed
    qed
  qed
qed

lemma rw3_prod_merge_components:
  assumes lin: "rw3_linear (RI_Times p q)"
    and pc: "rw3_components (ri_expr_vars p) (rw3_complement (rw3_edges (rw3_support p))) P"
    and qc: "rw3_components (ri_expr_vars q) (rw3_complement (rw3_edges (rw3_support q))) Q"
  shows "rw3_components (ri_expr_vars (RI_Times p q)) (rw3_complement (rw3_edges (rw3_support (RI_Times p q)))) (P \<union> Q)"
proof -
  have p: "rw3_linear p" and q: "rw3_linear q" and d: "ri_expr_vars p \<inter> ri_expr_vars q={}" using lin by simp_all
  let ?M = "rw3_support p" let ?N = "rw3_support q"
  have ap: "\<Union>?M=ri_expr_vars p" by (rule rw3_support_carrier[OF p])
  have aq: "\<Union>?N=ri_expr_vars q" by (rule rw3_support_carrier[OF q])
  have mn: "\<Union>?M \<inter> \<Union>?N={}" using ap aq d by simp
  have nm: "\<Union>?N \<inter> \<Union>?M={}" using mn by (simp add: Int_commute)
  have neM: "?M \<noteq> {}" by (rule rw3_support_nonempty[OF p])
  have neN: "?N \<noteq> {}" by (rule rw3_support_nonempty[OF q])
  have comm: "rw3_join_support ?M ?N=rw3_join_support ?N ?M" unfolding rw3_join_support_def by (auto simp: Un_commute)
  show ?thesis unfolding ri_expr_vars.simps rw3_support_times[OF lin]
  proof (rule rw3_components_merge[where H="rw3_complement (rw3_edges (rw3_join_support ?M ?N))", OF pc qc d])
    fix x y assume x: "x \<in> ri_expr_vars p" and y: "y \<in> ri_expr_vars p"
    have "rw3_edges (rw3_join_support ?M ?N) x y=rw3_edges ?M x y"
      by (rule rw3_product_internal[OF mn neN]) (simp_all only: ap x y)
    then show "rw3_complement (rw3_edges (rw3_join_support ?M ?N)) x y=rw3_complement (rw3_edges ?M) x y" by (simp only: rw3_complement_def)
  next
    fix x y assume x: "x \<in> ri_expr_vars q" and y: "y \<in> ri_expr_vars q"
    have "rw3_edges (rw3_join_support ?N ?M) x y=rw3_edges ?N x y"
      by (rule rw3_product_internal[OF nm neM]) (simp_all only: aq x y)
    then show "rw3_complement (rw3_edges (rw3_join_support ?M ?N)) x y=rw3_complement (rw3_edges ?N) x y" by (simp only: rw3_complement_def comm)
  next
    fix x y assume x: "x \<in> ri_expr_vars p" and y: "y \<in> ri_expr_vars q"
    have xp: "x \<in> \<Union>?M" unfolding ap by (rule x)
    have yq: "y \<in> \<Union>?N" unfolding aq by (rule y)
    have ne: "x \<noteq> y" using x y d by auto
    have edge: "rw3_edges (rw3_join_support ?M ?N) x y"
      by (rule rw3_product_cross[OF xp yq ne])
    show "\<not> rw3_complement (rw3_edges (rw3_join_support ?M ?N)) x y"
      unfolding rw3_complement_def using edge by simp
  next
    fix x y assume x: "x \<in> ri_expr_vars q" and y: "y \<in> ri_expr_vars p"
    have yp: "y \<in> \<Union>?M" unfolding ap by (rule y)
    have xq: "x \<in> \<Union>?N" unfolding aq by (rule x)
    have ne: "y \<noteq> x" using x y d by auto
    have edge0: "rw3_edges (rw3_join_support ?M ?N) y x"
      by (rule rw3_product_cross[OF yp xq ne])
    have edge: "rw3_edges (rw3_join_support ?M ?N) x y"
      by (subst rw3_edges_sym[where x=x and y=y], rule edge0)
    show "\<not> rw3_complement (rw3_edges (rw3_join_support ?M ?N)) x y"
      unfolding rw3_complement_def using edge by simp
  qed
qed

lemma rw3_flat_sum_components:
  assumes "rw3_linear p"
  shows "rw3_components (ri_expr_vars p) (rw3_edges (rw3_support p)) (rw3_sum_partition p)"
  using assms
proof (induction p)
  case (RI_X x)
  show ?case by (simp only: ri_expr_vars.simps rw3_sum_partition.simps rw3_prod_partition.simps) (rule rw3_components_single, rule rw3_connected_singleton)
next
  case (RI_C c)
  then show ?case by simp
next
  case (RI_Plus p q)
  have linp: "rw3_linear p" and linq: "rw3_linear q" using RI_Plus.prems by simp_all
  note pc = RI_Plus.IH(1)[OF linp]
  note qc = RI_Plus.IH(2)[OF linq]
  show ?case unfolding rw3_sum_partition.simps
    by (rule rw3_sum_merge_components[OF RI_Plus.prems pc qc])
next
  case (RI_Times p q)
  show ?case by (simp only: rw3_sum_partition.simps) (rule rw3_components_single, rule rw3_product_connected[OF RI_Times.prems])
next
  case (RI_Minus p)
  then show ?case by (simp add: rw3_support_neg)
qed

lemma rw3_flat_prod_components:
  assumes "rw3_linear p"
  shows "rw3_components (ri_expr_vars p) (rw3_complement (rw3_edges (rw3_support p))) (rw3_prod_partition p)"
  using assms
proof (induction p)
  case (RI_X x)
  show ?case by (simp only: ri_expr_vars.simps rw3_sum_partition.simps rw3_prod_partition.simps) (rule rw3_components_single, rule rw3_connected_singleton)
next
  case (RI_C c)
  then show ?case by simp
next
  case (RI_Plus p q)
  show ?case by (simp only: rw3_prod_partition.simps) (rule rw3_components_single, rule rw3_sum_complement_connected[OF RI_Plus.prems])
next
  case (RI_Times p q)
  have linp: "rw3_linear p" and linq: "rw3_linear q" using RI_Times.prems by simp_all
  note pc = RI_Times.IH(1)[OF linp]
  note qc = RI_Times.IH(2)[OF linq]
  show ?case unfolding rw3_prod_partition.simps
    by (rule rw3_prod_merge_components[OF RI_Times.prems pc qc])
next
  case (RI_Minus p)
  then show ?case by (simp add: rw3_support_neg)
qed

lemma rw3_rigidity_partitions:
  assumes p: "rw3_linear p" and q: "rw3_linear q" and eq: "ri_poly_eq p q"
  shows "rw3_sum_partition p=rw3_sum_partition q \<and> rw3_prod_partition p=rw3_prod_partition q"
proof -
  have sup: "rw3_support p=rw3_support q" by (rule rw3_equal_poly_same_graph[OF eq])
  have vars: "ri_expr_vars p=ri_expr_vars q" using rw3_support_carrier[OF p] rw3_support_carrier[OF q] sup by simp
  have sumq: "rw3_components (ri_expr_vars p) (rw3_edges (rw3_support p)) (rw3_sum_partition q)"
    unfolding vars sup by (rule rw3_flat_sum_components[OF q])
  have prodq: "rw3_components (ri_expr_vars p) (rw3_complement (rw3_edges (rw3_support p))) (rw3_prod_partition q)"
    unfolding vars sup by (rule rw3_flat_prod_components[OF q])
  show ?thesis by (rule conjI, rule rw3_components_unique[OF rw3_flat_sum_components[OF p] sumq], rule rw3_components_unique[OF rw3_flat_prod_components[OF p] prodq])
qed

lemma rw3_support_leaf: "rw3_support (RI_X x) = {{x}}"
proof -
  have lin: "rw3_linear (RI_X x)" by simp
  show ?thesis by (simp only: rw3_support_terms[OF lin] ri_terms.simps) (simp add: comp_def)
qed

lemma rw3_support_reindex:
  assumes lin: "rw3_linear p" and inj: "inj_on g (ri_expr_vars p)"
  shows "rw3_support (ri_reindex g p) = image g ` rw3_support p"
  using lin inj
proof (induction p)
  case (RI_X x)
  show ?case by (simp add: rw3_support_leaf)
next
  case (RI_C c)
  then show ?case by simp
next
  case (RI_Plus p q)
  have linp: "rw3_linear p" and linq: "rw3_linear q" using RI_Plus.prems(1) by simp_all
  have ip: "inj_on g (ri_expr_vars p)" and iq: "inj_on g (ri_expr_vars q)" using RI_Plus.prems(2) by (auto simp: inj_on_def)
  have rl: "rw3_linear (ri_reindex g (RI_Plus p q))" by (rule rw3_linear_reindex[OF RI_Plus.prems])
  have rl': "rw3_linear (RI_Plus (ri_reindex g p) (ri_reindex g q))" using rl by (simp only: ri_reindex.simps)
  show ?case by (simp only: ri_reindex.simps rw3_support_plus[OF rl'] rw3_support_plus[OF RI_Plus.prems(1)] RI_Plus.IH(1)[OF linp ip] RI_Plus.IH(2)[OF linq iq] image_Un)
next
  case (RI_Times p q)
  have linp: "rw3_linear p" and linq: "rw3_linear q" using RI_Times.prems(1) by simp_all
  have ip: "inj_on g (ri_expr_vars p)" and iq: "inj_on g (ri_expr_vars q)" using RI_Times.prems(2) by (auto simp: inj_on_def)
  have rl: "rw3_linear (ri_reindex g (RI_Times p q))" by (rule rw3_linear_reindex[OF RI_Times.prems])
  have rl': "rw3_linear (RI_Times (ri_reindex g p) (ri_reindex g q))" using rl by (simp only: ri_reindex.simps)
  have im: "rw3_join_support (image g ` M) (image g ` N) = image g ` rw3_join_support M N" for M N
  proof (rule set_eqI, rule iffI)
    fix S
    assume mem: "S \<in> rw3_join_support (image g ` M) (image g ` N)"
    from mem obtain U W where u: "U \<in> image g ` M" and w: "W \<in> image g ` N" and eq: "S = U \<union> W"
      unfolding rw3_join_support_def by (elim CollectE exE conjE) (rule that; assumption)
    from u obtain m where m: "m \<in> M" and gu: "U = g ` m"
      by (elim imageE) (rule that; assumption)
    from w obtain n where n: "n \<in> N" and gw: "W = g ` n"
      by (elim imageE) (rule that; assumption)
    have mn: "m \<union> n \<in> rw3_join_support M N"
      unfolding rw3_join_support_def
      by (rule CollectI, rule exI[where x=m], rule exI[where x=n],
          rule conjI, rule refl, rule conjI, rule m, rule n)
    have se: "S = g ` (m \<union> n)" by (simp only: eq gu gw image_Un)
    show "S \<in> image g ` rw3_join_support M N"
      unfolding se by (rule imageI[OF mn])
  next
    fix S
    assume mem: "S \<in> image g ` rw3_join_support M N"
    from mem obtain T where t: "T \<in> rw3_join_support M N" and st: "S = g ` T"
      by (elim imageE) (rule that; assumption)
    from t obtain m n where m: "m \<in> M" and n: "n \<in> N" and eq: "T = m \<union> n"
      unfolding rw3_join_support_def by (elim CollectE exE conjE) (rule that; assumption)
    have gm: "g ` m \<in> image g ` M" by (rule imageI[OF m])
    have gn: "g ` n \<in> image g ` N" by (rule imageI[OF n])
    have se: "S = g ` m \<union> g ` n" by (simp only: st eq image_Un)
    show "S \<in> rw3_join_support (image g ` M) (image g ` N)"
      unfolding rw3_join_support_def
      by (rule CollectI, rule exI[where x="g ` m"], rule exI[where x="g ` n"],
          rule conjI, rule se, rule conjI, rule gm, rule gn)
  qed
  show ?case by (simp only: ri_reindex.simps rw3_support_times[OF rl'] rw3_support_times[OF RI_Times.prems(1)] RI_Times.IH(1)[OF linp ip] RI_Times.IH(2)[OF linq iq] im)
next
  case (RI_Minus p)
  have p: "rw3_linear p" and i: "inj_on g (ri_expr_vars p)" using RI_Minus.prems by simp_all
  show ?case by (simp only: ri_reindex.simps rw3_support_neg RI_Minus.IH[OF p i])
qed

lemma rw3_support_member:
  assumes "rw3_linear p" "m \<in> rw3_support p"
  shows "finite m \<and> m \<noteq> {} \<and> m \<subseteq> ri_expr_vars p"
proof -
  obtain n where m: "m=set_mset n" and nz: "ri_coeff p n \<noteq> 0" using assms(2) unfolding rw3_support_def by auto
  show ?thesis using rw3_linear_coeff_properties[OF assms(1) nz] by (auto simp: m)
qed

end
