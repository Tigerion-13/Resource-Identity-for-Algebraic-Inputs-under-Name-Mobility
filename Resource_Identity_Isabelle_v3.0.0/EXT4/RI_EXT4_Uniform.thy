theory RI_EXT4_Uniform
  imports RI_EXT4_Essential
begin

text \<open>Uniform preservation for integer resource polynomials. The finite
family is a set of actual RI expressions, not a set of unrestricted HOL
functions. Reuse the T1 grid separation theorem verbatim.\<close>

lemma ext_uniform_grid_iff:
  fixes p :: "('r,int) ri_expr"
  assumes fr: "finite R" and onto: "m ` R = S"
  shows "(\<forall>u::'r \<Rightarrow> int. \<exists>j\<in>ext_sections R S m.
      ri_eval u p = ri_eval (u \<circ> j \<circ> m) p) \<longleftrightarrow>
    (\<exists>j\<in>ext_sections R S m. ri_poly_eq p (ri_reindex (j \<circ> m) p))"
proof
  assume h: "\<forall>u::'r \<Rightarrow> int. \<exists>j\<in>ext_sections R S m.
      ri_eval u p = ri_eval (u \<circ> j \<circ> m) p"
  show "\<exists>j\<in>ext_sections R S m. ri_poly_eq p (ri_reindex (j \<circ> m) p)"
  proof (rule ccontr)
    assume no: "\<not> (\<exists>j\<in>ext_sections R S m. ri_poly_eq p (ri_reindex (j \<circ> m) p))"
    let ?Q = "(\<lambda>j. ri_reindex (j \<circ> m) p) ` ext_sections R S m"
    have fi: "finite (m ` R)" by (rule finite_imageI, fact fr)
    have fs: "finite S" using fi by (simp only: onto)
    have fj: "finite (ext_sections R S m)" by (rule ext_sections_finite, fact fr, fact fs)
    have fin: "finite ?Q" by (rule finite_imageI, fact fj)
    have neq: "\<not> ri_poly_eq p q" if "q \<in> ?Q" for q using that no by blast
    obtain u :: "'r \<Rightarrow> int" where sep: "\<forall>q\<in>?Q. ri_eval (\<lambda>a. of_int (u a)) p \<noteq> ri_eval (\<lambda>a. of_int (u a)) q"
      using ri_grid_separate_family[OF fin neq] by blast
    obtain j where j: "j \<in> ext_sections R S m" and ev: "ri_eval u p = ri_eval (u \<circ> j \<circ> m) p" using h by blast
    have mem: "ri_reindex (j \<circ> m) p \<in> ?Q" by (rule imageI, fact j)
    have sep_at: "ri_eval (\<lambda>a. of_int (u a)) p \<noteq> ri_eval (\<lambda>a. of_int (u a)) (ri_reindex (j \<circ> m) p)"
      by (rule bspec, fact sep, fact mem)
    have iu: "(\<lambda>a. (of_int (u a)::int)) = u" by simp
    have neq_at: "ri_eval u p \<noteq> ri_eval u (ri_reindex (j \<circ> m) p)"
      by (fact sep_at[unfolded iu])
    have eval_eq: "ri_eval u (ri_reindex (j \<circ> m) p) = ri_eval (u \<circ> j \<circ> m) p"
      by (simp only: ri_eval_reindex comp_assoc)
    have same: "ri_eval u p = ri_eval u (ri_reindex (j \<circ> m) p)"
      by (rule trans, fact ev, rule sym, fact eval_eq)
    show False by (rule notE, fact neq_at, fact same)
  qed
next
  assume "\<exists>j\<in>ext_sections R S m. ri_poly_eq p (ri_reindex (j \<circ> m) p)"
  then obtain j where j: "j \<in> ext_sections R S m" and eq: "ri_poly_eq p (ri_reindex (j \<circ> m) p)" by blast
  have ev: "ri_eval u p = ri_eval (u \<circ> j \<circ> m) p" for u
    using ri_poly_eq_eval[OF eq, of u] by (simp add: ri_eval_reindex comp_assoc)
  show "\<forall>u::'r \<Rightarrow> int. \<exists>j\<in>ext_sections R S m. ri_eval u p = ri_eval (u \<circ> j \<circ> m) p"
    using j ev by blast
qed

lemma ext_poly_section_exists_iff:
  fixes p :: "('r,int) ri_expr"
  assumes vars: "ri_expr_vars p \<subseteq> R" and onto: "m ` R = S"
  shows "(\<exists>j\<in>ext_sections R S m. ri_poly_eq p (ri_reindex (j \<circ> m) p))
    \<longleftrightarrow> inj_on m (ext_essential p)"
proof -
  have sub: "ext_essential p \<subseteq> R" using ext_essential_subset[of p] vars by blast
  show ?thesis using ext_section_contains_iff[OF onto sub] ext_fixed_section_iff[OF vars onto] by blast
qed

lemma ext_grid_fixed_section:
  fixes p :: "('r,int) ri_expr"
  shows "ri_poly_eq p (ri_reindex (j \<circ> m) p) \<longleftrightarrow>
    (\<forall>u::'r \<Rightarrow> int. ri_eval u p = ri_eval (u \<circ> j \<circ> m) p)"
  by (simp add: ri_poly_eq_eval_iff ri_eval_reindex comp_assoc)

theorem ri_ext_uniform_preservation:
  fixes p :: "('r,int) ri_expr"
  assumes fr: "finite R" and onto: "m ` R = S" and vars: "ri_expr_vars p \<subseteq> R"
  shows "((\<forall>u::'r \<Rightarrow> int. \<exists>j\<in>ext_sections R S m.
      ri_eval u p = ri_eval (u \<circ> j \<circ> m) p) \<longleftrightarrow> inj_on m (ext_essential p))"
    and "((\<exists>j\<in>ext_sections R S m. \<forall>u::'r \<Rightarrow> int.
      ri_eval u p = ri_eval (u \<circ> j \<circ> m) p) \<longleftrightarrow> inj_on m (ext_essential p))"
    and "((\<exists>j\<in>ext_sections R S m. ri_poly_eq p (ri_reindex (j \<circ> m) p)) \<longleftrightarrow> inj_on m (ext_essential p))"
    and "((\<exists>j\<in>ext_sections R S m. ext_essential p \<subseteq> j ` S) \<longleftrightarrow> inj_on m (ext_essential p))"
proof -
  note a = ext_uniform_grid_iff[OF fr onto, of p]
  note b = ext_poly_section_exists_iff[OF vars onto]
  have sub: "ext_essential p \<subseteq> R" using ext_essential_subset[of p] vars by blast
  show "((\<forall>u::'r \<Rightarrow> int. \<exists>j\<in>ext_sections R S m. ri_eval u p = ri_eval (u \<circ> j \<circ> m) p) \<longleftrightarrow> inj_on m (ext_essential p))" using a b by blast
  show "((\<exists>j\<in>ext_sections R S m. \<forall>u::'r \<Rightarrow> int. ri_eval u p = ri_eval (u \<circ> j \<circ> m) p) \<longleftrightarrow> inj_on m (ext_essential p))" using b ext_grid_fixed_section[of p] by blast
  show "((\<exists>j\<in>ext_sections R S m. ri_poly_eq p (ri_reindex (j \<circ> m) p)) \<longleftrightarrow> inj_on m (ext_essential p))" by (rule b)
  show "((\<exists>j\<in>ext_sections R S m. ext_essential p \<subseteq> j ` S) \<longleftrightarrow> inj_on m (ext_essential p))" by (rule ext_section_contains_iff[OF onto sub])
qed

lemma ext_all_sections_element:
  assumes onto: "m ` R = S" and r: "r \<in> R"
  shows "(\<forall>j\<in>ext_sections R S m. r \<in> j ` S) \<longleftrightarrow> ext_fibre R m (m r) = {r}"
proof
  assume all: "\<forall>j\<in>ext_sections R S m. r \<in> j ` S"
  show "ext_fibre R m (m r) = {r}"
  proof (rule equalityI)
    show "{r} \<subseteq> ext_fibre R m (m r)" using r unfolding ext_fibre_def by simp
    show "ext_fibre R m (m r) \<subseteq> {r}"
    proof
      fix q assume q: "q \<in> ext_fibre R m (m r)"
      have qr: "q \<in> R" and mq: "m q = m r" using q unfolding ext_fibre_def by auto
      have sub: "{q} \<subseteq> R" using qr by simp
      have inj: "inj_on m {q}" by simp
      obtain j where j: "j \<in> ext_sections R S m" and mem: "q \<in> j ` S"
        using ext_section_contains_iff[OF onto sub] inj by blast
      have rm: "r \<in> j ` S" using all j by blast
      from mem obtain c where c: "c \<in> S" and qc: "q = j c" by (elim imageE) simp
      from rm obtain d where d: "d \<in> S" and rd: "r = j d" by (elim imageE) simp
      have ac: "j c \<in> R \<and> m (j c) = c" by (rule ext_section_at, fact j, fact c)
      have ad: "j d \<in> R \<and> m (j d) = d" by (rule ext_section_at, fact j, fact d)
      have mc: "m (j c) = c" using ac by (rule conjunct2)
      have md: "m (j d) = d" using ad by (rule conjunct2)
      have cd: "c = d" using mq by (simp only: qc rd mc md)
      have "q = r" by (simp only: qc rd cd)
      then show "q \<in> {r}" by simp
    qed
  qed
next
  assume one: "ext_fibre R m (m r) = {r}"
  show "\<forall>j\<in>ext_sections R S m. r \<in> j ` S"
  proof (intro ballI)
    fix j assume j: "j \<in> ext_sections R S m"
    have mr: "m r \<in> S" using r onto by blast
    have at: "j (m r) \<in> R \<and> m (j (m r)) = m r" by (rule ext_section_at, fact j, fact mr)
    have fibre: "j (m r) \<in> ext_fibre R m (m r)"
      using at unfolding ext_fibre_def by (simp only: mem_Collect_eq)
    have eq: "j (m r) = r" using fibre by (simp only: one singleton_iff)
    have mem: "j (m r) \<in> j ` S" by (rule imageI, fact mr)
    show "r \<in> j ` S" using mem by (simp only: eq)
  qed
qed

lemma ri_ext_every_section_preserves:
  fixes p :: "('r,int) ri_expr"
  assumes vars: "ri_expr_vars p \<subseteq> R" and onto: "m ` R = S"
  shows "(\<forall>j\<in>ext_sections R S m. \<forall>u::'r \<Rightarrow> int. ri_eval u p = ri_eval (u \<circ> j \<circ> m) p)
    \<longleftrightarrow> (\<forall>r\<in>ext_essential p. ext_fibre R m (m r) = {r})"
proof -
  have sub: "ext_essential p \<subseteq> R"
    by (rule subset_trans, rule ext_essential_subset, fact vars)
  have at: "(\<forall>j\<in>ext_sections R S m. r \<in> j ` S) \<longleftrightarrow> ext_fibre R m (m r) = {r}"
    if r: "r \<in> ext_essential p" for r
  proof -
    have rR: "r \<in> R" by (rule subsetD, fact sub, fact r)
    show ?thesis by (rule ext_all_sections_element, fact onto, fact rR)
  qed
  have pointwise: "(\<forall>u::'r \<Rightarrow> int. ri_eval u p = ri_eval (u \<circ> j \<circ> m) p)
    \<longleftrightarrow> ext_essential p \<subseteq> j ` S"
    if j: "j \<in> ext_sections R S m" for j
  proof -
    have grid: "ri_poly_eq p (ri_reindex (j \<circ> m) p) \<longleftrightarrow>
      (\<forall>u::'r \<Rightarrow> int. ri_eval u p = ri_eval (u \<circ> j \<circ> m) p)"
      by (rule ext_grid_fixed_section)
    have fixed: "ri_poly_eq p (ri_reindex (j \<circ> m) p) \<longleftrightarrow> ext_essential p \<subseteq> j ` S"
      by (rule ext_fixed_section_iff, fact vars, fact onto, fact j)
    show ?thesis by (rule trans, rule sym, fact grid, fact fixed)
  qed
  show ?thesis
  proof (rule iffI)
    assume all: "\<forall>j\<in>ext_sections R S m. \<forall>u::'r \<Rightarrow> int.
      ri_eval u p = ri_eval (u \<circ> j \<circ> m) p"
    show "\<forall>r\<in>ext_essential p. ext_fibre R m (m r) = {r}"
    proof (rule ballI)
      fix r assume r: "r \<in> ext_essential p"
      have mem: "\<forall>j\<in>ext_sections R S m. r \<in> j ` S"
      proof (rule ballI)
        fix j assume j: "j \<in> ext_sections R S m"
        have ev: "\<forall>u::'r \<Rightarrow> int. ri_eval u p = ri_eval (u \<circ> j \<circ> m) p"
          by (rule all[THEN bspec[where x=j]], fact j)
        have inc: "ext_essential p \<subseteq> j ` S"
          by (rule iffD1, rule pointwise, fact j, fact ev)
        show "r \<in> j ` S" by (fact subsetD[OF inc r])
      qed
      show "ext_fibre R m (m r) = {r}"
        by (rule iffD1, rule at, fact r, fact mem)
    qed
  next
    assume all: "\<forall>r\<in>ext_essential p. ext_fibre R m (m r) = {r}"
    show "\<forall>j\<in>ext_sections R S m. \<forall>u::'r \<Rightarrow> int.
      ri_eval u p = ri_eval (u \<circ> j \<circ> m) p"
    proof (rule ballI)
      fix j assume j: "j \<in> ext_sections R S m"
      have inc: "ext_essential p \<subseteq> j ` S"
      proof (rule subsetI)
        fix r assume r: "r \<in> ext_essential p"
        have one: "ext_fibre R m (m r) = {r}" by (rule all[THEN bspec[where x=r]], fact r)
        have mem: "\<forall>j\<in>ext_sections R S m. r \<in> j ` S"
          by (rule iffD2, rule at, fact r, fact one)
        show "r \<in> j ` S" by (rule mem[THEN bspec[where x=j]], fact j)
      qed
      show "\<forall>u::'r \<Rightarrow> int. ri_eval u p = ri_eval (u \<circ> j \<circ> m) p"
        by (rule iffD2, rule pointwise, fact j, fact inc)
    qed
  qed
qed

end
