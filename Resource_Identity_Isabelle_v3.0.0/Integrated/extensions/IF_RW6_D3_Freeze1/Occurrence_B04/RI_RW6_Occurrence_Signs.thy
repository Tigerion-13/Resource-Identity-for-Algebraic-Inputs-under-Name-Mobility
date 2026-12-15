theory RI_RW6_Occurrence_Signs
  imports "RI_RW6_D3_B03.RI_RW6_Occurrence_Graph"
begin

text \<open>Support projection and sign rigidity. No division in the coefficient
  ring and no cancellation of dimensions. The finite index set is arbitrary;
  the witness tuple is obtained from nonempty supports, not assumed globally.\<close>

lemma rw3_project_join:
  assumes "\<Union>M \<subseteq> A" "\<Union>N \<inter> A={}" "N \<noteq> {}"
  shows "(\<lambda>m. m \<inter> A) ` rw3_join_support M N = M"
proof -
  have proj: "(m \<union> n) \<inter> A = m"
    if m: "m \<in> M" and n: "n \<in> N" for m n
  proof (rule set_eqI, rule iffI)
    fix x assume hit: "x \<in> (m \<union> n) \<inter> A"
    have un: "x \<in> m \<union> n" by (rule IntD1[OF hit])
    have xa: "x \<in> A" by (rule IntD2[OF hit])
    from un show "x \<in> m"
    proof (rule UnE)
      assume "x \<in> m"
      then show "x \<in> m" .
    next
      assume xn: "x \<in> n"
      have unN: "x \<in> \<Union>N" by (rule UnionI[OF n xn])
      have inter: "x \<in> \<Union>N \<inter> A" by (rule IntI[OF unN xa])
      have empty: "x \<in> {}" by (fact inter[unfolded assms(2)])
      have False using empty by simp
      then show "x \<in> m" by (rule FalseE)
    qed
  next
    fix x assume xm: "x \<in> m"
    have unM: "x \<in> \<Union>M" by (rule UnionI[OF m xm])
    have xa: "x \<in> A" by (rule subsetD[OF assms(1) unM])
    show "x \<in> (m \<union> n) \<inter> A"
      by (rule IntI, rule UnI1[OF xm], rule xa)
  qed
  show ?thesis
  proof (rule set_eqI, rule iffI)
    fix T assume hit: "T \<in> (\<lambda>m. m \<inter> A) ` rw3_join_support M N"
    from hit obtain S where s: "S \<in> rw3_join_support M N" and ts: "T = S \<inter> A"
      by (elim imageE) (rule that; assumption)
    from s obtain m n where m: "m \<in> M" and n: "n \<in> N" and sn: "S = m \<union> n"
      unfolding rw3_join_support_def by (elim CollectE exE conjE) (rule that; assumption)
    have tm: "T = m" by (simp only: ts sn proj[OF m n])
    show "T \<in> M" unfolding tm by (rule m)
  next
    fix T assume t: "T \<in> M"
    from assms(3) obtain n where n: "n \<in> N" by blast
    have join: "T \<union> n \<in> rw3_join_support M N"
      unfolding rw3_join_support_def
      by (rule CollectI, rule exI[where x=T], rule exI[where x=n],
          rule conjI, rule refl, rule conjI, rule t, rule n)
    have img: "(\<lambda>m. m \<inter> A) (T \<union> n) \<in> (\<lambda>m. m \<inter> A) ` rw3_join_support M N"
      by (rule imageI[OF join])
    show "T \<in> (\<lambda>m. m \<inter> A) ` rw3_join_support M N"
      by (fact img[unfolded proj[OF t n]])
  qed
qed

lemma rw3_aligned_binary_support:
  assumes "\<Union>M \<subseteq> A" "\<Union>M' \<subseteq> A" "\<Union>N \<subseteq> B" "\<Union>N' \<subseteq> B"
    "A \<inter> B={}" "M \<noteq> {}" "M' \<noteq> {}" "N \<noteq> {}" "N' \<noteq> {}"
    and eq: "rw3_join_support M N=rw3_join_support M' N'"
  shows "M=M' \<and> N=N'"
proof -
  have disj: "\<Union>X \<inter> Z = {}"
    if sub: "\<Union>X \<subseteq> Y" and apart: "Y \<inter> Z = {}" for X Y Z
  proof (rule equals0I)
    fix x assume hit: "x \<in> \<Union>X \<inter> Z"
    have xy: "x \<in> Y" by (rule subsetD[OF sub IntD1[OF hit]])
    have xz: "x \<in> Z" by (rule IntD2[OF hit])
    have both: "x \<in> Y \<inter> Z" by (rule IntI[OF xy xz])
    have empty: "x \<in> {}" by (fact both[unfolded apart])
    show False using empty by simp
  qed
  have ba: "B \<inter> A = {}" by (rule trans[OF Int_commute assms(5)])
  have na: "\<Union>N \<inter> A = {}" by (rule disj[OF assms(3) ba])
  have na': "\<Union>N' \<inter> A = {}" by (rule disj[OF assms(4) ba])
  have ml: "(\<lambda>m. m \<inter> A) ` rw3_join_support M N = M"
    by (rule rw3_project_join[OF assms(1) na assms(8)])
  have mr: "(\<lambda>m. m \<inter> A) ` rw3_join_support M' N' = M'"
    by (rule rw3_project_join[OF assms(2) na' assms(9)])
  have m: "M=M'"
  proof -
    have "M = (\<lambda>m. m \<inter> A) ` rw3_join_support M N" by (rule ml[symmetric])
    also have "... = (\<lambda>m. m \<inter> A) ` rw3_join_support M' N'" by (simp only: eq)
    also have "... = M'" by (rule mr)
    finally show "M=M'" .
  qed
  have swap: "S \<in> rw3_join_support Y X" if s: "S \<in> rw3_join_support X Y" for S X Y
  proof -
    from s obtain a b where a: "a \<in> X" and b: "b \<in> Y" and se: "S = a \<union> b"
      unfolding rw3_join_support_def by (elim CollectE exE conjE) (rule that; assumption)
    have se': "S = b \<union> a" by (rule trans[OF se Un_commute])
    show ?thesis unfolding rw3_join_support_def
      by (rule CollectI, rule exI[where x=b], rule exI[where x=a],
          rule conjI, rule se', rule conjI, rule b, rule a)
  qed
  have comm: "rw3_join_support X Y=rw3_join_support Y X" for X Y
    by (rule set_eqI, rule iffI, rule swap, assumption, rule swap, assumption)
  have eq': "rw3_join_support N M=rw3_join_support N' M'"
  proof -
    have "rw3_join_support N M = rw3_join_support M N" by (rule comm)
    also have "... = rw3_join_support M' N'" by (rule eq)
    also have "... = rw3_join_support N' M'" by (rule comm)
    finally show ?thesis .
  qed
  have mb: "\<Union>M \<inter> B = {}" by (rule disj[OF assms(1,5)])
  have mb': "\<Union>M' \<inter> B = {}" by (rule disj[OF assms(2,5)])
  have nl: "(\<lambda>m. m \<inter> B) ` rw3_join_support N M = N"
    by (rule rw3_project_join[OF assms(3) mb assms(6)])
  have nr: "(\<lambda>m. m \<inter> B) ` rw3_join_support N' M' = N'"
    by (rule rw3_project_join[OF assms(4) mb' assms(7)])
  have n: "N=N'"
  proof -
    have "N = (\<lambda>m. m \<inter> B) ` rw3_join_support N M" by (rule nl[symmetric])
    also have "... = (\<lambda>m. m \<inter> B) ` rw3_join_support N' M'" by (simp only: eq')
    also have "... = N'" by (rule nr)
    finally show "N=N'" .
  qed
  show ?thesis by (rule conjI[OF m n])
qed

lemma rw3_sign_unit: "(a::int)=1 \<or> a= -1 \<Longrightarrow> a*a=1" by auto

lemma rw3_product_sign_ratio:
  fixes P Q :: "'i \<Rightarrow> 'm \<Rightarrow> int"
  assumes fin: "finite I" and support: "\<And>i. i \<in> I \<Longrightarrow> S i \<noteq> {}"
    and ps: "\<And>i m. i \<in> I \<Longrightarrow> m \<in> S i \<Longrightarrow> P i m=1 \<or> P i m= -1"
    and qs: "\<And>i m. i \<in> I \<Longrightarrow> m \<in> S i \<Longrightarrow> Q i m=1 \<or> Q i m= -1"
    and total: "\<And>u. (\<forall>i\<in>I. u i \<in> S i) \<Longrightarrow> (\<Prod>i\<in>I. P i (u i)) = (\<Prod>i\<in>I. Q i (u i))"
  shows "\<exists>eps::'i\<Rightarrow>int. (\<forall>i\<in>I. eps i=1 \<or> eps i= -1) \<and> (\<Prod>i\<in>I. eps i)=1 \<and> (\<forall>i\<in>I. \<forall>m\<in>S i. P i m=eps i * Q i m)"
proof -
  let ?u = "\<lambda>i. SOME m. m \<in> S i"
  have u: "?u i \<in> S i" if "i \<in> I" for i
  proof (rule someI_ex)
    show "\<exists>m. m \<in> S i" using support[OF that] by auto
  qed
  let ?r = "\<lambda>i m. P i m * Q i m"
  have unit: "?r i m=1 \<or> ?r i m= -1" if "i \<in> I" "m \<in> S i" for i m
    using ps[OF that] qs[OF that] by auto
  have ratio: "(\<Prod>i\<in>I. ?r i (v i))=1" if v: "\<forall>i\<in>I. v i \<in> S i" for v
  proof -
    have square: "(\<Prod>i\<in>I. Q i (v i) * Q i (v i))=1"
    proof (rule prod.neutral, rule ballI)
      fix i assume i: "i \<in> I"
      have vi: "v i \<in> S i" by (rule bspec[OF v i])
      show "Q i (v i) * Q i (v i)=1" by (rule rw3_sign_unit[OF qs[OF i vi]])
    qed
    have "(\<Prod>i\<in>I. ?r i (v i)) = (\<Prod>i\<in>I. P i (v i)) * (\<Prod>i\<in>I. Q i (v i))" by (rule prod.distrib)
    also have "... = (\<Prod>i\<in>I. Q i (v i)) * (\<Prod>i\<in>I. Q i (v i))" by (simp only: total[OF v])
    also have "...=1" by (fact square[unfolded prod.distrib])
    finally show ?thesis .
  qed
  have base: "(\<Prod>i\<in>I. ?r i (?u i))=1" by (rule ratio) (intro ballI, rule u)
  let ?eps = "\<lambda>i. ?r i (?u i)"
  have factor: "P i m=?eps i * Q i m" if i: "i \<in> I" and m: "m \<in> S i" for i m
  proof -
    let ?v = "?u(i:=m)"
    have v: "\<forall>j\<in>I. ?v j \<in> S j" using u m by auto
    have vr: "(\<Prod>j\<in>I. ?r j (?v j))=1" by (rule ratio[OF v])
    have outside: "(\<Prod>j\<in>I-{i}. ?r j (?v j))=(\<Prod>j\<in>I-{i}. ?r j (?u j))"
      by (rule prod.cong) simp_all
    let ?rest = "\<Prod>j\<in>I-{i}. ?r j (?u j)"
    have split1: "(\<Prod>j\<in>I. ?r j (?u j)) = ?eps i * ?rest"
      by (rule prod.remove, fact fin, fact i)
    have eq1: "?eps i * ?rest=1"
      by (rule trans[OF split1[symmetric] base])
    have split2: "(\<Prod>j\<in>I. ?r j (?v j)) =
      ?r i (?v i) * (\<Prod>j\<in>I-{i}. ?r j (?v j))"
      by (rule prod.remove, fact fin, fact i)
    have updated: "?r i (?v i)=?r i m" by simp
    have split2': "(\<Prod>j\<in>I. ?r j (?v j)) = ?r i m * ?rest"
    proof -
      have "(\<Prod>j\<in>I. ?r j (?v j)) =
        ?r i (?v i) * (\<Prod>j\<in>I-{i}. ?r j (?v j))"
        by (fact split2)
      also have "... = ?r i m * ?rest" by (simp only: updated outside)
      finally show ?thesis .
    qed
    have eq2: "?r i m * ?rest=1"
      by (rule trans[OF split2'[symmetric] vr])
    have nz: "?rest \<noteq> 0" using eq1 by auto
    have mult_eq: "?r i m * ?rest = ?eps i * ?rest" using eq1 eq2 by simp
    have same: "?r i m=?eps i" using mult_eq nz by simp
    have q2: "Q i m * Q i m=1" by (rule rw3_sign_unit[OF qs[OF i m]])
    have "P i m = (P i m * Q i m) * Q i m" using q2 by (simp add: mult.assoc)
    then show ?thesis unfolding same .
  qed
  show ?thesis
  proof (rule exI[where x="?eps"], rule conjI)
    show "\<forall>i\<in>I. ?eps i=1 \<or> ?eps i= -1"
    proof (rule ballI)
      fix i assume ii: "i \<in> I"
      show "?eps i=1 \<or> ?eps i= -1"
        by (rule unit, rule ii, rule u[OF ii])
    qed
    show "(\<Prod>i\<in>I. ?eps i)=1 \<and>
      (\<forall>i\<in>I. \<forall>m\<in>S i. P i m=?eps i * Q i m)"
    proof (rule conjI)
      show "(\<Prod>i\<in>I. ?eps i)=1" by (fact base)
      show "\<forall>i\<in>I. \<forall>m\<in>S i. P i m=?eps i * Q i m"
      proof (intro ballI)
        fix i m
        assume ii: "i \<in> I" and mm: "m \<in> S i"
        show "P i m=?eps i * Q i m" by (rule factor[OF ii mm])
      qed
    qed
  qed
qed

(* Connect the factor sign argument to actual integer coefficient expansion. *)
lemma rw3_product_coeff_factor:
  assumes lin: "rw3_linear (RI_Times p q)"
    and m: "ri_coeff p m \<noteq> 0" and n: "ri_coeff q n \<noteq> 0"
  shows "ri_coeff (RI_Times p q) (m+n)=ri_coeff p m * ri_coeff q n"
proof -
  have p: "rw3_linear p" and q: "rw3_linear q" using lin by simp_all
  have pg: "rw3_terms_good (ri_expr_vars p) (ri_terms p)" by (rule rw3_linear_terms_good[OF p])
  have qg: "rw3_terms_good (ri_expr_vars q) (ri_terms q)" by (rule rw3_linear_terms_good[OF q])
  have pd: "distinct (map fst (ri_terms p))" and qd: "distinct (map fst (ri_terms q))" using pg qg unfolding rw3_terms_good_def by auto
  have mi: "m \<in> fst ` set (ri_terms p)"
    by (rule rw3_linear_coeff_support[OF p, THEN iffD1], rule m)
  have ni: "n \<in> fst ` set (ri_terms q)"
    by (rule rw3_linear_coeff_support[OF q, THEN iffD1], rule n)
  from rw3_term_fst_member[OF mi] obtain c where mc: "(m,c) \<in> set (ri_terms p)"
    by (elim exE) (rule that; assumption)
  from rw3_term_fst_member[OF ni] obtain d where nd: "(n,d) \<in> set (ri_terms q)"
    by (elim exE) (rule that; assumption)
  have c: "ri_coeff p m=c" unfolding ri_coeff_def by (rule rw3_unique_term_coeff[OF pd mc])
  have d: "ri_coeff q n=d" unfolding ri_coeff_def by (rule rw3_unique_term_coeff[OF qd nd])
  have mem: "(m+n,c*d) \<in> set (ri_terms (RI_Times p q))"
    using rw3_term_product_memberI[OF mc nd] by (simp only: ri_terms.simps fst_conv snd_conv)
  have good: "rw3_terms_good (ri_expr_vars (RI_Times p q)) (ri_terms (RI_Times p q))" by (rule rw3_linear_terms_good[OF lin])
  have dist: "distinct (map fst (ri_terms (RI_Times p q)))" using good unfolding rw3_terms_good_def by simp
  have "ri_coeff (RI_Times p q) (m+n)=c*d" unfolding ri_coeff_def by (rule rw3_unique_term_coeff[OF dist mem])
  then show ?thesis by (simp only: c d)
qed

lemma rw3_sum_coeff_factor:
  assumes lin: "rw3_linear (RI_Plus p q)" and nz: "ri_coeff p m \<noteq> 0"
  shows "ri_coeff (RI_Plus p q) m=ri_coeff p m"
proof -
  have p: "rw3_linear p" and q: "rw3_linear q" and disj: "ri_expr_vars p \<inter> ri_expr_vars q={}" using lin by simp_all
  have props: "m \<noteq> {#} \<and> set_mset m \<subseteq> ri_expr_vars p \<and> (\<forall>x. count m x \<le> 1) \<and> (ri_coeff p m=1 \<or> ri_coeff p m= -1)"
    by (rule rw3_linear_coeff_properties[OF p nz])
  have zero: "ri_coeff q m=0"
  proof (rule ccontr)
    assume "ri_coeff q m \<noteq> 0"
    then have mq: "set_mset m \<subseteq> ri_expr_vars q" using rw3_linear_coeff_properties[OF q] by auto
    have nonempty: "m \<noteq> {#}" by (rule conjunct1[OF props])
    have mp: "set_mset m \<subseteq> ri_expr_vars p" by (rule conjunct1[OF conjunct2[OF props]])
    show False by (rule rw3_nonempty_disjoint_support[OF disj nonempty mp mq])
  qed
  show ?thesis by (simp only: ri_coeff_plus zero add_0_right)
qed

end
