theory RI_RW6_D5_Transport
  imports "RI_RW6_D5_Coefficients.RI_RW6_D5_Coefficients"
begin

text \<open>Reflect polynomial equalities along a prefix injection on role paths.
  All polynomial coefficients in this theory are integers. No injectivity
  assumption on the incidence map (names may repeat) is needed.\<close>

lemma rw5_prefix_reflect:
  fixes P Q :: "(bool list,int) ri_expr" and q :: "bool list"
    and A :: "bool list set"
  assumes pv: "ri_expr_vars P \<subseteq> A" and qv: "ri_expr_vars Q \<subseteq> A"
    and eq: "ri_poly_eq (ri_reindex (\<lambda>r. q@r) P) (ri_reindex (\<lambda>r. q@r) Q)"
  shows "ri_poly_eq P Q"
proof -
  have bij: "bij_betw (\<lambda>r. q@r) A ((\<lambda>r. q@r) ` A)"
    by (rule rw4_prefix_bij)
  have inj: "inj_on (\<lambda>r. q@r) A"
    by (rule conjunct1[OF bij[unfolded bij_betw_def]])
  show ?thesis by (rule rw6_int_poly_reindex_reflects[OF pv qv inj eq])
qed

lemma rw5_prefix_signed_reflect:
  fixes P Q :: "(bool list,int) ri_expr" and q :: "bool list"
    and A :: "bool list set" and eps :: int and m :: "bool list multiset"
  assumes pv: "ri_expr_vars P \<subseteq> A" and qv: "ri_expr_vars Q \<subseteq> A"
    and sign: "eps=1 \<or> eps= -1"
    and coeff: "\<And>m. ri_coeff (ri_reindex (\<lambda>r. q@r) P) m =
      eps * ri_coeff (ri_reindex (\<lambda>r. q@r) Q) m"
  shows "ri_coeff P m = eps * ri_coeff Q m"
  using sign
proof (rule disjE)
  assume pos: "eps=1"
  have eq: "ri_poly_eq (ri_reindex (\<lambda>r. q@r) P) (ri_reindex (\<lambda>r. q@r) Q)"
    unfolding ri_poly_eq_def
  proof (rule allI)
    fix n :: "bool list multiset"
    show "ri_coeff (ri_reindex (\<lambda>r. q@r) P) n = ri_coeff (ri_reindex (\<lambda>r. q@r) Q) n"
      using coeff[of n] by (simp add: pos)
  qed
  have local_eq: "ri_poly_eq P Q" by (rule rw5_prefix_reflect[OF pv qv eq])
  have c: "ri_coeff P m = ri_coeff Q m" by (rule spec[OF local_eq[unfolded ri_poly_eq_def]])
  show ?thesis using c by (simp add: pos)
next
  assume neg: "eps= -1"
  have nv: "ri_expr_vars (RI_Minus Q) \<subseteq> A"
    using qv by (simp only: ri_expr_vars.simps)
  have eq: "ri_poly_eq (ri_reindex (\<lambda>r. q@r) P) (ri_reindex (\<lambda>r. q@r) (RI_Minus Q))"
    unfolding ri_poly_eq_def
  proof (rule allI)
    fix n :: "bool list multiset"
    have c: "ri_coeff (ri_reindex (\<lambda>r. q@r) P) n = (-1::int) * ri_coeff (ri_reindex (\<lambda>r. q@r) Q) n"
      by (fact coeff[of n, unfolded neg])
    show "ri_coeff (ri_reindex (\<lambda>r. q@r) P) n = ri_coeff (ri_reindex (\<lambda>r. q@r) (RI_Minus Q)) n"
      using c by simp
  qed
  have local_eq: "ri_poly_eq P (RI_Minus Q)" by (rule rw5_prefix_reflect[OF pv nv eq])
  have c: "ri_coeff P m = ri_coeff (RI_Minus Q) m" by (rule spec[OF local_eq[unfolded ri_poly_eq_def]])
  show ?thesis using c by (simp add: neg)
qed

lemma rw5_local_reindex:
  fixes p q :: "bool list" and h ell :: "bool list \<Rightarrow> bool list" and t :: ri_input
  assumes point: "\<forall>r\<in>ri_roles t. q @ ell r = h (p@r)"
  shows "rw5_factor_poly h (p,t) = ri_reindex (\<lambda>r. q@r) (ri_reindex ell (ri_occ_expr t))"
  unfolding case_prod_conv ri_reindex_comp
proof (rule ri_reindex_cong)
  fix r assume r: "r \<in> ri_expr_vars (ri_occ_expr t)"
  have role: "r \<in> ri_roles t" by (fact r[unfolded ri_occ_vars])
  have same: "q@ell r=h (p@r)" by (rule bspec[OF point role])
  show "(h \<circ> (\<lambda>s. p@s)) r = ((\<lambda>s. q@s) \<circ> ell) r"
    unfolding comp_apply by (fact same[symmetric])
qed

lemma rw5_local_signed_iso:
  fixes p q :: "bool list" and h ell :: "bool list \<Rightarrow> bool list"
    and t u :: ri_input and eps :: int
  assumes bij: "bij_betw ell (ri_roles t) (ri_roles u)"
    and inc: "\<forall>r\<in>ri_roles t. ri_incidence u (ell r)=ri_incidence t r"
    and point: "\<forall>r\<in>ri_roles t. q@ell r=h (p@r)"
    and sign: "eps=1 \<or> eps= -1"
    and coeff: "\<And>m. ri_coeff (rw5_factor_poly h (p,t)) m = eps * ri_coeff (rw5_factor_poly id (q,u)) m"
  shows "rw3_role_iso t (rw4_sign (eps= -1) u)"
proof -
  let ?P = "ri_reindex ell (ri_occ_expr t)"
  let ?Q = "ri_occ_expr u"
  have img: "ell ` ri_roles t = ri_roles u"
    by (rule conjunct2[OF bij[unfolded bij_betw_def]])
  have pv: "ri_expr_vars ?P \<subseteq> ri_roles u"
    by (simp only: ri_reindex_vars ri_occ_vars img subset_refl)
  have qv: "ri_expr_vars ?Q \<subseteq> ri_roles u"
    by (simp only: ri_occ_vars subset_refl)
  have left: "rw5_factor_poly h (p,t) = ri_reindex (\<lambda>r. q@r) ?P"
    by (rule rw5_local_reindex[OF point])
  have idp: "id \<circ> (\<lambda>r. q@r) = (\<lambda>r. q@r)"
    by (rule ext) (simp add: comp_apply)
  have right: "rw5_factor_poly id (q,u) = ri_reindex (\<lambda>r. q@r) ?Q"
    by (simp only: case_prod_conv idp)
  have wide_coeff: "ri_coeff (ri_reindex (\<lambda>r. q@r) ?P) m =
      eps * ri_coeff (ri_reindex (\<lambda>r. q@r) ?Q) m" for m
    by (fact coeff[of m, unfolded left right])
  have local_coeff: "ri_coeff ?P m = eps * ri_coeff ?Q m" for m
  proof (rule rw5_prefix_signed_reflect[where P="?P" and Q="?Q" and q=q and A="ri_roles u" and eps=eps])
    show "ri_expr_vars ?P \<subseteq> ri_roles u" by (fact pv)
    show "ri_expr_vars ?Q \<subseteq> ri_roles u" by (fact qv)
    show "eps=1 \<or> eps= -1" by (fact sign)
    fix n :: "bool list multiset"
    show "ri_coeff (ri_reindex (\<lambda>r. q@r) ?P) n = eps * ri_coeff (ri_reindex (\<lambda>r. q@r) ?Q) n"
      by (fact wide_coeff[of n])
  qed
  show ?thesis
  proof (rule rw4_signed_factor_iso[where k=ell, OF bij inc sign])
    fix n :: "bool list multiset"
    show "ri_coeff ?P n = eps * ri_coeff ?Q n" by (fact local_coeff[of n])
  qed
qed

end
