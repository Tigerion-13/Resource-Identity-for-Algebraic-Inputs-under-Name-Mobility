theory RI_Quotient_Descent
  imports RI_Presentation_Tests
begin

text \<open>Descent through two arbitrary surjections.  The old bijection
  identifies their kernels on the actual carriers.  Neither quotient map
  is assumed injective; the representative chosen by inv_into is used
  only on the image of the source carrier.\<close>
lemma ri_quotient_bij_descent:
  fixes h :: "'r \<Rightarrow> 's" and m :: "'r \<Rightarrow> 'a" and n :: "'s \<Rightarrow> 'b"
  assumes bij: "bij_betw h R S"
    and mi: "m ` R = A" and ni: "n ` S = B"
    and ker: "\<And>r t. r \<in> R \<Longrightarrow> t \<in> R \<Longrightarrow>
      (m r = m t) = (n (h r) = n (h t))"
  shows "\<exists>j. bij_betw j A B \<and> (\<forall>r\<in>R. j (m r) = n (h r))"
proof -
  let ?j = "\<lambda>a. n (h (inv_into R m a))"
  have hi: "h ` R = S" using bij unfolding bij_betw_def by (rule conjunct2)
  have sq: "?j (m r) = n (h r)" if r: "r \<in> R" for r
  proof -
    have mem: "m r \<in> m ` R" by (rule imageI, rule r)
    have w: "inv_into R m (m r) \<in> R" by (rule inv_into_into, rule mem)
    have e: "m (inv_into R m (m r)) = m r" by (rule f_inv_into_f, rule mem)
    show ?thesis by (rule ker[OF w r, THEN iffD1], rule e)
  qed
  have lift: "\<exists>r\<in>R. a = m r" if a: "a \<in> A" for a
  proof -
    have "a \<in> m ` R" by (fact a[unfolded mi[symmetric]])
    then show ?thesis by auto
  qed
  have inj: "inj_on ?j A"
  proof (rule inj_onI)
    fix a b assume a: "a \<in> A" and b: "b \<in> A" and eq: "?j a = ?j b"
    from lift[OF a] obtain r where r: "r \<in> R" and ar: "a = m r" by (elim bexE)
    from lift[OF b] obtain t where t: "t \<in> R" and bt: "b = m t" by (elim bexE)
    have e: "n (h r) = n (h t)" by (fact eq[unfolded ar bt sq[OF r] sq[OF t]])
    show "a = b" unfolding ar bt by (rule ker[OF r t, THEN iffD2], rule e)
  qed
  have im: "?j ` A = B"
  proof -
    have e: "?j ` (m ` R) = (\<lambda>r. n (h r)) ` R"
      unfolding image_image
      by (rule image_cong, rule refl, rule sq)
    have e': "(\<lambda>r. n (h r)) ` R = n ` (h ` R)"
      by (simp only: image_image)
    show ?thesis by (rule trans, rule e[unfolded mi], rule e'[unfolded hi ni])
  qed
  have b: "bij_betw ?j A B" unfolding bij_betw_def by (rule conjI, rule inj, rule im)
  show ?thesis
    by (rule exI[where x="?j"], rule conjI, rule b, rule ballI, rule sq)
qed

text \<open>Polynomial transport through the same commuting square.  The
  domain restriction is on the syntactic variable carrier, not on the
  coefficient support (zero-coefficient resource obligations survive).\<close>
lemma ri_quotient_poly_descent:
  fixes p :: "('r,int) ri_expr" and q :: "('s,int) ri_expr"
    and m :: "'r \<Rightarrow> 'a" and n :: "'s \<Rightarrow> 'b" and j :: "'a \<Rightarrow> 'b"
  assumes vars: "ri_expr_vars p \<subseteq> R"
    and eq: "ri_poly_eq (ri_reindex h p) q"
    and sq: "\<forall>r\<in>R. j (m r) = n (h r)"
  shows "ri_poly_eq (ri_reindex j (ri_reindex m p)) (ri_reindex n q)"
proof -
  have commute: "ri_reindex (j \<circ> m) p = ri_reindex (n \<circ> h) p"
  proof (rule ri_reindex_cong)
    fix r assume r: "r \<in> ri_expr_vars p"
    have mem: "r \<in> R" by (rule subsetD[OF vars r])
    show "(j \<circ> m) r = (n \<circ> h) r" unfolding comp_apply
      by (rule bspec[OF sq mem])
  qed
  have lift: "ri_poly_eq (ri_reindex n (ri_reindex h p)) (ri_reindex n q)"
    by (rule ri_poly_eq_reindex, rule eq)
  have e: "ri_poly_eq (ri_reindex (n \<circ> h) p) (ri_reindex n q)"
    by (fact lift[unfolded ri_reindex_comp])
  show ?thesis unfolding ri_reindex_comp commute by (fact e)
qed

end
