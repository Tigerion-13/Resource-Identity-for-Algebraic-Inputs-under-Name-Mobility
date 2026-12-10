theory RI_Presentation_Mobility
  imports RI_Presentation_Tests
begin

section \<open>Quotient Descent\<close>

(* Source theory: RI_Quotient_Descent (v1.1.0). Original body follows. *)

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


section \<open>Presentation Mobility\<close>

(* Source theory: RI_Presentation_Mobility (v1.1.0). Original body follows. *)

lemma ri_move_occ_identity:
  assumes r: "r \<in> ri_resources Occurrence e"
  shows "ri_move Occurrence g e r = r"
proof -
  have mem: "r \<in> ri_mu Occurrence e ` ri_roles e" by (fact r[unfolded ri_mu_image[symmetric]])
  from mem obtain p where p: "p \<in> ri_roles e" and r0: "r = ri_mu Occurrence e p"
    by (elim imageE) simp
  show ?thesis unfolding r0 ri_move_mu[OF p] by (rule ri_mu_occ_mobility[OF p])
qed

lemma ri_move_sharing_kernel:
  assumes r: "r \<in> ri_resources Sharing e" and t: "t \<in> ri_resources Sharing e"
  shows "(ri_move Sharing g e r = ri_move Sharing g e t) =
    (g (ri_rho e r) = g (ri_rho e t))"
proof -
  let ?f = "ri_rename g e"
  let ?m = "ri_move Sharing g e"
  have im: "?m ` ri_resources Sharing e = ri_resources Sharing ?f" by (rule ri_move_onto)
  have mr: "?m r \<in> ?m ` ri_resources Sharing e" by (rule imageI, rule r)
  have mt: "?m t \<in> ?m ` ri_resources Sharing e" by (rule imageI, rule t)
  have br: "?m r \<in> ri_resources Sharing ?f" by (fact mr[unfolded im])
  have bt: "?m t \<in> ri_resources Sharing ?f" by (fact mt[unfolded im])
  have bi: "bij_betw (ri_rho ?f) (ri_resources Sharing ?f) (ri_input_names ?f)"
    by (rule ri_sharing_bij)
  have inj: "inj_on (ri_rho ?f) (ri_resources Sharing ?f)"
    using bi unfolding bij_betw_def by (rule conjunct1)
  have ir: "ri_rho ?f (?m r) = g (ri_rho e r)" by (rule ri_move_incidence[OF r])
  have it: "ri_rho ?f (?m t) = g (ri_rho e t)" by (rule ri_move_incidence[OF t])
  show ?thesis
  proof (rule iffI)
    assume eq: "?m r = ?m t"
    have a: "ri_rho ?f (?m r) = ri_rho ?f (?m t)" by (simp only: eq)
    show "g (ri_rho e r) = g (ri_rho e t)" by (fact a[unfolded ir it])
  next
    assume eq: "g (ri_rho e r) = g (ri_rho e t)"
    have a: "ri_rho ?f (?m r) = ri_rho ?f (?m t)" unfolding ir it by (fact eq)
    show "?m r = ?m t" by (rule inj_onD[OF inj a br bt])
  qed
qed

lemma ri_iso_move_kernel:
  assumes bij: "bij_betw h (ri_resources k e) (ri_resources k f)"
    and inc: "\<forall>r\<in>ri_resources k e. ri_rho f (h r) = ri_rho e r"
    and r: "r \<in> ri_resources k e" and t: "t \<in> ri_resources k e"
  shows "(ri_move k g e r = ri_move k g e t) =
    (ri_move k g f (h r) = ri_move k g f (h t))"
proof -
  have im: "h ` ri_resources k e = ri_resources k f" using bij unfolding bij_betw_def by (rule conjunct2)
  have inj: "inj_on h (ri_resources k e)" using bij unfolding bij_betw_def by (rule conjunct1)
  have hr0: "h r \<in> h ` ri_resources k e" by (rule imageI, rule r)
  have ht0: "h t \<in> h ` ri_resources k e" by (rule imageI, rule t)
  have hr: "h r \<in> ri_resources k f" by (fact hr0[unfolded im])
  have ht: "h t \<in> ri_resources k f" by (fact ht0[unfolded im])
  show ?thesis
  proof (cases k)
    case Occurrence
    have rr: "r \<in> ri_resources Occurrence e" by (fact r[unfolded Occurrence])
    have tt: "t \<in> ri_resources Occurrence e" by (fact t[unfolded Occurrence])
    have rr': "h r \<in> ri_resources Occurrence f" by (fact hr[unfolded Occurrence])
    have tt': "h t \<in> ri_resources Occurrence f" by (fact ht[unfolded Occurrence])
    show ?thesis unfolding Occurrence ri_move_occ_identity[OF rr] ri_move_occ_identity[OF tt]
        ri_move_occ_identity[OF rr'] ri_move_occ_identity[OF tt']
    proof (rule iffI)
      assume "r = t" then show "h r = h t" by simp
    next
      assume eq: "h r = h t"
      show "r = t" by (rule inj_onD[OF inj eq r t])
    qed
  next
    case Sharing
    have rr: "r \<in> ri_resources Sharing e" by (fact r[unfolded Sharing])
    have tt: "t \<in> ri_resources Sharing e" by (fact t[unfolded Sharing])
    have rr': "h r \<in> ri_resources Sharing f" by (fact hr[unfolded Sharing])
    have tt': "h t \<in> ri_resources Sharing f" by (fact ht[unfolded Sharing])
    have ir: "ri_rho f (h r) = ri_rho e r" by (rule bspec[OF inc r])
    have it: "ri_rho f (h t) = ri_rho e t" by (rule bspec[OF inc t])
    show ?thesis unfolding Sharing ri_move_sharing_kernel[OF rr tt]
        ri_move_sharing_kernel[OF rr' tt'] ir it by (rule refl)
  qed
qed

text \<open>The witness is retained, including its exact re-quotienting
  square.  This is stronger than merely finding an unrelated new iso.\<close>
lemma ri_input_iso_mobility_witness:
  assumes bij: "bij_betw h (ri_resources k e) (ri_resources k f)"
    and inc: "\<forall>r\<in>ri_resources k e. ri_rho f (h r) = ri_rho e r"
    and poly: "ri_poly_eq (ri_reindex h (ri_res_expr k e)) (ri_res_expr k f)"
  shows "\<exists>j. bij_betw j (ri_resources k (ri_rename g e)) (ri_resources k (ri_rename g f)) \<and>
    (\<forall>r\<in>ri_resources k e. j (ri_move k g e r) = ri_move k g f (h r)) \<and>
    (\<forall>a\<in>ri_resources k (ri_rename g e). ri_rho (ri_rename g f) (j a) = ri_rho (ri_rename g e) a) \<and>
    ri_poly_eq (ri_reindex j (ri_res_expr k (ri_rename g e))) (ri_res_expr k (ri_rename g f))"
proof -
  let ?R = "ri_resources k e"
  let ?S = "ri_resources k f"
  let ?m = "ri_move k g e"
  let ?n = "ri_move k g f"
  let ?A = "ri_resources k (ri_rename g e)"
  let ?B = "ri_resources k (ri_rename g f)"
  have mi: "?m ` ?R = ?A" by (rule ri_move_onto)
  have ni: "?n ` ?S = ?B" by (rule ri_move_onto)
  have ex: "\<exists>j. bij_betw j ?A ?B \<and> (\<forall>r\<in>?R. j (?m r) = ?n (h r))"
  proof (rule ri_quotient_bij_descent[where h=h and R="?R" and S="?S" and m="?m" and n="?n"])
    show "bij_betw h ?R ?S" by (fact bij)
    show "?m ` ?R = ?A" by (fact mi)
    show "?n ` ?S = ?B" by (fact ni)
    fix r t assume r: "r \<in> ?R" and t: "t \<in> ?R"
    show "(?m r = ?m t) = (?n (h r) = ?n (h t))"
      by (rule ri_iso_move_kernel[OF bij inc r t])
  qed
  from ex obtain j where jb: "bij_betw j ?A ?B" and sq: "\<forall>r\<in>?R. j (?m r) = ?n (h r)"
    by (elim exE conjE)
  have hi: "h ` ?R = ?S" using bij unfolding bij_betw_def by (rule conjunct2)
  have incidence: "\<forall>a\<in>?A. ri_rho (ri_rename g f) (j a) = ri_rho (ri_rename g e) a"
  proof (rule ballI)
    fix a assume a: "a \<in> ?A"
    have mem: "a \<in> ?m ` ?R" by (fact a[unfolded mi[symmetric]])
    from mem obtain r where r: "r \<in> ?R" and ar: "a = ?m r" by (elim imageE) simp
    have hr0: "h r \<in> h ` ?R" by (rule imageI, rule r)
    have hr: "h r \<in> ?S" by (fact hr0[unfolded hi])
    have s: "j (?m r) = ?n (h r)" by (rule bspec[OF sq r])
    have i: "ri_rho f (h r) = ri_rho e r" by (rule bspec[OF inc r])
    show "ri_rho (ri_rename g f) (j a) = ri_rho (ri_rename g e) a"
      unfolding ar s ri_move_incidence[OF hr] ri_move_incidence[OF r] i by (rule refl)
  qed
  have vars: "ri_expr_vars (ri_res_expr k e) \<subseteq> ?R" by (simp only: ri_res_vars subset_refl)
  have pe: "ri_poly_eq (ri_reindex j (ri_reindex ?m (ri_res_expr k e))) (ri_reindex ?n (ri_res_expr k f))"
    by (rule ri_quotient_poly_descent[
          where R="?R" and h=h and m="?m" and n="?n" and j=j
            and p="ri_res_expr k e" and q="ri_res_expr k f"],
        rule vars, rule poly, rule sq)
  have pe': "ri_poly_eq (ri_reindex j (ri_res_expr k (ri_rename g e))) (ri_res_expr k (ri_rename g f))"
    by (fact pe[unfolded ri_res_expr_mobility])
  show ?thesis by (rule exI[where x=j], rule conjI, rule jb, rule conjI, rule sq,
      rule conjI, rule incidence, rule pe')
qed

lemma ri_input_iso_mobility:
  assumes iso: "ri_input_iso k e k f"
  shows "ri_input_iso k (ri_rename g e) k (ri_rename g f)"
proof -
  from iso obtain h where bij: "bij_betw h (ri_resources k e) (ri_resources k f)"
    and inc: "\<forall>r\<in>ri_resources k e. ri_rho f (h r) = ri_rho e r"
    and poly: "ri_poly_eq (ri_reindex h (ri_res_expr k e)) (ri_res_expr k f)"
    unfolding ri_pres_iso_def by (elim exE conjE)
  from ri_input_iso_mobility_witness[OF bij inc poly, where g=g]
  obtain j where b: "bij_betw j (ri_resources k (ri_rename g e)) (ri_resources k (ri_rename g f))"
    and i: "\<forall>a\<in>ri_resources k (ri_rename g e). ri_rho (ri_rename g f) (j a) = ri_rho (ri_rename g e) a"
    and p: "ri_poly_eq (ri_reindex j (ri_res_expr k (ri_rename g e))) (ri_res_expr k (ri_rename g f))"
    by (elim exE conjE)
  show ?thesis by (rule ri_pres_isoI[where h=j], rule b, rule i, rule p)
qed

lemma ri_typed_input_iso_mobility:
  assumes de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
    and typed: "ri_typed_map G H g" and iso: "ri_input_iso k e k f"
  shows "ri_input_dim H (ri_rename g e) D \<and> ri_input_dim H (ri_rename g f) D \<and>
    ri_input_iso k (ri_rename g e) k (ri_rename g f)"
  by (rule conjI, rule ri_input_dim_rename, rule de, rule typed,
      rule conjI, rule ri_input_dim_rename, rule df, rule typed,
      rule ri_input_iso_mobility, rule iso)

end
