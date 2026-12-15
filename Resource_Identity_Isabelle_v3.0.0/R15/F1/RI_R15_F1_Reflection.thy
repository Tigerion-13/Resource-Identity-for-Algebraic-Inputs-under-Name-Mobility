theory RI_R15_F1_Reflection
  imports RI_R15_F1_Arrows
begin

definition r15_unit where
  "r15_unit R rho = r15_norm R rho"

lemma r15_reflect_generated:
  assumes "r11_generated G D R rho p"
  shows "r11_generated G D (rho ` R) id (ri_reindex rho p)"
  by (rule ri_r11_reflection_generated[OF assms])

lemma r15_unit_hom:
  assumes pv: "ri_expr_vars p \<subseteq> R"
  shows "r15_unit R rho \<in> r15_hom R rho p (rho ` R) id (ri_reindex rho p)"
  unfolding r15_unit_def by (rule r15_hom_norm[OF pv r11_reflection_unit])

lemma r15_reflect_hom:
  assumes pv: "ri_expr_vars p \<subseteq> R"
    and h: "h \<in> r15_hom R rho p S sig q"
  shows "r15_ident (rho ` R) \<in>
    r15_hom (rho ` R) id (ri_reindex rho p) (sig ` S) id (ri_reindex sig q)"
proof -
  have pv': "ri_expr_vars (ri_reindex rho p) \<subseteq> rho ` R"
    using pv by (auto simp: ri_reindex_vars)
  have m: "r11_morphism R rho p S sig q h" by (rule r15_hom_morphism[OF h])
  have lm: "r11_morphism (rho ` R) id (ri_reindex rho p) (sig ` S) id (ri_reindex sig q) id"
    by (rule ri_r11_reflection_arrow[OF pv m])
  show ?thesis unfolding r15_ident_def by (rule r15_hom_norm[OF pv' lm])
qed

lemma r15_unit_natural:
  assumes h: "h \<in> r15_hom R rho p S sig q"
  shows "r15_comp R (r15_ident (rho ` R)) (r15_unit R rho) =
    r15_comp R (r15_unit S sig) h"
  unfolding r15_comp_def
proof (rule r15_norm_eq_iff[THEN iffD2], intro ballI)
  fix x assume x: "x \<in> R"
  have hx: "h x \<in> S" by (rule r15_hom_into[OF h x])
  have rx: "rho x \<in> rho ` R" by (rule imageI[OF x])
  have m: "r11_morphism R rho p S sig q h" by (rule r15_hom_morphism[OF h])
  have inc: "sig (h x) = rho x" using m x by (auto simp: r11_morphism_def)
  show "(r15_ident (rho ` R) \<circ> r15_unit R rho) x = (r15_unit S sig \<circ> h) x"
    using x hx rx inc by (simp add: r15_ident_def r15_unit_def)
qed

lemma r15_reflection_unique_normalized:
  assumes pv: "ri_expr_vars p \<subseteq> R"
    and h: "h \<in> r15_hom R rho p S sig q" and inj: "inj_on sig S"
  shows "\<exists>!j. j \<in> r15_hom (rho ` R) id (ri_reindex rho p) S sig q \<and>
    r15_comp R j (r15_unit R rho) = h"
proof -
  let ?j = "r15_norm (rho ` R) (r11_factor R rho h)"
  have m: "r11_morphism R rho p S sig q h" by (rule r15_hom_morphism[OF h])
  have pv': "ri_expr_vars (ri_reindex rho p) \<subseteq> rho ` R"
    using pv by (auto simp: ri_reindex_vars)
  have fm: "r11_morphism (rho ` R) id (ri_reindex rho p) S sig q (r11_factor R rho h)"
    by (rule r11_reflection_factor(1)[OF pv m inj])
  have jh: "?j \<in> r15_hom (rho ` R) id (ri_reindex rho p) S sig q"
    by (rule r15_hom_norm[OF pv' fm])
  have j_at: "?j (rho x) = h x" if x: "x \<in> R" for x
  proof -
    have rx: "rho x \<in> rho ` R" by (rule imageI[OF x])
    have fac: "r11_factor R rho h (rho x) = h x" by (rule r11_reflection_factor(2)[OF pv m inj x])
    show ?thesis using rx fac by simp
  qed
  have fact_eq: "r15_comp R ?j (r15_unit R rho) = h"
  proof -
    have "r15_norm R (?j \<circ> r15_unit R rho) = r15_norm R h"
    proof (rule r15_norm_eq_iff[THEN iffD2], intro ballI)
      fix x assume x: "x \<in> R"
      have unit_at: "r15_unit R rho x = rho x"
        unfolding r15_unit_def by (rule r15_norm_on[OF x])
      have fac_at: "?j (rho x) = h x" by (rule j_at[OF x])
      show "(?j \<circ> r15_unit R rho) x = h x"
        unfolding comp_apply unit_at by (rule fac_at)
    qed
    then show ?thesis unfolding r15_comp_def using r15_hom_fixed[OF h] by simp
  qed
  show ?thesis
  proof (rule ex1I[where a="?j"])
    show "?j \<in> r15_hom (rho ` R) id (ri_reindex rho p) S sig q \<and>
      r15_comp R ?j (r15_unit R rho) = h" using jh fact_eq by (rule conjI)
  next
    fix j assume a: "j \<in> r15_hom (rho ` R) id (ri_reindex rho p) S sig q \<and>
      r15_comp R j (r15_unit R rho) = h"
    have jh': "j \<in> r15_hom (rho ` R) id (ri_reindex rho p) S sig q" using a by (rule conjunct1)
    have jc: "r15_comp R j (r15_unit R rho) = h" using a by (rule conjunct2)
    have eq: "j (rho x) = h x" if x: "x \<in> R" for x
    proof -
      have "r15_comp R j (r15_unit R rho) x = h x" by (rule fun_cong[OF jc])
      then show ?thesis using x by (simp add: r15_comp_def r15_unit_def)
    qed
    have ne: "r15_norm (rho ` R) j = r15_norm (rho ` R) ?j"
    proof (rule r15_norm_eq_iff[THEN iffD2], intro ballI)
      fix b assume b: "b \<in> rho ` R"
      obtain x where x: "x \<in> R" and bx: "b = rho x" using b by auto
      show "j b = ?j b" unfolding bx eq[OF x] j_at[OF x] by (rule refl)
    qed
    show "j = ?j" using ne r15_hom_fixed[OF jh'] r15_hom_fixed[OF jh] by simp
  qed
qed

text \<open>The class inverted by the reflector. The forward collapsed
  arrow is the normalized inclusion on the image of the incidence.
  Here invertibility is stated by two actual normalized inverse laws.\<close>

definition r15_reflected_invertible where
  "r15_reflected_invertible R rho p S sig q \<longleftrightarrow>
    (\<exists>j \<in> r15_hom (sig ` S) id (ri_reindex sig q) (rho ` R) id (ri_reindex rho p).
      r15_comp (rho ` R) j (r15_ident (rho ` R)) = r15_ident (rho ` R) \<and>
      r15_comp (sig ` S) (r15_ident (rho ` R)) j = r15_ident (sig ` S))"

lemma r15_inverted_iff_image:
  assumes pv: "ri_expr_vars p \<subseteq> R" and qv: "ri_expr_vars q \<subseteq> S"
    and h: "h \<in> r15_hom R rho p S sig q"
  shows "r15_reflected_invertible R rho p S sig q \<longleftrightarrow> rho ` R = sig ` S"
proof
  let ?A = "rho ` R"
  let ?B = "sig ` S"
  have lh: "r15_ident ?A \<in> r15_hom ?A id (ri_reindex rho p) ?B id (ri_reindex sig q)"
    by (rule r15_reflect_hom[OF pv h])
  have ab: "?A \<subseteq> ?B"
  proof (rule subsetI)
    fix a assume a: "a \<in> ?A"
    have "r15_ident ?A a \<in> ?B" by (rule r15_hom_into[OF lh a])
    then show "a \<in> ?B" using a by (simp add: r15_ident_def)
  qed
  assume "r15_reflected_invertible R rho p S sig q"
  then obtain j where jh: "j \<in> r15_hom ?B id (ri_reindex sig q) ?A id (ri_reindex rho p)"
    unfolding r15_reflected_invertible_def by blast
  have ba: "?B \<subseteq> ?A"
  proof (rule subsetI)
    fix b assume b: "b \<in> ?B"
    have jb: "j b \<in> ?A" by (rule r15_hom_into[OF jh b])
    have jm: "r11_morphism ?B id (ri_reindex sig q) ?A id (ri_reindex rho p) j"
      by (rule r15_hom_morphism[OF jh])
    have incidence: "\<forall>r\<in>?B. id (j r) = id r"
      using jm unfolding r11_morphism_def by blast
    have at_b: "id (j b) = id b" by (rule bspec[OF incidence b])
    have "j b = b" using at_b by simp
    then show "b \<in> ?A" using jb by simp
  qed
  show "?A = ?B" by (rule subset_antisym[OF ab ba])
next
  assume eq: "rho ` R = sig ` S"
  let ?A = "rho ` R"
  let ?B = "sig ` S"
  have m: "r11_morphism R rho p S sig q h" by (rule r15_hom_morphism[OF h])
  have lm: "r11_morphism ?A id (ri_reindex rho p) ?B id (ri_reindex sig q) id"
    by (rule ri_r11_reflection_arrow[OF pv m])
  have pol: "ri_poly_eq (ri_reindex rho p) (ri_reindex sig q)"
    using lm by (simp add: r11_morphism_def ri_reindex_id)
  have rev: "ri_poly_eq (ri_reindex sig q) (ri_reindex rho p)" by (rule ri_poly_eq_sym[OF pol])
  have reverse_morphism: "r11_morphism ?B id (ri_reindex sig q) ?A id (ri_reindex rho p) id"
    using eq rev by (simp add: r11_morphism_def ri_reindex_id)
  have qv': "ri_expr_vars (ri_reindex sig q) \<subseteq> ?B"
    using qv by (auto simp: ri_reindex_vars)
  have j: "r15_ident ?B \<in> r15_hom ?B id (ri_reindex sig q) ?A id (ri_reindex rho p)"
    unfolding r15_ident_def by (rule r15_hom_norm[OF qv' reverse_morphism])
  have pv': "ri_expr_vars (ri_reindex rho p) \<subseteq> ?A"
    using pv by (auto simp: ri_reindex_vars)
  have forward: "r15_ident ?A \<in> r15_hom ?A id (ri_reindex rho p) ?B id (ri_reindex sig q)"
    unfolding r15_ident_def by (rule r15_hom_norm[OF pv' lm])
  have first: "r15_comp ?A (r15_ident ?B) (r15_ident ?A) = r15_ident ?A"
    by (rule r15_comp_left_identity[OF forward])
  have second: "r15_comp ?B (r15_ident ?A) (r15_ident ?B) = r15_ident ?B"
    by (rule r15_comp_left_identity[OF j])
  show "r15_reflected_invertible R rho p S sig q"
    unfolding r15_reflected_invertible_def
    by (rule bexI[where x="r15_ident ?B"]) (use first second j in \<open>auto\<close>)
qed

lemma r15_unit_inverted:
  assumes pv: "ri_expr_vars p \<subseteq> R"
  shows "r15_reflected_invertible R rho p (rho ` R) id (ri_reindex rho p)"
proof -
  have qv: "ri_expr_vars (ri_reindex rho p) \<subseteq> rho ` R"
    using pv by (auto simp: ri_reindex_vars)
  have h: "r15_unit R rho \<in> r15_hom R rho p (rho ` R) id (ri_reindex rho p)"
    by (rule r15_unit_hom[OF pv])
  show ?thesis by (rule r15_inverted_iff_image[OF pv qv h, THEN iffD2]) simp
qed


lemma r15_reflect_comp:
  assumes pv: "ri_expr_vars p \<subseteq> R"
    and h: "h \<in> r15_hom R rho p S sig q"
  shows "r15_comp (rho ` R) (r15_ident (sig ` S)) (r15_ident (rho ` R)) =
    r15_ident (rho ` R)"
proof -
  have lh: "r15_ident (rho ` R) \<in>
    r15_hom (rho ` R) id (ri_reindex rho p) (sig ` S) id (ri_reindex sig q)"
    by (rule r15_reflect_hom[OF pv h])
  show ?thesis by (rule r15_comp_left_identity[OF lh])
qed

lemma r15_local_unit_inverse:
  assumes pv: "ri_expr_vars p \<subseteq> R" and inj: "inj_on rho R"
  shows "\<exists>j \<in> r15_hom (rho ` R) id (ri_reindex rho p) R rho p.
    r15_comp R j (r15_unit R rho) = r15_ident R \<and>
    r15_comp (rho ` R) (r15_unit R rho) j = r15_ident (rho ` R)"
proof -
  have ih: "r15_ident R \<in> r15_hom R rho p R rho p"
    by (rule r15_hom_identity[OF pv])
  obtain j where jh: "j \<in> r15_hom (rho ` R) id (ri_reindex rho p) R rho p"
    and ji: "r15_comp R j (r15_unit R rho) = r15_ident R"
    using r15_reflection_unique_normalized[OF pv ih inj] by blast
  have jm: "r11_morphism (rho ` R) id (ri_reindex rho p) R rho p j"
    by (rule r15_hom_morphism[OF jh])
  have second: "r15_comp (rho ` R) (r15_unit R rho) j = r15_ident (rho ` R)"
    unfolding r15_comp_def r15_ident_def
  proof (rule r15_norm_eq_iff[THEN iffD2], intro ballI)
    fix b assume b: "b \<in> rho ` R"
    have jb: "j b \<in> R" by (rule r15_hom_into[OF jh b])
    have incidence: "\<forall>r\<in>rho ` R. rho (j r) = id r"
      using jm unfolding r11_morphism_def by blast
    have at_b: "rho (j b) = id b" by (rule bspec[OF incidence b])
    have inc: "rho (j b) = b" using at_b by simp
    show "(r15_unit R rho \<circ> j) b = id b"
      using jb inc by (simp add: r15_unit_def)
  qed
  show ?thesis by (rule bexI[where x=j]) (use ji second jh in \<open>auto\<close>)
qed

end
