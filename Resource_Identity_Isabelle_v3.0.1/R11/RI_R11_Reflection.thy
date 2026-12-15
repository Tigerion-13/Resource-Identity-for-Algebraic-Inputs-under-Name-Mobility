theory RI_R11_Reflection
  imports RI_R11_Compatible
begin

text \<open>Fixed-base resource maps. Equality and uniqueness of arrows are
  on the source carrier. The coefficient equality is that of the existing
  integer polynomial model, not equality of expression syntax. These are
  the arrow-level laws of a reflection; no categorical library or new
  process semantics is assumed.\<close>

definition r11_morphism where
  "r11_morphism R rho (p :: ('r,int) ri_expr) S sig q h \<longleftrightarrow>
    h ` R \<subseteq> S \<and> (\<forall>r\<in>R. sig (h r) = rho r) \<and> ri_poly_eq (ri_reindex h p) q"

lemma r11_morphism_image:
  assumes "r11_morphism R rho p S sig q h" shows "h ` R \<subseteq> S"
  by (fact assms[unfolded r11_morphism_def, THEN conjunct1])

lemma r11_morphism_at:
  assumes m: "r11_morphism R rho p S sig q h" and r: "r \<in> R"
  shows "sig (h r) = rho r"
  by (rule bspec, fact m[unfolded r11_morphism_def, THEN conjunct2, THEN conjunct1], fact r)

lemma r11_morphism_poly:
  assumes "r11_morphism R rho p S sig q h" shows "ri_poly_eq (ri_reindex h p) q"
  by (fact assms[unfolded r11_morphism_def, THEN conjunct2, THEN conjunct2])

lemma r11_morphism_member:
  assumes m: "r11_morphism R rho p S sig q h" and r: "r \<in> R"
  shows "h r \<in> S"
proof -
  have sub: "h ` R \<subseteq> S" by (rule r11_morphism_image, fact m)
  show ?thesis by (rule subsetD, fact sub, rule imageI, fact r)
qed

lemma r11_morphism_intro:
  assumes im: "h ` R \<subseteq> S" and at: "\<And>r. r \<in> R \<Longrightarrow> sig (h r) = rho r"
    and pol: "ri_poly_eq (ri_reindex h p) q"
  shows "r11_morphism R rho p S sig q h"
  unfolding r11_morphism_def
  by (rule conjI, fact im, rule conjI, rule ballI, rule at, assumption, fact pol)

lemma r11_morphism_id:
  "r11_morphism R rho p R rho p id"
  by (simp add: r11_morphism_def)

lemma r11_morphism_comp:
  assumes f: "r11_morphism R rho p S sig q h" and g: "r11_morphism S sig q U tau v j"
  shows "r11_morphism R rho p U tau v (j \<circ> h)"
proof -
  have im: "(j \<circ> h) ` R \<subseteq> U"
  proof (rule subsetI)
    fix u assume u: "u \<in> (j \<circ> h) ` R"
    obtain r where r: "r \<in> R" and ur: "u = (j \<circ> h) r" using u by auto
    have hr: "h r \<in> S" by (rule r11_morphism_member, fact f, fact r)
    show "u \<in> U" unfolding ur comp_apply by (rule r11_morphism_member, fact g, fact hr)
  qed
  have inc: "tau ((j \<circ> h) r) = rho r" if r: "r \<in> R" for r
  proof -
    have hr: "h r \<in> S" by (rule r11_morphism_member, fact f, fact r)
    have a: "tau (j (h r)) = sig (h r)" by (rule r11_morphism_at, fact g, fact hr)
    have b: "sig (h r) = rho r" by (rule r11_morphism_at, fact f, fact r)
    show ?thesis unfolding comp_apply by (rule trans, fact a, fact b)
  qed
  have h: "ri_poly_eq (ri_reindex h p) q" by (rule r11_morphism_poly, fact f)
  have j: "ri_poly_eq (ri_reindex j q) v" by (rule r11_morphism_poly, fact g)
  have eq: "ri_poly_eq (ri_reindex (j \<circ> h) p) (ri_reindex j q)"
    using ri_poly_eq_reindex[OF h, of j] by (simp only: ri_reindex_comp)
  show ?thesis by (rule r11_morphism_intro, fact im, rule inc, assumption, rule ri_poly_eq_trans, fact eq, fact j)
qed

lemma r11_morphism_cong:
  assumes pv: "ri_expr_vars p \<subseteq> R" and m: "r11_morphism R rho p S sig q h"
    and eq: "\<And>r. r \<in> R \<Longrightarrow> j r = h r"
  shows "r11_morphism R rho p S sig q j"
proof -
  have poly: "ri_reindex j p = ri_reindex h p"
  proof (rule ri_reindex_cong)
    fix r assume r: "r \<in> ri_expr_vars p"
    have mem: "r \<in> R" by (rule subsetD, fact pv, fact r)
    show "j r = h r" by (rule eq, fact mem)
  qed
  have img: "j ` R = h ` R" by (rule r11_image_eq_on, rule eq, assumption)
  show ?thesis
  proof (rule r11_morphism_intro)
    show "j ` R \<subseteq> S" unfolding img by (rule r11_morphism_image, fact m)
    fix r assume r: "r \<in> R"
    show "sig (j r) = rho r" unfolding eq[OF r] by (rule r11_morphism_at, fact m, fact r)
  next
    show "ri_poly_eq (ri_reindex j p) q" unfolding poly by (rule r11_morphism_poly, fact m)
  qed
qed

lemma r11_reflection_unit:
  "r11_morphism R rho p (rho ` R) id (ri_reindex rho p) rho"
  by (simp add: r11_morphism_def)

lemma r11_reflection_factor:
  assumes pv: "ri_expr_vars p \<subseteq> R"
    and m: "r11_morphism R rho p S sig q h" and inj: "inj_on sig S"
  shows "r11_morphism (rho ` R) id (ri_reindex rho p) S sig q (r11_factor R rho h)"
    "r \<in> R \<Longrightarrow> r11_factor R rho h (rho r) = h r"
    "(\<And>r. r \<in> R \<Longrightarrow> j (rho r) = h r) \<Longrightarrow> a \<in> rho ` R \<Longrightarrow> j a = r11_factor R rho h a"
proof -
  have at: "r11_factor R rho h (rho r) = h r" if r: "r \<in> R" for r
  proof (rule r11_factor_at[OF r])
    fix u v assume u: "u \<in> R" and v: "v \<in> R" and eq: "rho u = rho v"
    have hu: "h u \<in> S" by (rule r11_morphism_member, fact m, fact u)
    have hv: "h v \<in> S" by (rule r11_morphism_member, fact m, fact v)
    have a: "sig (h u) = rho u" by (rule r11_morphism_at, fact m, fact u)
    have b: "sig (h v) = rho v" by (rule r11_morphism_at, fact m, fact v)
    have same: "sig (h u) = sig (h v)" by (rule trans, fact a, rule trans, fact eq, rule sym, fact b)
    show "h u = h v" by (rule inj_onD[OF inj same hu hv])
  qed
  have im0: "(r11_factor R rho h \<circ> rho) ` R = h ` R"
    by (rule r11_image_eq_on) (simp only: comp_apply at)
  have im: "r11_factor R rho h ` (rho ` R) = h ` R" by (fact im0[unfolded r11_image_comp])
  have inc: "sig (r11_factor R rho h a) = id a" if a: "a \<in> rho ` R" for a
  proof -
    obtain r where r: "r \<in> R" and ar: "a = rho r" using a by auto
    have eq: "sig (h r) = rho r" by (rule r11_morphism_at, fact m, fact r)
    show ?thesis unfolding ar at[OF r] id_apply by (fact eq)
  qed
  have eq: "ri_reindex (r11_factor R rho h) (ri_reindex rho p) = ri_reindex h p"
    unfolding ri_reindex_comp
  proof (rule ri_reindex_cong)
    fix r assume r: "r \<in> ri_expr_vars p"
    have mem: "r \<in> R" by (rule subsetD, fact pv, fact r)
    show "(r11_factor R rho h \<circ> rho) r = h r" unfolding comp_apply by (rule at, fact mem)
  qed
  show "r11_morphism (rho ` R) id (ri_reindex rho p) S sig q (r11_factor R rho h)"
  proof (rule r11_morphism_intro)
    show "r11_factor R rho h ` (rho ` R) \<subseteq> S" unfolding im by (rule r11_morphism_image, fact m)
    fix a assume a: "a \<in> rho ` R"
    show "sig (r11_factor R rho h a) = id a" by (rule inc, fact a)
  next
    show "ri_poly_eq (ri_reindex (r11_factor R rho h) (ri_reindex rho p)) q"
      unfolding eq by (rule r11_morphism_poly, fact m)
  qed
  show "r \<in> R \<Longrightarrow> r11_factor R rho h (rho r) = h r" by (rule at)
  assume j: "\<And>r. r \<in> R \<Longrightarrow> j (rho r) = h r" and a: "a \<in> rho ` R"
  show "j a = r11_factor R rho h a"
  proof (rule r11_factor_unique[where roles=R and m=rho and h=h])
    fix x assume x: "x \<in> R"
    show "j (rho x) = h x" by (rule j, fact x)
  next
    fix x assume x: "x \<in> R"
    show "r11_factor R rho h (rho x) = h x" by (rule at, fact x)
  next
    show "a \<in> rho ` R" by (fact a)
  qed
qed

lemma ri_r11_reflection_universal:
  assumes pv: "ri_expr_vars p \<subseteq> R" and m: "r11_morphism R rho p S sig q h" and inj: "inj_on sig S"
  shows "\<exists>j. r11_morphism (rho ` R) id (ri_reindex rho p) S sig q j \<and>
    (\<forall>r\<in>R. j (rho r) = h r) \<and>
    (\<forall>j'. (\<forall>r\<in>R. j' (rho r) = h r) \<longrightarrow> (\<forall>a\<in>rho ` R. j' a = j a))"
proof (rule exI[where x="r11_factor R rho h"], intro conjI)
  show "r11_morphism (rho ` R) id (ri_reindex rho p) S sig q (r11_factor R rho h)"
    by (rule r11_reflection_factor(1)[OF pv m inj])
  show "\<forall>r\<in>R. r11_factor R rho h (rho r) = h r" by (intro ballI, rule r11_reflection_factor(2)[OF pv m inj])
  show "\<forall>j'. (\<forall>r\<in>R. j' (rho r) = h r) \<longrightarrow> (\<forall>a\<in>rho ` R. j' a = r11_factor R rho h a)"
  proof (intro allI impI ballI)
    fix j' a assume j: "\<forall>r\<in>R. j' (rho r) = h r" and a: "a \<in> rho ` R"
    show "j' a = r11_factor R rho h a"
    proof (rule r11_factor_unique[where roles=R and m=rho and h=h])
      fix r assume r: "r \<in> R"
      show "j' (rho r) = h r" by (rule bspec, fact j, fact r)
    next
      fix r assume r: "r \<in> R"
      show "r11_factor R rho h (rho r) = h r" by (rule r11_reflection_factor(2)[OF pv m inj], fact r)
    next
      show "a \<in> rho ` R" by (fact a)
    qed
  qed
qed

lemma ri_r11_reflection_arrow:
  assumes pv: "ri_expr_vars p \<subseteq> R" and m: "r11_morphism R rho p S sig q h"
  shows "r11_morphism (rho ` R) id (ri_reindex rho p) (sig ` S) id (ri_reindex sig q) id"
proof -
  have comp: "r11_morphism R rho p (sig ` S) id (ri_reindex sig q) (sig \<circ> h)"
    by (rule r11_morphism_comp[OF m r11_reflection_unit])
  have inj: "inj_on id (sig ` S)" by simp
  have fac: "r11_morphism (rho ` R) id (ri_reindex rho p) (sig ` S) id (ri_reindex sig q) (r11_factor R rho (sig \<circ> h))"
    by (rule r11_reflection_factor(1)[OF pv comp inj])
  have at: "r11_factor R rho (sig \<circ> h) a = id a" if a: "a \<in> rho ` R" for a
  proof -
    obtain r where r: "r \<in> R" and eq: "a = rho r" using a by (auto elim: imageE)
    have "sig (h r) = rho r" by (rule r11_morphism_at, fact m, fact r)
    then show ?thesis unfolding eq r11_reflection_factor(2)[OF pv comp inj r] by simp
  qed
  have pv': "ri_expr_vars (ri_reindex rho p) \<subseteq> rho ` R" using pv by (auto simp: ri_reindex_vars)
  show ?thesis by (rule r11_morphism_cong[OF pv' fac]) (simp only: at)
qed

text \<open>Generatedness is stated over the actual typed inputs. The
  polynomial witness is coefficient equality, since an object carries
  a polynomial rather than an arbitrary choice of expression syntax.\<close>
definition r11_generated where
  "r11_generated G D R rho (p :: ('r,int) ri_expr) \<longleftrightarrow>
    ri_expr_vars p \<subseteq> R \<and> (\<exists>e a. ri_input_dim G e D \<and> a ` ri_roles e = R \<and>
     (\<forall>r\<in>ri_roles e. rho (a r) = ri_incidence e r) \<and>
     ri_poly_eq (ri_reindex a (ri_occ_expr e)) p)"

lemma ri_r11_generated_canonical:
  assumes dim: "ri_input_dim G e D"
  shows "r11_generated G D (ri_resources k e) (ri_rho e) (ri_res_expr k e)"
  unfolding r11_generated_def
proof (intro conjI)
  show "ri_expr_vars (ri_res_expr k e) \<subseteq> ri_resources k e" by (simp only: ri_res_vars subset_refl)
  show "\<exists>f a. ri_input_dim G f D \<and> a ` ri_roles f = ri_resources k e \<and>
    (\<forall>r\<in>ri_roles f. ri_rho e (a r) = ri_incidence f r) \<and>
    ri_poly_eq (ri_reindex a (ri_occ_expr f)) (ri_res_expr k e)"
  proof (rule exI[where x=e], rule exI[where x="ri_mu k e"])
  show "ri_input_dim G e D \<and> ri_mu k e ` ri_roles e = ri_resources k e \<and>
    (\<forall>r\<in>ri_roles e. ri_rho e (ri_mu k e r) = ri_incidence e r) \<and>
    ri_poly_eq (ri_reindex (ri_mu k e) (ri_occ_expr e)) (ri_res_expr k e)"
    using dim by (simp add: ri_mu_image ri_rho_mu ri_res_expr_def)
  qed
qed

lemma ri_r11_reflection_generated:
  assumes gen: "r11_generated G D R rho p"
  shows "r11_generated G D (rho ` R) id (ri_reindex rho p)"
proof -
  obtain e a where dim: "ri_input_dim G e D" and img: "a ` ri_roles e = R"
    and inc: "\<forall>r\<in>ri_roles e. rho (a r) = ri_incidence e r"
    and pol: "ri_poly_eq (ri_reindex a (ri_occ_expr e)) p" using gen unfolding r11_generated_def by blast
  have pv: "ri_expr_vars p \<subseteq> R" using gen unfolding r11_generated_def by blast
  have pv': "ri_expr_vars (ri_reindex rho p) \<subseteq> rho ` R" using pv by (auto simp: ri_reindex_vars)
  have im: "(rho \<circ> a) ` ri_roles e = rho ` R"
    by (simp only: r11_image_comp img)
  have eq: "ri_poly_eq (ri_reindex (rho \<circ> a) (ri_occ_expr e)) (ri_reindex rho p)"
    using ri_poly_eq_reindex[OF pol, of rho] by (simp only: ri_reindex_comp)
  show ?thesis unfolding r11_generated_def
  proof (rule conjI[OF pv'], rule exI[where x=e], rule exI[where x="rho \<circ> a"])
    show "ri_input_dim G e D \<and> (rho \<circ> a) ` ri_roles e = rho ` R \<and>
      (\<forall>r\<in>ri_roles e. id ((rho \<circ> a) r) = ri_incidence e r) \<and>
      ri_poly_eq (ri_reindex (rho \<circ> a) (ri_occ_expr e)) (ri_reindex rho p)" using dim im inc eq by simp
  qed
qed

lemma ri_r11_generated_base_change:
  assumes gen: "r11_generated G D R rho p" and tm: "ri_typed_map G H g"
  shows "r11_generated H D R (g \<circ> rho) p"
proof -
  obtain e a where dim: "ri_input_dim G e D" and img: "a ` ri_roles e = R"
    and inc: "\<forall>r\<in>ri_roles e. rho (a r) = ri_incidence e r"
    and pol: "ri_poly_eq (ri_reindex a (ri_occ_expr e)) p" using gen unfolding r11_generated_def by blast
  have pv: "ri_expr_vars p \<subseteq> R" using gen unfolding r11_generated_def by blast
  have dt: "ri_input_dim H (ri_rename g e) D" by (rule ri_input_dim_rename, fact dim, fact tm)
  have at: "\<forall>r\<in>ri_roles (ri_rename g e). (g \<circ> rho) (a r) = ri_incidence (ri_rename g e) r"
    using inc by (simp add: ri_roles_mobility ri_incidence_mobility)
  show ?thesis unfolding r11_generated_def
    by (rule conjI[OF pv], rule exI[where x="ri_rename g e"], rule exI[where x=a]) (use dt img at pol in \<open>simp add: ri_roles_mobility ri_occ_rename\<close>)
qed

lemma ri_r11_base_change_comparison:
  "r11_morphism (rho ` R) g (ri_reindex rho p) ((g \<circ> rho) ` R) id (ri_reindex (g \<circ> rho) p) g"
proof (rule r11_morphism_intro)
  show "g ` (rho ` R) \<subseteq> (g \<circ> rho) ` R"
    by (rule equalityD1, rule sym, rule r11_image_comp)
  fix a assume "a \<in> rho ` R"
  show "id (g a) = g a" by (rule id_apply)
next
  show "ri_poly_eq (ri_reindex g (ri_reindex rho p)) (ri_reindex (g \<circ> rho) p)"
    unfolding ri_reindex_comp by (rule ri_poly_eq_refl)
qed

lemma ri_r11_base_change_naturality:
  assumes pv: "ri_expr_vars p \<subseteq> R" and m: "r11_morphism R rho p S sig q h"
  shows "r11_morphism ((g \<circ> rho) ` R) id (ri_reindex (g \<circ> rho) p)
    ((g \<circ> sig) ` S) id (ri_reindex (g \<circ> sig) q) id"
    "r11_morphism (rho ` R) g (ri_reindex rho p) ((g \<circ> sig) ` S) id (ri_reindex (g \<circ> sig) q) (id \<circ> g)"
    "r11_morphism (rho ` R) g (ri_reindex rho p) ((g \<circ> sig) ` S) id (ri_reindex (g \<circ> sig) q) (g \<circ> id)"
proof -
  have relabel: "r11_morphism R (g \<circ> rho) p S (g \<circ> sig) q h" using m unfolding r11_morphism_def by auto
  show bot: "r11_morphism ((g \<circ> rho) ` R) id (ri_reindex (g \<circ> rho) p)
    ((g \<circ> sig) ` S) id (ri_reindex (g \<circ> sig) q) id" by (rule ri_r11_reflection_arrow[OF pv relabel])
  show "r11_morphism (rho ` R) g (ri_reindex rho p) ((g \<circ> sig) ` S) id (ri_reindex (g \<circ> sig) q) (id \<circ> g)"
    by (rule r11_morphism_comp[OF ri_r11_base_change_comparison bot])
  have top: "r11_morphism (rho ` R) g (ri_reindex rho p) (sig ` S) g (ri_reindex sig q) id"
    using ri_r11_reflection_arrow[OF pv m] unfolding r11_morphism_def by auto
  show "r11_morphism (rho ` R) g (ri_reindex rho p) ((g \<circ> sig) ` S) id (ri_reindex (g \<circ> sig) q) (g \<circ> id)"
    by (rule r11_morphism_comp[OF top ri_r11_base_change_comparison])
qed

lemma ri_r11_comparison_bij_iff:
  "bij_betw g (rho ` R) ((g \<circ> rho) ` R) \<longleftrightarrow> inj_on g (rho ` R)"
proof -
  have im: "g ` (rho ` R) = (g \<circ> rho) ` R" by (rule sym, rule r11_image_comp)
  show ?thesis unfolding bij_betw_def
  proof
    assume b: "inj_on g (rho ` R) \<and> g ` (rho ` R) = (g \<circ> rho) ` R"
    show "inj_on g (rho ` R)" by (fact b[THEN conjunct1])
  next
    assume i: "inj_on g (rho ` R)"
    show "inj_on g (rho ` R) \<and> g ` (rho ` R) = (g \<circ> rho) ` R"
      by (rule conjI, fact i, fact im)
  qed
qed

lemma ri_r11_comparison_iso_iff:
  assumes fin: "finite R" and pv: "ri_expr_vars p \<subseteq> R"
  shows "ri_pres_iso (rho ` R) g (ri_reindex rho p) ((g \<circ> rho) ` R) id (ri_reindex (g \<circ> rho) p)
    \<longleftrightarrow> inj_on g (rho ` R)"
proof
  assume iso: "ri_pres_iso (rho ` R) g (ri_reindex rho p) ((g \<circ> rho) ` R) id (ri_reindex (g \<circ> rho) p)"
  obtain h where bij: "bij_betw h (rho ` R) ((g \<circ> rho) ` R)" using iso unfolding ri_pres_iso_def by blast
  have cards: "card (rho ` R) = card ((g \<circ> rho) ` R)" by (rule bij_betw_same_card, fact bij)
  have card: "card (g ` (rho ` R)) = card (rho ` R)"
    by (rule sym, fact cards[unfolded r11_image_comp])
  have fr: "finite (rho ` R)" using fin by simp
  show "inj_on g (rho ` R)" by (rule eq_card_imp_inj_on[OF fr card])
next
  assume inj: "inj_on g (rho ` R)"
  show "ri_pres_iso (rho ` R) g (ri_reindex rho p) ((g \<circ> rho) ` R) id (ri_reindex (g \<circ> rho) p)"
  proof (rule ri_pres_isoI[where h=g])
    show "bij_betw g (rho ` R) ((g \<circ> rho) ` R)"
      by (rule ri_r11_comparison_bij_iff[THEN iffD2], fact inj)
    show "\<forall>a\<in>rho ` R. id (g a) = g a" by simp
    show "ri_poly_eq (ri_reindex g (ri_reindex rho p)) (ri_reindex (g \<circ> rho) p)"
      unfolding ri_reindex_comp by (rule ri_poly_eq_refl)
  qed
qed

lemma ri_r11_comparison_inverse:
  assumes pv: "ri_expr_vars p \<subseteq> R" and inj: "inj_on g (rho ` R)"
  shows "r11_morphism ((g \<circ> rho) ` R) id (ri_reindex (g \<circ> rho) p)
    (rho ` R) g (ri_reindex rho p) (inv_into (rho ` R) g)"
    "a \<in> rho ` R \<Longrightarrow> inv_into (rho ` R) g (g a) = a"
    "b \<in> (g \<circ> rho) ` R \<Longrightarrow> g (inv_into (rho ` R) g b) = b"
proof -
  let ?i = "inv_into (rho ` R) g"
  have left: "?i (g a) = a" if "a \<in> rho ` R" for a by (rule inv_into_f_f[OF inj that])
  have into: "?i b \<in> rho ` R" and right: "g (?i b) = b"
    if b: "b \<in> (g \<circ> rho) ` R" for b
  proof -
    have b': "b \<in> g ` (rho ` R)" by (fact b[unfolded r11_image_comp])
    have witness: "\<exists>a\<in>rho ` R. b = g a"
    proof (rule imageE[OF b'])
      fix a assume eq: "b = g a" and a: "a \<in> rho ` R"
      show ?thesis by (rule bexI[where x=a], fact eq, fact a)
    qed
    from witness obtain a where a: "a \<in> rho ` R" and eq: "b = g a"
      by (elim bexE)
    have ia: "?i (g a) = a" by (rule left, fact a)
    have ib: "?i b = a" by (simp only: eq ia)
    show "?i b \<in> rho ` R" unfolding ib by (fact a)
    have gi: "g (?i b) = g a"
      by (rule arg_cong[where f=g], fact ib)
    show "g (?i b) = b"
      by (rule trans, fact gi, rule sym, fact eq)
  qed
  have im: "?i ` ((g \<circ> rho) ` R) \<subseteq> rho ` R"
  proof (rule image_subsetI)
    fix b assume b: "b \<in> (g \<circ> rho) ` R"
    show "?i b \<in> rho ` R" by (rule into, fact b)
  qed
  have inc: "\<forall>b\<in>(g \<circ> rho) ` R. g (?i b) = id b"
  proof (rule ballI)
    fix b assume b: "b \<in> (g \<circ> rho) ` R"
    show "g (?i b) = id b" unfolding id_apply by (rule right, fact b)
  qed
  have eq: "ri_reindex ?i (ri_reindex (g \<circ> rho) p) = ri_reindex rho p"
    unfolding ri_reindex_comp
  proof (rule ri_reindex_cong)
    fix r assume r: "r \<in> ri_expr_vars p"
    have mem: "r \<in> R" by (rule subsetD, fact pv, fact r)
    have a: "rho r \<in> rho ` R" by (rule imageI, fact mem)
    show "(?i \<circ> (g \<circ> rho)) r = rho r" by (simp only: comp_apply left[OF a])
  qed
  show "r11_morphism ((g \<circ> rho) ` R) id (ri_reindex (g \<circ> rho) p)
    (rho ` R) g (ri_reindex rho p) ?i"
  proof (rule r11_morphism_intro)
    show "?i ` ((g \<circ> rho) ` R) \<subseteq> rho ` R" by (fact im)
    fix b assume b: "b \<in> (g \<circ> rho) ` R"
    show "g (?i b) = id b" by (rule bspec, fact inc, fact b)
  next
    show "ri_poly_eq (ri_reindex ?i (ri_reindex (g \<circ> rho) p)) (ri_reindex rho p)"
      unfolding eq by (rule ri_poly_eq_refl)
  qed
  show "a \<in> rho ` R \<Longrightarrow> ?i (g a) = a" by (rule left)
  show "b \<in> (g \<circ> rho) ` R \<Longrightarrow> g (?i b) = b" by (rule right)
qed

lemma ri_r11_reflection_sharing:
  "ri_pres_iso (ri_resources Sharing e) (ri_rho e) (ri_res_expr Sharing e)
    (ri_rho e ` ri_resources Occurrence e) id (ri_reindex (ri_rho e) (ri_res_expr Occurrence e))"
proof (rule ri_pres_isoI[where h="ri_rho e"])
  show "bij_betw (ri_rho e) (ri_resources Sharing e) (ri_rho e ` ri_resources Occurrence e)"
    unfolding ri_rho_image by (rule ri_sharing_bij)
  show "\<forall>r\<in>ri_resources Sharing e. id (ri_rho e r) = ri_rho e r" by simp
  show "ri_poly_eq (ri_reindex (ri_rho e) (ri_res_expr Sharing e)) (ri_reindex (ri_rho e) (ri_res_expr Occurrence e))"
    by (simp only: ri_ext_name_poly_normalization ri_poly_eq_refl)
qed

end
