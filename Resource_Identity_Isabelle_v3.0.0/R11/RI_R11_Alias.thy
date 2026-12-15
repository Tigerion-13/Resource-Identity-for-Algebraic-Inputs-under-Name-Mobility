theory RI_R11_Alias
  imports RI_R11_Compatible
begin

text \<open>Alias profiles use realized kernels on a finite base of actual RI
  names. This avoids an unproved change of the nominal atom type to a
  quotient type. A kernel has a canonical representative realization in
  the same base, preserving kinds and fixing names outside the base.\<close>

definition r11_alias_profile where
  "r11_alias_profile A k e f = {E. \<exists>g. E = r11_kernel A g \<and> ri_input_iso k (ri_rename g e) k (ri_rename g f)}"

definition r11_algebra_profile where
  "r11_algebra_profile A e f = {E. \<exists>g. E = r11_kernel A g \<and>
     ri_poly_eq (rw6_name_poly (ri_rename g e)) (rw6_name_poly (ri_rename g f))}"

lemma r11_kernel_factor:
  assumes sub: "r11_kernel A g \<subseteq> r11_kernel A h" and a: "a \<in> A"
  shows "r11_factor A g h (g a) = h a"
proof (rule r11_factor_at[OF a])
  fix u v assume u: "u \<in> A" and v: "v \<in> A" and eq: "g u = g v"
  have guv: "(u,v) \<in> r11_kernel A g" unfolding r11_kernel_mem
    by (rule conjI, fact u, rule conjI, fact v, fact eq)
  have huv: "(u,v) \<in> r11_kernel A h" by (rule subsetD, fact sub, fact guv)
  show "h u = h v" by (fact huv[unfolded r11_kernel_mem, THEN conjunct2, THEN conjunct2])
qed

lemma r11_rename_factor:
  assumes names: "ri_input_names e \<subseteq> A" and sub: "r11_kernel A g \<subseteq> r11_kernel A h"
  shows "ri_rename (r11_factor A g h) (ri_rename g e) = ri_rename h e"
  unfolding d6_rename_composition
proof (rule d6_rename_agreement)
  show "\<forall>a\<in>ri_input_names e. (r11_factor A g h \<circ> g) a = h a"
    using names r11_kernel_factor[OF sub] by auto
qed

lemma ri_r11_alias_monotone:
  assumes names: "ri_input_names e \<union> ri_input_names f \<subseteq> A"
    and sub: "r11_kernel A g \<subseteq> r11_kernel A h"
    and iso: "ri_input_iso k (ri_rename g e) k (ri_rename g f)"
  shows "ri_input_iso k (ri_rename h e) k (ri_rename h f)"
proof -
  have e: "ri_input_names e \<subseteq> A" and f: "ri_input_names f \<subseteq> A" using names by auto
  have new: "ri_input_iso k (ri_rename (r11_factor A g h) (ri_rename g e)) k (ri_rename (r11_factor A g h) (ri_rename g f))"
    by (rule d6_iso_rename[OF iso])
  show ?thesis using new unfolding r11_rename_factor[OF e sub] r11_rename_factor[OF f sub] .
qed

lemma ri_r11_alias_kernel_iff:
  assumes names: "ri_input_names e \<union> ri_input_names f \<subseteq> A"
  shows "r11_kernel A g \<in> r11_alias_profile A k e f \<longleftrightarrow> ri_input_iso k (ri_rename g e) k (ri_rename g f)"
proof
  assume mem: "r11_kernel A g \<in> r11_alias_profile A k e f"
  obtain h where eq: "r11_kernel A g = r11_kernel A h" and iso: "ri_input_iso k (ri_rename h e) k (ri_rename h f)"
    using mem unfolding r11_alias_profile_def by blast
  have sub: "r11_kernel A h \<subseteq> r11_kernel A g" using eq by simp
  show "ri_input_iso k (ri_rename g e) k (ri_rename g f)" by (rule ri_r11_alias_monotone[OF names sub iso])
next
  assume iso: "ri_input_iso k (ri_rename g e) k (ri_rename g f)"
  show "r11_kernel A g \<in> r11_alias_profile A k e f" unfolding r11_alias_profile_def
    by (rule CollectI, rule exI[where x=g], rule conjI, rule refl, fact iso)
qed

lemma ri_r11_alias_inclusions:
  "r11_alias_profile A Occurrence e f \<subseteq> r11_alias_profile A Sharing e f"
  "r11_alias_profile A Sharing e f \<subseteq> r11_algebra_profile A e f"
  unfolding r11_alias_profile_def r11_algebra_profile_def
  using ri_r11_occ_sharing_inclusion ri_r11_sharing_poly_inclusion by blast+

lemma ri_r11_algebra_alias_monotone:
  assumes names: "ri_input_names e \<union> ri_input_names f \<subseteq> A"
    and sub: "r11_kernel A g \<subseteq> r11_kernel A h"
    and eq: "ri_poly_eq (rw6_name_poly (ri_rename g e)) (rw6_name_poly (ri_rename g f))"
  shows "ri_poly_eq (rw6_name_poly (ri_rename h e)) (rw6_name_poly (ri_rename h f))"
proof -
  have e: "ri_input_names e \<subseteq> A" and f: "ri_input_names f \<subseteq> A" using names by auto
  have new: "ri_poly_eq (ri_reindex (r11_factor A g h) (rw6_name_poly (ri_rename g e)))
    (ri_reindex (r11_factor A g h) (rw6_name_poly (ri_rename g f)))" by (rule ri_poly_eq_reindex[OF eq])
  have e': "rw6_name_poly (ri_rename (r11_factor A g h) (ri_rename g e)) = rw6_name_poly (ri_rename h e)"
    by (simp only: r11_rename_factor[OF e sub])
  have f': "rw6_name_poly (ri_rename (r11_factor A g h) (ri_rename g f)) = rw6_name_poly (ri_rename h f)"
    by (simp only: r11_rename_factor[OF f sub])
  show ?thesis using new unfolding d6_name_poly_rename[symmetric] e' f' .
qed

definition r11_alias_rep where
  "r11_alias_rep A E a = (if a \<in> A then (SOME b. b \<in> r11_class A E a) else a)"

lemma r11_alias_rep_mem:
  assumes c: "r11_compatible A l E" and a: "a \<in> A"
  shows "r11_alias_rep A E a \<in> r11_class A E a"
proof -
  have aa: "(a,a) \<in> E" by (rule r11_compatible_refl, fact c, fact a)
  have mem: "a \<in> r11_class A E a" unfolding r11_class_mem by (rule conjI, fact a, fact aa)
  have ex: "\<exists>b. b \<in> r11_class A E a" by (rule exI[where x=a], fact mem)
  have w: "(SOME b. b \<in> r11_class A E a) \<in> r11_class A E a"
    by (rule someI_ex, fact ex)
  have rep: "r11_alias_rep A E a = (SOME b. b \<in> r11_class A E a)"
    unfolding r11_alias_rep_def by (simp only: a if_True)
  show ?thesis unfolding rep by (fact w)
qed

lemma r11_alias_rep_kernel:
  assumes c: "r11_compatible A l E"
  shows "r11_kernel A (r11_alias_rep A E) = E"
proof (rule equalityI)
  show "r11_kernel A (r11_alias_rep A E) \<subseteq> E"
  proof (rule subsetI)
    fix z assume z: "z \<in> r11_kernel A (r11_alias_rep A E)"
    obtain a b where ab: "z = (a,b)" by (cases z) auto
    note data = z[unfolded ab r11_kernel_mem]
    have a: "a \<in> A" by (fact data[THEN conjunct1])
    have b: "b \<in> A" by (fact data[THEN conjunct2, THEN conjunct1])
    have eq: "r11_alias_rep A E a = r11_alias_rep A E b" by (fact data[THEN conjunct2, THEN conjunct2])
    have ma: "r11_alias_rep A E a \<in> r11_class A E a"
      by (rule r11_alias_rep_mem, fact c, fact a)
    have mb: "r11_alias_rep A E b \<in> r11_class A E b"
      by (rule r11_alias_rep_mem, fact c, fact b)
    have ar: "(a,r11_alias_rep A E a) \<in> E"
      by (fact ma[unfolded r11_class_mem, THEN conjunct2])
    have br: "(b,r11_alias_rep A E b) \<in> E"
      by (fact mb[unfolded r11_class_mem, THEN conjunct2])
    have rb: "(r11_alias_rep A E b,b) \<in> E" by (rule r11_compatible_sym, fact c, fact br)
    have ar': "(a,r11_alias_rep A E b) \<in> E" by (subst eq[symmetric], fact ar)
    show "z \<in> E" unfolding ab
      by (rule r11_compatible_trans[where y="r11_alias_rep A E b" and l=l], fact c, fact ar', fact rb)
  qed
  show "E \<subseteq> r11_kernel A (r11_alias_rep A E)"
  proof (rule subsetI)
    fix z assume z: "z \<in> E"
    obtain a b where ab: "z = (a,b)" by (cases z) auto
    note rel = z[unfolded ab]
    have a: "a \<in> A" by (rule r11_compatible_carrier(1), fact c, fact rel)
    have b: "b \<in> A" by (rule r11_compatible_carrier(2), fact c, fact rel)
    have ce: "r11_class A E a = r11_class A E b \<longleftrightarrow> (a,b) \<in> E"
      by (rule r11_class_eq, fact c, fact a, fact b)
    have eq: "r11_class A E a = r11_class A E b" by (rule ce[THEN iffD2], fact rel)
    have rep: "r11_alias_rep A E a = r11_alias_rep A E b"
      unfolding r11_alias_rep_def by (simp only: a b if_True eq)
    show "z \<in> r11_kernel A (r11_alias_rep A E)" unfolding ab r11_kernel_mem
      by (rule conjI, fact a, rule conjI, fact b, fact rep)
  qed
qed

lemma ri_r11_alias_typed_realization:
  assumes fin: "finite (dom G)" and c: "r11_compatible A G E"
  shows "ri_typed_map G G (r11_alias_rep A E) \<and> r11_kernel A (r11_alias_rep A E) = E"
proof -
  have eq: "G (r11_alias_rep A E a) = G a" for a
  proof (cases "a \<in> A")
    case True
    have mem: "r11_alias_rep A E a \<in> r11_class A E a"
      by (rule r11_alias_rep_mem, fact c, fact True)
    have rel: "(a,r11_alias_rep A E a) \<in> E"
      by (fact mem[unfolded r11_class_mem, THEN conjunct2])
    have eq: "G a = G (r11_alias_rep A E a)" by (rule r11_compatible_inc, fact c, fact rel)
    show ?thesis by (rule sym, fact eq)
  next
    case False
    show ?thesis by (simp only: r11_alias_rep_def False if_False)
  qed
  have tm: "ri_typed_map G G (r11_alias_rep A E)"
    unfolding ri_typed_map_def
  proof (rule conjI, fact fin, rule conjI, fact fin, intro allI impI)
    fix a K assume k: "G a = Some K"
    show "G (r11_alias_rep A E a) = Some K" by (rule trans, rule eq, fact k)
  qed
  show ?thesis by (rule conjI, fact tm, rule r11_alias_rep_kernel, fact c)
qed

lemma ri_r11_alias_upward_closed:
  assumes names: "ri_input_names e \<union> ri_input_names f \<subseteq> A"
    and E: "E \<in> r11_alias_profile A k e f" and sub: "E \<subseteq> F"
    and F: "r11_compatible A l F"
  shows "F \<in> r11_alias_profile A k e f"
proof -
  obtain g where eq: "E = r11_kernel A g" and iso: "ri_input_iso k (ri_rename g e) k (ri_rename g f)"
    using E unfolding r11_alias_profile_def by blast
  have kernels: "r11_kernel A g \<subseteq> r11_kernel A (r11_alias_rep A F)" using sub eq r11_alias_rep_kernel[OF F] by simp
  have new: "ri_input_iso k (ri_rename (r11_alias_rep A F) e) k (ri_rename (r11_alias_rep A F) f)"
    by (rule ri_r11_alias_monotone[OF names kernels iso])
  show ?thesis unfolding r11_alias_profile_def
    by (rule CollectI, rule exI[where x="r11_alias_rep A F"], rule conjI, rule sym,
        rule r11_alias_rep_kernel, fact F, fact new)
qed

lemma ri_r11_alias_zero_pad:
  "ri_input_iso Sharing (ri_rename g (rw6_zero_pad (RILeaf a) b)) Sharing (ri_rename g (RILeaf a)) \<longleftrightarrow> g a = g b"
proof -
  have eq: "ri_rename g (rw6_zero_pad (RILeaf a) b) = rw6_zero_pad (RILeaf (g a)) (g b)"
    by (simp add: rw6_zero_pad_def)
  show ?thesis unfolding eq ri_rename_Leaf rw6_zero_pad_iso_iff by auto
qed

lemma ri_r11_alias_occ_never:
  "\<not> ri_input_iso Occurrence (ri_rename g (rw6_zero_pad (RILeaf a) b)) Occurrence (ri_rename g (RILeaf a))"
proof
  assume iso: "ri_input_iso Occurrence (ri_rename g (rw6_zero_pad (RILeaf a) b)) Occurrence (ri_rename g (RILeaf a))"
  have c: "card (ri_roles (ri_rename g (rw6_zero_pad (RILeaf a) b))) = card (ri_roles (ri_rename g (RILeaf a)))"
    by (rule r11_occ_iso_card[OF iso])
  have roles: "ri_roles (rw6_zero_pad (RILeaf a) b) = {[False], [True,False], [True,True]}" by (auto simp add: rw6_zero_pad_def)
  show False using c by (simp add: d6_roles_image roles)
qed

text \<open>A kernel on the base that is below both cross-matchings must be
  discrete. This rules out a least sufficient kernel in either discipline.\<close>
lemma ri_r11_alias_no_least:
  fixes a b c d :: ri_name
  assumes distinct: "distinct [a,b,c,d]"
  defines "A \<equiv> {a,b,c,d}" and "e \<equiv> RIAdd (RILeaf a) (RILeaf b)" and "f \<equiv> RIAdd (RILeaf c) (RILeaf d)"
  shows "\<not> (\<exists>E\<in>r11_alias_profile A k e f. \<forall>F\<in>r11_alias_profile A k e f. E \<subseteq> F)"
proof -
  let ?g = "id(c := a, d := b)"
  let ?h = "id(c := b, d := a)"
  have ge: "ri_rename ?g e = e" and gf: "ri_rename ?g f = e" using distinct unfolding e_def f_def by simp_all
  have he: "ri_rename ?h e = e" and hf: "ri_rename ?h f = RIAdd (RILeaf b) (RILeaf a)"
    using distinct unfolding e_def f_def by simp_all
  have gi: "ri_input_iso k (ri_rename ?g e) k (ri_rename ?g f)" unfolding ge gf by (rule ri_pres_iso_refl)
  have occ: "ri_input_iso Occurrence e Occurrence (RIAdd (RILeaf b) (RILeaf a))"
    unfolding e_def by (rule rw3_role_iso_iff[THEN iffD1], rule rw3_schema_add_comm)
  have hi: "ri_input_iso k (ri_rename ?h e) k (ri_rename ?h f)"
    unfolding he hf using occ ri_r11_occ_sharing_inclusion[OF occ] by (cases k) simp_all
  have g: "r11_kernel A ?g \<in> r11_alias_profile A k e f" and h: "r11_kernel A ?h \<in> r11_alias_profile A k e f"
    using gi hi unfolding r11_alias_profile_def by blast+
  have neq: "a \<noteq> b" "a \<noteq> c" "a \<noteq> d" "b \<noteq> c" "b \<noteq> d" "c \<noteq> d"
    "b \<noteq> a" "c \<noteq> a" "d \<noteq> a" "c \<noteq> b" "d \<noteq> b" "d \<noteq> c"
    using distinct by auto
  have base_cases: "x = a \<or> x = b \<or> x = c \<or> x = d" if "x \<in> A" for x
    using that unfolding A_def by simp
  have separate: "x = y" if x: "x \<in> A" and y: "y \<in> A"
    and gx: "?g x = ?g y" and hx: "?h x = ?h y" for x y
  proof -
    have xc: "x = a \<or> x = b \<or> x = c \<or> x = d" by (rule base_cases, fact x)
    have yc: "y = a \<or> y = b \<or> y = c \<or> y = d" by (rule base_cases, fact y)
    from xc yc gx hx show "x = y"
      by (elim disjE; simp add: neq)
  qed
  show ?thesis
  proof
    assume "\<exists>E\<in>r11_alias_profile A k e f. \<forall>F\<in>r11_alias_profile A k e f. E \<subseteq> F"
    then obtain E where E: "E \<in> r11_alias_profile A k e f" and least: "\<forall>F\<in>r11_alias_profile A k e f. E \<subseteq> F" by blast
    obtain m where Em: "E = r11_kernel A m" and mi: "ri_input_iso k (ri_rename m e) k (ri_rename m f)"
      using E unfolding r11_alias_profile_def by blast
    have Eg: "E \<subseteq> r11_kernel A ?g"
      by (rule bspec, fact least, fact g)
    have Eh: "E \<subseteq> r11_kernel A ?h"
      by (rule bspec, fact least, fact h)
    have subg: "r11_kernel A m \<subseteq> r11_kernel A ?g"
      using Eg by (simp only: Em)
    have subh: "r11_kernel A m \<subseteq> r11_kernel A ?h"
      using Eh by (simp only: Em)
    have sub: "r11_kernel A m \<subseteq> r11_kernel A id"
    proof (rule subsetI)
      fix z :: "ri_name \<times> ri_name"
      assume zm: "z \<in> r11_kernel A m"
      obtain x y where z: "z = (x,y)" by (cases z) auto
      have zg: "z \<in> r11_kernel A ?g" by (rule subsetD, fact subg, fact zm)
      have zh: "z \<in> r11_kernel A ?h" by (rule subsetD, fact subh, fact zm)
      have gd: "x \<in> A \<and> y \<in> A \<and> ?g x = ?g y"
        using zg by (simp only: z r11_kernel_mem)
      have hd: "x \<in> A \<and> y \<in> A \<and> ?h x = ?h y"
        using zh by (simp only: z r11_kernel_mem)
      have x: "x \<in> A" by (fact gd[THEN conjunct1])
      have y: "y \<in> A" by (fact gd[THEN conjunct2, THEN conjunct1])
      have gx: "?g x = ?g y" by (fact gd[THEN conjunct2, THEN conjunct2])
      have hx: "?h x = ?h y" by (fact hd[THEN conjunct2, THEN conjunct2])
      have xy: "x = y" by (rule separate, fact x, fact y, fact gx, fact hx)
      show "z \<in> r11_kernel A id"
        unfolding z r11_kernel_mem id_apply
        by (rule conjI, fact x, rule conjI, fact y, fact xy)
    qed
    have names: "ri_input_names e \<union> ri_input_names f \<subseteq> A" unfolding e_def f_def A_def by simp
    have iso: "ri_input_iso k e k f" using ri_r11_alias_monotone[OF names sub mi] by (simp only: d6_rename_identity)
    have eq: "ri_input_names e = ri_input_names f" by (rule d6_iso_names[OF iso])
    show False using eq distinct unfolding e_def f_def by auto
  qed
qed


lemma ri_r11_typed_alias_monotone:
  fixes G H K :: "'d::{fs,ab_group_add} ri_nctx"
  assumes names: "ri_input_names e \<union> ri_input_names f \<subseteq> A"
    and sub: "r11_kernel A g \<subseteq> r11_kernel A h"
    and e: "ri_input_dim G e D" and f: "ri_input_dim G f D"
    and g: "ri_typed_map G H g" and h: "ri_typed_map G K h"
    and old: "ri_input_ewbc k H (ri_rename g e) (ri_rename g f) D"
  shows "ri_input_ewbc k K (ri_rename h e) (ri_rename h f) D"
proof -
  have fH: "finite (dom H)" and fK: "finite (dom K)" using g h unfolding ri_typed_map_def by auto
  have ge: "ri_input_dim H (ri_rename g e) D" by (rule ri_input_dim_rename, fact e, fact g)
  have gf: "ri_input_dim H (ri_rename g f) D" by (rule ri_input_dim_rename, fact f, fact g)
  have he: "ri_input_dim K (ri_rename h e) D" by (rule ri_input_dim_rename, fact e, fact h)
  have hf: "ri_input_dim K (ri_rename h f) D" by (rule ri_input_dim_rename, fact f, fact h)
  have iff_g: "ri_input_ewbc k H (ri_rename g e) (ri_rename g f) D \<longleftrightarrow>
    ri_input_iso k (ri_rename g e) k (ri_rename g f)"
    by (rule ri_paper_finite_input_full_abstraction(1), fact fH, fact ge, fact gf)
  have iso: "ri_input_iso k (ri_rename g e) k (ri_rename g f)" by (rule iff_g[THEN iffD1], fact old)
  have new: "ri_input_iso k (ri_rename h e) k (ri_rename h f)"
    by (rule ri_r11_alias_monotone[OF names sub iso])
  have iff_h: "ri_input_ewbc k K (ri_rename h e) (ri_rename h f) D \<longleftrightarrow>
    ri_input_iso k (ri_rename h e) k (ri_rename h f)"
    by (rule ri_paper_finite_input_full_abstraction(1), fact fK, fact he, fact hf)
  show ?thesis by (rule iff_h[THEN iffD2], fact new)
qed

end
