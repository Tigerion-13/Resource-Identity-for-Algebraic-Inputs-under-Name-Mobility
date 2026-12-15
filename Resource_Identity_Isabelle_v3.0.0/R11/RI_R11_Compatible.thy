theory RI_R11_Compatible
  imports RI_R11_Hierarchy "RI_EXT3_Resources.RI_EXT3_Resource_Transport"
begin

text \<open>All equations between maps below are restricted to their declared carriers.
  The compatible relation is on roles, not a relation on all HOL values. No new
  operational discipline is introduced.\<close>

definition r11_kernel where
  "r11_kernel roles l = {(x,y). x \<in> roles \<and> y \<in> roles \<and> l x = l y}"

definition r11_compatible where
  "r11_compatible roles l E \<longleftrightarrow> E \<subseteq> roles \<times> roles \<and>
     (\<forall>x\<in>roles. (x,x) \<in> E) \<and>
     (\<forall>x y. (x,y) \<in> E \<longrightarrow> (y,x) \<in> E \<and> l x = l y) \<and>
     (\<forall>x y z. (x,y) \<in> E \<longrightarrow> (y,z) \<in> E \<longrightarrow> (x,z) \<in> E)"

definition r11_class where "r11_class roles E x = {y\<in>roles. (x,y) \<in> E}"
abbreviation r11_quot where "r11_quot roles E \<equiv> r11_class roles E ` roles"

definition r11_factor where "r11_factor roles m h = (\<lambda>c. h (SOME x. x \<in> roles \<and> m x = c))"

lemma r11_factor_at:
  assumes x: "x \<in> roles" and const: "\<And>u v. u \<in> roles \<Longrightarrow> v \<in> roles \<Longrightarrow> m u = m v \<Longrightarrow> h u = h v"
  shows "r11_factor roles m h (m x) = h x"
proof -
  have ex: "\<exists>u. u \<in> roles \<and> m u = m x"
    by (rule exI[where x=x], rule conjI, fact x, rule refl)
  have w: "(SOME u. u \<in> roles \<and> m u = m x) \<in> roles \<and> m (SOME u. u \<in> roles \<and> m u = m x) = m x"
    by (rule someI_ex[OF ex])
  show ?thesis unfolding r11_factor_def
    by (rule const, rule conjunct1, fact w, fact x, rule conjunct2, fact w)
qed

lemma r11_factor_unique:
  assumes "\<And>x. x \<in> roles \<Longrightarrow> f (m x) = h x"
    "\<And>x. x \<in> roles \<Longrightarrow> g (m x) = h x" "c \<in> m ` roles"
  shows "f c = g c"
proof -
  obtain x where x: "x \<in> roles" and eq: "c = m x"
    using assms(3) by (auto elim: imageE)
  have fx: "f (m x) = h x" by (rule assms(1), fact x)
  have gx: "g (m x) = h x" by (rule assms(2), fact x)
  show ?thesis unfolding eq by (rule trans[OF fx gx[symmetric]])
qed

text \<open>Project the relation laws before using them. Expanding all quantified
  laws together under a classical proof method can cause unbounded search.\<close>

lemma r11_compatible_carrier:
  assumes c: "r11_compatible roles l E" and xy: "(x,y) \<in> E"
  shows "x \<in> roles" "y \<in> roles"
proof -
  have sub: "E \<subseteq> roles \<times> roles"
    by (rule conjunct1, fact c[unfolded r11_compatible_def])
  have pair: "(x,y) \<in> roles \<times> roles" by (rule subsetD, fact sub, fact xy)
  show "x \<in> roles" using pair by simp
  show "y \<in> roles" using pair by simp
qed

lemma r11_compatible_refl:
  assumes c: "r11_compatible roles l E" and x: "x \<in> roles"
  shows "(x,x) \<in> E"
proof -
  note law = c[unfolded r11_compatible_def, THEN conjunct2, THEN conjunct1]
  show ?thesis by (rule bspec, fact law, fact x)
qed

lemma r11_compatible_sym_inc:
  assumes c: "r11_compatible roles l E" and xy: "(x,y) \<in> E"
  shows "(y,x) \<in> E \<and> l x = l y"
proof -
  note law = c[unfolded r11_compatible_def, THEN conjunct2, THEN conjunct2, THEN conjunct1, rule_format]
  show ?thesis by (rule law, fact xy)
qed

lemma r11_compatible_sym:
  assumes "r11_compatible roles l E" "(x,y) \<in> E"
  shows "(y,x) \<in> E"
proof -
  have data: "(y,x) \<in> E \<and> l x = l y"
    by (rule r11_compatible_sym_inc, fact assms(1), fact assms(2))
  show ?thesis by (fact data[THEN conjunct1])
qed

lemma r11_compatible_inc:
  assumes "r11_compatible roles l E" "(x,y) \<in> E"
  shows "l x = l y"
proof -
  have data: "(y,x) \<in> E \<and> l x = l y"
    by (rule r11_compatible_sym_inc, fact assms(1), fact assms(2))
  show ?thesis by (fact data[THEN conjunct2])
qed

lemma r11_compatible_trans:
  assumes c: "r11_compatible roles l E" and xy: "(x,y) \<in> E" and yz: "(y,z) \<in> E"
  shows "(x,z) \<in> E"
proof -
  note law = c[unfolded r11_compatible_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, rule_format]
  show ?thesis by (rule law, fact xy, fact yz)
qed

lemma r11_compatible_intro:
  assumes sub: "E \<subseteq> roles \<times> roles"
    and rf: "\<And>x. x \<in> roles \<Longrightarrow> (x,x) \<in> E"
    and sy: "\<And>x y. (x,y) \<in> E \<Longrightarrow> (y,x) \<in> E"
    and inc: "\<And>x y. (x,y) \<in> E \<Longrightarrow> l x = l y"
    and tr: "\<And>x y z. (x,y) \<in> E \<Longrightarrow> (y,z) \<in> E \<Longrightarrow> (x,z) \<in> E"
  shows "r11_compatible roles l E"
  unfolding r11_compatible_def
proof (rule conjI, fact sub, rule conjI)
  show "\<forall>x\<in>roles. (x,x) \<in> E" by (rule ballI, rule rf, assumption)
  show "(\<forall>x y. (x,y) \<in> E \<longrightarrow> (y,x) \<in> E \<and> l x = l y) \<and>
    (\<forall>x y z. (x,y) \<in> E \<longrightarrow> (y,z) \<in> E \<longrightarrow> (x,z) \<in> E)"
  proof (rule conjI)
    show "\<forall>x y. (x,y) \<in> E \<longrightarrow> (y,x) \<in> E \<and> l x = l y"
    proof (intro allI impI)
      fix x y assume xy: "(x,y) \<in> E"
      show "(y,x) \<in> E \<and> l x = l y"
        by (rule conjI, rule sy, fact xy, rule inc, fact xy)
    qed
    show "\<forall>x y z. (x,y) \<in> E \<longrightarrow> (y,z) \<in> E \<longrightarrow> (x,z) \<in> E"
      by (intro allI impI, rule tr, assumption, assumption)
  qed
qed

lemma r11_kernel_mem:
  "(x,y) \<in> r11_kernel roles l \<longleftrightarrow> x \<in> roles \<and> y \<in> roles \<and> l x = l y"
  by (simp add: r11_kernel_def)

lemma r11_kernel_carrier:
  "r11_kernel roles l \<subseteq> roles \<times> roles"
proof (rule subsetI)
  fix z assume z: "z \<in> r11_kernel roles l"
  obtain x y where xy: "z = (x,y)" by (cases z) auto
  note data = z[unfolded xy r11_kernel_mem]
  have x: "x \<in> roles" by (fact data[THEN conjunct1])
  have y: "y \<in> roles" by (fact data[THEN conjunct2, THEN conjunct1])
  show "z \<in> roles \<times> roles" unfolding xy using x y by simp
qed

lemma r11_kernel_compatible: "r11_compatible roles l (r11_kernel roles l)"
proof (rule r11_compatible_intro)
  show "r11_kernel roles l \<subseteq> roles \<times> roles" by (rule r11_kernel_carrier)
next
  fix x assume "x \<in> roles" then show "(x,x) \<in> r11_kernel roles l" by (simp add: r11_kernel_mem)
next
  fix x y assume xy: "(x,y) \<in> r11_kernel roles l"
  note data = xy[unfolded r11_kernel_mem]
  show "(y,x) \<in> r11_kernel roles l" unfolding r11_kernel_mem
    by (rule conjI, fact data[THEN conjunct2, THEN conjunct1], rule conjI,
        fact data[THEN conjunct1], rule sym, fact data[THEN conjunct2, THEN conjunct2])
next
  fix x y assume xy: "(x,y) \<in> r11_kernel roles l"
  show "l x = l y" by (fact xy[unfolded r11_kernel_mem, THEN conjunct2, THEN conjunct2])
next
  fix x y z assume xy: "(x,y) \<in> r11_kernel roles l" and yz: "(y,z) \<in> r11_kernel roles l"
  note a = xy[unfolded r11_kernel_mem]
  note b = yz[unfolded r11_kernel_mem]
  have eq: "l x = l z" by (rule trans, fact a[THEN conjunct2, THEN conjunct2], fact b[THEN conjunct2, THEN conjunct2])
  show "(x,z) \<in> r11_kernel roles l" unfolding r11_kernel_mem
    by (rule conjI, fact a[THEN conjunct1], rule conjI, fact b[THEN conjunct2, THEN conjunct1], fact eq)
qed

lemma r11_discrete_compatible: "r11_compatible roles l (r11_kernel roles id)"
proof (rule r11_compatible_intro)
  show "r11_kernel roles id \<subseteq> roles \<times> roles" by (rule r11_kernel_carrier)
next
  fix x assume "x \<in> roles" then show "(x,x) \<in> r11_kernel roles id" by (simp add: r11_kernel_mem)
next
  fix x y assume xy: "(x,y) \<in> r11_kernel roles id"
  show "(y,x) \<in> r11_kernel roles id" by (rule r11_compatible_sym[where l=id], rule r11_kernel_compatible, fact xy)
next
  fix x y assume xy: "(x,y) \<in> r11_kernel roles id"
  have "id x = id y" by (rule r11_compatible_inc, rule r11_kernel_compatible, fact xy)
  then show "l x = l y" by simp
next
  fix x y z assume xy: "(x,y) \<in> r11_kernel roles id" and yz: "(y,z) \<in> r11_kernel roles id"
  show "(x,z) \<in> r11_kernel roles id" by (rule r11_compatible_trans[where l=id], rule r11_kernel_compatible, fact xy, fact yz)
qed

lemma r11_compatible_sandwich:
  assumes c: "r11_compatible roles l E"
  shows "r11_kernel roles id \<subseteq> E" "E \<subseteq> r11_kernel roles l"
proof -
  show "r11_kernel roles id \<subseteq> E"
  proof (rule subsetI)
    fix z assume z: "z \<in> r11_kernel roles id"
    obtain x y where xy: "z = (x,y)" by (cases z) auto
    note data = z[unfolded xy r11_kernel_mem]
    have x: "x \<in> roles" by (fact data[THEN conjunct1])
    have eq: "x = y" using data[THEN conjunct2, THEN conjunct2] by simp
    have rf: "(x,x) \<in> E" by (rule r11_compatible_refl, fact c, fact x)
    show "z \<in> E" using rf by (simp only: xy eq)
  qed
  show "E \<subseteq> r11_kernel roles l"
  proof (rule subsetI)
    fix z assume z: "z \<in> E"
    obtain x y where xy: "z = (x,y)" by (cases z) auto
    note rel = z[unfolded xy]
    show "z \<in> r11_kernel roles l" unfolding xy r11_kernel_mem
      by (rule conjI, rule r11_compatible_carrier(1), fact c, fact rel,
          rule conjI, rule r11_compatible_carrier(2), fact c, fact rel,
          rule r11_compatible_inc, fact c, fact rel)
  qed
qed

lemma r11_class_mem:
  "z \<in> r11_class roles E x \<longleftrightarrow> z \<in> roles \<and> (x,z) \<in> E"
  by (simp add: r11_class_def)

lemma r11_class_eq:
  assumes c: "r11_compatible roles l E" and x: "x \<in> roles" and y: "y \<in> roles"
  shows "r11_class roles E x = r11_class roles E y \<longleftrightarrow> (x,y) \<in> E"
proof
  assume eq: "r11_class roles E x = r11_class roles E y"
  have rf: "(y,y) \<in> E" by (rule r11_compatible_refl, fact c, fact y)
  have mem: "y \<in> r11_class roles E y" unfolding r11_class_mem by (rule conjI, fact y, fact rf)
  have "y \<in> r11_class roles E x" unfolding eq by (fact mem)
  then show "(x,y) \<in> E" unfolding r11_class_mem by (rule conjunct2)
next
  assume xy: "(x,y) \<in> E"
  have yx: "(y,x) \<in> E" by (rule r11_compatible_sym, fact c, fact xy)
  show "r11_class roles E x = r11_class roles E y"
  proof (rule equalityI)
    show "r11_class roles E x \<subseteq> r11_class roles E y"
    proof (rule subsetI)
      fix z assume z: "z \<in> r11_class roles E x"
      note data = z[unfolded r11_class_mem]
      show "z \<in> r11_class roles E y" unfolding r11_class_mem
        by (rule conjI, fact data[THEN conjunct1], rule r11_compatible_trans, fact c, fact yx, fact data[THEN conjunct2])
    qed
    show "r11_class roles E y \<subseteq> r11_class roles E x"
    proof (rule subsetI)
      fix z assume z: "z \<in> r11_class roles E y"
      note data = z[unfolded r11_class_mem]
      show "z \<in> r11_class roles E x" unfolding r11_class_mem
        by (rule conjI, fact data[THEN conjunct1], rule r11_compatible_trans, fact c, fact xy, fact data[THEN conjunct2])
    qed
  qed
qed

lemma r11_class_incidence:
  assumes c: "r11_compatible roles l E" and x: "x \<in> roles"
  shows "r11_factor roles (r11_class roles E) l (r11_class roles E x) = l x"
proof (rule r11_factor_at[OF x])
  fix u v assume u: "u \<in> roles" and v: "v \<in> roles" and eq: "r11_class roles E u = r11_class roles E v"
  have uv: "(u,v) \<in> E" by (rule r11_class_eq[OF c u v, THEN iffD1], fact eq)
  show "l u = l v" by (rule r11_compatible_inc, fact c, fact uv)
qed

lemma r11_refinement_at:
  assumes E: "r11_compatible roles l E" and F: "r11_compatible roles l F" and sub: "E \<subseteq> F" and x: "x \<in> roles"
  shows "r11_factor roles (r11_class roles E) (r11_class roles F) (r11_class roles E x) = r11_class roles F x"
proof (rule r11_factor_at[OF x])
  fix u v assume u: "u \<in> roles" and v: "v \<in> roles" and eq: "r11_class roles E u = r11_class roles E v"
  have uv: "(u,v) \<in> E" by (rule r11_class_eq[OF E u v, THEN iffD1], fact eq)
  have uv': "(u,v) \<in> F" by (rule subsetD, fact sub, fact uv)
  show "r11_class roles F u = r11_class roles F v" by (rule r11_class_eq[OF F u v, THEN iffD2], fact uv')
qed

abbreviation r11_qrho where "r11_qrho roles l E \<equiv> r11_factor roles (r11_class roles E) l"
abbreviation r11_qmap where "r11_qmap roles E F \<equiv> r11_factor roles (r11_class roles E) (r11_class roles F)"
abbreviation r11_qpoly where "r11_qpoly e E \<equiv> ri_reindex (r11_class (ri_roles e) E) (ri_occ_expr e)"

text \<open>Carrier-restricted image equality and composition. Keep these
  separate from rewriting of individual points and from higher-order
  instantiation of the quotient maps.\<close>
lemma r11_image_eq_on:
  assumes at: "\<And>x. x \<in> A \<Longrightarrow> f x = g x"
  shows "f ` A = g ` A"
proof (rule equalityI)
  show "f ` A \<subseteq> g ` A"
  proof (rule subsetI)
    fix y assume y: "y \<in> f ` A"
    obtain x where x: "x \<in> A" and yx: "y = f x" using y by (auto elim: imageE)
    have eq: "f x = g x" by (rule at, fact x)
    have mem: "g x \<in> g ` A" by (rule imageI, fact x)
    show "y \<in> g ` A" unfolding yx eq by (fact mem)
  qed
  show "g ` A \<subseteq> f ` A"
  proof (rule subsetI)
    fix y assume y: "y \<in> g ` A"
    obtain x where x: "x \<in> A" and yx: "y = g x" using y by (auto elim: imageE)
    have eq: "g x = f x" by (rule sym, rule at, fact x)
    have mem: "f x \<in> f ` A" by (rule imageI, fact x)
    show "y \<in> f ` A" unfolding yx eq by (fact mem)
  qed
qed

lemma r11_image_comp:
  "(f \<circ> g) ` A = f ` (g ` A)"
  by (simp only: image_image comp_def)

lemma r11_refinement_onto:
  assumes E: "r11_compatible roles l E" and F: "r11_compatible roles l F" and sub: "E \<subseteq> F"
  shows "r11_qmap roles E F ` r11_quot roles E = r11_quot roles F"
proof -
  have at: "(r11_qmap roles E F \<circ> r11_class roles E) x = r11_class roles F x"
    if x: "x \<in> roles" for x
  proof -
    have step: "r11_qmap roles E F (r11_class roles E x) = r11_class roles F x"
      by (rule r11_refinement_at[where l=l and roles=roles and E=E and F=F],
          fact E, fact F, fact sub, fact x)
    show ?thesis unfolding comp_apply by (fact step)
  qed
  have im: "(r11_qmap roles E F \<circ> r11_class roles E) ` roles = r11_class roles F ` roles"
  proof (rule r11_image_eq_on)
    fix x assume x: "x \<in> roles"
    show "(r11_qmap roles E F \<circ> r11_class roles E) x = r11_class roles F x"
      by (rule at, fact x)
  qed
  show ?thesis by (fact im[unfolded r11_image_comp])
qed

lemma r11_refinement_incidence:
  assumes E: "r11_compatible roles l E" and F: "r11_compatible roles l F" and sub: "E \<subseteq> F" and r: "r \<in> r11_quot roles E"
  shows "r11_qrho roles l F (r11_qmap roles E F r) = r11_qrho roles l E r"
proof -
  obtain x where x: "x \<in> roles" and eq: "r = r11_class roles E x" using r by auto
  show ?thesis unfolding eq r11_refinement_at[OF E F sub x]
    by (simp only: r11_class_incidence[OF E x] r11_class_incidence[OF F x])
qed

lemma r11_refinement_poly:
  assumes E: "r11_compatible (ri_roles e) (ri_incidence e) E"
    and F: "r11_compatible (ri_roles e) (ri_incidence e) F" and sub: "E \<subseteq> F"
  shows "ri_reindex (r11_qmap (ri_roles e) E F) (r11_qpoly e E) = r11_qpoly e F"
  unfolding ri_reindex_comp
  by (rule ri_reindex_cong) (simp only: ri_occ_vars comp_apply r11_refinement_at[OF E F sub])

lemma r11_refinement_comp:
  assumes E: "r11_compatible roles l E" and F: "r11_compatible roles l F" and H: "r11_compatible roles l H"
    and EF: "E \<subseteq> F" and FH: "F \<subseteq> H" and r: "r \<in> r11_quot roles E"
  shows "r11_qmap roles F H (r11_qmap roles E F r) = r11_qmap roles E H r"
proof -
  obtain x where x: "x \<in> roles" and eq: "r = r11_class roles E x" using r by auto
  have EH: "E \<subseteq> H" by (rule subset_trans, fact EF, fact FH)
  show ?thesis unfolding eq by (simp only: r11_refinement_at[OF E F EF x] r11_refinement_at[OF F H FH x] r11_refinement_at[OF E H EH x])
qed

lemma r11_refinement_injective_iff:
  assumes E: "r11_compatible roles l E" and F: "r11_compatible roles l F" and sub: "E \<subseteq> F"
  shows "inj_on (r11_qmap roles E F) (r11_quot roles E) \<longleftrightarrow> E = F"
proof
  assume inj: "inj_on (r11_qmap roles E F) (r11_quot roles E)"
  have "F \<subseteq> E"
  proof
    fix z assume z: "z \<in> F"
    obtain x y where xy: "z = (x,y)" by (cases z) auto
    note rel = z[unfolded xy]
    have x: "x \<in> roles" by (rule r11_compatible_carrier(1), fact F, fact rel)
    have y: "y \<in> roles" by (rule r11_compatible_carrier(2), fact F, fact rel)
    have c: "r11_class roles F x = r11_class roles F y" by (rule r11_class_eq[OF F x y, THEN iffD2], fact rel)
    have ex: "r11_class roles E x \<in> r11_quot roles E" by (rule imageI[OF x])
    have ey: "r11_class roles E y \<in> r11_quot roles E" by (rule imageI[OF y])
    have same: "r11_qmap roles E F (r11_class roles E x) = r11_qmap roles E F (r11_class roles E y)"
      by (simp only: r11_refinement_at[OF E F sub x] r11_refinement_at[OF E F sub y] c)
    have eq: "r11_class roles E x = r11_class roles E y" by (rule inj_onD[OF inj same ex ey])
    show "z \<in> E" unfolding xy by (rule r11_class_eq[OF E x y, THEN iffD1], fact eq)
  qed
  then show "E = F" by (rule equalityI[OF sub])
next
  assume eq: "E = F"
  have at: "r11_qmap roles E F r = r" if r: "r \<in> r11_quot roles E" for r
  proof -
    obtain x where x: "x \<in> roles" and rx: "r = r11_class roles E x" using r by auto
    have step: "r11_qmap roles E F r = r11_class roles F x"
      unfolding rx by (rule r11_refinement_at, fact E, fact F, fact sub, fact x)
    have same: "r11_class roles F x = r" by (simp only: rx eq)
    show ?thesis by (rule trans, fact step, fact same)
  qed
  show "inj_on (r11_qmap roles E F) (r11_quot roles E)"
  proof (rule inj_onI)
    fix a b assume a: "a \<in> r11_quot roles E" and b: "b \<in> r11_quot roles E"
      and same: "r11_qmap roles E F a = r11_qmap roles E F b"
    show "a = b" by (fact same[unfolded at[OF a] at[OF b]])
  qed
qed

lemma r11_discrete_mu:
  assumes "r \<in> ri_roles e"
  shows "r11_class (ri_roles e) (r11_kernel (ri_roles e) id) r = ri_mu Occurrence e r"
  using assms by (auto simp: r11_class_def r11_kernel_def ri_mu_occ)

lemma r11_sharing_mu:
  assumes "r \<in> ri_roles e"
  shows "r11_class (ri_roles e) (r11_kernel (ri_roles e) (ri_incidence e)) r = ri_mu Sharing e r"
  using assms by (auto simp: r11_class_def r11_kernel_def ri_if8_sharing_class)

lemma r11_extremal_presentations:
  fixes e :: ri_input and k :: ri_discipline and E :: "(ri_role \<times> ri_role) set"
  defines "E \<equiv> (if k = Occurrence then r11_kernel (ri_roles e) id else r11_kernel (ri_roles e) (ri_incidence e))"
  shows "r11_quot (ri_roles e) E = ri_resources k e"
    "r11_qpoly e E = ri_res_expr k e"
    "r \<in> ri_resources k e \<Longrightarrow> r11_qrho (ri_roles e) (ri_incidence e) E r = ri_rho e r"
proof -
  have c: "r11_compatible (ri_roles e) (ri_incidence e) E"
    unfolding E_def by (cases k) (simp_all add: r11_discrete_compatible r11_kernel_compatible)
  have at: "r11_class (ri_roles e) E x = ri_mu k e x" if "x \<in> ri_roles e" for x
    using that unfolding E_def by (cases k) (simp_all add: r11_discrete_mu r11_sharing_mu)
  have img: "r11_quot (ri_roles e) E = ri_mu k e ` ri_roles e"
    by (rule r11_image_eq_on, rule at, assumption)
  show carrier: "r11_quot (ri_roles e) E = ri_resources k e" using img by (simp only: ri_mu_image)
  show "r11_qpoly e E = ri_res_expr k e" unfolding ri_res_expr_def by (rule ri_reindex_cong) (simp only: ri_occ_vars at)
  assume r: "r \<in> ri_resources k e"
  have mem: "r \<in> r11_quot (ri_roles e) E" unfolding carrier by (fact r)
  obtain x where x: "x \<in> ri_roles e" and eq: "r = r11_class (ri_roles e) E x" using mem by auto
  have left: "r11_qrho (ri_roles e) (ri_incidence e) E r = ri_incidence e x"
    unfolding eq by (rule r11_class_incidence, fact c, fact x)
  have mu: "r = ri_mu k e x" by (rule trans, fact eq, rule at, fact x)
  have right: "ri_rho e r = ri_incidence e x"
    unfolding mu by (rule ri_rho_mu, fact x)
  show "r11_qrho (ri_roles e) (ri_incidence e) E r = ri_rho e r"
    by (rule trans, fact left, rule sym, fact right)
qed

lemma r11_compatible_relabel:
  assumes "r11_compatible roles l E"
  shows "r11_compatible roles (g \<circ> l) E"
proof (rule r11_compatible_intro)
  show "E \<subseteq> roles \<times> roles" by (rule conjunct1, fact assms[unfolded r11_compatible_def])
next
  fix x assume x: "x \<in> roles"
  show "(x,x) \<in> E" by (rule r11_compatible_refl, fact assms, fact x)
next
  fix x y assume xy: "(x,y) \<in> E"
  show "(y,x) \<in> E" by (rule r11_compatible_sym, fact assms, fact xy)
next
  fix x y assume xy: "(x,y) \<in> E"
  have "l x = l y" by (rule r11_compatible_inc, fact assms, fact xy)
  then show "(g \<circ> l) x = (g \<circ> l) y" by (simp only: comp_apply)
next
  fix x y z assume xy: "(x,y) \<in> E" and yz: "(y,z) \<in> E"
  show "(x,z) \<in> E" by (rule r11_compatible_trans, fact assms, fact xy, fact yz)
qed

end
