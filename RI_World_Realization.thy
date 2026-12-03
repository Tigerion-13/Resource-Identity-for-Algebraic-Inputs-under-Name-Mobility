theory RI_World_Realization
  imports RI_World_Isomorphism
begin

text \<open>The realizing permutation is required to be name-only. Its
prescribed action is on the whole disjoint union of declared references,
not on the chart image alone.\<close>
definition ri_iso_realizes :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow>
    ri_chart \<Rightarrow> ri_chart \<Rightarrow> perm \<Rightarrow> bool" where
  "ri_iso_realizes G H f g c d p \<longleftrightarrow> ri_name_only_perm p \<and>
    (\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u))"

lemma ri_iso_realizes_at:
  assumes r: "ri_iso_realizes G H f g c d p" and u: "u \<in> ri_refs G H"
  shows "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u)"
  by (rule bspec, fact r[unfolded ri_iso_realizes_def, THEN conjunct2], fact u)

lemma ri_iso_realizes_only:
  "ri_iso_realizes G H f g c d p \<Longrightarrow> ri_name_only_perm p"
  unfolding ri_iso_realizes_def by (rule conjunct1)

lemma ri_name_only_values:
  fixes T :: "'d ri_vctx"
  assumes p: "ri_name_only_perm p"
  shows "p \<bullet> T = T"
proof (rule ri_boundary_ctx_fixed)
  show "\<forall>x\<in>dom T. p \<bullet> x = x"
  proof (rule ballI)
    fix x assume "x \<in> dom T"
    show "p \<bullet> x = x" by (rule spec[where x=x], fact p[unfolded ri_name_only_perm_def, THEN conjunct1])
  qed
qed

lemma ri_iso_realizes_exists:
  fixes G :: "'d ri_nctx"
  assumes i: "ri_world_iso G H J L f g" and w: "ri_world_wf G H T"
    and c: "ri_chart_ok G H c" and d: "ri_chart_ok J L d"
  shows "\<exists>p. ri_iso_realizes G H f g c d p"
proof -
  have fin: "finite (ri_refs G H)" unfolding ri_refs_def
    by (rule finite_UnI, rule finite_imageI, rule ri_world_finite_parts(1), fact w,
        rule finite_imageI, rule ri_world_finite_parts(2), fact w)
  have inj: "inj_on (ri_realize_ref d \<circ> ri_iso_ref f g) (ri_refs G H)"
  proof (rule inj_onI)
    fix u v assume u: "u \<in> ri_refs G H" and v: "v \<in> ri_refs G H"
      and eq: "(ri_realize_ref d \<circ> ri_iso_ref f g) u = (ri_realize_ref d \<circ> ri_iso_ref f g) v"
    have same: "ri_iso_ref f g u = ri_iso_ref f g v"
      by (rule inj_onD, rule ri_chart_ref_inj, fact d, fact eq[unfolded comp_apply],
          rule ri_iso_ref_mem, fact i, fact u, rule ri_iso_ref_mem, fact i, fact v)
    show "u = v" by (rule inj_onD, rule ri_iso_ref_inj, fact i, fact same, fact u, fact v)
  qed
  have ex: "\<exists>p. ri_base_fixes p (\<lambda>_::ri_name. None :: 'd ri_kind option) T \<and>
    (\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = (ri_realize_ref d \<circ> ri_iso_ref f g) u) \<and> ri_name_only_perm p"
    by (rule ri_chart_align_finite, fact fin, rule ri_chart_ref_inj, fact c, fact inj, simp add: dom_def, simp add: dom_def)
  from ex obtain p where at: "\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = (ri_realize_ref d \<circ> ri_iso_ref f g) u"
    and names_only: "ri_name_only_perm p" by (elim exE conjE)
  show ?thesis unfolding ri_iso_realizes_def
    by (rule exI[where x=p], rule conjI, fact names_only, fact at[unfolded comp_apply])
qed

lemma ri_iso_realizes_domain:
  assumes i: "ri_world_iso G H J L f g" and r: "ri_iso_realizes G H f g c d p"
  shows "dom (ri_chart_env J L d) = (\<lambda>a. p \<bullet> a) ` dom (ri_chart_env G H c)"
proof -
  have im: "ri_realize_ref d ` (ri_iso_ref f g ` ri_refs G H) =
      (\<lambda>a. p \<bullet> a) ` (ri_realize_ref c ` ri_refs G H)"
    unfolding image_image comp_def
  proof (rule image_cong, rule refl)
    fix u assume u: "u \<in> ri_refs G H"
    show "ri_realize_ref d (ri_iso_ref f g u) = p \<bullet> ri_realize_ref c u"
      by (rule sym, rule ri_iso_realizes_at, fact r, fact u)
  qed
  show ?thesis by (fact im[unfolded ri_iso_ref_image[OF i] ri_chart_ref_image])
qed

lemma ri_iso_realizes_env:
  assumes i: "ri_world_iso G H J L f g" and r: "ri_iso_realizes G H f g c d p"
    and c: "ri_chart_ok G H c" and d: "ri_chart_ok J L d"
  shows "p \<bullet> ri_chart_env G H c = ri_chart_env J L d"
proof (rule ri_boundary_perm_ext[where p=p])
  fix a :: ri_name
  have at: "(p \<bullet> ri_chart_env G H c) (p \<bullet> a) = ri_chart_env G H c a" by (rule ri_ctx_perm_at)
  show "(p \<bullet> ri_chart_env G H c) (p \<bullet> a) = ri_chart_env J L d (p \<bullet> a)"
  proof (cases "a \<in> dom (ri_chart_env G H c)")
    case True
    have im: "a \<in> ri_realize_ref c ` ri_refs G H" by (fact True[unfolded ri_chart_ref_image[symmetric]])
    from im obtain u where u: "u \<in> ri_refs G H" and a: "a = ri_realize_ref c u" by (elim imageE)
    have l: "ri_chart_env G H c a = ri_ref_kind G H u" unfolding a by (rule ri_chart_ref_at, fact c, fact u)
    have m: "ri_iso_ref f g u \<in> ri_refs J L" by (rule ri_iso_ref_mem, fact i, fact u)
    have b: "p \<bullet> a = ri_realize_ref d (ri_iso_ref f g u)" unfolding a by (rule ri_iso_realizes_at, fact r, fact u)
    have k: "ri_ref_kind J L (ri_iso_ref f g u) = ri_ref_kind G H u" by (rule ri_iso_ref_kind, fact i, fact u)
    have rr: "ri_chart_env J L d (p \<bullet> a) = ri_ref_kind G H u"
      unfolding b by (rule trans, rule ri_chart_ref_at, fact d, fact m, fact k)
    show ?thesis by (simp only: at l rr)
  next
    case False
    have no: "p \<bullet> a \<notin> dom (ri_chart_env J L d)"
      unfolding ri_iso_realizes_domain[OF i r] ri_boundary_perm_mem by (fact False)
    have l: "ri_chart_env G H c a = None" using False by (simp add: dom_def)
    have rr: "ri_chart_env J L d (p \<bullet> a) = None" using no by (simp add: dom_def)
    show ?thesis by (simp only: at l rr)
  qed
qed

lemma ri_iso_realizes_comp:
  assumes i: "ri_world_iso G H J L f g" and p: "ri_iso_realizes G H f g c d p"
    and q: "ri_iso_realizes J L f' g' d e q"
  shows "ri_iso_realizes G H (f' \<circ> f) (g' \<circ> g) c e (q+p)"
proof (unfold ri_iso_realizes_def, rule conjI)
  show "ri_name_only_perm (q+p)" by (rule ri_name_only_plus, rule ri_iso_realizes_only, fact p, rule ri_iso_realizes_only, fact q)
  show "\<forall>u\<in>ri_refs G H. (q+p) \<bullet> ri_realize_ref c u = ri_realize_ref e (ri_iso_ref (f' \<circ> f) (g' \<circ> g) u)"
  proof (rule ballI)
    fix u assume u: "u \<in> ri_refs G H"
    have m: "ri_iso_ref f g u \<in> ri_refs J L" by (rule ri_iso_ref_mem, fact i, fact u)
    have a: "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u)" by (rule ri_iso_realizes_at, fact p, fact u)
    have b: "q \<bullet> ri_realize_ref d (ri_iso_ref f g u) = ri_realize_ref e (ri_iso_ref f' g' (ri_iso_ref f g u))" by (rule ri_iso_realizes_at, fact q, fact m)
    show "(q+p) \<bullet> ri_realize_ref c u = ri_realize_ref e (ri_iso_ref (f' \<circ> f) (g' \<circ> g) u)"
      by (simp only: permute_plus a b ri_iso_ref_comp)
  qed
qed


lemma ri_iso_realizes_inverse:
  assumes i: "ri_world_iso G H J L f g" and r: "ri_iso_realizes G H f g c d p"
  shows "ri_iso_realizes J L (inv_into (dom G) f) (inv_into (dom H) g) d c (-p)"
proof (unfold ri_iso_realizes_def, rule conjI)
  show "ri_name_only_perm (-p)" by (rule ri_name_only_inverse, rule ri_iso_realizes_only, fact r)
  show "\<forall>v\<in>ri_refs J L. (-p) \<bullet> ri_realize_ref d v =
    ri_realize_ref c (ri_iso_ref (inv_into (dom G) f) (inv_into (dom H) g) v)"
  proof (rule ballI)
    fix v assume v: "v \<in> ri_refs J L"
    have mem: "v \<in> ri_iso_ref f g ` ri_refs G H" by (fact v[unfolded ri_iso_ref_image[OF i, symmetric]])
    from mem obtain u where u: "u \<in> ri_refs G H" and v: "v = ri_iso_ref f g u" by (elim imageE)
    have a: "p \<bullet> ri_realize_ref c u = ri_realize_ref d v" unfolding v by (rule ri_iso_realizes_at, fact r, fact u)
    have inv: "(-p) \<bullet> ri_realize_ref d v = ri_realize_ref c u" unfolding a[symmetric] by (rule permute_minus_cancel)
    have inverse_ref: "ri_iso_ref (inv_into (dom G) f) (inv_into (dom H) g) v = u"
      unfolding v by (rule ri_iso_ref_inverse, fact i, fact u)
    show "(-p) \<bullet> ri_realize_ref d v = ri_realize_ref c (ri_iso_ref (inv_into (dom G) f) (inv_into (dom H) g) v)"
    proof (rule trans, fact inv)
      show "ri_realize_ref c u = ri_realize_ref c (ri_iso_ref (inv_into (dom G) f) (inv_into (dom H) g) v)"
        by (rule arg_cong, fact inverse_ref[symmetric])
    qed
  qed
qed

end
