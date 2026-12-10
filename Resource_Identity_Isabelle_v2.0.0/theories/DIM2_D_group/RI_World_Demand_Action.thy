theory RI_World_Demand_Action
  imports RI_Handle_Restriction
begin

section \<open>World Isomorphism\<close>

(* Source theory: RI_World_Isomorphism (v1.1.0). Original body follows. *)

text \<open>FV157 World-Isomorphism: declaration preserving bijections of
public and handle coordinates, with the value context unchanged. Total HOL
maps are compared only on the declared domains. No permutation of handles
or value variables is required to realize an isomorphism on processes.\<close>

definition ri_world_iso :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow> bool" where
  "ri_world_iso G H J L f g \<longleftrightarrow>
    bij_betw f (dom G) (dom J) \<and> bij_betw g (dom H) (dom L) \<and>
    (\<forall>a\<in>dom G. J (f a) = G a) \<and> (\<forall>h\<in>dom H. L (g h) = H h)"

fun ri_iso_ref :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow> ri_reference \<Rightarrow> ri_reference" where
  "ri_iso_ref f g (RIPublic a) = RIPublic (f a)"
| "ri_iso_ref f g (RIHandle h) = RIHandle (g h)"

lemma ri_world_iso_parts:
  assumes i: "ri_world_iso G H J L f g"
  shows "bij_betw f (dom G) (dom J)" "bij_betw g (dom H) (dom L)"
    "\<forall>a\<in>dom G. J (f a) = G a" "\<forall>h\<in>dom H. L (g h) = H h"
proof -
  note fields = i[unfolded ri_world_iso_def]
  show "bij_betw f (dom G) (dom J)" by (fact fields[THEN conjunct1])
  show "bij_betw g (dom H) (dom L)" by (fact fields[THEN conjunct2, THEN conjunct1])
  show "\<forall>a\<in>dom G. J (f a) = G a" by (fact fields[THEN conjunct2, THEN conjunct2, THEN conjunct1])
  show "\<forall>h\<in>dom H. L (g h) = H h" by (fact fields[THEN conjunct2, THEN conjunct2, THEN conjunct2])
qed

lemma ri_world_iso_id: "ri_world_iso G H G H id id"
  unfolding ri_world_iso_def bij_betw_def inj_on_def by simp

lemma ri_iso_ref_id: "ri_iso_ref id id u = u"
  by (cases u) simp_all

lemma ri_iso_ref_comp:
  "ri_iso_ref f' g' (ri_iso_ref f g u) = ri_iso_ref (f' \<circ> f) (g' \<circ> g) u"
  by (cases u) (simp_all add: comp_def)

lemma ri_iso_ref_image:
  assumes i: "ri_world_iso G H J L f g"
  shows "ri_iso_ref f g ` ri_refs G H = ri_refs J L"
proof -
  have f: "f ` dom G = dom J" by (fact ri_world_iso_parts(1)[OF i, unfolded bij_betw_def, THEN conjunct2])
  have g: "g ` dom H = dom L" by (fact ri_world_iso_parts(2)[OF i, unfolded bij_betw_def, THEN conjunct2])
  have a: "ri_iso_ref f g ` (RIPublic ` dom G) = RIPublic ` (f ` dom G)"
    unfolding image_image comp_def
  proof (rule image_cong, rule refl)
    fix a assume "a \<in> dom G"
    show "ri_iso_ref f g (RIPublic a) = RIPublic (f a)" by (rule ri_iso_ref.simps(1))
  qed
  have b: "ri_iso_ref f g ` (RIHandle ` dom H) = RIHandle ` (g ` dom H)"
    unfolding image_image comp_def
  proof (rule image_cong, rule refl)
    fix h assume "h \<in> dom H"
    show "ri_iso_ref f g (RIHandle h) = RIHandle (g h)" by (rule ri_iso_ref.simps(2))
  qed
  show ?thesis unfolding ri_refs_def by (simp only: image_Un a b f g)
qed

lemma ri_iso_ref_mem:
  assumes i: "ri_world_iso G H J L f g" and u: "u \<in> ri_refs G H"
  shows "ri_iso_ref f g u \<in> ri_refs J L"
proof -
  have m: "ri_iso_ref f g u \<in> ri_iso_ref f g ` ri_refs G H" by (rule imageI, fact u)
  show ?thesis by (fact m[unfolded ri_iso_ref_image[OF i]])
qed

lemma ri_iso_ref_inj:
  assumes i: "ri_world_iso G H J L f g"
  shows "inj_on (ri_iso_ref f g) (ri_refs G H)"
proof (rule inj_onI)
  fix u v assume u: "u \<in> ri_refs G H" and v: "v \<in> ri_refs G H"
    and eq: "ri_iso_ref f g u = ri_iso_ref f g v"
  have f: "inj_on f (dom G)" by (fact ri_world_iso_parts(1)[OF i, unfolded bij_betw_def, THEN conjunct1])
  have g: "inj_on g (dom H)" by (fact ri_world_iso_parts(2)[OF i, unfolded bij_betw_def, THEN conjunct1])
  show "u = v" using u v eq f g unfolding ri_refs_def
    by (cases u; cases v) (auto dest: inj_onD)
qed

lemma ri_iso_ref_bij:
  assumes i: "ri_world_iso G H J L f g"
  shows "bij_betw (ri_iso_ref f g) (ri_refs G H) (ri_refs J L)"
  unfolding bij_betw_def by (rule conjI, rule ri_iso_ref_inj, fact i, rule ri_iso_ref_image, fact i)

lemma ri_iso_ref_kind:
  assumes i: "ri_world_iso G H J L f g" and u: "u \<in> ri_refs G H"
  shows "ri_ref_kind J L (ri_iso_ref f g u) = ri_ref_kind G H u"
proof (cases u)
  case (RIPublic a)
  have a: "a \<in> dom G" using u unfolding RIPublic ri_refs_def by auto
  note preserves = ri_world_iso_parts(3)[OF i]
  show ?thesis unfolding RIPublic ri_iso_ref.simps ri_ref_kind.simps
    by (rule bspec, fact preserves, fact a)
next
  case (RIHandle h)
  have h: "h \<in> dom H" using u unfolding RIHandle ri_refs_def by auto
  note preserves = ri_world_iso_parts(4)[OF i]
  show ?thesis unfolding RIHandle ri_iso_ref.simps ri_ref_kind.simps
    by (rule bspec, fact preserves, fact h)
qed

lemma ri_world_iso_world:
  assumes i: "ri_world_iso G H J L f g" and w: "ri_world_wf G H T"
  shows "ri_world_wf J L T"
proof -
  have f: "f ` dom G = dom J" by (fact ri_world_iso_parts(1)[OF i, unfolded bij_betw_def, THEN conjunct2])
  have g: "g ` dom H = dom L" by (fact ri_world_iso_parts(2)[OF i, unfolded bij_betw_def, THEN conjunct2])
  have fj: "finite (f ` dom G)" by (rule finite_imageI, rule ri_world_finite_parts(1), fact w)
  have fl: "finite (g ` dom H)" by (rule finite_imageI, rule ri_world_finite_parts(2), fact w)
  show ?thesis unfolding ri_world_wf_def
    by (rule conjI, fact fj[unfolded f], rule conjI, fact fl[unfolded g], rule ri_world_finite_parts(3), fact w)
qed

lemma ri_world_iso_comp:
  assumes i: "ri_world_iso G H J L f g" and j: "ri_world_iso J L B C f' g'"
  shows "ri_world_iso G H B C (f' \<circ> f) (g' \<circ> g)"
proof -
  have fb: "bij_betw (f' \<circ> f) (dom G) (dom B)"
    by (rule bij_betw_trans, rule ri_world_iso_parts(1), fact i, rule ri_world_iso_parts(1), fact j)
  have gb: "bij_betw (g' \<circ> g) (dom H) (dom C)"
    by (rule bij_betw_trans, rule ri_world_iso_parts(2), fact i, rule ri_world_iso_parts(2), fact j)
  have f: "f ` dom G = dom J" by (fact ri_world_iso_parts(1)[OF i, unfolded bij_betw_def, THEN conjunct2])
  have g: "g ` dom H = dom L" by (fact ri_world_iso_parts(2)[OF i, unfolded bij_betw_def, THEN conjunct2])
  have n: "\<forall>a\<in>dom G. B ((f' \<circ> f) a) = G a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom G"
    have m: "f a \<in> f ` dom G" by (rule imageI, fact a)
    have at: "B (f' (f a)) = J (f a)" by (rule bspec, rule ri_world_iso_parts(3), fact j, fact m[unfolded f])
    have old: "J (f a) = G a" by (rule bspec, rule ri_world_iso_parts(3), fact i, fact a)
    show "B ((f' \<circ> f) a) = G a" unfolding comp_apply by (rule trans, fact at, fact old)
  qed
  have h: "\<forall>a\<in>dom H. C ((g' \<circ> g) a) = H a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom H"
    have m: "g a \<in> g ` dom H" by (rule imageI, fact a)
    have at: "C (g' (g a)) = L (g a)" by (rule bspec, rule ri_world_iso_parts(4), fact j, fact m[unfolded g])
    have old: "L (g a) = H a" by (rule bspec, rule ri_world_iso_parts(4), fact i, fact a)
    show "C ((g' \<circ> g) a) = H a" unfolding comp_apply by (rule trans, fact at, fact old)
  qed
  show ?thesis unfolding ri_world_iso_def by (rule conjI, fact fb, rule conjI, fact gb, rule conjI, fact n, fact h)
qed


lemma ri_iso_inverse_declaration:
  assumes b: "bij_betw f (dom A) (dom B)"
    and dec: "\<forall>a\<in>dom A. B (f a) = A a"
  shows "\<forall>b\<in>dom B. A (inv_into (dom A) f b) = B b"
proof (rule ballI)
  fix b assume bmem: "b \<in> dom B"
  have image: "f ` dom A = dom B" by (fact b[unfolded bij_betw_def, THEN conjunct2])
  have inj: "inj_on f (dom A)" by (fact b[unfolded bij_betw_def, THEN conjunct1])
  have mem: "b \<in> f ` dom A" by (fact bmem[unfolded image[symmetric]])
  from mem obtain a where a: "a \<in> dom A" and at: "b = f a" by (elim imageE)
  have inv: "inv_into (dom A) f (f a) = a" by (rule inv_into_f_f, fact inj, fact a)
  have k: "B (f a) = A a" by (rule bspec, fact dec, fact a)
  show "A (inv_into (dom A) f b) = B b" unfolding at inv by (rule sym, fact k)
qed

lemma ri_world_iso_inverse:
  assumes i: "ri_world_iso G H J L f g"
  shows "ri_world_iso J L G H (inv_into (dom G) f) (inv_into (dom H) g)"
  unfolding ri_world_iso_def
  by (rule conjI, rule bij_betw_inv_into, fact ri_world_iso_parts(1)[OF i],
      rule conjI, rule bij_betw_inv_into, fact ri_world_iso_parts(2)[OF i],
      rule conjI, rule ri_iso_inverse_declaration, fact ri_world_iso_parts(1)[OF i], fact ri_world_iso_parts(3)[OF i],
      rule ri_iso_inverse_declaration, fact ri_world_iso_parts(2)[OF i], fact ri_world_iso_parts(4)[OF i])

lemma ri_iso_ref_inverse:
  assumes i: "ri_world_iso G H J L f g" and u: "u \<in> ri_refs G H"
  shows "ri_iso_ref (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_ref f g u) = u"
proof (cases u)
  case (RIPublic a)
  have a: "a \<in> dom G" using u unfolding RIPublic ri_refs_def by auto
  have inj: "inj_on f (dom G)" by (fact ri_world_iso_parts(1)[OF i, unfolded bij_betw_def, THEN conjunct1])
  have inv: "inv_into (dom G) f (f a) = a" by (rule inv_into_f_f, fact inj, fact a)
  show ?thesis unfolding RIPublic ri_iso_ref.simps inv by (rule refl)
next
  case (RIHandle h)
  have h: "h \<in> dom H" using u unfolding RIHandle ri_refs_def by auto
  have inj: "inj_on g (dom H)" by (fact ri_world_iso_parts(2)[OF i, unfolded bij_betw_def, THEN conjunct1])
  have inv: "inv_into (dom H) g (g h) = h" by (rule inv_into_f_f, fact inj, fact h)
  show ?thesis unfolding RIHandle ri_iso_ref.simps inv by (rule refl)
qed


section \<open>World Realization\<close>

(* Source theory: RI_World_Realization (v1.1.0). Original body follows. *)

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


section \<open>World Configuration Action\<close>

(* Source theory: RI_World_Configuration_Action (v1.1.0). Original body follows. *)

lemma ri_iso_config_rep:
  assumes i: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p"
  shows "ri_config_rep J L T d (p \<bullet> P)"
proof -
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d"
    by (rule ri_iso_realizes_env, fact i, fact p, rule ri_config_rep_chart, fact cp, fact d)
  have vals: "p \<bullet> T = T" by (rule ri_name_only_values, rule ri_iso_realizes_only, fact p)
  have wf: "ri_proc_wf (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P)"
    by (rule ri_proc_wf_perm_forward, rule ri_config_rep_proc, fact cp)
  show ?thesis unfolding ri_config_rep_def
    by (rule conjI, rule ri_world_iso_world, fact i, rule ri_config_rep_world, fact cp,
        rule conjI, fact d, fact wf[unfolded env vals])
qed

lemma ri_chart_refresh_from_refs:
  assumes names_only: "ri_name_only_perm p"
    and at: "\<And>u. u \<in> ri_refs G H \<Longrightarrow> p \<bullet> ri_realize_ref c u = ri_realize_ref d u"
  shows "ri_chart_refresh G H T c d p"
proof -
  have names: "\<forall>a\<in>dom G. p \<bullet> a = a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom G"
    have m: "RIPublic a \<in> ri_refs G H" unfolding ri_refs_def by (rule UnI1, rule imageI, fact a)
    have eq: "p \<bullet> ri_realize_ref c (RIPublic a) = ri_realize_ref d (RIPublic a)" by (rule at, fact m)
    show "p \<bullet> a = a" by (fact eq[unfolded ri_realize_ref.simps])
  qed
  have vars: "\<forall>x\<in>dom T. p \<bullet> x = x"
  proof (rule ballI)
    fix x assume "x \<in> dom T"
    show "p \<bullet> x = x" by (rule spec[where x=x], fact names_only[unfolded ri_name_only_perm_def, THEN conjunct1])
  qed
  have handles: "\<forall>h\<in>dom H. p \<bullet> c h = d h"
  proof (rule ballI)
    fix h assume h: "h \<in> dom H"
    have m: "RIHandle h \<in> ri_refs G H" unfolding ri_refs_def by (rule UnI2, rule imageI, fact h)
    have eq: "p \<bullet> ri_realize_ref c (RIHandle h) = ri_realize_ref d (RIHandle h)" by (rule at, fact m)
    show "p \<bullet> c h = d h" by (fact eq[unfolded ri_realize_ref.simps])
  qed
  show ?thesis unfolding ri_chart_refresh_def ri_base_fixes_def
    by (rule conjI, rule conjI, fact names, fact vars, rule conjI, fact handles, fact names_only)
qed

text \<open>Independence of the source representative, target chart, and
both realizing permutations in one square. Conjugate the original
refresh by the two chosen realizing permutations.\<close>
lemma ri_iso_config_orbit:
  assumes i: "ri_world_iso G H J L f g" and orb: "ri_config_orbit G H T c P e Q"
    and d: "ri_chart_ok J L d" and b: "ri_chart_ok J L b"
    and p: "ri_iso_realizes G H f g c d p" and q: "ri_iso_realizes G H f g e b q"
  shows "ri_config_orbit J L T d (p \<bullet> P) b (q \<bullet> Q)"
proof -
  from orb obtain s where cp: "ri_config_rep G H T c P" and eq: "ri_config_rep G H T e Q"
    and s: "ri_chart_refresh G H T c e s" and sc: "ri_sc (ri_chart_env G H e) T (s \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have op: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact p)
  have oq: "ri_name_only_perm q" by (rule ri_iso_realizes_only, fact q)
  have os: "ri_name_only_perm s" by (fact s[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  let ?t = "q + (s + (-p))"
  have names_only: "ri_name_only_perm ?t"
    by (rule ri_name_only_plus, rule ri_name_only_plus, rule ri_name_only_inverse, fact op, fact os, fact oq)
  have refresh: "ri_chart_refresh J L T d b ?t"
  proof (rule ri_chart_refresh_from_refs, fact names_only)
    fix v assume v: "v \<in> ri_refs J L"
    have m: "v \<in> ri_iso_ref f g ` ri_refs G H" by (fact v[unfolded ri_iso_ref_image[OF i, symmetric]])
    from m obtain u where u: "u \<in> ri_refs G H" and v: "v = ri_iso_ref f g u" by (elim imageE)
    have a: "p \<bullet> ri_realize_ref c u = ri_realize_ref d v" unfolding v by (rule ri_iso_realizes_at, fact p, fact u)
    have inv: "(-p) \<bullet> ri_realize_ref d v = ri_realize_ref c u" unfolding a[symmetric] by (rule permute_minus_cancel)
    have mid: "s \<bullet> ri_realize_ref c u = ri_realize_ref e u" by (rule ri_chart_refresh_ref, fact s, fact u)
    have endp: "q \<bullet> ri_realize_ref e u = ri_realize_ref b v" unfolding v by (rule ri_iso_realizes_at, fact q, fact u)
    show "?t \<bullet> ri_realize_ref d v = ri_realize_ref b v" by (simp only: permute_plus inv mid endp)
  qed
  have env: "q \<bullet> ri_chart_env G H e = ri_chart_env J L b"
    by (rule ri_iso_realizes_env, fact i, fact q, rule ri_config_rep_chart, fact eq, fact b)
  have vals: "q \<bullet> T = T" by (rule ri_name_only_values, fact oq)
  have moved: "ri_sc (q \<bullet> ri_chart_env G H e) (q \<bullet> T) (q \<bullet> (s \<bullet> P)) (q \<bullet> Q)"
    by (rule ri_sc_perm_forward, fact sc)
  have final_sc: "ri_sc (ri_chart_env J L b) T (?t \<bullet> (p \<bullet> P)) (q \<bullet> Q)"
    unfolding permute_plus permute_minus_cancel by (fact moved[unfolded env vals])
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule ri_iso_config_rep, fact i, fact cp, fact d, fact p,
        rule conjI, rule ri_iso_config_rep, fact i, fact eq, fact b, fact q,
        rule exI[where x="?t"], rule conjI, fact refresh, fact final_sc)
qed

definition ri_world_action :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow>
    'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_world_action G H T J L f g X Y \<longleftrightarrow> ri_world_iso G H J L f g \<and>
    (\<exists>c P d p. ri_config_rep G H T c P \<and> ri_chart_ok J L d \<and> ri_iso_realizes G H f g c d p \<and>
      X = ri_config_class G H T c P \<and> Y = ri_config_class J L T d (p \<bullet> P))"

lemma ri_world_action_intro:
  assumes i: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p"
  shows "ri_world_action G H T J L f g (ri_config_class G H T c P) (ri_config_class J L T d (p \<bullet> P))"
  unfolding ri_world_action_def
  by (rule conjI, fact i, rule exI[where x=c], rule exI[where x=P], rule exI[where x=d], rule exI[where x=p],
      rule conjI, fact cp, rule conjI, fact d, rule conjI, fact p, rule conjI, rule refl, rule refl)

lemma ri_world_action_total:
  assumes i: "ri_world_iso G H J L f g" and x: "X \<in> ri_config_carrier G H T"
  shows "\<exists>Y. ri_world_action G H T J L f g X Y"
proof -
  have ex: "\<exists>c P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P"
    using x unfolding ri_config_carrier_def by simp
  from ex obtain c P where cp: "ri_config_rep G H T c P" and X: "X = ri_config_class G H T c P" by (elim exE conjE)
  have w: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have j: "ri_world_wf J L T" by (rule ri_world_iso_world, fact i, fact w)
  have charts: "\<exists>d. ri_chart_ok J L d" by (rule ri_chart_exists, rule ri_world_finite_parts(1), fact j, rule ri_world_finite_parts(2), fact j)
  from charts obtain d where d: "ri_chart_ok J L d" by (elim exE)
  have perms: "\<exists>p. ri_iso_realizes G H f g c d p"
    by (rule ri_iso_realizes_exists, fact i, fact w, rule ri_config_rep_chart, fact cp, fact d)
  from perms obtain p where p: "ri_iso_realizes G H f g c d p" by (elim exE)
  show ?thesis unfolding X
    by (rule exI[where x="ri_config_class J L T d (p \<bullet> P)"], rule ri_world_action_intro, fact i, fact cp, fact d, fact p)
qed

lemma ri_world_action_unique:
  assumes y: "ri_world_action G H T J L f g X Y" and z: "ri_world_action G H T J L f g X Z"
  shows "Y = Z"
proof -
  from y obtain c P d p where i: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p"
    and X: "X = ri_config_class G H T c P" and Y: "Y = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  from z obtain e Q b q where eq: "ri_config_rep G H T e Q"
    and b: "ri_chart_ok J L b" and q: "ri_iso_realizes G H f g e b q"
    and X': "X = ri_config_class G H T e Q" and Z: "Z = ri_config_class J L T b (q \<bullet> Q)"
    unfolding ri_world_action_def by (elim conjE exE)
  have same: "ri_config_class G H T c P = ri_config_class G H T e Q" by (rule trans, fact X[symmetric], fact X')
  have orb: "ri_config_orbit G H T c P e Q" by (rule ri_config_class_eq[THEN iffD1], fact cp, fact eq, fact same)
  have moved: "ri_config_orbit J L T d (p \<bullet> P) b (q \<bullet> Q)"
    by (rule ri_iso_config_orbit, fact i, fact orb, fact d, fact b, fact p, fact q)
  have out: "ri_config_class J L T d (p \<bullet> P) = ri_config_class J L T b (q \<bullet> Q)"
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), fact moved, rule ri_config_orbit_rep(2), fact moved, fact moved)
  show ?thesis by (rule trans, fact Y, rule trans, fact out, fact Z[symmetric])
qed

lemma ri_world_action_target:
  assumes y: "ri_world_action G H T J L f g X Y"
  shows "Y \<in> ri_config_carrier J L T"
proof -
  from y obtain c P d p where i: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p" and Y: "Y = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  show ?thesis unfolding Y by (rule ri_config_class_member, rule ri_iso_config_rep, fact i, fact cp, fact d, fact p)
qed

lemma ri_world_action_exists_unique:
  assumes i: "ri_world_iso G H J L f g" and x: "X \<in> ri_config_carrier G H T"
  shows "\<exists>!Y. ri_world_action G H T J L f g X Y"
proof -
  have ex: "\<exists>Y. ri_world_action G H T J L f g X Y" by (rule ri_world_action_total, fact i, fact x)
  from ex obtain Y where y: "ri_world_action G H T J L f g X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y], fact y)
    fix Z assume z: "ri_world_action G H T J L f g X Z"
    show "Z = Y" by (rule ri_world_action_unique, fact z, fact y)
  qed
qed


lemma ri_world_action_id:
  assumes x: "X \<in> ri_config_carrier G H T"
  shows "ri_world_action G H T G H id id X X"
proof -
  have ex: "\<exists>c P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P"
    using x unfolding ri_config_carrier_def by simp
  from ex obtain c P where cp: "ri_config_rep G H T c P" and X: "X = ri_config_class G H T c P" by (elim exE conjE)
  have r: "ri_iso_realizes G H id id c c 0"
  proof (unfold ri_iso_realizes_def, rule conjI)
    show "ri_name_only_perm 0" by (rule ri_name_only_zero)
    show "\<forall>u\<in>ri_refs G H. 0 \<bullet> ri_realize_ref c u = ri_realize_ref c (ri_iso_ref id id u)"
      by (rule ballI, simp only: permute_zero ri_iso_ref_id)
  qed
  have a: "ri_world_action G H T G H id id (ri_config_class G H T c P) (ri_config_class G H T c (0 \<bullet> P))"
    by (rule ri_world_action_intro, rule ri_world_iso_id, fact cp, rule ri_config_rep_chart, fact cp, fact r)
  show ?thesis unfolding X by (fact a[unfolded permute_zero])
qed

lemma ri_world_action_comp:
  assumes y: "ri_world_action G H T J L f g X Y"
    and z: "ri_world_action J L T B C f' g' Y Z"
  shows "ri_world_action G H T B C (f' \<circ> f) (g' \<circ> g) X Z"
proof -
  from y obtain c P d p where i: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p"
    and X: "X = ri_config_class G H T c P" and Y: "Y = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  from z obtain e Q b q where j: "ri_world_iso J L B C f' g'" and eq: "ri_config_rep J L T e Q"
    and b: "ri_chart_ok B C b" and q: "ri_iso_realizes J L f' g' e b q"
    and Z: "Z = ri_config_class B C T b (q \<bullet> Q)"
    unfolding ri_world_action_def by (elim conjE exE)
  have dp: "ri_config_rep J L T d (p \<bullet> P)" by (rule ri_iso_config_rep, fact i, fact cp, fact d, fact p)
  have w: "ri_world_wf J L T" by (rule ri_config_rep_world, fact dp)
  have perms: "\<exists>r. ri_iso_realizes J L f' g' d b r"
    by (rule ri_iso_realizes_exists, fact j, fact w, fact d, fact b)
  from perms obtain r where r: "ri_iso_realizes J L f' g' d b r" by (elim exE)
  have z': "ri_world_action J L T B C f' g' Y (ri_config_class B C T b (r \<bullet> (p \<bullet> P)))"
    unfolding Y by (rule ri_world_action_intro, fact j, fact dp, fact b, fact r)
  have zz: "ri_config_class B C T b (r \<bullet> (p \<bullet> P)) = Z"
    by (rule ri_world_action_unique, fact z', fact z)
  have ij: "ri_world_iso G H B C (f' \<circ> f) (g' \<circ> g)" by (rule ri_world_iso_comp, fact i, fact j)
  have pr: "ri_iso_realizes G H (f' \<circ> f) (g' \<circ> g) c b (r+p)"
    by (rule ri_iso_realizes_comp, fact i, fact p, fact r)
  have result: "ri_world_action G H T B C (f' \<circ> f) (g' \<circ> g) X (ri_config_class B C T b ((r+p) \<bullet> P))"
    unfolding X by (rule ri_world_action_intro, fact ij, fact cp, fact b, fact pr)
  show ?thesis by (fact result[unfolded permute_plus zz])
qed


lemma ri_world_action_inverse:
  assumes y: "ri_world_action G H T J L f g X Y"
  shows "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Y X"
proof -
  from y obtain c P d p where i: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p"
    and X: "X = ri_config_class G H T c P" and Y: "Y = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have dp: "ri_config_rep J L T d (p \<bullet> P)" by (rule ri_iso_config_rep, fact i, fact cp, fact d, fact p)
  have inverse_iso: "ri_world_iso J L G H (inv_into (dom G) f) (inv_into (dom H) g)" by (rule ri_world_iso_inverse, fact i)
  have r: "ri_iso_realizes J L (inv_into (dom G) f) (inv_into (dom H) g) d c (-p)"
    by (rule ri_iso_realizes_inverse, fact i, fact p)
  have a: "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g)
    (ri_config_class J L T d (p \<bullet> P)) (ri_config_class G H T c ((-p) \<bullet> (p \<bullet> P)))"
    by (rule ri_world_action_intro, fact inverse_iso, fact dp, rule ri_config_rep_chart, fact cp, fact r)
  show ?thesis unfolding X Y by (fact a[unfolded permute_minus_cancel])
qed

lemma ri_world_action_injective:
  assumes a: "ri_world_action G H T J L f g X Z" and b: "ri_world_action G H T J L f g Y Z"
  shows "X = Y"
proof -
  have x: "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Z X"
    by (rule ri_world_action_inverse, fact a)
  have y: "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Z Y"
    by (rule ri_world_action_inverse, fact b)
  show ?thesis by (rule ri_world_action_unique, fact x, fact y)
qed

lemma ri_world_action_surjective:
  assumes i: "ri_world_iso G H J L f g" and y: "Y \<in> ri_config_carrier J L T"
  shows "\<exists>X. ri_world_action G H T J L f g X Y"
proof -
  have inverse_iso: "ri_world_iso J L G H (inv_into (dom G) f) (inv_into (dom H) g)" by (rule ri_world_iso_inverse, fact i)
  have ex: "\<exists>X. ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Y X"
    by (rule ri_world_action_total, fact inverse_iso, fact y)
  from ex obtain X where x: "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Y X" by (elim exE)
  have mem: "X \<in> ri_config_carrier G H T" by (rule ri_world_action_target, fact x)
  have exz: "\<exists>Z. ri_world_action G H T J L f g X Z" by (rule ri_world_action_total, fact i, fact mem)
  from exz obtain Z where z: "ri_world_action G H T J L f g X Z" by (elim exE)
  have zback: "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Z X"
    by (rule ri_world_action_inverse, fact z)
  have eq: "Z = Y" by (rule ri_world_action_injective, fact zback, fact x)
  show ?thesis by (rule exI[where x=X], fact z[unfolded eq])
qed


section \<open>World Demand Action\<close>

(* Source theory: RI_World_Demand_Action (v1.1.0). Original body follows. *)

text \<open>World transport changes subjects, not the value-variable
indices of a semantic demand. In particular it does not perform demand
alpha-conversion. The target value context is literally unchanged.\<close>
definition ri_iso_demand :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow>
    (ri_handle \<Rightarrow> ri_handle) \<Rightarrow> ri_sem_demand \<Rightarrow> ri_sem_demand" where
  "ri_iso_demand f g delta z = map_option (ri_iso_ref f g) (delta z)"

lemma ri_iso_demand_dom:
  "dom (ri_iso_demand f g delta) = dom delta"
  unfolding ri_iso_demand_def dom_def by (auto split: option.splits)

lemma ri_iso_demand_id:
  "ri_iso_demand id id delta = delta"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_iso_demand id id delta z = delta z"
    unfolding ri_iso_demand_def by (cases "delta z") (simp_all add: ri_iso_ref_id)
qed

lemma ri_iso_demand_ok:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_sem_demand_ok G H T delta"
  shows "ri_sem_demand_ok J L T (ri_iso_demand f g delta)"
proof -
  note fin = ok[unfolded ri_sem_demand_ok_def, THEN conjunct1]
  note dis = ok[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct1]
  note ne = ok[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  have typed: "\<forall>z v. ri_iso_demand f g delta z = Some v \<longrightarrow>
      (\<exists>D. ri_ref_kind J L v = Some (RIValueKind D))"
  proof (intro allI impI)
    fix z v assume at: "ri_iso_demand f g delta z = Some v"
    obtain u where orig: "delta z = Some u" and eq: "v = ri_iso_ref f g u"
      using at unfolding ri_iso_demand_def by (cases "delta z") auto
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact orig)
    have ex: "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)"
      by (rule ri_sem_demand_decl, fact ok, fact orig)
    from ex obtain D where decl: "ri_ref_kind G H u = Some (RIValueKind D)" by (elim exE)
    have kind: "ri_ref_kind J L (ri_iso_ref f g u) = ri_ref_kind G H u"
      by (rule ri_iso_ref_kind, fact iso, fact mem)
    show "\<exists>D. ri_ref_kind J L v = Some (RIValueKind D)"
      unfolding eq kind by (rule exI[where x=D], fact decl)
  qed
  show ?thesis unfolding ri_sem_demand_ok_def ri_iso_demand_dom
    by (rule conjI, fact fin, rule conjI, fact dis, rule conjI, fact ne, fact typed)
qed

lemma ri_iso_demand_target:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_sem_demand_ok G H T delta"
  shows "ri_sem_demand_target J L T (ri_iso_demand f g delta) = ri_sem_demand_target G H T delta"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_sem_demand_target J L T (ri_iso_demand f g delta) z = ri_sem_demand_target G H T delta z"
  proof (cases "delta z")
    case None
    show ?thesis unfolding ri_sem_demand_target_def ri_iso_demand_def None by simp
  next
    case (Some u)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact Some)
    have kind: "ri_ref_kind J L (ri_iso_ref f g u) = ri_ref_kind G H u"
      by (rule ri_iso_ref_kind, fact iso, fact mem)
    show ?thesis unfolding ri_sem_demand_target_def ri_iso_demand_def Some
      by (simp add: ri_ref_dimension_def kind)
  qed
qed

lemma ri_iso_demand_inverse:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_sem_demand_ok G H T delta"
  shows "ri_iso_demand (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_demand f g delta) = delta"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_iso_demand (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_demand f g delta) z = delta z"
  proof (cases "delta z")
    case None
    show ?thesis unfolding ri_iso_demand_def None by simp
  next
    case (Some u)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact Some)
    have inv: "ri_iso_ref (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_ref f g u) = u"
      by (rule ri_iso_ref_inverse, fact iso, fact mem)
    show ?thesis unfolding ri_iso_demand_def Some by (simp add: inv)
  qed
qed

lemma ri_name_only_var:
  fixes z :: ri_vvar
  assumes names: "ri_name_only_perm p"
  shows "p \<bullet> z = z"
  by (rule spec[where x=z], fact names[unfolded ri_name_only_perm_def, THEN conjunct1])

lemma ri_name_only_expr:
  fixes v :: ri_value_expression
  assumes names: "ri_name_only_perm p"
  shows "p \<bullet> v = v"
proof -
  have value_fun: "(\<lambda>z::ri_vvar. p \<bullet> z) = id"
  proof (rule ext)
    fix z :: ri_vvar
    show "p \<bullet> z = id z" unfolding id_apply by (rule ri_name_only_var, fact names)
  qed
  show ?thesis unfolding ri_value_perm_reindex value_fun by (rule ri_reindex_id)
qed

lemma ri_iso_realize_demand:
  assumes r: "ri_iso_realizes G H f g c d p" and ok: "ri_sem_demand_ok G H T delta"
  shows "ri_demand_move p (ri_realize_demand c delta) = ri_realize_demand d (ri_iso_demand f g delta)"
proof (rule ext)
  fix z :: ri_vvar
  have fixed: "p \<bullet> z = z" by (rule ri_name_only_var, rule ri_iso_realizes_only, fact r)
  have raw: "ri_demand_move p (ri_realize_demand c delta) (p \<bullet> z) =
    map_option (\<lambda>a. p \<bullet> a) (ri_realize_demand c delta z)" by (rule ri_demand_move_at)
  have point: "ri_demand_move p (ri_realize_demand c delta) z =
    map_option (\<lambda>a. p \<bullet> a) (ri_realize_demand c delta z)" by (fact raw[unfolded fixed])
  show "ri_demand_move p (ri_realize_demand c delta) z = ri_realize_demand d (ri_iso_demand f g delta) z"
  proof (cases "delta z")
    case None
    show ?thesis unfolding point ri_realize_demand_def ri_iso_demand_def None by simp
  next
    case (Some u)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact Some)
    have eq: "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u)"
      by (rule ri_iso_realizes_at, fact r, fact mem)
    show ?thesis unfolding point ri_realize_demand_def ri_iso_demand_def Some
      by (simp add: eq)
  qed
qed

end
