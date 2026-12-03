theory RI_Chart_Refresh
  imports RI_Handle_Worlds
begin

text \<open>Refresh compares charts only on dom H. Permutations fix the
public names and declared value variables. Existence below constructs
only swaps of name atoms, so no value or handle atom is moved.\<close>
definition ri_name_only_perm where
  "ri_name_only_perm p \<longleftrightarrow>
    (\<forall>x::ri_vvar. p \<bullet> x = x) \<and> (\<forall>h::ri_handle. p \<bullet> h = h)"

lemma ri_name_only_zero: "ri_name_only_perm 0"
  unfolding ri_name_only_perm_def by (simp add: permute_zero)

lemma ri_name_only_inverse:
  assumes p: "ri_name_only_perm p"
  shows "ri_name_only_perm (-p)"
  using p unfolding ri_name_only_perm_def by (auto intro: ri_boundary_inverse_fixed)

lemma ri_name_only_plus:
  assumes p: "ri_name_only_perm p" and q: "ri_name_only_perm q"
  shows "ri_name_only_perm (q + p)"
  using p q unfolding ri_name_only_perm_def permute_plus by auto

lemma ri_name_only_swap:
  fixes a b :: ri_name
  shows "ri_name_only_perm (atom a \<rightleftharpoons> atom b)"
proof (unfold ri_name_only_perm_def, rule conjI)
  show "\<forall>x::ri_vvar. (atom a \<rightleftharpoons> atom b) \<bullet> x = x"
  proof (rule allI)
    fix x :: ri_vvar
    have f: "atom a \<sharp> x" "atom b \<sharp> x"
      by (simp_all add: fresh_def supp_at_base)
    show "(atom a \<rightleftharpoons> atom b) \<bullet> x = x"
      by (rule swap_fresh_fresh, rule f(1), rule f(2))
  qed
  show "\<forall>h::ri_handle. (atom a \<rightleftharpoons> atom b) \<bullet> h = h"
  proof (rule allI)
    fix h :: ri_handle
    have f: "atom a \<sharp> h" "atom b \<sharp> h"
      by (simp_all add: fresh_def supp_at_base)
    show "(atom a \<rightleftharpoons> atom b) \<bullet> h = h"
      by (rule swap_fresh_fresh, rule f(1), rule f(2))
  qed
qed

definition ri_chart_refresh :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_chart \<Rightarrow> ri_chart \<Rightarrow> perm \<Rightarrow> bool" where
  "ri_chart_refresh G H T c d p \<longleftrightarrow>
    ri_base_fixes p G T \<and> (\<forall>h\<in>dom H. p \<bullet> c h = d h) \<and> ri_name_only_perm p"

lemma ri_chart_refresh_zero:
  "ri_chart_refresh G H T c c 0"
  unfolding ri_chart_refresh_def by (simp add: ri_base_fixes_zero permute_zero ri_name_only_zero)

lemma ri_chart_refresh_inverse:
  assumes r: "ri_chart_refresh G H T c d p"
  shows "ri_chart_refresh G H T d c (-p)"
proof -
  note f = r[unfolded ri_chart_refresh_def, THEN conjunct1]
  note h = r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct1]
  have points: "\<forall>a\<in>dom H. (-p) \<bullet> d a = c a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom H"
    have at: "p \<bullet> c a = d a" by (rule bspec, rule h, rule a)
    show "(-p) \<bullet> d a = c a" unfolding at[symmetric] by (rule permute_minus_cancel)
  qed
  show ?thesis unfolding ri_chart_refresh_def
    by (rule conjI, rule ri_base_fixes_inverse, rule f, rule conjI, rule points,
        rule ri_name_only_inverse, fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
qed

lemma ri_chart_refresh_plus:
  assumes r: "ri_chart_refresh G H T c d p" and s: "ri_chart_refresh G H T d e q"
  shows "ri_chart_refresh G H T c e (q + p)"
proof -
  note p = r[unfolded ri_chart_refresh_def, THEN conjunct1]
  note q = s[unfolded ri_chart_refresh_def, THEN conjunct1]
  note cd = r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct1]
  note de = s[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct1]
  have points: "\<forall>a\<in>dom H. (q + p) \<bullet> c a = e a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom H"
    have l: "p \<bullet> c a = d a" by (rule bspec, rule cd, rule a)
    have rr: "q \<bullet> d a = e a" by (rule bspec, rule de, rule a)
    show "(q + p) \<bullet> c a = e a" by (simp only: permute_plus l rr)
  qed
  show ?thesis unfolding ri_chart_refresh_def
    by (rule conjI, rule ri_base_fixes_plus, rule q, rule p, rule conjI, rule points,
        rule ri_name_only_plus, fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2],
        fact s[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
qed

lemma ri_chart_refresh_ref:
  assumes r: "ri_chart_refresh G H T c d p" and u: "u \<in> ri_refs G H"
  shows "p \<bullet> ri_realize_ref c u = ri_realize_ref d u"
proof (cases u)
  case (RIPublic a)
  have a: "a \<in> dom G" using u unfolding RIPublic ri_refs_def by auto
  note base = r[unfolded ri_chart_refresh_def, THEN conjunct1]
  note names = base[unfolded ri_base_fixes_def, THEN conjunct1]
  show ?thesis unfolding RIPublic ri_realize_ref.simps by (rule bspec, rule names, rule a)
next
  case (RIHandle h)
  have h: "h \<in> dom H" using u unfolding RIHandle ri_refs_def by auto
  note handles = r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct1]
  show ?thesis unfolding RIHandle ri_realize_ref.simps by (rule bspec, rule handles, rule h)
qed

lemma ri_chart_refresh_domain:
  assumes r: "ri_chart_refresh G H T c d p"
  shows "dom (ri_chart_env G H d) = (\<lambda>a. p \<bullet> a) ` dom (ri_chart_env G H c)"
proof -
  have im: "ri_realize_ref d ` ri_refs G H = (\<lambda>a. p \<bullet> a) ` (ri_realize_ref c ` ri_refs G H)"
    unfolding image_image comp_def
  proof (rule image_cong, rule refl)
    fix u assume u: "u \<in> ri_refs G H"
    show "ri_realize_ref d u = p \<bullet> ri_realize_ref c u"
      by (rule sym, rule ri_chart_refresh_ref, rule r, rule u)
  qed
  show ?thesis by (fact im[unfolded ri_chart_ref_image])
qed

lemma ri_chart_refresh_env:
  assumes r: "ri_chart_refresh G H T c d p" and c: "ri_chart_ok G H c" and d: "ri_chart_ok G H d"
  shows "p \<bullet> ri_chart_env G H c = ri_chart_env G H d"
proof (rule ri_boundary_perm_ext[where p=p])
  fix a :: ri_name
  have left: "(p \<bullet> ri_chart_env G H c) (p \<bullet> a) = ri_chart_env G H c a" by (rule ri_ctx_perm_at)
  show "(p \<bullet> ri_chart_env G H c) (p \<bullet> a) = ri_chart_env G H d (p \<bullet> a)"
  proof (cases "a \<in> dom (ri_chart_env G H c)")
    case True
    have im: "a \<in> ri_realize_ref c ` ri_refs G H" by (fact True[unfolded ri_chart_ref_image[symmetric]])
    from im obtain u where u: "u \<in> ri_refs G H" and a: "a = ri_realize_ref c u" by (elim imageE)
    have at_c: "ri_chart_env G H c a = ri_ref_kind G H u"
      unfolding a by (rule ri_chart_ref_at, rule c, rule u)
    have at_d: "ri_chart_env G H d (p \<bullet> a) = ri_ref_kind G H u"
      unfolding a ri_chart_refresh_ref[OF r u] by (rule ri_chart_ref_at, rule d, rule u)
    show ?thesis by (simp only: left at_c at_d)
  next
    case False
    have absent: "p \<bullet> a \<notin> dom (ri_chart_env G H d)"
      unfolding ri_chart_refresh_domain[OF r] ri_boundary_perm_mem
      by (fact False)
    have l: "ri_chart_env G H c a = None" using False by (simp add: dom_def)
    have rr: "ri_chart_env G H d (p \<bullet> a) = None" using absent by (simp add: dom_def)
    show ?thesis by (simp only: left l rr)
  qed
qed

lemma ri_chart_swap_fixes:
  fixes a b :: ri_name
  assumes a: "a \<notin> dom G" and b: "b \<notin> dom G"
  shows "ri_base_fixes (atom a \<rightleftharpoons> atom b) G T"
proof (unfold ri_base_fixes_def, rule conjI)
  show "\<forall>x\<in>dom G. (atom a \<rightleftharpoons> atom b) \<bullet> x = x"
  proof (rule ballI)
    fix x assume x: "x \<in> dom G"
    have ax: "a \<noteq> x" using a x by auto
    have bx: "b \<noteq> x" using b x by auto
    have na: "atom a \<noteq> atom x" using ax by simp
    have nb: "atom b \<noteq> atom x" using bx by simp
    show "(atom a \<rightleftharpoons> atom b) \<bullet> x = x"
      by (rule ri_swap_fix_atom, fact na, fact nb)
  qed
  have only_names: "ri_name_only_perm (atom a \<rightleftharpoons> atom b)"
    by (rule ri_name_only_swap)
  have vars: "\<forall>x::ri_vvar. (atom a \<rightleftharpoons> atom b) \<bullet> x = x"
    by (fact only_names[unfolded ri_name_only_perm_def, THEN conjunct1])
  show "\<forall>x\<in>dom T. (atom a \<rightleftharpoons> atom b) \<bullet> x = x"
  proof (rule ballI)
    fix x :: ri_vvar
    assume "x \<in> dom T"
    show "(atom a \<rightleftharpoons> atom b) \<bullet> x = x"
      by (rule spec[where x=x], fact vars)
  qed
qed

text \<open>Finite extension of the prescribed chart bijection. At the
inductive step swap the current image of the new coordinate with its
prescribed image. Both are outside the public base and the already
aligned images. This also handles intersecting chart ranges.\<close>
lemma ri_chart_align_finite:
  fixes c d :: "'a \<Rightarrow> ri_name"
  assumes fin: "finite A" and ic: "inj_on c A" and idd: "inj_on d A"
    and fc: "c ` A \<inter> dom G = {}" and fd: "d ` A \<inter> dom G = {}"
  shows "\<exists>p. ri_base_fixes p G T \<and> (\<forall>h\<in>A. p \<bullet> c h = d h) \<and> ri_name_only_perm p"
  using fin ic idd fc fd
proof (induction A rule: finite_induct)
  case empty
  show ?case by (rule exI[where x=0]) (simp add: ri_base_fixes_zero ri_name_only_zero)
next
  case (insert h A)
  have ic: "inj_on c A"
  proof (rule inj_onI)
    fix j l :: 'a
    assume j: "j \<in> A" and l: "l \<in> A" and eq: "c j = c l"
    have ji: "j \<in> insert h A" by (rule insertI2, rule j)
    have li: "l \<in> insert h A" by (rule insertI2, rule l)
    show "j = l"
      by (rule inj_onD, rule insert.prems(1), rule eq, rule ji, rule li)
  qed
  have idd: "inj_on d A"
  proof (rule inj_onI)
    fix j l :: 'a
    assume j: "j \<in> A" and l: "l \<in> A" and eq: "d j = d l"
    have ji: "j \<in> insert h A" by (rule insertI2, rule j)
    have li: "l \<in> insert h A" by (rule insertI2, rule l)
    show "j = l"
      by (rule inj_onD, rule insert.prems(2), rule eq, rule ji, rule li)
  qed
  have fc: "c ` A \<inter> dom G = {}" using insert.prems(3) by auto
  have fd: "d ` A \<inter> dom G = {}" using insert.prems(4) by auto
  have ex: "\<exists>p. ri_base_fixes p G T \<and> (\<forall>j\<in>A. p \<bullet> c j = d j) \<and> ri_name_only_perm p"
    by (rule insert.IH, rule ic, rule idd, rule fc, rule fd)
  from ex obtain p where base: "ri_base_fixes p G T" and aligned: "\<forall>j\<in>A. p \<bullet> c j = d j"
    and only_names: "ri_name_only_perm p"
    by (elim exE conjE)
  let ?a = "p \<bullet> c h"
  let ?b = "d h"
  let ?s = "(atom ?a \<rightleftharpoons> atom ?b)"
  have cfr: "c h \<notin> dom G" using insert.prems(3) by auto
  have bfr: "?b \<notin> dom G" using insert.prems(4) by auto
  have afr: "?a \<notin> dom G"
  proof (rule notI)
    assume mem: "?a \<in> dom G"
    have pp: "p \<bullet> ?a = ?a" by (rule bspec, fact base[unfolded ri_base_fixes_def, THEN conjunct1], rule mem)
    have eq: "?a = c h" by (rule ri_boundary_perm_eq[THEN iffD1], rule pp)
    have bad: "c h \<in> dom G" by (fact mem[unfolded eq])
    show False using cfr bad by contradiction
  qed
  have sf: "ri_base_fixes ?s G T" by (rule ri_chart_swap_fixes, fact afr, fact bfr)
  have base': "ri_base_fixes (?s + p) G T" by (rule ri_base_fixes_plus, rule sf, rule base)
  have mapped: "(?s + p) \<bullet> c h = d h"
    unfolding permute_plus by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have all: "\<forall>j\<in>insert h A. (?s + p) \<bullet> c j = d j"
  proof (rule ballI)
    fix j assume j: "j \<in> insert h A"
    show "(?s + p) \<bullet> c j = d j"
    proof (cases "j = h")
      case True show ?thesis unfolding True by (rule mapped)
    next
      case False
      have jA: "j \<in> A" using j False by simp
      have at: "p \<bullet> c j = d j" by (rule bspec, rule aligned, rule jA)
      have cne: "c j \<noteq> c h"
      proof (rule notI)
        assume eq: "c j = c h"
        have "j = h" by (rule inj_onD, rule insert.prems(1), rule eq, rule j, simp)
        with False show False by contradiction
      qed
      have dne: "d j \<noteq> d h"
      proof (rule notI)
        assume eq: "d j = d h"
        have "j = h" by (rule inj_onD, rule insert.prems(2), rule eq, rule j, simp)
        with False show False by contradiction
      qed
      have ane: "d j \<noteq> ?a"
        unfolding at[symmetric] ri_boundary_perm_eq by (fact cne)
      have fresh_a: "atom ?a \<sharp> d j" using ane by (auto simp: fresh_def supp_at_base)
      have fresh_b: "atom ?b \<sharp> d j" using dne by (auto simp: fresh_def supp_at_base)
      have fixed: "?s \<bullet> d j = d j" by (rule swap_fresh_fresh, rule fresh_a, rule fresh_b)
      show ?thesis by (simp only: permute_plus at fixed)
    qed
  qed
  show ?case by (rule exI[where x="?s + p"], rule conjI, rule base', rule conjI, rule all,
        rule ri_name_only_plus, rule only_names, rule ri_name_only_swap)
qed

lemma ri_chart_refresh_exists:
  assumes fh: "finite (dom H)" and c: "ri_chart_ok G H c" and d: "ri_chart_ok G H d"
  shows "\<exists>p. ri_chart_refresh G H T c d p"
  unfolding ri_chart_refresh_def
  by (rule ri_chart_align_finite, rule fh,
      fact c[unfolded ri_chart_ok_def, THEN conjunct1], fact d[unfolded ri_chart_ok_def, THEN conjunct1],
      fact c[unfolded ri_chart_ok_def, THEN conjunct2], fact d[unfolded ri_chart_ok_def, THEN conjunct2])

end
