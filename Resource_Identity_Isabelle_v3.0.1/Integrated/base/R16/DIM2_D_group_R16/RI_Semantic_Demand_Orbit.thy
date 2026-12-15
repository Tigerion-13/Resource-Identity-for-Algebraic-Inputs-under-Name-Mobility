theory RI_Semantic_Demand_Orbit
  imports RI_Handle_Worlds
begin

section \<open>Chart Refresh\<close>

(* Source theory: RI_Chart_Refresh (v1.1.0). Original body follows. *)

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


section \<open>Configuration Orbits\<close>

(* Source theory: RI_Configuration_Orbits (v1.1.0). Original body follows. *)

text \<open>FV157 Configuration-Orbit. The equivalence is on well-typed
representatives, not on all HOL pairs. Quotient classes are represented
by sets of equivalent well-formed pairs (with the world as a parameter).
No canonical chart is selected.\<close>
definition ri_config_rep where
  "ri_config_rep G H T c P \<longleftrightarrow>
    ri_world_wf G H T \<and> ri_chart_ok G H c \<and> ri_proc_wf (ri_chart_env G H c) T P"

definition ri_config_orbit where
  "ri_config_orbit G H T c P d Q \<longleftrightarrow>
    ri_config_rep G H T c P \<and> ri_config_rep G H T d Q \<and>
    (\<exists>p. ri_chart_refresh G H T c d p \<and> ri_sc (ri_chart_env G H d) T (p \<bullet> P) Q)"

lemma ri_config_rep_chart:
  "ri_config_rep G H T c P \<Longrightarrow> ri_chart_ok G H c"
  unfolding ri_config_rep_def by (rule conjunct2[THEN conjunct1])
lemma ri_config_rep_proc:
  "ri_config_rep G H T c P \<Longrightarrow> ri_proc_wf (ri_chart_env G H c) T P"
  unfolding ri_config_rep_def by (rule conjunct2[THEN conjunct2])
lemma ri_config_rep_world:
  "ri_config_rep G H T c P \<Longrightarrow> ri_world_wf G H T"
  unfolding ri_config_rep_def by (rule conjunct1)

lemma ri_config_orbit_rep:
  assumes h: "ri_config_orbit G H T c P d Q"
  shows "ri_config_rep G H T c P" and "ri_config_rep G H T d Q"
proof -
  show "ri_config_rep G H T c P" by (fact h[unfolded ri_config_orbit_def, THEN conjunct1])
  show "ri_config_rep G H T d Q" by (fact h[unfolded ri_config_orbit_def, THEN conjunct2, THEN conjunct1])
qed

lemma ri_config_orbit_refl:
  assumes h: "ri_config_rep G H T c P"
  shows "ri_config_orbit G H T c P c P"
proof -
  have sc: "ri_sc (ri_chart_env G H c) T (0 \<bullet> P) P"
    unfolding permute_zero by (rule ri_sc.SCRef, rule ri_config_rep_proc, rule h)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule h, rule conjI, rule h, rule exI[where x=0],
        rule conjI, rule ri_chart_refresh_zero, rule sc)
qed

lemma ri_config_refresh_sc:
  assumes r: "ri_chart_refresh G H T c d p" and c: "ri_chart_ok G H c" and d: "ri_chart_ok G H d"
    and sc: "ri_sc (ri_chart_env G H c) T P Q"
  shows "ri_sc (ri_chart_env G H d) T (p \<bullet> P) (p \<bullet> Q)"
proof -
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d" by (rule ri_chart_refresh_env, rule r, rule c, rule d)
  have t: "p \<bullet> T = T" by (rule ri_base_contexts_fixed(2), fact r[unfolded ri_chart_refresh_def, THEN conjunct1])
  have moved: "ri_sc (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_sc_perm_forward, rule sc)
  show ?thesis by (fact moved[unfolded env t])
qed

lemma ri_config_orbit_sym:
  assumes h: "ri_config_orbit G H T c P d Q"
  shows "ri_config_orbit G H T d Q c P"
proof -
  from h obtain p where cp: "ri_config_rep G H T c P" and dq: "ri_config_rep G H T d Q"
    and r: "ri_chart_refresh G H T c d p" and s: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have inv: "ri_chart_refresh G H T d c (-p)" by (rule ri_chart_refresh_inverse, rule r)
  have moved: "ri_sc (ri_chart_env G H c) T ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> Q)"
    by (rule ri_config_refresh_sc, rule inv, rule ri_config_rep_chart, rule dq,
        rule ri_config_rep_chart, rule cp, rule s)
  have sc: "ri_sc (ri_chart_env G H c) T ((-p) \<bullet> Q) P"
    by (rule ri_sc.SCSym, fact moved[unfolded permute_minus_cancel])
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule dq, rule conjI, rule cp, rule exI[where x="-p"], rule conjI, rule inv, rule sc)
qed

lemma ri_config_orbit_trans:
  assumes h: "ri_config_orbit G H T c P d Q" and j: "ri_config_orbit G H T d Q e R"
  shows "ri_config_orbit G H T c P e R"
proof -
  from h obtain p where cp: "ri_config_rep G H T c P" and dq: "ri_config_rep G H T d Q"
    and r: "ri_chart_refresh G H T c d p" and s: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  from j obtain q where er: "ri_config_rep G H T e R" and r': "ri_chart_refresh G H T d e q"
    and s': "ri_sc (ri_chart_env G H e) T (q \<bullet> Q) R"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have rr: "ri_chart_refresh G H T c e (q + p)" by (rule ri_chart_refresh_plus, rule r, rule r')
  have move: "ri_sc (ri_chart_env G H e) T (q \<bullet> (p \<bullet> P)) (q \<bullet> Q)"
    by (rule ri_config_refresh_sc, rule r', rule ri_config_rep_chart, rule dq,
        rule ri_config_rep_chart, rule er, rule s)
  have comp: "ri_sc (ri_chart_env G H e) T ((q + p) \<bullet> P) R"
    unfolding permute_plus by (rule ri_sc.SCTrans, rule move, rule s')
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule cp, rule conjI, rule er, rule exI[where x="q + p"], rule conjI, rule rr, rule comp)
qed

lemma ri_config_orbit_same_chart:
  assumes h: "ri_config_orbit G H T c P c Q"
  shows "ri_sc (ri_chart_env G H c) T P Q"
proof -
  from h obtain p where cp: "ri_config_rep G H T c P" and r: "ri_chart_refresh G H T c c p"
    and sc: "ri_sc (ri_chart_env G H c) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have names: "\<forall>a\<in>dom (ri_chart_env G H c). p \<bullet> a = a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom (ri_chart_env G H c)"
    have im: "a \<in> ri_realize_ref c ` ri_refs G H" by (fact a[unfolded ri_chart_ref_image[symmetric]])
    from im obtain u where u: "u \<in> ri_refs G H" and eq: "a = ri_realize_ref c u" by (elim imageE)
    show "p \<bullet> a = a" unfolding eq by (rule ri_chart_refresh_ref, rule r, rule u)
  qed
  have vars: "\<forall>x\<in>dom T. p \<bullet> x = x"
    by (fact r[unfolded ri_chart_refresh_def, THEN conjunct1, unfolded ri_base_fixes_def, THEN conjunct2])
  have fixed: "ri_base_fixes p (ri_chart_env G H c) T" unfolding ri_base_fixes_def
    by (rule conjI, rule names, rule vars)
  have pp: "p \<bullet> P = P" by (rule ri_base_proc_fixed, rule fixed, rule ri_config_rep_proc, rule cp)
  show ?thesis by (fact sc[unfolded pp])
qed

lemma ri_config_orbit_sc:
  assumes h: "ri_config_rep G H T c P" and sc: "ri_sc (ri_chart_env G H c) T P Q"
  shows "ri_config_orbit G H T c P c Q"
proof -
  have cq: "ri_config_rep G H T c Q" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, rule h, rule conjI, rule ri_config_rep_chart, rule h,
        rule ri_sc_target, rule sc)
  have ss: "ri_sc (ri_chart_env G H c) T (0 \<bullet> P) Q" unfolding permute_zero by (rule sc)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule h, rule conjI, rule cq, rule exI[where x=0], rule conjI, rule ri_chart_refresh_zero, rule ss)
qed

lemma ri_config_refresh_rep:
  assumes h: "ri_config_rep G H T c P" and d: "ri_chart_ok G H d"
    and r: "ri_chart_refresh G H T c d p"
  shows "ri_config_orbit G H T c P d (p \<bullet> P)"
proof -
  have sc: "ri_sc (ri_chart_env G H c) T P P" by (rule ri_sc.SCRef, rule ri_config_rep_proc, rule h)
  have moved: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) (p \<bullet> P)"
    by (rule ri_config_refresh_sc, rule r, rule ri_config_rep_chart, rule h, rule d, rule sc)
  have dp: "ri_config_rep G H T d (p \<bullet> P)" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, rule h, rule conjI, rule d, rule ri_sc_target, rule moved)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule h, rule conjI, rule dp, rule exI[where x=p], rule conjI, rule r, rule moved)
qed

lemma ri_config_common_chart:
  assumes h: "ri_config_rep G H T c P" and d: "ri_chart_ok G H d"
  shows "\<exists>Q. ri_config_orbit G H T c P d Q"
proof -
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, rule h)
  have fh: "finite (dom H)" by (fact world[unfolded ri_world_wf_def, THEN conjunct2, THEN conjunct1])
  have ex: "\<exists>p. ri_chart_refresh G H T c d p"
    by (rule ri_chart_refresh_exists, rule fh, rule ri_config_rep_chart, rule h, rule d)
  from ex obtain p where p: "ri_chart_refresh G H T c d p" by (elim exE)
  show ?thesis by (rule exI[where x="p \<bullet> P"], rule ri_config_refresh_rep, rule h, rule d, rule p)
qed

definition ri_config_class where
  "ri_config_class G H T c P = {(d,Q). ri_config_orbit G H T c P d Q}"

definition ri_config_carrier where
  "ri_config_carrier G H T = {X. \<exists>c P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P}"

lemma ri_config_class_eq:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and dq: "ri_config_rep G H T d Q"
  shows "ri_config_class G H T c P = ri_config_class G H T d Q \<longleftrightarrow> ri_config_orbit G H T c P d Q"
proof (rule iffI)
  assume eq: "ri_config_class G H T c P = ri_config_class G H T d Q"
  have rr: "ri_config_orbit G H T d Q d Q" by (rule ri_config_orbit_refl, rule dq)
  have mem: "(d,Q) \<in> ri_config_class G H T d Q" unfolding ri_config_class_def using rr by simp
  have mem': "(d,Q) \<in> ri_config_class G H T c P" unfolding eq by (fact mem)
  show "ri_config_orbit G H T c P d Q" using mem' unfolding ri_config_class_def by simp
next
  assume r: "ri_config_orbit G H T c P d Q"
  show "ri_config_class G H T c P = ri_config_class G H T d Q"
  proof (rule set_eqI)
    fix z :: "ri_chart \<times> 'd ri_proc"
    obtain e R where z: "z = (e,R)" by (cases z) auto
    have eq: "ri_config_orbit G H T c P e R \<longleftrightarrow> ri_config_orbit G H T d Q e R"
    proof (rule iffI)
      assume s: "ri_config_orbit G H T c P e R"
      show "ri_config_orbit G H T d Q e R"
        by (rule ri_config_orbit_trans, rule ri_config_orbit_sym, rule r, rule s)
    next
      assume s: "ri_config_orbit G H T d Q e R"
      show "ri_config_orbit G H T c P e R" by (rule ri_config_orbit_trans, rule r, rule s)
    qed
    show "(z \<in> ri_config_class G H T c P) = (z \<in> ri_config_class G H T d Q)"
      unfolding z ri_config_class_def by (simp only: mem_Collect_eq split_conv eq)
  qed
qed

lemma ri_config_class_member:
  assumes h: "ri_config_rep G H T c P"
  shows "ri_config_class G H T c P \<in> ri_config_carrier G H T"
  unfolding ri_config_carrier_def using h by auto


section \<open>Semantic Demand\<close>

(* Source theory: RI_Semantic_Demand (v1.1.0). Original body follows. *)

text \<open>FV157 Semantic-Demand-Realization. Distinct binders are
indices, not just a set of references. Reindexing is represented by
changing the enumeration, not by identifying occurrences. The target
value context is computed directly from semantic declarations.\<close>
type_synonym ri_sem_demand = "ri_vvar \<Rightarrow> ri_reference option"

definition ri_sem_demand_ok :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> bool" where
  "ri_sem_demand_ok G H T d \<longleftrightarrow>
    finite (dom d) \<and> dom d \<inter> dom T = {} \<and> dom d \<noteq> {} \<and>
    (\<forall>z u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)))"

definition ri_realize_demand :: "ri_chart \<Rightarrow> ri_sem_demand \<Rightarrow> ri_demand" where
  "ri_realize_demand c d z = map_option (ri_realize_ref c) (d z)"

definition ri_ref_dimension where
  "ri_ref_dimension G H u = (case ri_ref_kind G H u of Some (RIValueKind D) \<Rightarrow> Some D | _ \<Rightarrow> None)"

definition ri_sem_demand_target :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> 'd ri_vctx" where
  "ri_sem_demand_target G H T d z = (case d z of None \<Rightarrow> T z | Some u \<Rightarrow> ri_ref_dimension G H u)"

lemma ri_realize_demand_dom [simp]:
  "dom (ri_realize_demand c d) = dom d"
  unfolding ri_realize_demand_def dom_def by (auto split: option.splits)

lemma ri_sem_demand_decl:
  assumes h: "ri_sem_demand_ok G H T d" and at: "d z = Some u"
  shows "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)"
proof -
  note decls = h[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have row: "\<forall>u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D))"
    by (rule spec[where x=z], fact decls)
  have imp: "d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D))"
    by (rule spec[where x=u], fact row)
  show ?thesis by (rule mp, rule imp, rule at)
qed

lemma ri_sem_demand_ref:
  assumes ok: "ri_sem_demand_ok G H T d" and at: "d z = Some u"
  shows "u \<in> ri_refs G H"
proof -
  have ex: "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)"
    by (rule ri_sem_demand_decl, rule ok, rule at)
  from ex obtain D where D: "ri_ref_kind G H u = Some (RIValueKind D)" by (elim exE)
  show ?thesis unfolding ri_refs_declared D by simp
qed

lemma ri_sem_demand_realize_ok:
  assumes c: "ri_chart_ok G H c" and ok: "ri_sem_demand_ok G H T d"
  shows "ri_demand_ok (ri_chart_env G H c) T (ri_realize_demand c d)"
proof -
  have fin: "finite (dom d)" by (fact ok[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  have dis: "dom d \<inter> dom T = {}" by (fact ok[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have typed: "\<forall>z a. ri_realize_demand c d z = Some a \<longrightarrow>
    (\<exists>D. ri_chart_env G H c a = Some (RIValueKind D))"
  proof (intro allI impI)
    fix z a assume a: "ri_realize_demand c d z = Some a"
    obtain u where at: "d z = Some u" and eq: "a = ri_realize_ref c u"
      using a unfolding ri_realize_demand_def by (cases "d z") auto
    have ex: "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)"
      by (rule ri_sem_demand_decl, rule ok, rule at)
    from ex obtain D where D: "ri_ref_kind G H u = Some (RIValueKind D)" by (elim exE)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, rule ok, rule at)
    have dec: "ri_chart_env G H c a = Some (RIValueKind D)"
      unfolding eq by (rule trans, rule ri_chart_ref_at, rule c, rule mem, rule D)
    show "\<exists>D. ri_chart_env G H c a = Some (RIValueKind D)"
      by (rule exI[where x=D], rule dec)
  qed
  show ?thesis unfolding ri_demand_ok_def ri_realize_demand_dom
    by (rule conjI, rule fin, rule conjI, rule dis, rule typed)
qed

lemma ri_sem_demand_realize_nonempty:
  assumes ok: "ri_sem_demand_ok G H T d"
  shows "dom (ri_realize_demand c d) \<noteq> {}"
  unfolding ri_realize_demand_dom
  by (fact ok[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct2, THEN conjunct1])

lemma ri_sem_demand_target_realize:
  assumes c: "ri_chart_ok G H c" and ok: "ri_sem_demand_ok G H T d"
  shows "ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d) = ri_sem_demand_target G H T d"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d) z = ri_sem_demand_target G H T d z"
  proof (cases "d z")
    case None
    show ?thesis unfolding ri_demand_target_def ri_realize_demand_def ri_sem_demand_target_def
      by (simp add: None)
  next
    case (Some u)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, rule ok, rule Some)
    have kind: "ri_chart_env G H c (ri_realize_ref c u) = ri_ref_kind G H u"
      by (rule ri_chart_ref_at, rule c, rule mem)
    show ?thesis unfolding ri_demand_target_def ri_realize_demand_def ri_sem_demand_target_def
      by (simp add: Some ri_value_dim_at_def ri_ref_dimension_def kind)
  qed
qed

lemma ri_sem_demand_target_dom:
  assumes c: "ri_chart_ok G H c" and ok: "ri_sem_demand_ok G H T d"
  shows "dom (ri_sem_demand_target G H T d) = dom T \<union> dom d"
proof -
  have real: "ri_demand_ok (ri_chart_env G H c) T (ri_realize_demand c d)"
    by (rule ri_sem_demand_realize_ok, rule c, rule ok)
  have eq: "ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d) = ri_sem_demand_target G H T d"
    by (rule ri_sem_demand_target_realize, rule c, rule ok)
  have raw_dom: "dom (ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d)) = dom T \<union> dom (ri_realize_demand c d)"
    by (rule ri_demand_target_dom, rule real)
  show ?thesis by (fact raw_dom[unfolded eq ri_realize_demand_dom])
qed

lemma ri_sem_demand_realize_inj:
  assumes c: "ri_chart_ok G H c" and d: "ri_sem_demand_ok G H T d"
    and e: "ri_sem_demand_ok G H T e"
    and eq: "ri_realize_demand c d = ri_realize_demand c e"
  shows "d = e"
proof (rule ext)
  fix z :: ri_vvar
  have point: "ri_realize_demand c d z = ri_realize_demand c e z" by (rule fun_cong, rule eq)
  show "d z = e z"
  proof (cases "d z")
    case None
    show ?thesis using point unfolding ri_realize_demand_def None by (cases "e z") simp_all
  next
    case (Some u)
    note at = Some
    show ?thesis
    proof (cases "e z")
      case None
      show ?thesis using point unfolding ri_realize_demand_def at None by simp
    next
      case (Some v)
      have u: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, rule d, rule at)
      have v: "v \<in> ri_refs G H" by (rule ri_sem_demand_ref, rule e, rule Some)
      have r: "ri_realize_ref c u = ri_realize_ref c v"
        using point unfolding ri_realize_demand_def at Some by simp
      have uv: "u = v" by (rule inj_onD, rule ri_chart_ref_inj, rule c, rule r, rule u, rule v)
      show ?thesis unfolding at Some uv by (rule refl)
    qed
  qed
qed

text \<open>Raw A-Demand endpoint formation. The source and derivative
belong to the required configuration carriers; quotienting the transition
and its joint demand/derivative binder is a subsequent step.\<close>
lemma ri_sem_demand_endpoint:
  assumes rep: "ri_config_rep G H T c P" and ok: "ri_sem_demand_ok G H T d"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
  shows "ri_config_rep G H (ri_sem_demand_target G H T d) c Q"
proof -
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, rule rep)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, rule rep)
  have fg: "finite (dom G)" by (fact world[unfolded ri_world_wf_def, THEN conjunct1])
  have fh: "finite (dom H)" by (fact world[unfolded ri_world_wf_def, THEN conjunct2, THEN conjunct1])
  have ft: "finite (dom T)" by (fact world[unfolded ri_world_wf_def, THEN conjunct2, THEN conjunct2])
  have fd: "finite (dom d)" by (fact ok[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  have target: "finite (dom (ri_sem_demand_target G H T d))"
    unfolding ri_sem_demand_target_dom[OF c ok] using ft fd by simp
  have w: "ri_world_wf G H (ri_sem_demand_target G H T d)" unfolding ri_world_wf_def
    by (rule conjI, rule fg, rule conjI, rule fh, rule target)
  note typed = ri_lts_subject[OF step]
  have q: "ri_proc_wf (ri_chart_env G H c) (ri_sem_demand_target G H T d) Q"
    by (fact typed[unfolded ri_action_nctx.simps ri_action_vctx.simps ri_sem_demand_target_realize[OF c ok]])
  show ?thesis unfolding ri_config_rep_def by (rule conjI, rule w, rule conjI, rule c, rule q)
qed


section \<open>Semantic Demand Orbit\<close>

(* Source theory: RI_Semantic_Demand_Orbit (v1.1.0). Original body follows. *)

text \<open>The chart refresh uses name atoms only. In particular it
fixes all demand binders, not merely the source value context. This
proves representative independence for a fixed semantic demand, before
taking the dependent alpha quotient of its residual.\<close>
lemma ri_chart_refresh_value_fixed:
  fixes x :: ri_vvar
  assumes r: "ri_chart_refresh G H T c e p"
  shows "p \<bullet> x = x"
proof -
  note n = r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2]
  show ?thesis by (rule spec[where x=x], fact n[unfolded ri_name_only_perm_def, THEN conjunct1])
qed

lemma ri_chart_refresh_rebase_values:
  fixes U :: "'d ri_vctx" and G :: "'d ri_nctx"
  assumes r: "ri_chart_refresh G H T c e p"
  shows "ri_chart_refresh G H U c e p"
proof -
  note old = r[unfolded ri_chart_refresh_def, THEN conjunct1]
  have names: "\<forall>a\<in>dom G. p \<bullet> a = a" by (fact old[unfolded ri_base_fixes_def, THEN conjunct1])
  have vars: "\<forall>x\<in>dom U. p \<bullet> x = x"
  proof (rule ballI)
    fix x assume "x \<in> dom U"
    show "p \<bullet> x = x" by (rule ri_chart_refresh_value_fixed, rule r)
  qed
  have base: "ri_base_fixes p G U" unfolding ri_base_fixes_def by (rule conjI, rule names, rule vars)
  show ?thesis unfolding ri_chart_refresh_def
    by (rule conjI, rule base, fact r[unfolded ri_chart_refresh_def, THEN conjunct2])
qed

lemma ri_realize_demand_refresh:
  assumes r: "ri_chart_refresh G H T c e p" and ok: "ri_sem_demand_ok G H T d"
  shows "ri_demand_move p (ri_realize_demand c d) = ri_realize_demand e d"
proof (rule ext)
  fix z :: ri_vvar
  have fixed: "p \<bullet> z = z" by (rule ri_chart_refresh_value_fixed, rule r)
  have raw_point: "ri_demand_move p (ri_realize_demand c d) (p \<bullet> z) =
      map_option (\<lambda>a. p \<bullet> a) (ri_realize_demand c d z)"
    by (rule ri_demand_move_at)
  have point: "ri_demand_move p (ri_realize_demand c d) z =
      map_option (\<lambda>a. p \<bullet> a) (ri_realize_demand c d z)"
    by (fact raw_point[unfolded fixed])
  show "ri_demand_move p (ri_realize_demand c d) z = ri_realize_demand e d z"
  proof (cases "d z")
    case None
    show ?thesis unfolding point ri_realize_demand_def by (simp add: None)
  next
    case (Some u)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, rule ok, rule Some)
    have at: "p \<bullet> ri_realize_ref c u = ri_realize_ref e u"
      by (rule ri_chart_refresh_ref, rule r, rule mem)
    show ?thesis unfolding point ri_realize_demand_def by (simp add: Some at)
  qed
qed

lemma ri_sem_demand_step_refresh:
  assumes r: "ri_chart_refresh G H T c e p" and c: "ri_chart_ok G H c" and e: "ri_chart_ok G H e"
    and ok: "ri_sem_demand_ok G H T d"
    and st: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
  shows "ri_lts k (ri_chart_env G H e) T (p \<bullet> P) (RIADemand (ri_realize_demand e d)) (p \<bullet> Q)"
proof -
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H e" by (rule ri_chart_refresh_env, rule r, rule c, rule e)
  have vals: "p \<bullet> T = T" by (rule ri_base_contexts_fixed(2), fact r[unfolded ri_chart_refresh_def, THEN conjunct1])
  have label: "ri_demand_move p (ri_realize_demand c d) = ri_realize_demand e d"
    by (rule ri_realize_demand_refresh, rule r, rule ok)
  have moved: "ri_lts k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P)
      (ri_action_move p (RIADemand (ri_realize_demand c d))) (p \<bullet> Q)"
    by (rule ri_lts_move_forward, rule st)
  show ?thesis by (fact moved[unfolded env vals ri_action_move.simps label])
qed

lemma ri_sem_demand_orbit_step:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes orbit: "ri_config_orbit G H T c P e R" and ok: "ri_sem_demand_ok G H T d"
    and st: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
  shows "\<exists>S. ri_lts k (ri_chart_env G H e) T R (RIADemand (ri_realize_demand e d)) S \<and>
    ri_config_orbit G H (ri_sem_demand_target G H T d) c Q e S"
proof -
  from orbit obtain p where cp: "ri_config_rep G H T c P" and er: "ri_config_rep G H T e R"
    and r: "ri_chart_refresh G H T c e p" and sc: "ri_sc (ri_chart_env G H e) T (p \<bullet> P) R"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, rule cp)
  have e: "ri_chart_ok G H e" by (rule ri_config_rep_chart, rule er)
  have moved: "ri_lts k (ri_chart_env G H e) T (p \<bullet> P) (RIADemand (ri_realize_demand e d)) (p \<bullet> Q)"
    by (rule ri_sem_demand_step_refresh, rule r, rule c, rule e, rule ok, rule st)
  let ?E = "ri_chart_env G H e"
  let ?l = "(RIADemand (ri_realize_demand e d) :: 'd ri_action)"
  have q: "ri_proc_wf (ri_action_nctx ?E ?l) (ri_action_vctx ?E T ?l) (p \<bullet> Q)"
    by (rule ri_lts_subject, rule moved)
  have post: "ri_sc (ri_action_nctx ?E ?l) (ri_action_vctx ?E T ?l) (p \<bullet> Q) (p \<bullet> Q)"
    by (rule ri_sc.SCRef, rule q)
  have form: "ri_lts_ok ?E T R ?l (p \<bullet> Q)"
    unfolding ri_lts_ok_def
    by (rule conjI, rule ri_config_rep_proc, rule er, rule conjI, rule ri_lts_label, rule moved, rule q)
  have step: "ri_lts k ?E T R ?l (p \<bullet> Q)"
    by (rule ri_lts.LCong, rule ri_sc.SCSym, rule sc, rule moved, rule post, rule form)
  have cq: "ri_config_rep G H (ri_sem_demand_target G H T d) c Q"
    by (rule ri_sem_demand_endpoint, rule cp, rule ok, rule st)
  have refresh: "ri_chart_refresh G H (ri_sem_demand_target G H T d) c e p"
    by (rule ri_chart_refresh_rebase_values, rule r)
  have target: "ri_config_orbit G H (ri_sem_demand_target G H T d) c Q e (p \<bullet> Q)"
    by (rule ri_config_refresh_rep, rule cq, rule e, rule refresh)
  show ?thesis by (rule exI[where x="p \<bullet> Q"], rule conjI, rule step, rule target)
qed

text \<open>The fixed-demand transition on configuration classes. This is
not yet the dependent demand-alpha residual carrier of FV157: here the
binder assignment d is kept fixed.\<close>
definition ri_sem_demand_class_step where
  "ri_sem_demand_class_step k G H T X d Y \<longleftrightarrow>
    ri_sem_demand_ok G H T d \<and>
    (\<exists>c P Q. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P \<and>
      ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
      Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q)"

lemma ri_sem_demand_class_step_rep:
  assumes rep: "ri_config_rep G H T c P" and ok: "ri_sem_demand_ok G H T d"
  shows "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d Y \<longleftrightarrow>
    (\<exists>Q. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
      Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q)"
proof (rule iffI)
  assume cls: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d Y"
  from cls obtain e R S where er: "ri_config_rep G H T e R"
    and eq: "ri_config_class G H T c P = ri_config_class G H T e R"
    and st: "ri_lts k (ri_chart_env G H e) T R (RIADemand (ri_realize_demand e d)) S"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T d) e S"
    unfolding ri_sem_demand_class_step_def by (elim conjE exE)
  have same: "ri_config_orbit G H T c P e R"
    by (rule ri_config_class_eq[THEN iffD1], rule rep, rule er, rule eq)
  have ex: "\<exists>Q. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
    ri_config_orbit G H (ri_sem_demand_target G H T d) e S c Q"
    by (rule ri_sem_demand_orbit_step, rule ri_config_orbit_sym, rule same, rule ok, rule st)
  from ex obtain Q where q: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
    and orb: "ri_config_orbit G H (ri_sem_demand_target G H T d) e S c Q" by (elim exE conjE)
  have target: "ri_config_class G H (ri_sem_demand_target G H T d) e S =
    ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), rule orb,
        rule ri_config_orbit_rep(2), rule orb, rule orb)
  have y': "Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    by (rule trans, rule y, rule target)
  show "\<exists>Q. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
      Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    by (rule exI[where x=Q], rule conjI, rule q, rule y')
next
  assume ex: "\<exists>Q. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
      Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
  from ex obtain Q where q: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q" by (elim exE conjE)
  show "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d Y"
    unfolding ri_sem_demand_class_step_def
    by (rule conjI, rule ok, rule exI[where x=c], rule exI[where x=P], rule exI[where x=Q],
        rule conjI, rule rep, rule conjI, rule refl, rule conjI, rule q, rule y)
qed

end
