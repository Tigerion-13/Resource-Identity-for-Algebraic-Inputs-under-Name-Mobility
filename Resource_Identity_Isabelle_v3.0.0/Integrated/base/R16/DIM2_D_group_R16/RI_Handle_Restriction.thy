theory RI_Handle_Restriction
  imports RI_Semantic_Demand_Orbit
begin

section \<open>Chart Extension\<close>

(* Source theory: RI_Chart_Extension (v1.1.0). Original body follows. *)

text \<open>FV157 chart extension and public extension. All comparisons
are on declared domains. These lemmas do not identify a concrete name
with its semantic handle.\<close>

lemma ri_world_finite_parts:
  assumes w: "ri_world_wf G H T"
  shows "finite (dom G)" "finite (dom H)" "finite (dom T)"
  using w unfolding ri_world_wf_def by auto

lemma ri_world_ext_handle:
  assumes w: "ri_world_wf G H T"
  shows "ri_world_wf G (H(h := Some K)) T"
  unfolding ri_world_wf_def
  by (rule conjI, rule ri_world_finite_parts(1), rule w,
      rule conjI, rule ri_ctx_update_finite, rule ri_world_finite_parts(2), rule w,
      rule ri_world_finite_parts(3), rule w)

lemma ri_world_ext_public:
  assumes w: "ri_world_wf G H T" and fg: "finite (dom J)"
  shows "ri_world_wf J H T"
  unfolding ri_world_wf_def
  by (rule conjI, rule fg, rule conjI, rule ri_world_finite_parts(2), rule w,
      rule ri_world_finite_parts(3), rule w)

lemma ri_ctx_extension_domain:
  assumes e: "ri_ctx_extends C E"
  shows "dom C \<subseteq> dom E"
proof (rule subsetI)
  fix a assume a: "a \<in> dom C"
  then obtain K where k: "C a = Some K" unfolding dom_def by auto
  have at: "E a = Some K" by (rule ri_ctx_extends_at, rule e, rule k)
  show "a \<in> dom E" by (rule domI, fact at)
qed

lemma ri_chart_public_shrink:
  assumes e: "ri_ctx_extends G J" and ok: "ri_chart_ok J H c"
  shows "ri_chart_ok G H c"
proof -
  have sub: "dom G \<subseteq> dom J" by (rule ri_ctx_extension_domain, rule e)
  note inj = ok[unfolded ri_chart_ok_def, THEN conjunct1]
  note dis = ok[unfolded ri_chart_ok_def, THEN conjunct2]
  have small: "c ` dom H \<inter> dom G = {}"
  proof (rule equals0I)
    fix a assume mem: "a \<in> c ` dom H \<inter> dom G"
    have hc: "a \<in> c ` dom H" by (rule IntD1, fact mem)
    have hg: "a \<in> dom G" by (rule IntD2, fact mem)
    have hj: "a \<in> dom J" by (rule subsetD, fact sub, fact hg)
    have both: "a \<in> c ` dom H \<inter> dom J" by (rule IntI, fact hc, fact hj)
    have bad: "a \<in> {}" by (fact both[unfolded dis])
    show False by (rule emptyE, fact bad)
  qed
  show ?thesis unfolding ri_chart_ok_def by (rule conjI, rule inj, rule small)
qed

lemma ri_chart_public_env_extends:
  assumes e: "ri_ctx_extends G J" and ok: "ri_chart_ok J H c"
  shows "ri_ctx_extends (ri_chart_env G H c) (ri_chart_env J H c)"
proof (unfold ri_ctx_extends_def, intro allI impI)
  fix a K assume at: "ri_chart_env G H c a = Some K"
  have mem: "a \<in> dom (ri_chart_env G H c)" by (rule domI, fact at)
  have im: "a \<in> ri_realize_ref c ` ri_refs G H"
    by (fact mem[unfolded ri_chart_ref_image[symmetric]])
  from im obtain u where u: "u \<in> ri_refs G H" and a: "a = ri_realize_ref c u" by (elim imageE)
  have oc: "ri_chart_ok G H c" by (rule ri_chart_public_shrink, rule e, rule ok)
  have old: "ri_chart_env G H c a = ri_ref_kind G H u"
    unfolding a by (rule ri_chart_ref_at, rule oc, rule u)
  have kind: "ri_ref_kind G H u = Some K" by (rule trans, rule old[symmetric], rule at)
  have new: "ri_ref_kind J H u = Some K"
  proof (cases u)
    case (RIPublic b)
    have gb: "G b = Some K" by (fact kind[unfolded RIPublic ri_ref_kind.simps])
    show ?thesis unfolding RIPublic ri_ref_kind.simps
      by (rule ri_ctx_extends_at, rule e, rule gb)
  next
    case (RIHandle h)
    show ?thesis unfolding RIHandle ri_ref_kind.simps
      by (fact kind[unfolded RIHandle ri_ref_kind.simps])
  qed
  have uj: "u \<in> ri_refs J H"
    unfolding ri_refs_declared new by simp
  have target: "ri_chart_env J H c a = ri_ref_kind J H u"
    unfolding a by (rule ri_chart_ref_at, rule ok, rule uj)
  show "ri_chart_env J H c a = Some K" by (rule trans, rule target, rule new)
qed

lemma ri_chart_public_single:
  assumes ok: "ri_chart_ok G H c" and fresh: "m \<notin> dom (ri_chart_env G H c)"
  shows "ri_chart_ok (G(m := Some K)) H c"
proof -
  have nm: "m \<notin> c ` dom H" by (rule ri_chart_fresh_decl(2), rule ok, rule fresh)
  note inj = ok[unfolded ri_chart_ok_def, THEN conjunct1]
  note dis = ok[unfolded ri_chart_ok_def, THEN conjunct2]
  have dis': "c ` dom H \<inter> dom (G(m := Some K)) = {}"
    unfolding ri_scope_dom_update using nm dis by auto
  show ?thesis unfolding ri_chart_ok_def by (rule conjI, rule inj, rule dis')
qed

lemma ri_chart_public_single_env:
  assumes fresh: "m \<notin> dom (ri_chart_env G H c)"
  shows "ri_chart_env (G(m := Some K)) H c = (ri_chart_env G H c)(m := Some K)"
proof (rule ext)
  fix a :: ri_name
  show "ri_chart_env (G(m := Some K)) H c a = ((ri_chart_env G H c)(m := Some K)) a"
  proof (cases "a = m")
    case True
    show ?thesis unfolding True ri_chart_env_def ri_scope_dom_update by simp
  next
    case False
    have mem: "(a \<in> dom (G(m := Some K))) = (a \<in> dom G)"
      unfolding ri_scope_dom_update using False by simp
    have upd: "(G(m := Some K)) a = G a" using False by simp
    have rhs: "((ri_chart_env G H c)(m := Some K)) a = ri_chart_env G H c a"
      using False by simp
    show ?thesis unfolding rhs ri_chart_env_def by (simp only: mem upd)
  qed
qed

lemma ri_chart_handle_single:
  assumes ok: "ri_chart_ok G H c" and h: "h \<notin> dom H"
    and fresh: "m \<notin> dom (ri_chart_env G H c)"
  shows "ri_chart_ok G (H(h := Some K)) (c(h := m))"
proof -
  note inj = ok[unfolded ri_chart_ok_def, THEN conjunct1]
  note dis = ok[unfolded ri_chart_ok_def, THEN conjunct2]
  have ng: "m \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ok, rule fresh)
  have ni: "m \<notin> c ` dom H" by (rule ri_chart_fresh_decl(2), rule ok, rule fresh)
  have im: "(c(h := m)) ` dom H = c ` dom H"
  proof (rule image_cong, rule refl)
    fix a assume a: "a \<in> dom H"
    have ne: "a \<noteq> h" using a h by auto
    show "(c(h := m)) a = c a" using ne by simp
  qed
  have image_new: "(c(h := m)) ` dom (H(h := Some K)) = insert m (c ` dom H)"
    by (simp only: ri_scope_dom_update image_insert fun_upd_same im)
  have dis': "(c(h := m)) ` dom (H(h := Some K)) \<inter> dom G = {}"
    unfolding image_new using dis ng by auto
  have inj': "inj_on (c(h := m)) (dom (H(h := Some K)))"
    unfolding ri_scope_dom_update
  proof (rule inj_onI)
    fix a b :: ri_handle
    assume a: "a \<in> insert h (dom H)" and b: "b \<in> insert h (dom H)"
      and eq: "(c(h := m)) a = (c(h := m)) b"
    show "a = b"
    proof (cases "a = h"; cases "b = h")
      assume ah: "a = h" and bh: "b = h"
      show "a = b" unfolding ah bh by (rule refl)
    next
      assume ah: "a = h" and bh: "b \<noteq> h"
      have bm: "b \<in> dom H" using b bh by simp
      have cb: "c b \<in> c ` dom H" by (rule imageI, rule bm)
      have left: "(c(h := m)) a = m" using ah by simp
      have right: "(c(h := m)) b = c b" using bh by simp
      have eb: "m = c b" by (fact eq[unfolded left right])
      have mm: "m \<in> c ` dom H" unfolding eb by (fact cb)
      show "a = b" using ni mm by contradiction
    next
      assume ah: "a \<noteq> h" and bh: "b = h"
      have am: "a \<in> dom H" using a ah by simp
      have ca: "c a \<in> c ` dom H" by (rule imageI, rule am)
      have left: "(c(h := m)) a = c a" using ah by simp
      have right: "(c(h := m)) b = m" using bh by simp
      have ea: "c a = m" by (fact eq[unfolded left right])
      have mm: "m \<in> c ` dom H" unfolding ea[symmetric] by (fact ca)
      show "a = b" using ni mm by contradiction
    next
      assume ah: "a \<noteq> h" and bh: "b \<noteq> h"
      have am: "a \<in> dom H" using a ah by simp
      have bm: "b \<in> dom H" using b bh by simp
      have left: "(c(h := m)) a = c a" using ah by simp
      have right: "(c(h := m)) b = c b" using bh by simp
      have e: "c a = c b" by (fact eq[unfolded left right])
      show "a = b" by (rule inj_onD, rule inj, rule e, rule am, rule bm)
    qed
  qed
  show ?thesis unfolding ri_chart_ok_def by (rule conjI, rule inj', rule dis')
qed

lemma ri_chart_handle_old_ref:
  assumes fresh: "h \<notin> dom H" and u: "u \<in> ri_refs G H"
  shows "ri_realize_ref (c(h := m)) u = ri_realize_ref c u"
    and "ri_ref_kind G (H(h := Some K)) u = ri_ref_kind G H u"
    and "u \<in> ri_refs G (H(h := Some K))"
proof -
  show "ri_realize_ref (c(h := m)) u = ri_realize_ref c u"
    using fresh u by (cases u) (auto simp: ri_refs_def)
  show "ri_ref_kind G (H(h := Some K)) u = ri_ref_kind G H u"
    using fresh u by (cases u) (auto simp: ri_refs_def)
  show "u \<in> ri_refs G (H(h := Some K))"
    using u by (cases u) (auto simp: ri_refs_def ri_scope_dom_update)
qed

lemma ri_chart_handle_single_env:
  assumes ok: "ri_chart_ok G H c" and h: "h \<notin> dom H"
    and fresh: "m \<notin> dom (ri_chart_env G H c)"
  shows "ri_chart_env G (H(h := Some K)) (c(h := m)) = (ri_chart_env G H c)(m := Some K)"
proof (rule ext)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) (c(h := m))"
  have ok': "ri_chart_ok G (H(h := Some K)) (c(h := m))"
    by (rule ri_chart_handle_single, rule ok, rule h, rule fresh)
  have image_old: "(c(h := m)) ` dom H = c ` dom H"
  proof (rule image_cong, rule refl)
    fix a assume a: "a \<in> dom H"
    have ne: "a \<noteq> h" using a h by auto
    show "(c(h := m)) a = c a" using ne by simp
  qed
  have image_new: "(c(h := m)) ` dom (H(h := Some K)) = insert m (c ` dom H)"
    by (simp only: ri_scope_dom_update image_insert fun_upd_same image_old)
  have dj: "dom ?J = insert m (dom ?E)"
    by (simp only: ri_chart_env_dom image_new Un_insert_right)
  fix a :: ri_name
  show "?J a = (?E(m := Some K)) a"
  proof (cases "a = m")
    case True
    have hm: "h \<in> dom (H(h := Some K))" by (simp only: ri_scope_dom_update insertI1)
    have at: "?J ((c(h := m)) h) = (H(h := Some K)) h"
      by (rule ri_chart_handle_at, rule ok', rule hm)
    show ?thesis unfolding True fun_upd_same by (fact at[unfolded fun_upd_same])
  next
    case False
    note ne = False
    show ?thesis
    proof (cases "a \<in> dom ?E")
      case True
      have im: "a \<in> ri_realize_ref c ` ri_refs G H"
        by (fact True[unfolded ri_chart_ref_image[symmetric]])
      from im obtain u where u: "u \<in> ri_refs G H" and a: "a = ri_realize_ref c u" by (elim imageE)
      have old: "?E a = ri_ref_kind G H u" unfolding a by (rule ri_chart_ref_at, rule ok, rule u)
      have new: "?J (ri_realize_ref (c(h := m)) u) = ri_ref_kind G (H(h := Some K)) u"
        by (rule ri_chart_ref_at, rule ok', rule ri_chart_handle_old_ref(3), rule h, rule u)
      have address: "ri_realize_ref (c(h := m)) u = ri_realize_ref c u"
        by (rule ri_chart_handle_old_ref(1), rule h, rule u)
      have kind: "ri_ref_kind G (H(h := Some K)) u = ri_ref_kind G H u"
        by (rule ri_chart_handle_old_ref(2), rule h, rule u)
      have new': "?J a = ri_ref_kind G H u" unfolding a
        by (fact new[unfolded address kind])
      have rhs: "(?E(m := Some K)) a = ?E a" using ne by simp
      show ?thesis unfolding rhs by (rule trans, rule new', rule old[symmetric])
    next
      case False
      have absent: "a \<notin> dom ?J" unfolding dj using False ne by simp
      have l: "?J a = None" using absent by (simp add: dom_def)
      have r: "?E a = None" using False by (simp add: dom_def)
      have rhs: "(?E(m := Some K)) a = ?E a" using ne by simp
      show ?thesis unfolding rhs by (simp only: l r)
    qed
  qed
qed

lemma ri_chart_refresh_handle_single:
  assumes r: "ri_chart_refresh G H T c d p"
  shows "ri_chart_refresh G (H(h := Some K)) T (c(h := m)) (d(h := p \<bullet> m)) p"
proof -
  note pts = r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct1]
  have new: "\<forall>a\<in>dom (H(h := Some K)). p \<bullet> (c(h := m)) a = (d(h := p \<bullet> m)) a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom (H(h := Some K))"
    show "p \<bullet> (c(h := m)) a = (d(h := p \<bullet> m)) a"
    proof (cases "a = h")
      case True
      show ?thesis unfolding True fun_upd_same by (rule refl)
    next
      case False
      have mem: "a \<in> dom H" using a False unfolding ri_scope_dom_update by simp
      have left: "(c(h := m)) a = c a" using False by simp
      have right: "(d(h := p \<bullet> m)) a = d a" using False by simp
      show ?thesis unfolding left right by (rule bspec, rule pts, rule mem)
    qed
  qed
  show ?thesis unfolding ri_chart_refresh_def
    by (rule conjI, fact r[unfolded ri_chart_refresh_def, THEN conjunct1], rule conjI, rule new,
        fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
qed


section \<open>Public Extension\<close>

(* Source theory: RI_Public_Extension (v1.1.0). Original body follows. *)

text \<open>Public-Extension-Signature: refresh away from the entire enlarged
public domain before weakening. The two choices need not use the same
permutation outside the old declared coordinates.\<close>

lemma ri_chart_refresh_public_shrink:
  assumes e: "ri_ctx_extends G J" and r: "ri_chart_refresh J H T c d p"
  shows "ri_chart_refresh G H T c d p"
proof -
  have sub: "dom G \<subseteq> dom J" by (rule ri_ctx_extension_domain, rule e)
  note b = r[unfolded ri_chart_refresh_def, THEN conjunct1]
  have names: "\<forall>a\<in>dom G. p \<bullet> a = a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom G"
    have aj: "a \<in> dom J" by (rule subsetD, rule sub, rule a)
    show "p \<bullet> a = a" by (rule bspec, fact b[unfolded ri_base_fixes_def, THEN conjunct1], rule aj)
  qed
  have base: "ri_base_fixes p G T" unfolding ri_base_fixes_def
    by (rule conjI, rule names, fact b[unfolded ri_base_fixes_def, THEN conjunct2])
  show ?thesis unfolding ri_chart_refresh_def
    by (rule conjI, rule base, fact r[unfolded ri_chart_refresh_def, THEN conjunct2])
qed

lemma ri_config_public_rep:
  assumes rep: "ri_config_rep G H T c P" and ext: "ri_ctx_extends G J"
    and fj: "finite (dom J)" and chart: "ri_chart_ok J H c"
  shows "ri_config_rep J H T c P"
proof -
  have world: "ri_world_wf J H T"
    by (rule ri_world_ext_public, rule ri_config_rep_world, rule rep, rule fj)
  have fe: "finite (dom (ri_chart_env J H c))"
    by (rule ri_chart_env_finite, rule fj, rule ri_world_finite_parts(2), rule world)
  have ft: "finite (dom T)" by (rule ri_world_finite_parts(3), rule world)
  have ge: "ri_ctx_extends (ri_chart_env G H c) (ri_chart_env J H c)"
    by (rule ri_chart_public_env_extends, rule ext, rule chart)
  have te: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have wf: "ri_proc_wf (ri_chart_env J H c) T P"
    by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, rule rep,
        rule fe, rule ft, rule ge, rule te)
  show ?thesis unfolding ri_config_rep_def
    by (rule conjI, rule world, rule conjI, rule chart, rule wf)
qed

lemma ri_config_public_orbit:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes orb: "ri_config_orbit G H T c P d Q" and ext: "ri_ctx_extends G J"
    and fj: "finite (dom J)" and c: "ri_chart_ok J H c" and d: "ri_chart_ok J H d"
  shows "ri_config_orbit J H T c P d Q"
proof -
  have cp: "ri_config_rep G H T c P" by (rule ri_config_orbit_rep(1), rule orb)
  have dq: "ri_config_rep G H T d Q" by (rule ri_config_orbit_rep(2), rule orb)
  have cpj: "ri_config_rep J H T c P" by (rule ri_config_public_rep, rule cp, rule ext, rule fj, rule c)
  have dqj: "ri_config_rep J H T d Q" by (rule ri_config_public_rep, rule dq, rule ext, rule fj, rule d)
  have world: "ri_world_wf J H T" by (rule ri_config_rep_world, rule cpj)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule world)
  have ex: "\<exists>p. ri_chart_refresh J H T c d p"
    by (rule ri_chart_refresh_exists, rule fh, rule c, rule d)
  from ex obtain p where p: "ri_chart_refresh J H T c d p" by (elim exE)
  have small: "ri_chart_refresh G H T c d p"
    by (rule ri_chart_refresh_public_shrink, rule ext, rule p)
  have dc: "ri_chart_ok G H d" by (rule ri_config_rep_chart, rule dq)
  have pp: "ri_config_orbit G H T c P d (p \<bullet> P)"
    by (rule ri_config_refresh_rep, rule cp, rule dc, rule small)
  have same: "ri_config_orbit G H T d (p \<bullet> P) d Q"
    by (rule ri_config_orbit_trans, rule ri_config_orbit_sym, rule pp, rule orb)
  have sc: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) Q"
    by (rule ri_config_orbit_same_chart, rule same)
  have fe: "finite (dom (ri_chart_env J H d))" by (rule ri_chart_env_finite, rule fj, rule fh)
  have ft: "finite (dom T)" by (rule ri_world_finite_parts(3), rule world)
  have ge: "ri_ctx_extends (ri_chart_env G H d) (ri_chart_env J H d)"
    by (rule ri_chart_public_env_extends, rule ext, rule d)
  have te: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have scj: "ri_sc (ri_chart_env J H d) T (p \<bullet> P) Q"
    by (rule ri_sc_weaken, rule sc, rule fe, rule ft, rule ge, rule te)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule cpj, rule conjI, rule dqj, rule exI[where x=p], rule conjI, rule p, rule scj)
qed

text \<open>Graph of extension on configuration classes. A graph rather than
an arbitrary total choice exposes the carrier and finiteness conditions.
Totality and single-valuedness below certify the intended map.\<close>

type_synonym 'd ri_conf_class = "(ri_chart \<times> 'd ri_proc) set"

definition ri_public_extension :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_nctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_public_extension G H T J X Y \<longleftrightarrow>
    ri_ctx_extends G J \<and> finite (dom J) \<and>
    (\<exists>c P. ri_config_rep G H T c P \<and> ri_chart_ok J H c \<and>
      X = ri_config_class G H T c P \<and> Y = ri_config_class J H T c P)"

lemma ri_public_extension_total:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes x: "X \<in> ri_config_carrier G H T" and ext: "ri_ctx_extends G J" and fj: "finite (dom J)"
  shows "\<exists>Y. ri_public_extension G H T J X Y"
proof -
  have ex: "\<exists>c P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P"
    using x unfolding ri_config_carrier_def by simp
  from ex obtain c P where cp: "ri_config_rep G H T c P" and X: "X = ri_config_class G H T c P"
    by (elim exE conjE)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, rule cp)
  have charts: "\<exists>d. ri_chart_ok J H d" by (rule ri_chart_exists, rule fj, rule fh)
  from charts obtain d where d: "ri_chart_ok J H d" by (elim exE)
  have old: "ri_chart_ok G H d" by (rule ri_chart_public_shrink, rule ext, rule d)
  have exq: "\<exists>Q. ri_config_orbit G H T c P d Q" by (rule ri_config_common_chart, rule cp, rule old)
  from exq obtain Q where orb: "ri_config_orbit G H T c P d Q" by (elim exE)
  have dq: "ri_config_rep G H T d Q" by (rule ri_config_orbit_rep(2), rule orb)
  have eq: "ri_config_class G H T c P = ri_config_class G H T d Q"
    by (rule ri_config_class_eq[THEN iffD2], rule cp, rule dq, rule orb)
  have X': "X = ri_config_class G H T d Q" by (rule trans, rule X, rule eq)
  show ?thesis unfolding ri_public_extension_def
    by (rule exI[where x="ri_config_class J H T d Q"], rule conjI, rule ext,
        rule conjI, rule fj, rule exI[where x=d], rule exI[where x=Q], rule conjI, rule dq,
        rule conjI, rule d, rule conjI, rule X', rule refl)
qed

lemma ri_public_extension_unique:
  assumes y: "ri_public_extension G H T J X Y" and z: "ri_public_extension G H T J X Z"
  shows "Y = Z"
proof -
  from y obtain c P where ext: "ri_ctx_extends G J" and fj: "finite (dom J)"
    and cp: "ri_config_rep G H T c P" and c: "ri_chart_ok J H c"
    and x: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class J H T c P"
    unfolding ri_public_extension_def by (elim conjE exE)
  from z obtain d Q where dq: "ri_config_rep G H T d Q" and d: "ri_chart_ok J H d"
    and x': "X = ri_config_class G H T d Q" and zz: "Z = ri_config_class J H T d Q"
    unfolding ri_public_extension_def by (elim conjE exE)
  have eq: "ri_config_class G H T c P = ri_config_class G H T d Q"
    by (rule trans, rule x[symmetric], rule x')
  have orb: "ri_config_orbit G H T c P d Q"
    by (rule ri_config_class_eq[THEN iffD1], rule cp, rule dq, rule eq)
  have new: "ri_config_orbit J H T c P d Q"
    by (rule ri_config_public_orbit, rule orb, rule ext, rule fj, rule c, rule d)
  have same: "ri_config_class J H T c P = ri_config_class J H T d Q"
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), rule new,
        rule ri_config_orbit_rep(2), rule new, rule new)
  show ?thesis by (rule trans, rule yy, rule trans, rule same, rule zz[symmetric])
qed

lemma ri_public_extension_target:
  assumes y: "ri_public_extension G H T J X Y"
  shows "Y \<in> ri_config_carrier J H T"
proof -
  from y obtain c P where ext: "ri_ctx_extends G J" and fj: "finite (dom J)"
    and cp: "ri_config_rep G H T c P" and c: "ri_chart_ok J H c"
    and yy: "Y = ri_config_class J H T c P"
    unfolding ri_public_extension_def by (elim conjE exE)
  have rep: "ri_config_rep J H T c P" by (rule ri_config_public_rep, rule cp, rule ext, rule fj, rule c)
  show ?thesis unfolding yy by (rule ri_config_class_member, rule rep)
qed

lemma ri_public_extension_exists_unique:
  assumes x: "X \<in> ri_config_carrier G H T" and ext: "ri_ctx_extends G J" and fj: "finite (dom J)"
  shows "\<exists>!Y. ri_public_extension G H T J X Y"
proof -
  have ex: "\<exists>Y. ri_public_extension G H T J X Y"
    by (rule ri_public_extension_total, rule x, rule ext, rule fj)
  from ex obtain Y where y: "ri_public_extension G H T J X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y])
    show "ri_public_extension G H T J X Y" by (rule y)
  next
    fix Z assume z: "ri_public_extension G H T J X Z"
    show "Z = Y" by (rule ri_public_extension_unique, rule z, rule y)
  qed
qed


section \<open>Handle Extension Lifting\<close>

(* Source theory: RI_Handle_Extension_Lifting (v1.1.0). Original body follows. *)

text \<open>Raw A-BOut lifting with the newly introduced semantic handle
fixed. The concrete bound name is not fixed: the source refresh moves it
along with the derivative. Quotienting the handle binder itself belongs
to the later HRes layer.\<close>

lemma ri_bout_endpoint:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep: "ri_config_rep G H T c P" and h: "h \<notin> dom H"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIABOut a m K) Q"
  shows "ri_config_rep G (H(h := Some K)) T (c(h := m)) Q"
proof -
  have label: "ri_action_wf (ri_chart_env G H c) T (RIABOut a m K)"
    by (rule ri_lts_label, rule step)
  have fresh: "m \<notin> dom (ri_chart_env G H c)"
    by (fact label[unfolded ri_action_wf.simps, THEN conjunct2])
  have ok: "ri_chart_ok G H c" by (rule ri_config_rep_chart, rule rep)
  have chart: "ri_chart_ok G (H(h := Some K)) (c(h := m))"
    by (rule ri_chart_handle_single, rule ok, rule h, rule fresh)
  have env: "ri_chart_env G (H(h := Some K)) (c(h := m)) = (ri_chart_env G H c)(m := Some K)"
    by (rule ri_chart_handle_single_env, rule ok, rule h, rule fresh)
  have body: "ri_proc_wf ((ri_chart_env G H c)(m := Some K)) T Q"
    using ri_lts_subject[OF step] by (simp only: ri_action_nctx.simps ri_action_vctx.simps)
  have wf: "ri_proc_wf (ri_chart_env G (H(h := Some K)) (c(h := m))) T Q"
    unfolding env by (fact body)
  show ?thesis unfolding ri_config_rep_def
    by (rule conjI, rule ri_world_ext_handle, rule ri_config_rep_world, rule rep,
        rule conjI, rule chart, rule wf)
qed

lemma ri_nin_endpoint:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep: "ri_config_rep G H T c P"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a m K) Q"
  shows "ri_config_rep (G(m := Some K)) H T c Q"
proof -
  have label: "ri_action_wf (ri_chart_env G H c) T (RIANIn a m K)"
    by (rule ri_lts_label, rule step)
  have fresh: "m \<notin> dom (ri_chart_env G H c)"
    by (fact label[unfolded ri_action_wf.simps, THEN conjunct2])
  have ok: "ri_chart_ok G H c" by (rule ri_config_rep_chart, rule rep)
  have chart: "ri_chart_ok (G(m := Some K)) H c"
    by (rule ri_chart_public_single, rule ok, rule fresh)
  have env: "ri_chart_env (G(m := Some K)) H c = (ri_chart_env G H c)(m := Some K)"
    by (rule ri_chart_public_single_env, rule fresh)
  have body: "ri_proc_wf ((ri_chart_env G H c)(m := Some K)) T Q"
    using ri_lts_subject[OF step] by (simp only: ri_action_nctx.simps ri_action_vctx.simps)
  have wf: "ri_proc_wf (ri_chart_env (G(m := Some K)) H c) T Q"
    unfolding env by (fact body)
  have fg: "finite (dom (G(m := Some K)))"
    by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), rule ri_config_rep_world, rule rep)
  show ?thesis unfolding ri_config_rep_def
    by (rule conjI, rule ri_world_ext_public, rule ri_config_rep_world, rule rep, rule fg,
        rule conjI, rule chart, rule wf)
qed

lemma ri_bout_step_refresh:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_chart_refresh G H T c d p" and c: "ri_chart_ok G H c" and d: "ri_chart_ok G H d"
    and u: "u \<in> ri_refs G H"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
  shows "ri_lts k (ri_chart_env G H d) T (p \<bullet> P)
    (RIABOut (ri_realize_ref d u) (p \<bullet> m) K) (p \<bullet> Q)"
proof -
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d"
    by (rule ri_chart_refresh_env, rule r, rule c, rule d)
  have vals: "p \<bullet> T = T"
    by (rule ri_base_contexts_fixed(2), fact r[unfolded ri_chart_refresh_def, THEN conjunct1])
  have ref: "p \<bullet> ri_realize_ref c u = ri_realize_ref d u"
    by (rule ri_chart_refresh_ref, rule r, rule u)
  have moved: "ri_lts k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P)
    (ri_action_move p (RIABOut (ri_realize_ref c u) m K)) (p \<bullet> Q)"
    by (rule ri_lts_move_forward, rule step)
  show ?thesis by (fact moved[unfolded env vals ri_action_move.simps ref])
qed

lemma ri_bout_orbit_step:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes orb: "ri_config_orbit G H T c P d R" and u: "u \<in> ri_refs G H"
    and h: "h \<notin> dom H"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
  shows "\<exists>n S. ri_lts k (ri_chart_env G H d) T R (RIABOut (ri_realize_ref d u) n K) S \<and>
    ri_config_orbit G (H(h := Some K)) T (c(h := m)) Q (d(h := n)) S"
proof -
  from orb obtain p where cp: "ri_config_rep G H T c P" and dr: "ri_config_rep G H T d R"
    and r: "ri_chart_refresh G H T c d p" and sc: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) R"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, rule cp)
  have d: "ri_chart_ok G H d" by (rule ri_config_rep_chart, rule dr)
  let ?E = "ri_chart_env G H d"
  let ?l = "(RIABOut (ri_realize_ref d u) (p \<bullet> m) K :: 'd ri_action)"
  have moved: "ri_lts k ?E T (p \<bullet> P) ?l (p \<bullet> Q)"
    by (rule ri_bout_step_refresh, rule r, rule c, rule d, rule u, rule step)
  have body: "ri_proc_wf (ri_action_nctx ?E ?l) (ri_action_vctx ?E T ?l) (p \<bullet> Q)"
    by (rule ri_lts_subject, rule moved)
  have post: "ri_sc (ri_action_nctx ?E ?l) (ri_action_vctx ?E T ?l) (p \<bullet> Q) (p \<bullet> Q)"
    by (rule ri_sc.SCRef, rule body)
  have form: "ri_lts_ok ?E T R ?l (p \<bullet> Q)"
    unfolding ri_lts_ok_def
    by (rule conjI, rule ri_config_rep_proc, rule dr, rule conjI, rule ri_lts_label, rule moved, rule body)
  have st: "ri_lts k ?E T R ?l (p \<bullet> Q)"
    by (rule ri_lts.LCong, rule ri_sc.SCSym, rule sc, rule moved, rule post, rule form)
  have cq: "ri_config_rep G (H(h := Some K)) T (c(h := m)) Q"
    by (rule ri_bout_endpoint, rule cp, rule h, rule step)
  have ds: "ri_config_rep G (H(h := Some K)) T (d(h := p \<bullet> m)) (p \<bullet> Q)"
    by (rule ri_bout_endpoint, rule dr, rule h, rule st)
  have refresh: "ri_chart_refresh G (H(h := Some K)) T (c(h := m)) (d(h := p \<bullet> m)) p"
    by (rule ri_chart_refresh_handle_single, rule r)
  have target: "ri_config_orbit G (H(h := Some K)) T (c(h := m)) Q (d(h := p \<bullet> m)) (p \<bullet> Q)"
    by (rule ri_config_refresh_rep, rule cq, rule ri_config_rep_chart, rule ds, rule refresh)
  show ?thesis
    by (rule exI[where x="p \<bullet> m"], rule exI[where x="p \<bullet> Q"], rule conjI, rule st, rule target)
qed

definition ri_bout_class_step :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow>
    'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'd ri_kind \<Rightarrow>
    ri_handle \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_bout_class_step k G H T X u K h Y \<longleftrightarrow>
    u \<in> ri_refs G H \<and> h \<notin> dom H \<and>
    (\<exists>c P m Q. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P \<and>
      ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
      Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q)"

lemma ri_bout_class_step_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and u: "u \<in> ri_refs G H" and h: "h \<notin> dom H"
  shows "ri_bout_class_step k G H T (ri_config_class G H T c P) u K h Y \<longleftrightarrow>
    (\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
      Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q)"
proof (rule iffI)
  assume cl: "ri_bout_class_step k G H T (ri_config_class G H T c P) u K h Y"
  from cl obtain d R n S where dr: "ri_config_rep G H T d R"
    and eq: "ri_config_class G H T c P = ri_config_class G H T d R"
    and st: "ri_lts k (ri_chart_env G H d) T R (RIABOut (ri_realize_ref d u) n K) S"
    and y: "Y = ri_config_class G (H(h := Some K)) T (d(h := n)) S"
    unfolding ri_bout_class_step_def by (elim conjE exE)
  have orb: "ri_config_orbit G H T c P d R"
    by (rule ri_config_class_eq[THEN iffD1], rule cp, rule dr, rule eq)
  have ex: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
    ri_config_orbit G (H(h := Some K)) T (d(h := n)) S (c(h := m)) Q"
    by (rule ri_bout_orbit_step, rule ri_config_orbit_sym, rule orb, rule u, rule h, rule st)
  from ex obtain m Q where step: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
    and target: "ri_config_orbit G (H(h := Some K)) T (d(h := n)) S (c(h := m)) Q"
    by (elim exE conjE)
  have equal: "ri_config_class G (H(h := Some K)) T (d(h := n)) S =
    ri_config_class G (H(h := Some K)) T (c(h := m)) Q"
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), rule target,
        rule ri_config_orbit_rep(2), rule target, rule target)
  have y': "Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q"
    by (rule trans, rule y, rule equal)
  show "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
      Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q"
    by (rule exI[where x=m], rule exI[where x=Q], rule conjI, rule step, rule y')
next
  assume ex: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
    Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q"
  from ex obtain m Q where st: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
    and y: "Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q" by (elim exE conjE)
  show "ri_bout_class_step k G H T (ri_config_class G H T c P) u K h Y"
    unfolding ri_bout_class_step_def
    by (rule conjI, rule u, rule conjI, rule h, rule exI[where x=c], rule exI[where x=P],
        rule exI[where x=m], rule exI[where x=Q], rule conjI, rule cp, rule conjI, rule refl,
        rule conjI, rule st, rule y)
qed

lemma ri_bout_class_target:
  assumes st: "ri_bout_class_step k G H T X u K h Y"
  shows "Y \<in> ri_config_carrier G (H(h := Some K)) T"
proof -
  from st obtain c P m Q where cp: "ri_config_rep G H T c P" and h: "h \<notin> dom H"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
    and y: "Y = ri_config_class G (H(h := Some K)) T (c(h := m)) Q"
    unfolding ri_bout_class_step_def by (elim conjE exE)
  have rep: "ri_config_rep G (H(h := Some K)) T (c(h := m)) Q"
    by (rule ri_bout_endpoint, rule cp, rule h, rule step)
  show ?thesis unfolding y by (rule ri_config_class_member, rule rep)
qed


section \<open>Handle Restriction\<close>

(* Source theory: RI_Handle_Restriction (v1.1.0). Original body follows. *)

text \<open>One-coordinate restriction (the sealing building block).
A total chart is restricted by interpreting it on the smaller domain;
no arbitrary value outside that domain has semantic significance.
The full enumeration-independent Chart-Restriction and promotion
operations are not asserted by this file.\<close>

lemma ri_chart_handle_shrink:
  assumes ok: "ri_chart_ok G (H(h := Some K)) c"
  shows "ri_chart_ok G H c"
proof -
  note inj = ok[unfolded ri_chart_ok_def, THEN conjunct1]
  note dis = ok[unfolded ri_chart_ok_def, THEN conjunct2]
  have sub: "dom H \<subseteq> dom (H(h := Some K))"
    unfolding ri_scope_dom_update
  proof (rule subsetI)
    fix a :: ri_handle
    assume a: "a \<in> dom H"
    show "a \<in> insert h (dom H)" by (rule insertI2, fact a)
  qed
  have inj': "inj_on c (dom H)"
  proof (rule inj_onI)
    fix a b :: ri_handle
    assume a: "a \<in> dom H" and b: "b \<in> dom H" and eq: "c a = c b"
    have aa: "a \<in> dom (H(h := Some K))" by (rule subsetD, rule sub, rule a)
    have bb: "b \<in> dom (H(h := Some K))" by (rule subsetD, rule sub, rule b)
    show "a = b" by (rule inj_onD, rule inj, rule eq, rule aa, rule bb)
  qed
  have im: "c ` dom H \<subseteq> c ` dom (H(h := Some K))" by (rule image_mono, rule sub)
  have dis': "c ` dom H \<inter> dom G = {}" using im dis by auto
  show ?thesis unfolding ri_chart_ok_def by (rule conjI, rule inj', rule dis')
qed

lemma ri_chart_handle_shrink_fresh:
  assumes ok: "ri_chart_ok G (H(h := Some K)) c" and h: "h \<notin> dom H"
  shows "c h \<notin> dom (ri_chart_env G H c)"
proof -
  note inj = ok[unfolded ri_chart_ok_def, THEN conjunct1]
  note dis = ok[unfolded ri_chart_ok_def, THEN conjunct2]
  have hm: "h \<in> dom (H(h := Some K))" unfolding ri_scope_dom_update by simp
  have ch: "c h \<in> c ` dom (H(h := Some K))" by (rule imageI, rule hm)
  have ng: "c h \<notin> dom G" using dis ch by auto
  have ni: "c h \<notin> c ` dom H"
  proof (rule notI)
    assume im: "c h \<in> c ` dom H"
    from im obtain j where j: "j \<in> dom H" and eq: "c h = c j" by (elim imageE)
    have jm: "j \<in> dom (H(h := Some K))" unfolding ri_scope_dom_update by (rule insertI2, rule j)
    have hj: "h = j" by (rule inj_onD, rule inj, rule eq, rule hm, rule jm)
    have bad: "h \<in> dom H" unfolding hj by (fact j)
    show False using bad h by contradiction
  qed
  show ?thesis unfolding ri_chart_env_dom using ng ni by simp
qed

lemma ri_chart_handle_shrink_env:
  assumes ok: "ri_chart_ok G (H(h := Some K)) c" and h: "h \<notin> dom H"
  shows "ri_chart_env G (H(h := Some K)) c = (ri_chart_env G H c)(c h := Some K)"
proof -
  have small: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, rule ok)
  have fr: "c h \<notin> dom (ri_chart_env G H c)" by (rule ri_chart_handle_shrink_fresh, rule ok, rule h)
  have env: "ri_chart_env G (H(h := Some K)) (c(h := c h)) = (ri_chart_env G H c)(c h := Some K)"
    by (rule ri_chart_handle_single_env, rule small, rule h, rule fr)
  have same: "c(h := c h) = c" by (rule ext) simp
  show ?thesis by (fact env[unfolded same])
qed

lemma ri_chart_refresh_handle_shrink:
  assumes r: "ri_chart_refresh G (H(h := Some K)) T c d p"
  shows "ri_chart_refresh G H T c d p"
proof -
  note pts = r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct1]
  have small: "\<forall>a\<in>dom H. p \<bullet> c a = d a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom H"
    have at: "a \<in> dom (H(h := Some K))" unfolding ri_scope_dom_update by (rule insertI2, rule a)
    show "p \<bullet> c a = d a" by (rule bspec, rule pts, rule at)
  qed
  show ?thesis unfolding ri_chart_refresh_def
    by (rule conjI, fact r[unfolded ri_chart_refresh_def, THEN conjunct1], rule conjI, rule small,
        fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
qed

lemma ri_config_seal_rep:
  assumes rep: "ri_config_rep G (H(h := Some K)) T c P" and h: "h \<notin> dom H"
  shows "ri_config_rep G H T c (RIPNew (c h) K P)"
proof -
  have w: "ri_world_wf G (H(h := Some K)) T" by (rule ri_config_rep_world, rule rep)
  have fg: "finite (dom G)" by (rule ri_world_finite_parts(1), rule w)
  have ft: "finite (dom T)" by (rule ri_world_finite_parts(3), rule w)
  have fin: "finite (dom (H(h := Some K)))" by (rule ri_world_finite_parts(2), rule w)
  have fh: "finite (dom H)" using fin unfolding ri_scope_dom_update by simp
  have ok: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, rule rep)
  have small: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, rule ok)
  have fr: "c h \<notin> dom (ri_chart_env G H c)" by (rule ri_chart_handle_shrink_fresh, rule ok, rule h)
  have env: "ri_chart_env G (H(h := Some K)) c = (ri_chart_env G H c)(c h := Some K)"
    by (rule ri_chart_handle_shrink_env, rule ok, rule h)
  have body: "ri_proc_wf (ri_chart_env G (H(h := Some K)) c) T P" by (rule ri_config_rep_proc, rule rep)
  have wf: "ri_proc_wf (ri_chart_env G H c) T (RIPNew (c h) K P)"
    by (rule ri_proc_wf.WFNew, rule ri_chart_env_finite, rule fg, rule fh, rule ft, rule fr,
        fact body[unfolded env])
  have world: "ri_world_wf G H T" unfolding ri_world_wf_def
    by (rule conjI, rule fg, rule conjI, rule fh, rule ft)
  show ?thesis unfolding ri_config_rep_def by (rule conjI, rule world, rule conjI, rule small, rule wf)
qed

lemma ri_config_seal_orbit:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes orb: "ri_config_orbit G (H(h := Some K)) T c P d Q" and h: "h \<notin> dom H"
  shows "ri_config_orbit G H T c (RIPNew (c h) K P) d (RIPNew (d h) K Q)"
proof -
  from orb obtain p where cp: "ri_config_rep G (H(h := Some K)) T c P"
    and dq: "ri_config_rep G (H(h := Some K)) T d Q"
    and r: "ri_chart_refresh G (H(h := Some K)) T c d p"
    and sc: "ri_sc (ri_chart_env G (H(h := Some K)) d) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have sp: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, rule cp, rule h)
  have sq: "ri_config_rep G H T d (RIPNew (d h) K Q)" by (rule ri_config_seal_rep, rule dq, rule h)
  have w: "ri_world_wf G H T" by (rule ri_config_rep_world, rule sq)
  have fg: "finite (dom (ri_chart_env G H d))"
    by (rule ri_chart_env_finite, rule ri_world_finite_parts(1), rule w, rule ri_world_finite_parts(2), rule w)
  have ft: "finite (dom T)" by (rule ri_world_finite_parts(3), rule w)
  have ok: "ri_chart_ok G (H(h := Some K)) d" by (rule ri_config_rep_chart, rule dq)
  have fr: "d h \<notin> dom (ri_chart_env G H d)" by (rule ri_chart_handle_shrink_fresh, rule ok, rule h)
  have env: "ri_chart_env G (H(h := Some K)) d = (ri_chart_env G H d)(d h := Some K)"
    by (rule ri_chart_handle_shrink_env, rule ok, rule h)
  have hm: "h \<in> dom (H(h := Some K))" unfolding ri_scope_dom_update by simp
  have at: "p \<bullet> c h = d h"
    by (rule bspec, fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct1], rule hm)
  have sealed: "ri_sc (ri_chart_env G H d) T (RIPNew (d h) K (p \<bullet> P)) (RIPNew (d h) K Q)"
    by (rule ri_sc.SCNew, rule fg, rule ft, rule fr, fact sc[unfolded env])
  have moved: "ri_sc (ri_chart_env G H d) T (p \<bullet> RIPNew (c h) K P) (RIPNew (d h) K Q)"
    unfolding ri_proc.perm_simps permute_pure at by (fact sealed)
  have small: "ri_chart_refresh G H T c d p" by (rule ri_chart_refresh_handle_shrink, rule r)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule sp, rule conjI, rule sq, rule exI[where x=p], rule conjI, rule small, rule moved)
qed

end
