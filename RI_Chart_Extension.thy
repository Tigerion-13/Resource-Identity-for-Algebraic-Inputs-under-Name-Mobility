theory RI_Chart_Extension
  imports RI_Semantic_Demand_Orbit
begin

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

end
