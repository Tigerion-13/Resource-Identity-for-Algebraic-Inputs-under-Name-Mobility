theory RI_Pack_Order
  imports RI_Root_Head_Inversion
    RI_Weak_Contextual_Equivalence
begin

section \<open>Pack Refresh\<close>

(* Source theory: RI_Pack_Refresh (v1.1.0). Original body follows. *)

text \<open>For typed bodies, the trigger condition is exactly a chart
  condition on the concrete declared environment. This permits finite
  nominal refresh without changing the bodies or confusing triggers with
  realizations of handles.\<close>
lemma ri_pack_trigger_chart:
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
  shows "ri_pack_trigger_ok G H c P Q t \<longleftrightarrow> ri_chart_ok (ri_chart_env G H c) H t"
proof -
  have p: "ri_proc_names P \<subseteq> dom (ri_chart_env G H c)" by (rule ri_proc_wf_names, rule ri_config_rep_proc, fact cp)
  have q: "ri_proc_names Q \<subseteq> dom (ri_chart_env G H c)" by (rule ri_proc_wf_names, rule ri_config_rep_proc, fact cq)
  have eq: "ri_pack_forbidden G H c P Q = dom (ri_chart_env G H c)"
    unfolding ri_pack_forbidden_def ri_chart_env_dom using p q unfolding ri_chart_env_dom by blast
  show ?thesis unfolding ri_pack_trigger_ok_def eq ri_chart_ok_def by (rule refl)
qed

lemma ri_pack_env_extends:
  assumes ext: "ri_ctx_extends G J"
  shows "ri_ctx_extends (ri_pack_env G H t) (ri_pack_env J H t)"
  using ext unfolding ri_ctx_extends_def ri_pack_env_def by (auto split: if_splits)

lemma ri_pack_env_perm:
  fixes G :: "'d::fs ri_nctx"
  assumes gp: "p \<bullet> G = G"
    and points: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = u h"
  shows "p \<bullet> ri_pack_env G H t = ri_pack_env G H u"
proof (rule ri_boundary_perm_ext[where p=p])
  fix a :: ri_name
  have old: "(p \<bullet> ri_pack_env G H t) (p \<bullet> a) = ri_pack_env G H t a" by (rule ri_ctx_perm_at)
  have ga0: "(p \<bullet> G) (p \<bullet> a) = G a" by (rule ri_ctx_perm_at)
  have ga: "G (p \<bullet> a) = G a" by (fact ga0[unfolded gp])
  have im: "u ` dom H = (\<lambda>a. p \<bullet> a) ` (t ` dom H)"
    unfolding image_image comp_def by (rule image_cong, rule refl, rule sym, rule points, assumption)
  have hit: "(p \<bullet> a \<in> u ` dom H) = (a \<in> t ` dom H)"
    unfolding im by (rule ri_boundary_perm_mem)
  show "(p \<bullet> ri_pack_env G H t) (p \<bullet> a) = ri_pack_env G H u (p \<bullet> a)"
    unfolding old ri_pack_env_def hit ga by (rule refl)
qed

lemma ri_pack_outputs_perm:
  fixes H :: "'d::fs ri_hctx"
  assumes hs: "set hs \<subseteq> dom H"
    and c_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d h"
    and t_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = u h"
  shows "p \<bullet> (ri_pack_outputs c t hs :: 'd ri_proc) = ri_pack_outputs d u hs"
  using hs
proof (induction hs)
  case Nil show ?case by (simp add: ri_proc.perm_simps)
next
  case (Cons h hs)
  have hm: "h \<in> dom H" and tail: "set hs \<subseteq> dom H" using Cons.prems by auto+
  show ?case unfolding ri_pack_outputs.simps ri_proc.perm_simps
    by (simp only: c_at[OF hm] t_at[OF hm] Cons.IH[OF tail])
qed

lemma ri_pack_restrict_perm:
  fixes H :: "'d::fs ri_hctx"
  assumes hs: "set hs \<subseteq> dom H"
    and c_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d h"
  shows "p \<bullet> ri_pack_restrict H c hs P = ri_pack_restrict H d hs (p \<bullet> P)"
  using hs
proof (induction hs)
  case Nil show ?case by simp
next
  case (Cons h hs)
  have hm: "h \<in> dom H" and tail: "set hs \<subseteq> dom H" using Cons.prems by auto+
  show ?case unfolding ri_pack_restrict.simps ri_proc.perm_simps
    by (simp only: permute_pure c_at[OF hm] Cons.IH[OF tail])
qed

lemma ri_pack_process_perm:
  fixes H :: "'d::fs ri_hctx"
  assumes hs: "set hs \<subseteq> dom H"
    and c_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d h"
    and t_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = u h"
  shows "p \<bullet> ri_pack_process H c t hs P = ri_pack_process H d u hs (p \<bullet> P)"
proof -
  have out: "p \<bullet> (ri_pack_outputs c t hs :: 'd ri_proc) = ri_pack_outputs d u hs"
    by (rule ri_pack_outputs_perm[where H=H], fact hs, fact c_at, fact t_at)
  have restr: "p \<bullet> ri_pack_restrict H c hs (RIPPar (ri_pack_outputs c t hs) P) =
      ri_pack_restrict H d hs (p \<bullet> RIPPar (ri_pack_outputs c t hs) P)"
    by (rule ri_pack_restrict_perm, fact hs, fact c_at)
  show ?thesis unfolding ri_pack_process_def restr ri_proc.perm_simps out by (rule refl)
qed

lemma ri_pack_ewbc_perm:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes gp: "p \<bullet> G = G" and tp: "p \<bullet> T = T" and hs: "set hs \<subseteq> dom H"
    and c_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d h"
    and t_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = u h"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
  shows "ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H d u hs (p \<bullet> P)) (ri_pack_process H d u hs (p \<bullet> Q))"
proof -
  have env: "p \<bullet> ri_pack_env G H t = ri_pack_env G H u"
    by (rule ri_pack_env_perm, fact gp, fact t_at)
  have lp: "p \<bullet> ri_pack_process H c t hs P = ri_pack_process H d u hs (p \<bullet> P)"
    by (rule ri_pack_process_perm, fact hs, fact c_at, fact t_at)
  have lq: "p \<bullet> ri_pack_process H c t hs Q = ri_pack_process H d u hs (p \<bullet> Q)"
    by (rule ri_pack_process_perm, fact hs, fact c_at, fact t_at)
  note moved = ri_weak_equiv_perm_forward[OF ew, where p=p]
  show ?thesis by (fact moved[unfolded env tp lp lq])
qed

text \<open>Trigger-map independence with exactly the same chart, bodies
  and order. In particular this is not just an existence of some fresh map.
  The finite permutation fixes all concrete names of the bodies.\<close>
theorem ri_pack_trigger_change:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and tt: "ri_pack_trigger_ok G H c P Q t" and uu: "ri_pack_trigger_ok G H c P Q u"
    and hs: "set hs \<subseteq> dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
  shows "ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H c u hs P) (ri_pack_process H c u hs Q)"
proof -
  let ?E = "ri_chart_env G H c"
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have tc: "ri_chart_ok ?E H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tt)
  have uc: "ri_chart_ok ?E H u" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact uu)
  have ex: "\<exists>p. ri_chart_refresh ?E H T t u p" by (rule ri_chart_refresh_exists, fact fh, fact tc, fact uc)
  from ex obtain p where ref: "ri_chart_refresh ?E H T t u p" by (elim exE)
  note base = ref[unfolded ri_chart_refresh_def, THEN conjunct1]
  have fixed: "\<And>a. a \<in> dom ?E \<Longrightarrow> p \<bullet> a = a"
    using base unfolding ri_base_fixes_def by blast
  have gp: "p \<bullet> G = G"
  proof (rule ri_boundary_ctx_fixed, rule ballI)
    fix a assume a: "a \<in> dom G"
    have mem: "a \<in> dom ?E" unfolding ri_chart_env_dom using a by blast
    show "p \<bullet> a = a" by (rule fixed, fact mem)
  qed
  have tp: "p \<bullet> T = T" by (rule ri_base_contexts_fixed(2), fact base)
  have pp: "p \<bullet> P = P" by (rule ri_base_proc_fixed, fact base, rule ri_config_rep_proc, fact cp)
  have qp: "p \<bullet> Q = Q" by (rule ri_base_proc_fixed, fact base, rule ri_config_rep_proc, fact cq)
  have c_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = c h"
  proof -
    fix h assume hm: "h \<in> dom H"
    have mem: "c h \<in> dom ?E" unfolding ri_chart_env_dom using hm by blast
    show "p \<bullet> c h = c h" by (rule fixed, fact mem)
  qed
  have t_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = u h"
    using ref unfolding ri_chart_refresh_def by blast
  have moved: "ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H c u hs (p \<bullet> P)) (ri_pack_process H c u hs (p \<bullet> Q))"
    by (rule ri_pack_ewbc_perm[where p=p and c=c and t=t], fact gp, fact tp, fact hs, fact c_at, fact t_at, fact ew)
  show ?thesis by (fact moved[unfolded pp qp])
qed


section \<open>Pack Monotonicity\<close>

(* Source theory: RI_Pack_Monotonicity (v1.1.0). Original body follows. *)

text \<open>Refresh the actual common chart, fixing all public trigger
  names. The output is the SAME pair of old classes, with a new common
  representative and the same enumeration.\<close>
lemma ri_pack_rechart:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and tok: "ri_pack_trigger_ok G H c P Q t"
    and d_ok: "ri_chart_ok (ri_pack_env G H t) H d"
    and hs: "set hs \<subseteq> dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
  shows "\<exists>A B. ri_config_orbit G H T c P d A \<and> ri_config_orbit G H T c Q d B \<and>
    ri_pack_trigger_ok G H d A B t \<and>
    ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H d t hs A) (ri_pack_process H d t hs B)"
proof -
  let ?E = "ri_pack_env G H t"
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have c_ok: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have tdis: "t ` dom H \<inter> (dom G \<union> c ` dom H) = {}"
    using tok unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def by auto
  have c_ext: "ri_chart_ok ?E H c"
    using c_ok tdis unfolding ri_chart_ok_def ri_pack_env_dom by blast
  have ext: "ri_ctx_extends G ?E"
    using tdis unfolding ri_ctx_extends_def ri_pack_env_def dom_def by auto
  have d_small: "ri_chart_ok G H d" by (rule ri_chart_public_shrink, fact ext, fact d_ok)
  have ex: "\<exists>p. ri_chart_refresh ?E H T c d p"
    by (rule ri_chart_refresh_exists, fact fh, fact c_ext, fact d_ok)
  from ex obtain p where ref: "ri_chart_refresh ?E H T c d p" by (elim exE)
  have ref0: "ri_chart_refresh G H T c d p" by (rule ri_chart_refresh_public_shrink, fact ext, fact ref)
  note base = ref[unfolded ri_chart_refresh_def, THEN conjunct1]
  note base0 = ref0[unfolded ri_chart_refresh_def, THEN conjunct1]
  have gp: "p \<bullet> G = G" by (rule ri_base_contexts_fixed(1), fact base0)
  have tp: "p \<bullet> T = T" by (rule ri_base_contexts_fixed(2), fact base0)
  have c_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d h"
    using ref unfolding ri_chart_refresh_def by blast
  have t_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = t h"
  proof -
    fix h assume hm: "h \<in> dom H"
    have mem: "t h \<in> dom ?E" unfolding ri_pack_env_dom using hm by blast
    show "p \<bullet> t h = t h" using base mem unfolding ri_base_fixes_def by blast
  qed
  have op: "ri_config_orbit G H T c P d (p \<bullet> P)" by (rule ri_config_refresh_rep, fact cp, fact d_small, fact ref0)
  have oq: "ri_config_orbit G H T c Q d (p \<bullet> Q)" by (rule ri_config_refresh_rep, fact cq, fact d_small, fact ref0)
  have dp: "ri_config_rep G H T d (p \<bullet> P)" by (rule ri_config_orbit_rep(2), fact op)
  have dq: "ri_config_rep G H T d (p \<bullet> Q)" by (rule ri_config_orbit_rep(2), fact oq)
  have tk: "inj_on t (dom H)" using tok unfolding ri_pack_trigger_ok_def by blast
  have dd: "d ` dom H \<inter> (dom G \<union> t ` dom H) = {}"
    using d_ok unfolding ri_chart_ok_def ri_pack_env_dom by blast
  have t_chart: "ri_chart_ok (ri_chart_env G H d) H t"
    unfolding ri_chart_ok_def ri_chart_env_dom using tk tdis dd by blast
  have tok': "ri_pack_trigger_ok G H d (p \<bullet> P) (p \<bullet> Q) t"
    by (rule ri_pack_trigger_chart[OF dp dq, THEN iffD2], fact t_chart)
  have moved: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H d t hs (p \<bullet> P)) (ri_pack_process H d t hs (p \<bullet> Q))"
    by (rule ri_pack_ewbc_perm[where p=p and c=c and t=t], fact gp, fact tp, fact hs, fact c_at, fact t_at, fact ew)
  show ?thesis by (rule exI[where x="p \<bullet> P"], rule exI[where x="p \<bullet> Q"], rule conjI, fact op, rule conjI, fact oq, rule conjI, fact tok', fact moved)
qed

lemma ri_pack_extension_rep:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and ext: "ri_ctx_extends G J"
    and fj: "finite (dom J)" and cc: "ri_chart_ok J H c"
  shows "ri_public_extension G H T J (ri_config_class G H T c P) (ri_config_class J H T c P)"
  unfolding ri_public_extension_def
  by (rule conjI, fact ext, rule conjI, fact fj, rule exI[where x=c], rule exI[where x=P], rule conjI, fact cp, rule conjI, fact cc, rule conjI, rule refl, rule refl)

text \<open>Full Mon field for the EXISTING Pack candidate. Both families
  of names may collide with the enlarged public domain. First refresh
  triggers while fixing the old bodies, then refresh the handle chart
  while fixing the new triggers. Only then weaken the original EWBC.
  The two prescribed extension endpoints are recovered by graph uniqueness.\<close>
theorem ri_pack_candidate_mon:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_mon_at (ri_pack_candidate k) G H T X Y"
  unfolding ri_nwss_mon_at_def
proof (intro allI impI)
  fix J :: "'d ri_nctx" and X' Y' :: "'d ri_conf_class"
  assume dx: "ri_public_extension G H T J X X'" and dy: "ri_public_extension G H T J Y Y'"
  have ext: "ri_ctx_extends G J" and fj: "finite (dom J)" using dx unfolding ri_public_extension_def by blast+
  from rel obtain c P Q t hs where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    and tok: "ri_pack_trigger_ok G H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have sub: "dom G \<subseteq> dom J" by (rule ri_ctx_extension_domain, fact ext)
  have hsub: "set hs \<subseteq> dom H" unfolding sets by (rule subset_refl)
  let ?A = "ri_pack_env J H c"
  have fa: "finite (dom ?A)" by (rule ri_pack_env_finite, fact fj, fact fh)
  have exu: "\<exists>u. ri_chart_ok ?A H u" by (rule ri_chart_exists, fact fa, fact fh)
  from exu obtain u where uc: "ri_chart_ok ?A H u" by (elim exE)
  have uinj: "inj_on u (dom H)" using uc unfolding ri_chart_ok_def by blast
  have udis: "u ` dom H \<inter> (dom J \<union> c ` dom H) = {}" using uc unfolding ri_chart_ok_def ri_pack_env_dom by blast
  have uold: "ri_chart_ok (ri_chart_env G H c) H u" unfolding ri_chart_ok_def ri_chart_env_dom using uinj udis sub by blast
  have uok: "ri_pack_trigger_ok G H c P Q u" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD2], fact uold)
  have ew_u: "ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H c u hs P) (ri_pack_process H c u hs Q)"
    by (rule ri_pack_trigger_change[where t=t], fact cp, fact cq, fact tok, fact uok, fact hsub, fact ew)
  let ?D = "ri_pack_env J H u"
  have fd: "finite (dom ?D)" by (rule ri_pack_env_finite, fact fj, fact fh)
  have exd: "\<exists>d. ri_chart_ok ?D H d" by (rule ri_chart_exists, fact fd, fact fh)
  from exd obtain d where dc: "ri_chart_ok ?D H d" by (elim exE)
  have dext: "ri_ctx_extends (ri_pack_env G H u) ?D" by (rule ri_pack_env_extends, fact ext)
  have dsmall: "ri_chart_ok (ri_pack_env G H u) H d" by (rule ri_chart_public_shrink, fact dext, fact dc)
  have d_public: "ri_chart_ok J H d" using dc unfolding ri_chart_ok_def ri_pack_env_dom by blast
  have ex_ab: "\<exists>A B. ri_config_orbit G H T c P d A \<and> ri_config_orbit G H T c Q d B \<and>
    ri_pack_trigger_ok G H d A B u \<and>
    ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H d u hs A) (ri_pack_process H d u hs B)"
    by (rule ri_pack_rechart, fact cp, fact cq, fact uok, fact dsmall, fact hsub, fact ew_u)
  from ex_ab obtain A B where op: "ri_config_orbit G H T c P d A" and oq: "ri_config_orbit G H T c Q d B"
    and oldtok: "ri_pack_trigger_ok G H d A B u"
    and ew_d: "ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H d u hs A) (ri_pack_process H d u hs B)" by (elim exE conjE)
  have da: "ri_config_rep G H T d A" by (rule ri_config_orbit_rep(2), fact op)
  have db: "ri_config_rep G H T d B" by (rule ri_config_orbit_rep(2), fact oq)
  have xa: "X = ri_config_class G H T d A" unfolding xx by (rule ri_config_class_eq[THEN iffD2], fact cp, fact da, fact op)
  have yb: "Y = ri_config_class G H T d B" unfolding yy by (rule ri_config_class_eq[THEN iffD2], fact cq, fact db, fact oq)
  have ja: "ri_config_rep J H T d A" by (rule ri_config_public_rep, fact da, fact ext, fact fj, fact d_public)
  have jb: "ri_config_rep J H T d B" by (rule ri_config_public_rep, fact db, fact ext, fact fj, fact d_public)
  have exa: "ri_public_extension G H T J X (ri_config_class J H T d A)" unfolding xa
    by (rule ri_pack_extension_rep, fact da, fact ext, fact fj, fact d_public)
  have exb: "ri_public_extension G H T J Y (ri_config_class J H T d B)" unfolding yb
    by (rule ri_pack_extension_rep, fact db, fact ext, fact fj, fact d_public)
  have x_final: "X' = ri_config_class J H T d A" by (rule ri_public_extension_unique, fact dx, fact exa)
  have y_final: "Y' = ri_config_class J H T d B" by (rule ri_public_extension_unique, fact dy, fact exb)
  have dd: "d ` dom H \<inter> (dom J \<union> u ` dom H) = {}" using dc unfolding ri_chart_ok_def ri_pack_env_dom by blast
  have ut: "ri_chart_ok (ri_chart_env J H d) H u" unfolding ri_chart_ok_def ri_chart_env_dom using dd udis uinj by blast
  have newtok: "ri_pack_trigger_ok J H d A B u" by (rule ri_pack_trigger_chart[OF ja jb, THEN iffD2], fact ut)
  have ew_j: "ri_ewbc k ?D T (ri_pack_process H d u hs A) (ri_pack_process H d u hs B)"
    by (rule ri_ewbc_public_extension, fact ew_d, fact fd, fact dext)
  show "ri_pack_candidate k J H T X' Y'" unfolding ri_pack_candidate_def
    by (rule exI[where x=d], rule exI[where x=A], rule exI[where x=B], rule exI[where x=u], rule exI[where x=hs],
      rule conjI, fact ja, rule conjI, fact jb, rule conjI, fact x_final, rule conjI, fact y_final,
      rule conjI, fact newtok, rule conjI, fact dist, rule conjI, fact sets, fact ew_j)
qed


section \<open>Pack Representative\<close>

(* Source theory: RI_Pack_Representative (v1.1.0). Original body follows. *)

text \<open>Replacement by an actual SC-equivalent representative at
  a fixed chart. Both the packet and all closing binders are preserved.
  The open environment must be the very one used by that enumeration.\<close>
lemma ri_pack_restrict_sc:
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and body: "ri_sc (ri_pack_open_env J H c hs) T P Q"
  shows "ri_sc J T (ri_pack_restrict H c hs P) (ri_pack_restrict H c hs Q)"
  using fj ft dist inj dis decl body
proof (induction hs arbitrary: J)
  case Nil show ?case using Nil.prems(7) by simp
next
  case (Cons h hs)
  obtain K where hk: "H h = Some K" using Cons.prems(6) by (cases "H h") auto
  have nf: "c h \<notin> dom J" using Cons.prems(5) by auto
  have dt: "distinct hs" and ht: "h \<notin> set hs" using Cons.prems(3) by auto+
  have it: "inj_on c (set hs)" using Cons.prems(4) unfolding inj_on_def by auto
  have notin_at: "c h \<notin> c ` set hs" using Cons.prems(4) ht unfolding inj_on_def by auto
  have dtail: "c ` set hs \<inter> dom (J(c h := Some K)) = {}" using Cons.prems(5) notin_at by auto
  have decltail: "\<forall>j\<in>set hs. H j \<noteq> None" using Cons.prems(6) by simp
  have big: "finite (dom (J(c h := Some K)))" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have inner: "ri_sc (ri_pack_open_env (J(c h := Some K)) H c hs) T P Q"
    by (fact Cons.prems(7)[unfolded ri_pack_open_env.simps hk])
  have sc_tail: "ri_sc (J(c h := Some K)) T (ri_pack_restrict H c hs P) (ri_pack_restrict H c hs Q)"
    by (rule Cons.IH, fact big, fact Cons.prems(2), fact dt, fact it, fact dtail, fact decltail, fact inner)
  have sc_at: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c hs P)) (RIPNew (c h) K (ri_pack_restrict H c hs Q))"
    by (rule ri_sc.SCNew, fact Cons.prems(1), fact Cons.prems(2), fact nf, fact sc_tail)
  have kind_eq: "the (H h) = K" using hk by simp
  show ?case unfolding ri_pack_restrict.simps kind_eq by (fact sc_at)
qed

lemma ri_pack_open_extends_chart:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes chart_at: "ri_chart_ok G H c" and tok: "ri_chart_ok (ri_chart_env G H c) H t"
    and dist: "distinct hs" and sets: "set hs = dom H"
  shows "ri_ctx_extends (ri_chart_env G H c) (ri_pack_open_env (ri_pack_env G H t) H c hs)"
  unfolding ri_ctx_extends_def
proof (intro allI impI)
  fix a K assume old: "ri_chart_env G H c a = Some K"
  let ?L = "ri_pack_open_env (ri_pack_env G H t) H c hs"
  have inj: "inj_on c (set hs)" using chart_at unfolding sets ri_chart_ok_def by blast
  have tdis: "t ` dom H \<inter> (dom G \<union> c ` dom H) = {}" using tok unfolding ri_chart_ok_def ri_chart_env_dom by blast
  show "?L a = Some K"
  proof (cases "a \<in> c ` dom H")
    case True
    from True obtain h where hm: "h \<in> dom H" and aa: "a = c h" by (elim imageE)
    have mem: "h \<in> set hs" unfolding sets by (fact hm)
    have eq: "?L (c h) = H h" by (rule ri_pack_open_at, fact dist, fact inj, fact mem)
    have old_eq: "ri_chart_env G H c (c h) = H h" by (rule ri_chart_handle_at, fact chart_at, fact hm)
    have hk: "H h = Some K" by (fact old[unfolded aa old_eq])
    show ?thesis unfolding aa eq by (fact hk)
  next
    case False
    have gm: "a \<in> dom G" using old False unfolding ri_chart_env_def by (auto simp: dom_def split: if_splits)
    have ge: "G a = Some K" using old gm unfolding ri_chart_env_def by simp
    have ta: "a \<notin> t ` dom H" using gm tdis by blast
    have outside: "a \<notin> c ` set hs" unfolding sets by (fact False)
    have eq: "?L a = ri_pack_env G H t a" by (rule ri_pack_open_outside, fact outside)
    show ?thesis unfolding eq ri_pack_env_def using ta ge by simp
  qed
qed

lemma ri_pack_process_sc:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and tok: "ri_chart_ok (ri_chart_env G H c) H t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and sc: "ri_sc (ri_chart_env G H c) T P Q"
  shows "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  note fin = ri_world_finite_parts[OF ri_config_rep_world[OF cp]]
  have fj: "finite (dom ?J)" by (rule ri_pack_env_finite, fact fin(1), fact fin(2))
  have decl: "\<forall>h\<in>set hs. H h \<noteq> None" unfolding sets dom_def by simp
  have fl: "finite (dom ?L)" by (rule ri_pack_open_finite, fact fj, fact decl)
  have inj: "inj_on c (set hs)" using chart_at unfolding sets ri_chart_ok_def by blast
  have cdis: "c ` dom H \<inter> dom G = {}" using chart_at unfolding ri_chart_ok_def by blast
  have tdis: "t ` dom H \<inter> (dom G \<union> c ` dom H) = {}" using tok unfolding ri_chart_ok_def ri_chart_env_dom by blast
  have dis: "c ` set hs \<inter> dom ?J = {}" unfolding sets ri_pack_env_dom using cdis tdis by blast
  have ext: "ri_ctx_extends (ri_chart_env G H c) ?L" by (rule ri_pack_open_extends_chart, fact chart_at, fact tok, fact dist, fact sets)
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have weakened: "ri_sc ?L T P Q" by (rule ri_sc_weaken, fact sc, fact fl, fact fin(3), fact ext, fact tex)
  have rows: "\<forall>h\<in>set hs. ?L (t h) = Some RINameKind \<and> ?L (c h) \<noteq> None"
  proof (rule ballI)
    fix h assume hm: "h \<in> set hs"
    have ht: "h \<in> dom H" using hm unfolding sets by assumption
    have im: "t h \<in> t ` dom H" by (rule imageI, fact ht)
    have out: "t h \<notin> c ` set hs" using im tdis unfolding sets by blast
    have te: "?L (t h) = ?J (t h)" by (rule ri_pack_open_outside, fact out)
    have chan: "?L (t h) = Some RINameKind" unfolding te ri_pack_env_def using im by simp
    have he: "?L (c h) = H h" by (rule ri_pack_open_at, fact dist, fact inj, fact hm)
    have non: "?L (c h) \<noteq> None" unfolding he using ht unfolding dom_def by simp
    show "?L (t h) = Some RINameKind \<and> ?L (c h) \<noteq> None" by (rule conjI, fact chan, fact non)
  qed
  have outputs: "ri_proc_wf ?L T (ri_pack_outputs c t hs)" by (rule ri_pack_outputs_wf, fact fl, fact fin(3), fact rows)
  have body: "ri_sc ?L T (RIPPar (ri_pack_outputs c t hs) P) (RIPPar (ri_pack_outputs c t hs) Q)"
    by (rule ri_sc_par_right, fact outputs, fact weakened)
  show ?thesis unfolding ri_pack_process_def
    by (rule ri_pack_restrict_sc, fact fj, fact fin(3), fact dist, fact inj, fact dis, fact decl, fact body)
qed

text \<open>Fixed-chart class representative independence. This proof
  uses EWBC's already checked transitivity, not Root Full Abstraction.\<close>
theorem ri_pack_same_chart_replace:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and ca: "ri_config_rep G H T c A" and cb: "ri_config_rep G H T c B"
    and pe: "ri_config_class G H T c P = ri_config_class G H T c A"
    and qe: "ri_config_class G H T c Q = ri_config_class G H T c B"
    and tok: "ri_pack_trigger_ok G H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
  shows "ri_pack_trigger_ok G H c A B t"
    and "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs A) (ri_pack_process H c t hs B)"
proof -
  have tc: "ri_chart_ok (ri_chart_env G H c) H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  show "ri_pack_trigger_ok G H c A B t" by (rule ri_pack_trigger_chart[OF ca cb, THEN iffD2], fact tc)
  have po: "ri_config_orbit G H T c P c A" by (rule ri_config_class_eq[THEN iffD1], fact cp, fact ca, fact pe)
  have qo: "ri_config_orbit G H T c Q c B" by (rule ri_config_class_eq[THEN iffD1], fact cq, fact cb, fact qe)
  have ps: "ri_sc (ri_chart_env G H c) T P A" by (rule ri_config_orbit_same_chart, fact po)
  have qs: "ri_sc (ri_chart_env G H c) T Q B" by (rule ri_config_orbit_same_chart, fact qo)
  have pa: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs A)"
    by (rule ri_pack_process_sc, fact cp, fact ca, fact tc, fact dist, fact sets, fact ps)
  have qb: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs Q) (ri_pack_process H c t hs B)"
    by (rule ri_pack_process_sc, fact cq, fact cb, fact tc, fact dist, fact sets, fact qs)
  have left_at: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs A) (ri_pack_process H c t hs P)"
    by (rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact pa)
  have right_at: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs Q) (ri_pack_process H c t hs B)"
    by (rule ri_sc_weak_equiv, fact qb)
  have mid: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs A) (ri_pack_process H c t hs Q)"
    by (rule ri_weak_equiv_trans, fact left_at, fact ew)
  show "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs A) (ri_pack_process H c t hs B)"
    by (rule ri_weak_equiv_trans, fact mid, fact right_at)
qed


text \<open>Arbitrary common chart and trigger map, with the original
  enumeration retained. A temporary trigger map avoids BOTH charts.
  The two input class equalities are retained, not replaced by new classes.\<close>
theorem ri_pack_change_representation:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and da: "ri_config_rep G H T d A" and db: "ri_config_rep G H T d B"
    and pe: "ri_config_class G H T c P = ri_config_class G H T d A"
    and qe: "ri_config_class G H T c Q = ri_config_class G H T d B"
    and tok: "ri_pack_trigger_ok G H c P Q t" and vok: "ri_pack_trigger_ok G H d A B v"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
  shows "ri_ewbc k (ri_pack_env G H v) T (ri_pack_process H d v hs A) (ri_pack_process H d v hs B)"
proof -
  let ?E = "ri_pack_env (ri_pack_env G H c) H d"
  note fin = ri_world_finite_parts[OF ri_config_rep_world[OF cp]]
  have f0: "finite (dom (ri_pack_env G H c))" by (rule ri_pack_env_finite, fact fin(1), fact fin(2))
  have fe: "finite (dom ?E)" by (rule ri_pack_env_finite, fact f0, fact fin(2))
  have hsub: "set hs \<subseteq> dom H" unfolding sets by (rule subset_refl)
  from ri_chart_exists[OF fe fin(2)] obtain u where uc: "ri_chart_ok ?E H u" by (elim exE)
  have uinj: "inj_on u (dom H)" using uc unfolding ri_chart_ok_def by blast
  have dis: "u ` dom H \<inter> (dom G \<union> c ` dom H \<union> d ` dom H) = {}"
    using uc unfolding ri_chart_ok_def ri_pack_env_dom by blast
  have uold: "ri_chart_ok (ri_chart_env G H c) H u" unfolding ri_chart_ok_def ri_chart_env_dom using uinj dis by blast
  have uok: "ri_pack_trigger_ok G H c P Q u" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD2], fact uold)
  have ew_u: "ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H c u hs P) (ri_pack_process H c u hs Q)"
    by (rule ri_pack_trigger_change[where t=t], fact cp, fact cq, fact tok, fact uok, fact hsub, fact ew)
  have d0: "ri_chart_ok G H d" by (rule ri_config_rep_chart, fact da)
  have d_ok: "ri_chart_ok (ri_pack_env G H u) H d" using d0 dis unfolding ri_chart_ok_def ri_pack_env_dom by blast
  have ex_ab: "\<exists>L M. ri_config_orbit G H T c P d L \<and> ri_config_orbit G H T c Q d M \<and>
    ri_pack_trigger_ok G H d L M u \<and>
    ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H d u hs L) (ri_pack_process H d u hs M)"
    by (rule ri_pack_rechart, fact cp, fact cq, fact uok, fact d_ok, fact hsub, fact ew_u)
  from ex_ab obtain L M where op: "ri_config_orbit G H T c P d L" and oq: "ri_config_orbit G H T c Q d M"
    and ut: "ri_pack_trigger_ok G H d L M u"
    and ew_d: "ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H d u hs L) (ri_pack_process H d u hs M)" by (elim exE conjE)
  have dl: "ri_config_rep G H T d L" by (rule ri_config_orbit_rep(2), fact op)
  have dm: "ri_config_rep G H T d M" by (rule ri_config_orbit_rep(2), fact oq)
  have pl: "ri_config_class G H T c P = ri_config_class G H T d L" by (rule ri_config_class_eq[THEN iffD2], fact cp, fact dl, fact op)
  have qm: "ri_config_class G H T c Q = ri_config_class G H T d M" by (rule ri_config_class_eq[THEN iffD2], fact cq, fact dm, fact oq)
  have la: "ri_config_class G H T d L = ri_config_class G H T d A" by (rule trans, fact pl[symmetric], fact pe)
  have mb: "ri_config_class G H T d M = ri_config_class G H T d B" by (rule trans, fact qm[symmetric], fact qe)
  have u_chart: "ri_chart_ok (ri_chart_env G H d) H u"
    by (rule ri_pack_trigger_chart[OF dl dm, THEN iffD1], fact ut)
  have uab: "ri_pack_trigger_ok G H d A B u"
    by (rule ri_pack_trigger_chart[OF da db, THEN iffD2], fact u_chart)
  have ew_ab: "ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H d u hs A) (ri_pack_process H d u hs B)"
    by (rule ri_pack_same_chart_replace(2)[where P=L and Q=M], fact dl, fact dm, fact da, fact db, fact la, fact mb, fact ut, fact dist, fact sets, fact ew_d)
  show ?thesis by (rule ri_pack_trigger_change[where t=u], fact da, fact db, fact uab, fact vok, fact hsub, fact ew_ab)
qed


section \<open>Pack World Action\<close>

(* Source theory: RI_Pack_World_Action (v1.1.0). Original body follows. *)

text \<open>Transport the entire Pack witness along a world isomorphism.
  The handle enumeration is mapped, not sorted or chosen again. The
  concrete permutation acts on trigger names as well as chart names.\<close>
lemma ri_pack_world_public_perm:
  assumes iso: "ri_world_iso G H J L f g" and real: "ri_iso_realizes G H f g c d p"
  shows "p \<bullet> G = J"
proof (rule ri_boundary_perm_ext[where p=p])
  fix a :: ri_name
  have at: "(p \<bullet> G) (p \<bullet> a) = G a" by (rule ri_ctx_perm_at)
  have pub: "\<And>b. b \<in> dom G \<Longrightarrow> p \<bullet> b = f b"
  proof -
    fix b assume bm: "b \<in> dom G"
    have ref: "RIPublic b \<in> ri_refs G H" unfolding ri_refs_def by (rule UnI1, rule imageI, fact bm)
    note eq = ri_iso_realizes_at[OF real ref]
    show "p \<bullet> b = f b" by (fact eq[unfolded ri_realize_ref.simps ri_iso_ref.simps])
  qed
  have img: "dom J = (\<lambda>b. p \<bullet> b) ` dom G"
  proof -
    have im: "f ` dom G = dom J" using ri_world_iso_parts(1)[OF iso] unfolding bij_betw_def by blast
    have eq: "(\<lambda>b. p \<bullet> b) ` dom G = f ` dom G" by (rule image_cong, rule refl, rule pub, assumption)
    show ?thesis by (rule trans, fact im[symmetric], fact eq[symmetric])
  qed
  show "(p \<bullet> G) (p \<bullet> a) = J (p \<bullet> a)"
  proof (cases "a \<in> dom G")
    case True
    have kind: "J (f a) = G a" using ri_world_iso_parts(3)[OF iso] True by blast
    have rhs: "J (p \<bullet> a) = G a"
      unfolding pub[OF True] by (rule kind)
    show ?thesis by (rule trans, fact at, rule sym, fact rhs)
  next
    case False
    have nf: "p \<bullet> a \<notin> dom J" unfolding img ri_boundary_perm_mem by (fact False)
    show ?thesis unfolding at using False nf unfolding dom_def by auto
  qed
qed

lemma ri_pack_world_trigger_point:
  fixes g :: "ri_handle \<Rightarrow> ri_handle" and t :: ri_chart
  assumes inj: "inj_on g A" and hm: "h \<in> A"
  shows "p \<bullet> t (inv_into A g (g h)) = p \<bullet> t h"
proof -
  have inv: "inv_into A g (g h) = h" by (rule inv_into_f_f, fact inj, fact hm)
  show ?thesis unfolding inv by (rule refl)
qed

lemma ri_pack_world_trigger_image:
  fixes g :: "ri_handle \<Rightarrow> ri_handle" and t :: ri_chart
  assumes bij: "bij_betw g A B"
  shows "(\<lambda>h. p \<bullet> t (inv_into A g h)) ` B = (\<lambda>a. p \<bullet> a) ` (t ` A)"
proof -
  have inj: "inj_on g A" and im: "g ` A = B" using bij unfolding bij_betw_def by blast+
  show ?thesis unfolding im[symmetric] image_image comp_def
  proof (rule image_cong, rule refl)
    fix x :: ri_handle
    assume xm: "x \<in> A"
    have inv: "inv_into A g (g x) = x" by (rule inv_into_f_f, fact inj, fact xm)
    show "p \<bullet> t (inv_into A g (g x)) = p \<bullet> t x"
      unfolding inv by (rule refl)
  qed
qed

lemma ri_pack_world_env:
  assumes gp: "p \<bullet> G = J" and im: "u ` dom L = (\<lambda>a. p \<bullet> a) ` (t ` dom H)"
  shows "p \<bullet> ri_pack_env G H t = ri_pack_env J L u"
proof (rule ri_boundary_perm_ext[where p=p])
  fix a :: ri_name
  have old: "(p \<bullet> ri_pack_env G H t) (p \<bullet> a) = ri_pack_env G H t a" by (rule ri_ctx_perm_at)
  have ga0: "(p \<bullet> G) (p \<bullet> a) = G a" by (rule ri_ctx_perm_at)
  have ga: "J (p \<bullet> a) = G a" by (fact ga0[unfolded gp])
  have hit: "(p \<bullet> a \<in> u ` dom L) = (a \<in> t ` dom H)" unfolding im by (rule ri_boundary_perm_mem)
  show "(p \<bullet> ri_pack_env G H t) (p \<bullet> a) = ri_pack_env J L u (p \<bullet> a)"
    unfolding old ri_pack_env_def hit ga by (rule refl)
qed

lemma ri_pack_world_outputs:
  fixes H :: "'d::fs ri_hctx"
  assumes sub: "set hs \<subseteq> dom H"
    and coords: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d (g h)"
    and triggers: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = u (g h)"
  shows "p \<bullet> (ri_pack_outputs c t hs :: 'd ri_proc) = ri_pack_outputs d u (map g hs)"
  using sub
proof (induction hs)
  case Nil show ?case by (simp add: ri_proc.perm_simps)
next
  case (Cons h hs)
  have hm: "h \<in> dom H" and tail: "set hs \<subseteq> dom H" using Cons.prems by auto+
  show ?case by (simp only: list.map ri_pack_outputs.simps ri_proc.perm_simps coords[OF hm] triggers[OF hm] Cons.IH[OF tail])
qed

lemma ri_pack_world_restrict:
  fixes H :: "'d::fs ri_hctx"
  assumes sub: "set hs \<subseteq> dom H"
    and coords: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d (g h)"
    and kinds: "\<And>h. h \<in> dom H \<Longrightarrow> L (g h) = H h"
  shows "p \<bullet> ri_pack_restrict H c hs P = ri_pack_restrict L d (map g hs) (p \<bullet> P)"
  using sub
proof (induction hs)
  case Nil show ?case by simp
next
  case (Cons h hs)
  have hm: "h \<in> dom H" and tail: "set hs \<subseteq> dom H" using Cons.prems by auto+
  show ?case by (simp only: list.map ri_pack_restrict.simps ri_proc.perm_simps permute_pure coords[OF hm] kinds[OF hm] Cons.IH[OF tail])
qed

lemma ri_pack_world_process:
  fixes H :: "'d::fs ri_hctx"
  assumes sub: "set hs \<subseteq> dom H"
    and coords: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d (g h)"
    and triggers: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = u (g h)"
    and kinds: "\<And>h. h \<in> dom H \<Longrightarrow> L (g h) = H h"
  shows "p \<bullet> ri_pack_process H c t hs P = ri_pack_process L d u (map g hs) (p \<bullet> P)"
proof -
  have out: "p \<bullet> (ri_pack_outputs c t hs :: 'd ri_proc) = ri_pack_outputs d u (map g hs)"
    by (rule ri_pack_world_outputs[where H=H], fact sub, fact coords, fact triggers)
  have restr: "p \<bullet> ri_pack_restrict H c hs (RIPPar (ri_pack_outputs c t hs) P) =
      ri_pack_restrict L d (map g hs) (p \<bullet> RIPPar (ri_pack_outputs c t hs) P)"
    by (rule ri_pack_world_restrict, fact sub, fact coords, fact kinds)
  show ?thesis unfolding ri_pack_process_def restr ri_proc.perm_simps out by (rule refl)
qed

lemma ri_pack_world_trigger_ok:
  fixes G :: "'d::fs ri_nctx"
  assumes iso: "ri_world_iso G H J L f g" and real: "ri_iso_realizes G H f g c d p"
    and old: "ri_chart_ok (ri_chart_env G H c) H t"
    and points: "\<And>h. h \<in> dom H \<Longrightarrow> u (g h) = p \<bullet> t h"
    and im: "u ` dom L = (\<lambda>a. p \<bullet> a) ` (t ` dom H)"
  shows "ri_chart_ok (ri_chart_env J L d) L u"
proof -
  have ginj: "inj_on g (dom H)" and gim: "g ` dom H = dom L" using ri_world_iso_parts(2)[OF iso] unfolding bij_betw_def by blast+
  have tinj: "inj_on t (dom H)" and dis: "t ` dom H \<inter> dom (ri_chart_env G H c) = {}" using old unfolding ri_chart_ok_def by blast+
  have ui: "inj_on u (dom L)"
  proof (rule inj_onI)
    fix j l assume jm: "j \<in> dom L" and lm: "l \<in> dom L" and eq: "u j = u l"
    obtain h h' where hm: "h \<in> dom H" and hm': "h' \<in> dom H" and j: "j = g h" and l: "l = g h'" using jm lm gim by blast
    have ep: "p \<bullet> t h = p \<bullet> t h'" by (fact eq[unfolded j l points[OF hm] points[OF hm']])
    have et: "t h = t h'" by (rule ri_boundary_perm_eq[THEN iffD1], fact ep)
    have same: "h = h'" by (rule inj_onD, fact tinj, fact et, fact hm, fact hm')
    show "j = l" unfolding j l same by (rule refl)
  qed
  have nd: "u ` dom L \<inter> dom (ri_chart_env J L d) = {}"
    unfolding im ri_iso_realizes_domain[OF iso real]
    by (rule ri_boundary_perm_disjoint[THEN iffD2], fact dis)
  show ?thesis unfolding ri_chart_ok_def by (rule conjI, fact ui, fact nd)
qed

theorem ri_pack_candidate_world:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_world_at (ri_pack_candidate k) G H T X Y"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J L f g A B
  assume ax: "ri_world_action G H T J L f g X A" and ay: "ri_world_action G H T J L f g Y B"
  from rel obtain c P Q t hs where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    and tok: "ri_pack_trigger_ok G H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" using ax unfolding ri_world_action_def by blast
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have target_world: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact world_at)
  obtain d where dc: "ri_chart_ok J L d" using ri_chart_exists[OF ri_world_finite_parts(1)[OF target_world] ri_world_finite_parts(2)[OF target_world]] by (elim exE)
  obtain p where real: "ri_iso_realizes G H f g c d p"
    using ri_iso_realizes_exists[OF iso world_at ri_config_rep_chart[OF cp] dc] by (elim exE)
  let ?u = "\<lambda>h. p \<bullet> t (inv_into (dom H) g h)"
  let ?hs = "map g hs"
  let ?P = "p \<bullet> P"
  let ?Q = "p \<bullet> Q"
  have bij: "bij_betw g (dom H) (dom L)" by (rule ri_world_iso_parts(2), fact iso)
  have ginj: "inj_on g (dom H)" and gim: "g ` dom H = dom L" using bij unfolding bij_betw_def by blast+
  have point: "\<And>h. h \<in> dom H \<Longrightarrow> ?u (g h) = p \<bullet> t h"
  proof -
    fix h :: ri_handle
    assume hm: "h \<in> dom H"
    have inv: "inv_into (dom H) g (g h) = h"
      by (rule inv_into_f_f, fact ginj, fact hm)
    show "?u (g h) = p \<bullet> t h" unfolding inv by (rule refl)
  qed
  have im: "?u ` dom L = (\<lambda>a. p \<bullet> a) ` (t ` dom H)"
    by (rule ri_pack_world_trigger_image[where A="dom H" and B="dom L" and g=g and t=t and p=p], fact bij)
  have coords: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d (g h)"
  proof -
    fix h assume hm: "h \<in> dom H"
    have ref: "RIHandle h \<in> ri_refs G H" unfolding ri_refs_def by (rule UnI2, rule imageI, fact hm)
    note eq = ri_iso_realizes_at[OF real ref]
    show "p \<bullet> c h = d (g h)" by (fact eq[unfolded ri_realize_ref.simps ri_iso_ref.simps])
  qed
  have triggers: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = ?u (g h)"
    by (rule sym, rule point, assumption)
  have kinds: "\<And>h. h \<in> dom H \<Longrightarrow> L (g h) = H h" using ri_world_iso_parts(4)[OF iso] by blast
  have sub: "set hs \<subseteq> dom H" unfolding sets by simp
  have ginj_hs: "inj_on g (set hs)" unfolding sets by (fact ginj)
  have mapped_dist: "distinct ?hs" by (subst distinct_map, rule conjI, fact dist, fact ginj_hs)
  have mapped_sets: "set ?hs = dom L" by (simp only: set_map sets gim)
  have dp: "ri_config_rep J L T d ?P" by (rule ri_iso_config_rep, fact iso, fact cp, fact dc, fact real)
  have dq: "ri_config_rep J L T d ?Q" by (rule ri_iso_config_rep, fact iso, fact cq, fact dc, fact real)
  have old: "ri_chart_ok (ri_chart_env G H c) H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  have target_chart: "ri_chart_ok (ri_chart_env J L d) L ?u"
    by (rule ri_pack_world_trigger_ok[where G=G and H=H and f=f and g=g and c=c and p=p and t=t], fact iso, fact real, fact old, fact point, fact im)
  have newtok: "ri_pack_trigger_ok J L d ?P ?Q ?u" by (rule ri_pack_trigger_chart[OF dp dq, THEN iffD2], fact target_chart)
  have gp: "p \<bullet> G = J" by (rule ri_pack_world_public_perm, fact iso, fact real)
  have env: "p \<bullet> ri_pack_env G H t = ri_pack_env J L ?u" by (rule ri_pack_world_env, fact gp, fact im)
  have vals: "p \<bullet> T = T" by (rule ri_name_only_values, rule ri_iso_realizes_only, fact real)
  have pp: "p \<bullet> ri_pack_process H c t hs P = ri_pack_process L d ?u ?hs ?P"
    by (rule ri_pack_world_process, fact sub, fact coords, fact triggers, fact kinds)
  have qp: "p \<bullet> ri_pack_process H c t hs Q = ri_pack_process L d ?u ?hs ?Q"
    by (rule ri_pack_world_process, fact sub, fact coords, fact triggers, fact kinds)
  note moved = ri_weak_equiv_perm_forward[OF ew, where p=p]
  have ew_new: "ri_ewbc k (ri_pack_env J L ?u) T (ri_pack_process L d ?u ?hs ?P) (ri_pack_process L d ?u ?hs ?Q)"
    by (fact moved[unfolded env vals pp qp])
  have act_p: "ri_world_action G H T J L f g X (ri_config_class J L T d ?P)" unfolding xx
    by (rule ri_world_action_intro, fact iso, fact cp, fact dc, fact real)
  have act_q: "ri_world_action G H T J L f g Y (ri_config_class J L T d ?Q)" unfolding yy
    by (rule ri_world_action_intro, fact iso, fact cq, fact dc, fact real)
  have ae: "A = ri_config_class J L T d ?P" by (rule ri_world_action_unique, fact ax, fact act_p)
  have be: "B = ri_config_class J L T d ?Q" by (rule ri_world_action_unique, fact ay, fact act_q)
  show "ri_pack_candidate k J L T A B" unfolding ri_pack_candidate_def
    by (rule exI[where x=d], rule exI[where x="?P"], rule exI[where x="?Q"], rule exI[where x="?u"], rule exI[where x="?hs"],
        rule conjI, fact dp, rule conjI, fact dq, rule conjI, fact ae, rule conjI, fact be,
        rule conjI, fact newtok, rule conjI, fact mapped_dist, rule conjI, fact mapped_sets, fact ew_new)
qed


section \<open>Pack Order\<close>

(* Source theory: RI_Pack_Order (v1.1.0). Original body follows. *)

text \<open>Enumeration independence is a typed structural equivalence,
  not an appeal to commutativity of an untyped multiset of outputs.
  Opening all declarations is order independent; restriction commutation
  uses distinct concrete names and the original SCNewComm generator.\<close>
lemma ri_pack_open_order:
  assumes dx: "distinct xs" and dy: "distinct ys"
    and sets: "set xs = set ys" and inj: "inj_on c (set xs)"
  shows "ri_pack_open_env J H c xs = ri_pack_open_env J H c ys"
proof (rule ext)
  fix a
  have iy: "inj_on c (set ys)" by (fact inj[unfolded sets])
  show "ri_pack_open_env J H c xs a = ri_pack_open_env J H c ys a"
  proof (cases "a \<in> c ` set xs")
    case True
    from True obtain h where hm: "h \<in> set xs" and ae: "a = c h" by (elim imageE)
    have hy: "h \<in> set ys" by (fact hm[unfolded sets])
    have l: "ri_pack_open_env J H c xs (c h) = H h" by (rule ri_pack_open_at, fact dx, fact inj, fact hm)
    have r: "ri_pack_open_env J H c ys (c h) = H h" by (rule ri_pack_open_at, fact dy, fact iy, fact hy)
    show ?thesis unfolding ae l r by (rule refl)
  next
    case False
    have fy: "a \<notin> c ` set ys" by (fact False[unfolded sets])
    have l: "ri_pack_open_env J H c xs a = J a" by (rule ri_pack_open_outside, fact False)
    have r: "ri_pack_open_env J H c ys a = J a" by (rule ri_pack_open_outside, fact fy)
    show ?thesis unfolding l r by (rule refl)
  qed
qed

lemma ri_pack_outputs_head_wf:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and chan: "J (t h) = Some RINameKind" and pay: "J (c h) \<noteq> None"
  shows "ri_proc_wf J T (RIPNOut (t h) (c h))"
proof -
  obtain K where hk: "J (c h) = Some K" using pay by (cases "J (c h)") auto
  show ?thesis by (rule ri_proc_wf.WFNOut, fact fj, fact ft, fact chan, fact hk)
qed

lemma ri_pack_outputs_pull:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and rows: "\<forall>h\<in>set (xs @ r # ys). J (t h) = Some RINameKind \<and> J (c h) \<noteq> None"
  shows "ri_sc J T (ri_pack_outputs c t (xs @ r # ys))
    (RIPPar (RIPNOut (t r) (c r)) (ri_pack_outputs c t (xs @ ys)))"
  using rows
proof (induction xs)
  case Nil
  have rows0: "\<forall>h\<in>set (r # ys). J (t h) = Some RINameKind \<and> J (c h) \<noteq> None"
    using Nil.prems by simp
  have w: "ri_proc_wf J T (ri_pack_outputs c t (r # ys))" by (rule ri_pack_outputs_wf, fact fj, fact ft, fact rows0)
  have sc: "ri_sc J T (ri_pack_outputs c t (r # ys)) (ri_pack_outputs c t (r # ys))" by (rule ri_sc.SCRef, fact w)
  show ?case using sc by (simp only: append_Nil ri_pack_outputs.simps)
next
  case (Cons h xs)
  let ?A = "RIPNOut (t h) (c h) :: 'd ri_proc"
  let ?B = "RIPNOut (t r) (c r) :: 'd ri_proc"
  let ?S = "ri_pack_outputs c t (xs @ ys) :: 'd ri_proc"
  have h1: "J (t h) = Some RINameKind" and h2: "J (c h) \<noteq> None" using Cons.prems by simp_all
  have r1: "J (t r) = Some RINameKind" and r2: "J (c r) \<noteq> None" using Cons.prems by simp_all
  have a: "ri_proc_wf J T ?A" by (rule ri_pack_outputs_head_wf, fact fj, fact ft, fact h1, fact h2)
  have b: "ri_proc_wf J T ?B" by (rule ri_pack_outputs_head_wf, fact fj, fact ft, fact r1, fact r2)
  have rt: "\<forall>j\<in>set (xs @ r # ys). J (t j) = Some RINameKind \<and> J (c j) \<noteq> None" using Cons.prems by simp
  have rs: "\<forall>j\<in>set (xs @ ys). J (t j) = Some RINameKind \<and> J (c j) \<noteq> None" using Cons.prems by auto
  have w: "ri_proc_wf J T ?S" by (rule ri_pack_outputs_wf, fact fj, fact ft, fact rs)
  have inner: "ri_sc J T (ri_pack_outputs c t (xs @ r # ys)) (RIPPar ?B ?S)" by (rule Cons.IH, fact rt)
  have l: "ri_sc J T (RIPPar ?A (ri_pack_outputs c t (xs @ r # ys))) (RIPPar ?A (RIPPar ?B ?S))"
    by (rule ri_sc_par_right, fact a, fact inner)
  have m: "ri_sc J T (RIPPar ?A (RIPPar ?B ?S)) (RIPPar ?B (RIPPar ?A ?S))" by (rule ri_sc_par_swap_heads, fact a, fact b, fact w)
  have sc: "ri_sc J T (RIPPar ?A (ri_pack_outputs c t (xs @ r # ys))) (RIPPar ?B (RIPPar ?A ?S))"
    by (rule ri_sc.SCTrans, fact l, fact m)
  show ?case using sc by (simp only: append_Cons ri_pack_outputs.simps)
qed

lemma ri_pack_outputs_order:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dx: "distinct xs" and dy: "distinct ys" and sets: "set xs = set ys"
    and rows: "\<forall>h\<in>set xs. J (t h) = Some RINameKind \<and> J (c h) \<noteq> None"
  shows "ri_sc J T (ri_pack_outputs c t xs) (ri_pack_outputs c t ys)"
  using dx dy sets rows
proof (induction xs arbitrary: ys)
  case Nil
  have ey: "ys = []" using Nil.prems(3) by simp
  have w: "ri_proc_wf J T RIPZero" by (rule ri_proc_wf.WFZero, fact fj, fact ft)
  show ?case unfolding ey ri_pack_outputs.simps by (rule ri_sc.SCRef, fact w)
next
  case (Cons h xs)
  have head_mem: "h \<in> set (h # xs)" by simp
  have mem: "h \<in> set ys" by (fact head_mem[unfolded Cons.prems(3)])
  obtain ls rs where shape: "ys = ls @ h # rs" using split_list[OF mem] by (elim exE)
  have hx: "h \<notin> set xs" and dx: "distinct xs" using Cons.prems(1) by simp_all
  have dy: "distinct (ls @ rs)" and hy: "h \<notin> set (ls @ rs)" using Cons.prems(2) unfolding shape by (auto simp: distinct_append)
  have sets: "set xs = set (ls @ rs)" using Cons.prems(3) hx hy unfolding shape by auto
  have rows: "\<forall>j\<in>set xs. J (t j) = Some RINameKind \<and> J (c j) \<noteq> None" using Cons.prems(4) by simp
  have rys: "\<forall>j\<in>set (ls @ h # rs). J (t j) = Some RINameKind \<and> J (c j) \<noteq> None"
    using Cons.prems(4) unfolding Cons.prems(3) shape by assumption
  have h1: "J (t h) = Some RINameKind" and h2: "J (c h) \<noteq> None" using Cons.prems(4) by simp_all
  have w: "ri_proc_wf J T (RIPNOut (t h) (c h))" by (rule ri_pack_outputs_head_wf, fact fj, fact ft, fact h1, fact h2)
  have rec: "ri_sc J T (ri_pack_outputs c t xs) (ri_pack_outputs c t (ls @ rs))" by (rule Cons.IH, fact dx, fact dy, fact sets, fact rows)
  have l: "ri_sc J T (ri_pack_outputs c t (h # xs)) (RIPPar (RIPNOut (t h) (c h)) (ri_pack_outputs c t (ls @ rs)))"
    unfolding ri_pack_outputs.simps by (rule ri_sc_par_right, fact w, fact rec)
  have r: "ri_sc J T (ri_pack_outputs c t (ls @ h # rs)) (RIPPar (RIPNOut (t h) (c h)) (ri_pack_outputs c t (ls @ rs)))"
    by (rule ri_pack_outputs_pull, fact fj, fact ft, fact rys)
  show ?case unfolding shape by (rule ri_sc.SCTrans, fact l, rule ri_sc.SCSym, fact r)
qed

text \<open>Adjacent restriction exchange needs a typed body at the
  common double-update environment. This is a direct SC generator.\<close>
lemma ri_pack_new_exchange:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and af: "a \<notin> dom J" and bf: "b \<notin> dom J" and neq: "a \<noteq> b"
    and w: "ri_proc_wf ((J(a := Some K))(b := Some L)) T P"
  shows "ri_sc J T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))"
  by (rule ri_owner_new_comm_wf, fact af, fact bf, fact neq, fact fj, fact ft, fact w)

lemma ri_pack_restrict_pull:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct (xs @ r # ys)" and inj: "inj_on c (set (xs @ r # ys))"
    and dis: "c ` set (xs @ r # ys) \<inter> dom J = {}"
    and decl: "\<forall>h\<in>set (xs @ r # ys). H h \<noteq> None"
    and w: "ri_proc_wf (ri_pack_open_env J H c (xs @ r # ys)) T P"
  shows "ri_sc J T (ri_pack_restrict H c (xs @ r # ys) P)
    (ri_pack_restrict H c (r # xs @ ys) P)"
  using fj dist inj dis decl w
proof (induction xs arbitrary: J)
  case Nil
  have d: "distinct (r # ys)" and i: "inj_on c (set (r # ys))" and dj: "c ` set (r # ys) \<inter> dom J = {}"
    and de: "\<forall>h\<in>set (r # ys). H h \<noteq> None" using Nil.prems(2,3,4,5) by simp_all
  have wb: "ri_proc_wf (ri_pack_open_env J H c (r # ys)) T P" using Nil.prems(6) by simp
  have wf: "ri_proc_wf J T (ri_pack_restrict H c (r # ys) P)" by (rule ri_pack_restrict_wf, fact Nil.prems(1), fact ft, fact d, fact i, fact dj, fact de, fact wb)
  have sc: "ri_sc J T (ri_pack_restrict H c (r # ys) P) (ri_pack_restrict H c (r # ys) P)" by (rule ri_sc.SCRef, fact wf)
  show ?case using sc by simp
next
  case (Cons h xs)
  let ?ss = "xs @ r # ys"
  let ?tt = "r # xs @ ys"
  let ?tail = "xs @ ys"
  obtain K L where hk: "H h = Some K" and rk: "H r = Some L" using Cons.prems(5) by (cases "H h"; cases "H r") auto
  have neq_hr: "h \<noteq> r" using Cons.prems(2) by simp
  have neq: "c h \<noteq> c r" using Cons.prems(3) neq_hr unfolding inj_on_def by auto
  have hf: "c h \<notin> dom J" and rf: "c r \<notin> dom J" using Cons.prems(4) by auto+
  have ht: "h \<notin> set ?ss" and dt: "distinct ?ss" using Cons.prems(2) by simp_all
  have it: "inj_on c (set ?ss)" using Cons.prems(3) unfolding inj_on_def by auto
  have nh: "c h \<notin> c ` set ?ss" using Cons.prems(3) ht unfolding inj_on_def by auto
  let ?Jh = "J(c h := Some K)"
  have fjh: "finite (dom ?Jh)" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have dis: "c ` set ?ss \<inter> dom ?Jh = {}" using Cons.prems(4) nh by auto
  have decl: "\<forall>j\<in>set ?ss. H j \<noteq> None" using Cons.prems(5) by simp
  have body: "ri_proc_wf (ri_pack_open_env ?Jh H c ?ss) T P" by (fact Cons.prems(6)[unfolded append_Cons ri_pack_open_env.simps hk])
  have inner: "ri_sc ?Jh T (ri_pack_restrict H c ?ss P) (ri_pack_restrict H c ?tt P)"
    by (rule Cons.IH, fact fjh, fact dt, fact it, fact dis, fact decl, fact body)
  have l0: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c ?ss P)) (RIPNew (c h) K (ri_pack_restrict H c ?tt P))"
    by (rule ri_sc.SCNew, fact Cons.prems(1), fact ft, fact hf, fact inner)
  have l: "ri_sc J T (ri_pack_restrict H c (h # ?ss) P) (RIPNew (c h) K (ri_pack_restrict H c ?tt P))"
    using l0 by (simp only: ri_pack_restrict.simps hk option.sel)
  have se: "set ?ss = set ?tt" by auto
  have it': "inj_on c (set ?tt)" by (fact it[unfolded se])
  have dt': "distinct ?tt" using dt by (auto simp: distinct_append)
  have eq: "ri_pack_open_env ?Jh H c ?ss = ri_pack_open_env ?Jh H c ?tt" by (rule ri_pack_open_order, fact dt, fact dt', fact se, fact it)
  let ?Jhr = "?Jh(c r := Some L)"
  have w_open: "ri_proc_wf (ri_pack_open_env ?Jhr H c ?tail) T P" by (fact body[unfolded eq ri_pack_open_env.simps rk])
  have fjhr: "finite (dom ?Jhr)" by (rule ri_ctx_update_finite, fact fjh)
  have drest: "distinct ?tail" using dt' by simp
  have irest: "inj_on c (set ?tail)" using it' unfolding inj_on_def by auto
  have rnot: "r \<notin> set ?tail" using dt' by simp
  have nr: "c r \<notin> c ` set ?tail" using it' rnot unfolding inj_on_def by auto
  have drest_j: "c ` set ?tail \<inter> dom ?Jhr = {}" using dis se nr by auto
  have derest: "\<forall>j\<in>set ?tail. H j \<noteq> None" using decl by auto
  have w_tail: "ri_proc_wf ?Jhr T (ri_pack_restrict H c ?tail P)"
    by (rule ri_pack_restrict_wf, fact fjhr, fact ft, fact drest, fact irest, fact drest_j, fact derest, fact w_open)
  have swap: "ri_sc J T (RIPNew (c h) K (RIPNew (c r) L (ri_pack_restrict H c ?tail P)))
      (RIPNew (c r) L (RIPNew (c h) K (ri_pack_restrict H c ?tail P)))"
    by (rule ri_pack_new_exchange, fact Cons.prems(1), fact ft, fact hf, fact rf, fact neq, fact w_tail)
  have m: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c ?tt P))
      (ri_pack_restrict H c (r # h # ?tail) P)"
    using swap by (simp only: ri_pack_restrict.simps hk rk option.sel)
  have out: "ri_sc J T (ri_pack_restrict H c (h # ?ss) P) (ri_pack_restrict H c (r # h # ?tail) P)"
    by (rule ri_sc.SCTrans, fact l, fact m)
  show ?case using out by (simp only: append_Cons)
qed

lemma ri_pack_restrict_order:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dx: "distinct xs" and dy: "distinct ys" and sets: "set xs = set ys"
    and inj: "inj_on c (set xs)" and dis: "c ` set xs \<inter> dom J = {}"
    and decl: "\<forall>h\<in>set xs. H h \<noteq> None"
    and w: "ri_proc_wf (ri_pack_open_env J H c xs) T P"
  shows "ri_sc J T (ri_pack_restrict H c xs P) (ri_pack_restrict H c ys P)"
  using fj dx dy sets inj dis decl w
proof (induction xs arbitrary: J ys)
  case Nil
  have ey: "ys = []" using Nil.prems(4) by simp
  have w: "ri_proc_wf J T P" by (fact Nil.prems(8)[unfolded ri_pack_open_env.simps])
  show ?case unfolding ey ri_pack_restrict.simps by (rule ri_sc.SCRef, fact w)
next
  case (Cons h xs)
  have head_mem: "h \<in> set (h # xs)" by simp
  have mem: "h \<in> set ys" by (fact head_mem[unfolded Cons.prems(4)])
  obtain ls rs where shape: "ys = ls @ h # rs" using split_list[OF mem] by (elim exE)
  have hx: "h \<notin> set xs" and dx: "distinct xs" using Cons.prems(2) by simp_all
  have dy: "distinct (ls @ rs)" and hy: "h \<notin> set (ls @ rs)" using Cons.prems(3) unfolding shape by (auto simp: distinct_append)
  have sets: "set xs = set (ls @ rs)" using Cons.prems(4) hx hy unfolding shape by auto
  obtain K where hk: "H h = Some K" using Cons.prems(7) by (cases "H h") auto
  let ?J = "J(c h := Some K)"
  have nf: "c h \<notin> dom J" using Cons.prems(6) by auto
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have inj: "inj_on c (set xs)" using Cons.prems(5) unfolding inj_on_def by auto
  have abs: "c h \<notin> c ` set xs" using Cons.prems(5) hx unfolding inj_on_def by auto
  have dis: "c ` set xs \<inter> dom ?J = {}" using Cons.prems(6) abs by auto
  have decl: "\<forall>j\<in>set xs. H j \<noteq> None" using Cons.prems(7) by simp
  have wb: "ri_proc_wf (ri_pack_open_env ?J H c xs) T P" by (fact Cons.prems(8)[unfolded ri_pack_open_env.simps hk])
  have inner: "ri_sc ?J T (ri_pack_restrict H c xs P) (ri_pack_restrict H c (ls @ rs) P)"
    by (rule Cons.IH, fact fj, fact dx, fact dy, fact sets, fact inj, fact dis, fact decl, fact wb)
  have l0: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c xs P)) (RIPNew (c h) K (ri_pack_restrict H c (ls @ rs) P))"
    by (rule ri_sc.SCNew, fact Cons.prems(1), fact ft, fact nf, fact inner)
  have l: "ri_sc J T (ri_pack_restrict H c (h # xs) P) (ri_pack_restrict H c (h # ls @ rs) P)"
    using l0 by (simp only: ri_pack_restrict.simps hk option.sel)
  have dy': "distinct (ls @ h # rs)" by (fact Cons.prems(3)[unfolded shape])
  have sy: "set (h # xs) = set (ls @ h # rs)" by (fact Cons.prems(4)[unfolded shape])
  have iy: "inj_on c (set (ls @ h # rs))" by (fact Cons.prems(5)[unfolded sy])
  have dj: "c ` set (ls @ h # rs) \<inter> dom J = {}" by (fact Cons.prems(6)[unfolded sy])
  have de: "\<forall>j\<in>set (ls @ h # rs). H j \<noteq> None" by (fact Cons.prems(7)[unfolded sy])
  have env: "ri_pack_open_env J H c (h # xs) = ri_pack_open_env J H c (ls @ h # rs)"
    by (rule ri_pack_open_order, fact Cons.prems(2), fact dy', fact sy, fact Cons.prems(5))
  have wy: "ri_proc_wf (ri_pack_open_env J H c (ls @ h # rs)) T P" by (fact Cons.prems(8)[unfolded env])
  have r: "ri_sc J T (ri_pack_restrict H c (ls @ h # rs) P) (ri_pack_restrict H c (h # ls @ rs) P)"
    by (rule ri_pack_restrict_pull, fact Cons.prems(1), fact ft, fact dy', fact iy, fact dj, fact de, fact wy)
  show ?case unfolding shape by (rule ri_sc.SCTrans, fact l, rule ri_sc.SCSym, fact r)
qed

text \<open>Common open layout used by both order independence and the
  operational Pack lemmas. The trigger packet is typed in precisely the
  same environment as the weakened original body.\<close>
lemma ri_pack_open_layout:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
  shows "finite (dom (ri_pack_env G H t))"
    and "finite (dom T)"
    and "inj_on c (set hs)"
    and "c ` set hs \<inter> dom (ri_pack_env G H t) = {}"
    and "\<forall>h\<in>set hs. H h \<noteq> None"
    and "finite (dom (ri_pack_open_env (ri_pack_env G H t) H c hs))"
    and "ri_ctx_extends (ri_chart_env G H c) (ri_pack_open_env (ri_pack_env G H t) H c hs)"
    and "\<forall>h\<in>set hs. ri_pack_open_env (ri_pack_env G H t) H c hs (t h) = Some RINameKind \<and>
      ri_pack_open_env (ri_pack_env G H t) H c hs (c h) \<noteq> None"
    and "ri_proc_wf (ri_pack_open_env (ri_pack_env G H t) H c hs) T P"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have tc: "ri_chart_ok (ri_chart_env G H c) H t"
  proof -
    have cq_names: "ri_proc_names P \<subseteq> dom (ri_chart_env G H c)" by (rule ri_proc_wf_names, rule ri_config_rep_proc, fact cp)
    show ?thesis using tok cq_names unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def ri_chart_ok_def ri_chart_env_dom by blast
  qed
  note fin = ri_world_finite_parts[OF ri_config_rep_world[OF cp]]
  show fj: "finite (dom ?J)" by (rule ri_pack_env_finite, fact fin(1), fact fin(2))
  show ft: "finite (dom T)" by (fact fin(3))
  show decl: "\<forall>h\<in>set hs. H h \<noteq> None" unfolding sets dom_def by simp
  show fl: "finite (dom ?L)" by (rule ri_pack_open_finite, fact fj, fact decl)
  show inj: "inj_on c (set hs)" using chart_at unfolding sets ri_chart_ok_def by blast
  have cdis: "c ` dom H \<inter> dom G = {}" using chart_at unfolding ri_chart_ok_def by blast
  have tdis: "t ` dom H \<inter> (dom G \<union> c ` dom H) = {}" using tc unfolding ri_chart_ok_def ri_chart_env_dom by blast
  show "c ` set hs \<inter> dom ?J = {}" unfolding sets ri_pack_env_dom using cdis tdis by blast
  show ext: "ri_ctx_extends (ri_chart_env G H c) ?L" by (rule ri_pack_open_extends_chart, fact chart_at, fact tc, fact dist, fact sets)
  show "\<forall>h\<in>set hs. ?L (t h) = Some RINameKind \<and> ?L (c h) \<noteq> None"
  proof (rule ballI)
    fix h assume hm: "h \<in> set hs"
    have ht: "h \<in> dom H" by (fact hm[unfolded sets])
    have im: "t h \<in> t ` dom H" by (rule imageI, fact ht)
    have out: "t h \<notin> c ` set hs" using im tdis unfolding sets by blast
    have te: "?L (t h) = ?J (t h)" by (rule ri_pack_open_outside, fact out)
    have chan: "?L (t h) = Some RINameKind" unfolding te ri_pack_env_def using im by simp
    have he: "?L (c h) = H h" by (rule ri_pack_open_at, fact dist, fact inj, fact hm)
    have non: "?L (c h) \<noteq> None" unfolding he using ht unfolding dom_def by simp
    show "?L (t h) = Some RINameKind \<and> ?L (c h) \<noteq> None" by (rule conjI, fact chan, fact non)
  qed
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show "ri_proc_wf ?L T P" by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cp, fact fl, fact ft, fact ext, fact tex)
qed

theorem ri_pack_process_order:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dx: "distinct xs" and sx: "set xs = dom H" and dy: "distinct ys" and sy: "set ys = dom H"
  shows "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t xs P) (ri_pack_process H c t ys P)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c xs"
  note lay = ri_pack_open_layout[OF cp tok dx sx]
  have sets: "set xs = set ys" by (rule trans, fact sx, fact sy[symmetric])
  have env: "?L = ri_pack_open_env ?J H c ys" by (rule ri_pack_open_order, fact dx, fact dy, fact sets, fact lay(3))
  have out: "ri_sc ?L T (ri_pack_outputs c t xs) (ri_pack_outputs c t ys)"
    by (rule ri_pack_outputs_order, fact lay(6), fact lay(2), fact dx, fact dy, fact sets, fact lay(8))
  let ?A = "RIPPar (ri_pack_outputs c t xs) P"
  let ?B = "RIPPar (ri_pack_outputs c t ys) P"
  have body: "ri_sc ?L T ?A ?B" by (rule ri_sc_par_left, fact out, fact lay(9))
  have sc1: "ri_sc ?J T (ri_pack_restrict H c xs ?A) (ri_pack_restrict H c xs ?B)"
    by (rule ri_pack_restrict_sc, fact lay(1), fact lay(2), fact dx, fact lay(3), fact lay(4), fact lay(5), fact body)
  have w: "ri_proc_wf ?L T ?B" by (rule ri_sc_target, fact body)
  have sc2: "ri_sc ?J T (ri_pack_restrict H c xs ?B) (ri_pack_restrict H c ys ?B)"
    by (rule ri_pack_restrict_order, fact lay(1), fact lay(2), fact dx, fact dy, fact sets, fact lay(3), fact lay(4), fact lay(5), fact w)
  show ?thesis unfolding ri_pack_process_def by (rule ri_sc.SCTrans, fact sc1, fact sc2)
qed

lemma ri_pack_ewbc_order:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and tok: "ri_pack_trigger_ok G H c P Q t"
    and dx: "distinct xs" and sx: "set xs = dom H" and dy: "distinct ys" and sy: "set ys = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t xs P) (ri_pack_process H c t xs Q)"
  shows "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t ys P) (ri_pack_process H c t ys Q)"
proof -
  have tok': "ri_pack_trigger_ok G H c Q P t" using tok unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def by (simp add: Un_commute Un_left_commute Un_assoc)
  have sp: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t xs P) (ri_pack_process H c t ys P)"
    by (rule ri_pack_process_order, fact cp, fact tok, fact dx, fact sx, fact dy, fact sy)
  have sq: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t xs Q) (ri_pack_process H c t ys Q)"
    by (rule ri_pack_process_order, fact cq, fact tok', fact dx, fact sx, fact dy, fact sy)
  have mid: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t ys P) (ri_pack_process H c t xs Q)"
    by (rule ri_weak_equiv_trans, rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact sp, fact ew)
  show ?thesis by (rule ri_weak_equiv_trans, fact mid, rule ri_sc_weak_equiv, fact sq)
qed

text \<open>Universal representative form of the original existential
  candidate: any prescribed common chart, representatives, triggers and
  complete enumeration are admissible witnesses.\<close>
theorem ri_pack_candidate_at:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
    and ca: "ri_config_rep G H T d A" and cb: "ri_config_rep G H T d B"
    and xa: "X = ri_config_class G H T d A" and yb: "Y = ri_config_class G H T d B"
    and vok: "ri_pack_trigger_ok G H d A B v" and dy: "distinct ys" and sy: "set ys = dom H"
  shows "ri_ewbc k (ri_pack_env G H v) T (ri_pack_process H d v ys A) (ri_pack_process H d v ys B)"
proof -
  from rel obtain c P Q t hs where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    and tok: "ri_pack_trigger_ok G H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  have pe: "ri_config_class G H T c P = ri_config_class G H T d A" by (rule trans, fact xx[symmetric], fact xa)
  have qe: "ri_config_class G H T c Q = ri_config_class G H T d B" by (rule trans, fact yy[symmetric], fact yb)
  have moved: "ri_ewbc k (ri_pack_env G H v) T (ri_pack_process H d v hs A) (ri_pack_process H d v hs B)"
    by (rule ri_pack_change_representation[where c=c and P=P and Q=Q and t=t], fact cp, fact cq, fact ca, fact cb, fact pe, fact qe, fact tok, fact vok, fact dist, fact sets, fact ew)
  show ?thesis by (rule ri_pack_ewbc_order, fact ca, fact cb, fact vok, fact dist, fact sets, fact dy, fact sy, fact moved)
qed

end
