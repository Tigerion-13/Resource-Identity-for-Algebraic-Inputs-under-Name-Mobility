theory RI_Pack_Refresh
  imports RI_Root_Head_Inversion RI_Weak_Equivariance
begin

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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
