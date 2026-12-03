theory RI_Handle_Restriction
  imports RI_Handle_Extension_Lifting
begin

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
  fixes G :: "'d::fs ri_nctx"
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
