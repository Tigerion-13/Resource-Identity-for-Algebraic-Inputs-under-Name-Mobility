theory RI_Pack_Monotonicity
  imports RI_Pack_Refresh
begin

text \<open>Refresh the actual common chart, fixing all public trigger
  names. The output is the SAME pair of old classes, with a new common
  representative and the same enumeration.\<close>
lemma ri_pack_rechart:
  fixes G :: "'d::fs ri_nctx"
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
  fixes G J :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
