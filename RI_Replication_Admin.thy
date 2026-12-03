theory RI_Replication_Admin
  imports RI_Replication_Outputs
begin

lemma ri_rep_pdis_raw:
  assumes g: "ri_public_discharge_raw J H T n K b c P P'"
  shows "ri_public_discharge_raw J H T n K b c (RIPRep P) (RIPRep P')"
  unfolding ri_public_discharge_raw_def
  by (rule ri_proc_subst.PSRep, rule ri_proc_subst_pair, fact g[unfolded ri_public_discharge_raw_def], fact g[unfolded ri_public_discharge_raw_def])

lemma ri_rep_pdis_field:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_nwss_pdis_at (ri_rep_image k) G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class G H T c (RIPPar (RIPRep Q) L))"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J n K b A B
  assume env_at: "G = J(n := Some K)"
    and dx: "ri_public_discharge J H T n K b (ri_config_class G H T c (RIPPar (RIPRep P) F)) A"
    and dy: "ri_public_discharge J H T n K b (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B"
  have fr: "n \<notin> dom J" by (fact dx[unfolded ri_public_discharge_def, THEN conjunct1])
  have adm: "J b = Some K" by (fact dx[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1])
  have p0: "ri_config_rep (J(n := Some K)) H T c P" by (fact cp[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm p0] obtain P' where pg: "ri_public_discharge_raw J H T n K b c P P'"
    and p1: "ri_config_rep J H T c P'" by (elim exE conjE)
  have dp: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c P) (ri_config_class J H T c P')"
    by (rule ri_public_dischargeI, fact fr, fact adm, fact p0, fact pg)
  have q0: "ri_config_rep (J(n := Some K)) H T c Q" by (fact cq[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm q0] obtain Q' where qg: "ri_public_discharge_raw J H T n K b c Q Q'"
    and q1: "ri_config_rep J H T c Q'" by (elim exE conjE)
  have dq: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c Q) (ri_config_class J H T c Q')"
    by (rule ri_public_dischargeI, fact fr, fact adm, fact q0, fact qg)
  have f0: "ri_config_rep (J(n := Some K)) H T c F" by (fact cf[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm f0] obtain F' where fg: "ri_public_discharge_raw J H T n K b c F F'"
    and f1: "ri_config_rep J H T c F'" by (elim exE conjE)
  have df: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c F) (ri_config_class J H T c F')"
    by (rule ri_public_dischargeI, fact fr, fact adm, fact f0, fact fg)
  have l0: "ri_config_rep (J(n := Some K)) H T c L" by (fact cl[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm l0] obtain L' where lg: "ri_public_discharge_raw J H T n K b c L L'"
    and l1: "ri_config_rep J H T c L'" by (elim exE conjE)
  have dl: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c L) (ri_config_class J H T c L')"
    by (rule ri_public_dischargeI, fact fr, fact adm, fact l0, fact lg)
  have dpf: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c (RIPPar (RIPRep P) F))
    (ri_config_class J H T c (RIPPar (RIPRep P') F'))"
    by (rule ri_public_dischargeI, fact fr, fact adm, rule ri_cpar_rep, rule ri_rep_config, fact p0, fact f0,
      rule ri_cpar_public_raw, rule ri_rep_pdis_raw, fact pg, fact fg)
  have aeq: "A = ri_config_class J H T c (RIPPar (RIPRep P') F')"
    by (rule ri_public_discharge_unique, fact dx[unfolded env_at], fact dpf)
  have dql: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c (RIPPar (RIPRep Q) L))
    (ri_config_class J H T c (RIPPar (RIPRep Q') L'))"
    by (rule ri_public_dischargeI, fact fr, fact adm, rule ri_cpar_rep, rule ri_rep_config, fact q0, fact l0,
      rule ri_cpar_public_raw, rule ri_rep_pdis_raw, fact qg, fact lg)
  have beq: "B = ri_config_class J H T c (RIPPar (RIPRep Q') L')"
    by (rule ri_public_discharge_unique, fact dy[unfolded env_at], fact dql)
  have bodies_field: "ri_nwss_pdis_at (ri_nwss_equiv k) (J(n := Some K)) H T (ri_config_class (J(n := Some K)) H T c P) (ri_config_class (J(n := Some K)) H T c Q)"
    by (rule ri_nwss_obligations_parts(6), rule ri_nwss_equiv_parts(4), fact bodies[unfolded env_at])
  have bodies_new: "ri_nwss_equiv k J H T (ri_config_class J H T c P') (ri_config_class J H T c Q')"
    using bodies_field dp dq unfolding ri_nwss_pdis_at_def by blast
  have fronts_field: "ri_nwss_pdis_at (ri_nwss_equiv k) (J(n := Some K)) H T (ri_config_class (J(n := Some K)) H T c F) (ri_config_class (J(n := Some K)) H T c L)"
    by (rule ri_nwss_obligations_parts(6), rule ri_nwss_equiv_parts(4), fact fronts[unfolded env_at])
  have fronts_new: "ri_nwss_equiv k J H T (ri_config_class J H T c F') (ri_config_class J H T c L')"
    using fronts_field df dl unfolding ri_nwss_pdis_at_def by blast
  show "ri_rep_image k J H T A B" unfolding aeq beq
    by (rule ri_rep_imageI, fact p1, fact q1, fact f1, fact l1, fact bodies_new, fact fronts_new)
qed


lemma ri_rep_vdis_raw:
  assumes g: "ri_value_discharge_raw G H U x D v c P P'"
  shows "ri_value_discharge_raw G H U x D v c (RIPRep P) (RIPRep P')"
  unfolding ri_value_discharge_raw_def
  by (rule ri_proc_subst.PSRep, rule ri_proc_subst_pair, fact g[unfolded ri_value_discharge_raw_def], fact g[unfolded ri_value_discharge_raw_def])

lemma ri_rep_vdis_field:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_nwss_vdis_at (ri_rep_image k) G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class G H T c (RIPPar (RIPRep Q) L))"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix U x D v A B
  assume env_at: "T = U(x := Some D)"
    and dx: "ri_value_discharge G H U x D v (ri_config_class G H T c (RIPPar (RIPRep P) F)) A"
    and dy: "ri_value_discharge G H U x D v (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B"
  have fr: "x \<notin> dom U" by (fact dx[unfolded ri_value_discharge_def, THEN conjunct1])
  have adm: "ri_value_adm U v D" by (fact dx[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1])
  have p0: "ri_config_rep G H (U(x := Some D)) c P" by (fact cp[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm p0] obtain P' where pg: "ri_value_discharge_raw G H U x D v c P P'"
    and p1: "ri_config_rep G H U c P'" by (elim exE conjE)
  have dp: "ri_value_discharge G H U x D v (ri_config_class G H (U(x := Some D)) c P) (ri_config_class G H U c P')"
    by (rule ri_value_dischargeI, fact fr, fact adm, fact p0, fact pg)
  have q0: "ri_config_rep G H (U(x := Some D)) c Q" by (fact cq[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm q0] obtain Q' where qg: "ri_value_discharge_raw G H U x D v c Q Q'"
    and q1: "ri_config_rep G H U c Q'" by (elim exE conjE)
  have dq: "ri_value_discharge G H U x D v (ri_config_class G H (U(x := Some D)) c Q) (ri_config_class G H U c Q')"
    by (rule ri_value_dischargeI, fact fr, fact adm, fact q0, fact qg)
  have f0: "ri_config_rep G H (U(x := Some D)) c F" by (fact cf[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm f0] obtain F' where fg: "ri_value_discharge_raw G H U x D v c F F'"
    and f1: "ri_config_rep G H U c F'" by (elim exE conjE)
  have df: "ri_value_discharge G H U x D v (ri_config_class G H (U(x := Some D)) c F) (ri_config_class G H U c F')"
    by (rule ri_value_dischargeI, fact fr, fact adm, fact f0, fact fg)
  have l0: "ri_config_rep G H (U(x := Some D)) c L" by (fact cl[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm l0] obtain L' where lg: "ri_value_discharge_raw G H U x D v c L L'"
    and l1: "ri_config_rep G H U c L'" by (elim exE conjE)
  have dl: "ri_value_discharge G H U x D v (ri_config_class G H (U(x := Some D)) c L) (ri_config_class G H U c L')"
    by (rule ri_value_dischargeI, fact fr, fact adm, fact l0, fact lg)
  have dpf: "ri_value_discharge G H U x D v (ri_config_class G H (U(x := Some D)) c (RIPPar (RIPRep P) F))
    (ri_config_class G H U c (RIPPar (RIPRep P') F'))"
    by (rule ri_value_dischargeI, fact fr, fact adm, rule ri_cpar_rep, rule ri_rep_config, fact p0, fact f0,
      rule ri_cpar_value_raw, rule ri_rep_vdis_raw, fact pg, fact fg)
  have aeq: "A = ri_config_class G H U c (RIPPar (RIPRep P') F')"
    by (rule ri_value_discharge_unique, fact dx[unfolded env_at], fact dpf)
  have dql: "ri_value_discharge G H U x D v (ri_config_class G H (U(x := Some D)) c (RIPPar (RIPRep Q) L))
    (ri_config_class G H U c (RIPPar (RIPRep Q') L'))"
    by (rule ri_value_dischargeI, fact fr, fact adm, rule ri_cpar_rep, rule ri_rep_config, fact q0, fact l0,
      rule ri_cpar_value_raw, rule ri_rep_vdis_raw, fact qg, fact lg)
  have beq: "B = ri_config_class G H U c (RIPPar (RIPRep Q') L')"
    by (rule ri_value_discharge_unique, fact dy[unfolded env_at], fact dql)
  have bodies_field: "ri_nwss_vdis_at (ri_nwss_equiv k) G H (U(x := Some D)) (ri_config_class G H (U(x := Some D)) c P) (ri_config_class G H (U(x := Some D)) c Q)"
    by (rule ri_nwss_obligations_parts(7), rule ri_nwss_equiv_parts(4), fact bodies[unfolded env_at])
  have bodies_new: "ri_nwss_equiv k G H U (ri_config_class G H U c P') (ri_config_class G H U c Q')"
    using bodies_field dp dq unfolding ri_nwss_vdis_at_def by blast
  have fronts_field: "ri_nwss_vdis_at (ri_nwss_equiv k) G H (U(x := Some D)) (ri_config_class G H (U(x := Some D)) c F) (ri_config_class G H (U(x := Some D)) c L)"
    by (rule ri_nwss_obligations_parts(7), rule ri_nwss_equiv_parts(4), fact fronts[unfolded env_at])
  have fronts_new: "ri_nwss_equiv k G H U (ri_config_class G H U c F') (ri_config_class G H U c L')"
    using fronts_field df dl unfolding ri_nwss_vdis_at_def by blast
  show "ri_rep_image k G H U A B" unfolding aeq beq
    by (rule ri_rep_imageI, fact p1, fact q1, fact f1, fact l1, fact bodies_new, fact fronts_new)
qed


lemma ri_rep_mon_field:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_nwss_mon_at (ri_rep_image k) G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class G H T c (RIPPar (RIPRep Q) L))"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J A B
  assume dx: "ri_public_extension G H T J (ri_config_class G H T c (RIPPar (RIPRep P) F)) A"
    and dy: "ri_public_extension G H T J (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B"
  have ext: "ri_ctx_extends G J" by (fact dx[unfolded ri_public_extension_def, THEN conjunct1])
  have fin: "finite (dom J)" by (fact dx[unfolded ri_public_extension_def, THEN conjunct2, THEN conjunct1])
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  from ri_chart_exists[OF fin fh] obtain d where dj: "ri_chart_ok J H d" by (elim exE)
  have dg: "ri_chart_ok G H d" by (rule ri_chart_public_shrink, fact ext, fact dj)
  have refresh_ex: "\<exists>p. ri_chart_refresh G H T c d p"
    by (rule ri_chart_refresh_exists, fact fh, rule ri_config_rep_chart, fact cp, fact dg)
  from refresh_ex obtain p where pr: "ri_chart_refresh G H T c d p" by (elim exE)
  let ?P = "p \<bullet> P"
  have porb: "ri_config_orbit G H T c P d ?P" by (rule ri_config_refresh_rep, fact cp, fact dg, fact pr)
  have pg: "ri_config_rep G H T d ?P" by (rule ri_config_orbit_rep(2), fact porb)
  have peq: "ri_config_class G H T c P = ri_config_class G H T d ?P"
    by (rule ri_config_class_eq[THEN iffD2], fact cp, fact pg, fact porb)
  have pj: "ri_config_rep J H T d ?P" by (rule ri_config_public_rep, fact pg, fact ext, fact fin, fact dj)
  have dp: "ri_public_extension G H T J (ri_config_class G H T d ?P) (ri_config_class J H T d ?P)"
    by (rule ri_cpar_extension_intro, fact pg, fact ext, fact fin, fact dj)
  let ?Q = "p \<bullet> Q"
  have qorb: "ri_config_orbit G H T c Q d ?Q" by (rule ri_config_refresh_rep, fact cq, fact dg, fact pr)
  have qg: "ri_config_rep G H T d ?Q" by (rule ri_config_orbit_rep(2), fact qorb)
  have qeq: "ri_config_class G H T c Q = ri_config_class G H T d ?Q"
    by (rule ri_config_class_eq[THEN iffD2], fact cq, fact qg, fact qorb)
  have qj: "ri_config_rep J H T d ?Q" by (rule ri_config_public_rep, fact qg, fact ext, fact fin, fact dj)
  have dq: "ri_public_extension G H T J (ri_config_class G H T d ?Q) (ri_config_class J H T d ?Q)"
    by (rule ri_cpar_extension_intro, fact qg, fact ext, fact fin, fact dj)
  let ?F = "p \<bullet> F"
  have forb: "ri_config_orbit G H T c F d ?F" by (rule ri_config_refresh_rep, fact cf, fact dg, fact pr)
  have fg: "ri_config_rep G H T d ?F" by (rule ri_config_orbit_rep(2), fact forb)
  have feq: "ri_config_class G H T c F = ri_config_class G H T d ?F"
    by (rule ri_config_class_eq[THEN iffD2], fact cf, fact fg, fact forb)
  have fj: "ri_config_rep J H T d ?F" by (rule ri_config_public_rep, fact fg, fact ext, fact fin, fact dj)
  have df: "ri_public_extension G H T J (ri_config_class G H T d ?F) (ri_config_class J H T d ?F)"
    by (rule ri_cpar_extension_intro, fact fg, fact ext, fact fin, fact dj)
  let ?L = "p \<bullet> L"
  have lorb: "ri_config_orbit G H T c L d ?L" by (rule ri_config_refresh_rep, fact cl, fact dg, fact pr)
  have lg: "ri_config_rep G H T d ?L" by (rule ri_config_orbit_rep(2), fact lorb)
  have leq: "ri_config_class G H T c L = ri_config_class G H T d ?L"
    by (rule ri_config_class_eq[THEN iffD2], fact cl, fact lg, fact lorb)
  have lj: "ri_config_rep J H T d ?L" by (rule ri_config_public_rep, fact lg, fact ext, fact fin, fact dj)
  have dl: "ri_public_extension G H T J (ri_config_class G H T d ?L) (ri_config_class J H T d ?L)"
    by (rule ri_cpar_extension_intro, fact lg, fact ext, fact fin, fact dj)
  have pfold: "ri_config_rep G H T c (RIPPar (RIPRep P) F)" by (rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf)
  have pfnew: "ri_config_rep G H T d (RIPPar (RIPRep ?P) ?F)" by (rule ri_cpar_rep, rule ri_rep_config, fact pg, fact fg)
  have pforb0: "ri_config_orbit G H T c (RIPPar (RIPRep P) F) d (p \<bullet> RIPPar (RIPRep P) F)"
    by (rule ri_config_refresh_rep, fact pfold, fact dg, fact pr)
  have pforb: "ri_config_orbit G H T c (RIPPar (RIPRep P) F) d (RIPPar (RIPRep ?P) ?F)"
    by (fact pforb0[unfolded ri_proc.perm_simps])
  have pfeq: "ri_config_class G H T c (RIPPar (RIPRep P) F) = ri_config_class G H T d (RIPPar (RIPRep ?P) ?F)"
    by (rule ri_config_class_eq[THEN iffD2], fact pfold, fact pfnew, fact pforb)
  have dpf: "ri_public_extension G H T J (ri_config_class G H T d (RIPPar (RIPRep ?P) ?F)) (ri_config_class J H T d (RIPPar (RIPRep ?P) ?F))"
    by (rule ri_cpar_extension_intro, fact pfnew, fact ext, fact fin, fact dj)
  have aeq: "A = ri_config_class J H T d (RIPPar (RIPRep ?P) ?F)"
    by (rule ri_public_extension_unique, fact dx[unfolded pfeq], fact dpf)
  have qlold: "ri_config_rep G H T c (RIPPar (RIPRep Q) L)" by (rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
  have qlnew: "ri_config_rep G H T d (RIPPar (RIPRep ?Q) ?L)" by (rule ri_cpar_rep, rule ri_rep_config, fact qg, fact lg)
  have qlorb0: "ri_config_orbit G H T c (RIPPar (RIPRep Q) L) d (p \<bullet> RIPPar (RIPRep Q) L)"
    by (rule ri_config_refresh_rep, fact qlold, fact dg, fact pr)
  have qlorb: "ri_config_orbit G H T c (RIPPar (RIPRep Q) L) d (RIPPar (RIPRep ?Q) ?L)"
    by (fact qlorb0[unfolded ri_proc.perm_simps])
  have qleq: "ri_config_class G H T c (RIPPar (RIPRep Q) L) = ri_config_class G H T d (RIPPar (RIPRep ?Q) ?L)"
    by (rule ri_config_class_eq[THEN iffD2], fact qlold, fact qlnew, fact qlorb)
  have dql: "ri_public_extension G H T J (ri_config_class G H T d (RIPPar (RIPRep ?Q) ?L)) (ri_config_class J H T d (RIPPar (RIPRep ?Q) ?L))"
    by (rule ri_cpar_extension_intro, fact qlnew, fact ext, fact fin, fact dj)
  have beq: "B = ri_config_class J H T d (RIPPar (RIPRep ?Q) ?L)"
    by (rule ri_public_extension_unique, fact dy[unfolded qleq], fact dql)
  have bodies_new: "ri_nwss_equiv k J H T (ri_config_class J H T d ?P) (ri_config_class J H T d ?Q)"
    by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact bodies[unfolded peq qeq], fact dp, fact dq)
  have fronts_new: "ri_nwss_equiv k J H T (ri_config_class J H T d ?F) (ri_config_class J H T d ?L)"
    by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact fronts[unfolded feq leq], fact df, fact dl)
  show "ri_rep_image k J H T A B" unfolding aeq beq
    by (rule ri_rep_imageI, fact pj, fact qj, fact fj, fact lj, fact bodies_new, fact fronts_new)
qed


lemma ri_rep_world_field:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_nwss_world_at (ri_rep_image k) G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class G H T c (RIPPar (RIPRep Q) L))"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J M f g A B
  assume dx: "ri_world_action G H T J M f g (ri_config_class G H T c (RIPPar (RIPRep P) F)) A"
    and dy: "ri_world_action G H T J M f g (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B"
  have iso: "ri_world_iso G H J M f g" by (fact dx[unfolded ri_world_action_def, THEN conjunct1])
  have w: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have wj: "ri_world_wf J M T" by (rule ri_world_iso_world, fact iso, fact w)
  from ri_chart_exists[OF ri_world_finite_parts(1)[OF wj] ri_world_finite_parts(2)[OF wj]]
    obtain d where dj: "ri_chart_ok J M d" by (elim exE)
  from ri_iso_realizes_exists[OF iso w ri_config_rep_chart[OF cp] dj]
    obtain p where pr: "ri_iso_realizes G H f g c d p" by (elim exE)
  let ?P = "p \<bullet> P"
  have pj: "ri_config_rep J M T d ?P" by (rule ri_iso_config_rep, fact iso, fact cp, fact dj, fact pr)
  have dp: "ri_world_action G H T J M f g (ri_config_class G H T c P) (ri_config_class J M T d ?P)"
    by (rule ri_world_action_intro, fact iso, fact cp, fact dj, fact pr)
  let ?Q = "p \<bullet> Q"
  have qj: "ri_config_rep J M T d ?Q" by (rule ri_iso_config_rep, fact iso, fact cq, fact dj, fact pr)
  have dq: "ri_world_action G H T J M f g (ri_config_class G H T c Q) (ri_config_class J M T d ?Q)"
    by (rule ri_world_action_intro, fact iso, fact cq, fact dj, fact pr)
  let ?F = "p \<bullet> F"
  have fj: "ri_config_rep J M T d ?F" by (rule ri_iso_config_rep, fact iso, fact cf, fact dj, fact pr)
  have df: "ri_world_action G H T J M f g (ri_config_class G H T c F) (ri_config_class J M T d ?F)"
    by (rule ri_world_action_intro, fact iso, fact cf, fact dj, fact pr)
  let ?L = "p \<bullet> L"
  have lj: "ri_config_rep J M T d ?L" by (rule ri_iso_config_rep, fact iso, fact cl, fact dj, fact pr)
  have dl: "ri_world_action G H T J M f g (ri_config_class G H T c L) (ri_config_class J M T d ?L)"
    by (rule ri_world_action_intro, fact iso, fact cl, fact dj, fact pr)
  have dpf0: "ri_world_action G H T J M f g (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class J M T d (p \<bullet> RIPPar (RIPRep P) F))"
    by (rule ri_world_action_intro, fact iso, rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf, fact dj, fact pr)
  have dpf: "ri_world_action G H T J M f g (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class J M T d (RIPPar (RIPRep ?P) ?F))"
    by (fact dpf0[unfolded ri_proc.perm_simps])
  have aeq: "A = ri_config_class J M T d (RIPPar (RIPRep ?P) ?F)"
    by (rule ri_world_action_unique, fact dx, fact dpf)
  have dql0: "ri_world_action G H T J M f g (ri_config_class G H T c (RIPPar (RIPRep Q) L)) (ri_config_class J M T d (p \<bullet> RIPPar (RIPRep Q) L))"
    by (rule ri_world_action_intro, fact iso, rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl, fact dj, fact pr)
  have dql: "ri_world_action G H T J M f g (ri_config_class G H T c (RIPPar (RIPRep Q) L)) (ri_config_class J M T d (RIPPar (RIPRep ?Q) ?L))"
    by (fact dql0[unfolded ri_proc.perm_simps])
  have beq: "B = ri_config_class J M T d (RIPPar (RIPRep ?Q) ?L)"
    by (rule ri_world_action_unique, fact dy, fact dql)
  have bodies_new: "ri_nwss_equiv k J M T (ri_config_class J M T d ?P) (ri_config_class J M T d ?Q)"
    by (rule ri_admin_world_apply, rule ri_nwss_admin_closed, rule ri_nwss_equiv_is_nwss, fact bodies, fact dp, fact dq)
  have fronts_new: "ri_nwss_equiv k J M T (ri_config_class J M T d ?F) (ri_config_class J M T d ?L)"
    by (rule ri_admin_world_apply, rule ri_nwss_admin_closed, rule ri_nwss_equiv_is_nwss, fact fronts, fact df, fact dl)
  show "ri_rep_image k J M T A B" unfolding aeq beq
    by (rule ri_rep_imageI, fact pj, fact qj, fact fj, fact lj, fact bodies_new, fact fronts_new)
qed

end
