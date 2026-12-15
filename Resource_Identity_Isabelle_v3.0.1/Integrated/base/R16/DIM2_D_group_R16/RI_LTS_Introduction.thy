theory RI_LTS_Introduction
  imports RI_Process_LTS
begin

text \<open>The typed endpoint checks of Par and V-Fill can actually
be constructed from the original premises. In particular, V-Fill does
not assume the desired target well-formedness or an existing receive
graph. The latter is obtained from ri_demand_fill_total.\<close>
lemma ri_lts_par_intro:
  assumes s: "ri_lts k G T P l P'" and q: "ri_proc_wf G T Q"
  shows "ri_lts k G T (RIPPar P Q) l (RIPPar P' Q)"
proof -
  have p: "ri_proc_wf G T P" by (rule ri_lts_source, rule s)
  have w: "ri_action_wf G T l" by (rule ri_lts_label, rule s)
  have p': "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) P'"
    by (rule ri_lts_subject, rule s)
  note f = ri_proc_wf_finite[OF p]
  have fr: "ri_action_bn l \<inter> ri_proc_names Q = {} \<and> ri_action_bv l \<inter> ri_proc_vars Q = {}"
    by (rule ri_action_par_fresh, rule w, rule q)
  have ext: "ri_ctx_extends G (ri_action_nctx G l) \<and> ri_ctx_extends T (ri_action_vctx G T l)"
    by (rule ri_action_target_extends, rule w)
  have fin: "finite (dom (ri_action_nctx G l)) \<and> finite (dom (ri_action_vctx G T l))"
    by (rule ri_action_target_finite, rule w, rule f[THEN conjunct1], rule f[THEN conjunct2])
  have q': "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) Q"
    by (rule ri_proc_wf_weaken, rule q, rule fin[THEN conjunct1], rule fin[THEN conjunct2],
        rule ext[THEN conjunct1], rule ext[THEN conjunct2])
  have src: "ri_proc_wf G T (RIPPar P Q)"
    by (rule ri_proc_wf.WFPar, rule f[THEN conjunct1], rule f[THEN conjunct2], rule p, rule q)
  have dst: "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) (RIPPar P' Q)"
    by (rule ri_proc_wf.WFPar, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule p', rule q')
  have ok: "ri_lts_ok G T (RIPPar P Q) l (RIPPar P' Q)"
    unfolding ri_lts_ok_def by (rule conjI, rule src, rule conjI, rule w, rule dst)
  show ?thesis by (rule ri_lts.LPar, rule s, rule q, rule fr[THEN conjunct1], rule fr[THEN conjunct2], rule ok)
qed

lemma ri_lts_vfill_exists:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes s: "ri_lts k G T P (RIADemand d) P'"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
  shows "\<exists>R. ri_proc_subst G (ri_demand_target G T d) G
    (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<and>
    ri_lts k G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
proof -
  let ?e = "ri_demand_restrict d (dom d - set js)"
  let ?U = "ri_demand_target G T ?e"
  have p: "ri_proc_wf G T P" by (rule ri_lts_source, rule s)
  have q: "ri_proc_wf G T Q" by (rule ri_sc_source, rule sc)
  note fin = ri_proc_wf_finite[OF p]
  have fg: "finite (dom G)" by (rule fin[THEN conjunct1])
  have ft: "finite (dom T)" by (rule fin[THEN conjunct2])
  have w: "ri_action_wf G T (RIADemand d)" by (rule ri_lts_label, rule s)
  have ok: "ri_demand_ok G T d" by (rule w[unfolded ri_action_wf.simps, THEN conjunct1])
  have eok: "ri_demand_ok G T ?e" by (rule ri_demand_ok_restrict, rule ok)
  have p'0: "ri_proc_wf (ri_action_nctx G (RIADemand d)) (ri_action_vctx G T (RIADemand d)) P'"
    by (rule ri_lts_subject, rule s)
  have p': "ri_proc_wf G (ri_demand_target G T d) P'"
    by (fact p'0[unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have sub: "set js \<subseteq> dom d" using proper by auto
  have ex: "\<exists>R. ri_proc_subst G (ri_demand_target G T d) G ?U id (ri_demand_subst (set js) u) P' R"
    by (rule ri_demand_fill_total, rule ok, rule ft, rule fg, rule sub, rule pay, rule p')
  obtain R where r: "ri_proc_subst G (ri_demand_target G T d) G ?U id (ri_demand_subst (set js) u) P' R"
    using ex by (elim exE)
  have rw: "ri_proc_wf G ?U R" by (rule ri_proc_subst_target, rule r)
  have qw0: "ri_proc_wf G T (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    by (rule ri_sc_target, rule sc)
  have qw: "ri_proc_wf G T Q'"
  proof -
    have id: "ri_proc_subst G T G T id RI_X (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')
      (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
      by (rule ri_proc_subst_identity, rule qw0)
    obtain A B where shp: "RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q' = RIPPar A B"
      and l: "ri_proc_subst G T G T id RI_X (ri_demand_providers (ri_demand_restrict d (set js)) u js) A"
      and rr: "ri_proc_subst G T G T id RI_X Q' B"
      using id by (elim ri_subst_par_inv)
    show ?thesis by (rule ri_proc_subst_source, rule rr)
  qed
  have fu: "finite (dom ?U)" by (rule ri_demand_target_finite, rule eok, rule ft)
  have ext: "ri_ctx_extends T ?U" by (rule ri_demand_target_extends, rule eok)
  have gg: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have qwu: "ri_proc_wf G ?U Q'" by (rule ri_proc_wf_weaken, rule qw, rule fg, rule fu, rule gg, rule ext)
  have src: "ri_proc_wf G T (RIPPar P Q)" by (rule ri_proc_wf.WFPar, rule fg, rule ft, rule p, rule q)
  have dst: "ri_proc_wf G ?U (RIPPar R Q')" by (rule ri_proc_wf.WFPar, rule fg, rule fu, rule rw, rule qwu)
  have ed: "dom ?e = dom d - set js" unfolding ri_demand_restrict_dom by auto
  have ene: "dom ?e \<noteq> {}" unfolding ed using proper by auto
  have form: "ri_lts_ok G T (RIPPar P Q) (RIADemand ?e) (RIPPar R Q')"
    unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps ri_action_wf.simps
    by (rule conjI, rule src, rule conjI, rule conjI, rule eok, rule ene, rule dst)
  have step: "ri_lts k G T (RIPPar P Q) (RIADemand ?e) (RIPPar R Q')"
    by (rule ri_lts.LVFill, rule s, rule dist, rule ne, rule proper, rule pay, rule sc, rule r, rule form)
  show ?thesis by (rule exI[where x=R], rule conjI, rule r, rule step)
qed

end
