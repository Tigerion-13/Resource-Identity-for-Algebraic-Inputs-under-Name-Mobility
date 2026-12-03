theory RI_Demand_Completion_Fill
  imports RI_Demand_Completion_Context
begin

text \<open>The V-Fill case uses the actual SC decomposition and the
  actual partial substitution from the last rule. The merged assignment
  is indexed by binders, not subjects or output equality.\<close>
lemma ri_completion_provider_rearrange:
  assumes p: "ri_proc_wf G T P" and v: "ri_proc_wf G T V"
    and j: "ri_proc_wf G T J" and q: "ri_proc_wf G T Q'"
    and sc: "ri_sc G T Q (RIPPar J Q')"
    and split: "ri_sc G T A (RIPPar J V)"
  shows "ri_sc G T (RIPPar V (RIPPar P Q)) (RIPPar (RIPPar A P) Q')"
proof -
  note fin = ri_proc_wf_finite[OF p]
  note par = ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2]]
  have a: "ri_proc_wf G T A" by (rule ri_sc_source, rule split)
  have pq: "ri_proc_wf G T (RIPPar P Q')" by (rule par, rule p, rule q)
  have s1: "ri_sc G T (RIPPar V (RIPPar P Q)) (RIPPar V (RIPPar P (RIPPar J Q')))"
    by (rule ri_sc_par_right, rule v, rule ri_sc_par_right, rule p, rule sc)
  have s2: "ri_sc G T (RIPPar V (RIPPar P (RIPPar J Q'))) (RIPPar V (RIPPar J (RIPPar P Q')))"
    by (rule ri_sc_par_right, rule v, rule ri_sc_par_swap_heads, rule p, rule j, rule q)
  have s3: "ri_sc G T (RIPPar V (RIPPar J (RIPPar P Q'))) (RIPPar (RIPPar V J) (RIPPar P Q'))"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, rule v, rule j, rule pq)
  have s4: "ri_sc G T (RIPPar (RIPPar V J) (RIPPar P Q')) (RIPPar (RIPPar J V) (RIPPar P Q'))"
    by (rule ri_sc_par_left, rule ri_sc_par_comm_wf, rule v, rule j, rule pq)
  have s5: "ri_sc G T (RIPPar (RIPPar J V) (RIPPar P Q')) (RIPPar A (RIPPar P Q'))"
    by (rule ri_sc_par_left, rule ri_sc.SCSym, rule split, rule pq)
  have s6: "ri_sc G T (RIPPar A (RIPPar P Q')) (RIPPar (RIPPar A P) Q')"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, rule a, rule p, rule q)
  show ?thesis by (rule ri_sc.SCTrans, rule s1, rule ri_sc.SCTrans, rule s2,
    rule ri_sc.SCTrans, rule s3, rule ri_sc.SCTrans, rule s4, rule ri_sc.SCTrans, rule s5, rule s6)
qed

lemma ri_completion_filter_selected:
  assumes sub: "set xs \<subseteq> J"
  shows "filter (\<lambda>x. x \<notin> J) xs = []"
  using sub by (induction xs) auto

lemma ri_completion_filter_remaining:
  assumes dis: "set xs \<inter> J = {}"
  shows "filter (\<lambda>x. x \<notin> J) xs = xs"
  using dis by (induction xs) auto

lemma ri_demand_completion_fill:
  fixes G :: "'d::fs ri_nctx"
  assumes c: "ri_demand_completion k G T P d A" and ok: "ri_demand_ok G T d"
    and p: "ri_proc_wf G T P" and dj: "distinct js" and sub: "set js \<subseteq> dom d"
    and pay0: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and first: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) A B"
  shows "ri_demand_completion k G T (RIPPar P Q) (ri_demand_restrict d (dom d - set js)) (RIPPar B Q')"
proof (unfold ri_demand_completion_def, intro allI impI)
  let ?J = "set js"
  let ?e = "ri_demand_restrict d (dom d - ?J)"
  let ?j = "ri_demand_restrict d ?J"
  fix v zs assume pay: "ri_demand_assignment G T ?e v" and dz: "distinct zs" and sz: "set zs = dom ?e"
  let ?w = "\<lambda>x. if x \<in> ?J then u x else v x"
  let ?V = "ri_demand_providers ?e v zs"
  let ?F = "ri_demand_providers ?j u js"
  let ?All = "ri_demand_providers d ?w (js @ zs)"
  note fin = ri_proc_wf_finite[OF p]
  have fg: "finite (dom G)" by (rule fin[THEN conjunct1])
  have ft: "finite (dom T)" by (rule fin[THEN conjunct2])
  have sz': "set zs = dom d - ?J" by (fact sz[unfolded ri_demand_full_remainder])
  have dis: "set zs \<inter> ?J = {}" unfolding sz' by blast
  have da: "distinct (js @ zs)" using dj dz dis by auto
  have sa: "set (js @ zs) = dom d" using sub by (simp only: set_append sz', blast)
  have merged: "ri_demand_assignment G T d ?w" by (rule ri_demand_full_restrict_merge, rule sub, rule pay0, rule pay)
  obtain R where g: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) ?w) A R"
    and r: "ri_red k G T (RIPPar ?All P) R"
    using ri_demand_completion_at[OF c merged da sa] by (elim exE conjE)
  have eok: "ri_demand_ok G T ?e" by (rule ri_demand_ok_restrict, rule ok)
  have bw: "ri_proc_wf G (ri_demand_target G T ?e) B" by (rule ri_proc_subst_target, rule first)
  obtain S where h: "ri_proc_subst G (ri_demand_target G T ?e) G T id (ri_demand_subst (dom ?e) v) B S"
    using ri_demand_full_total[OF eok pay bw ft] by (elim exE)
  have graph0: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) ?w) A S"
    by (rule ri_demand_full_merge_graph, rule ok, rule sub, rule pay0, rule first, rule h)
  have eq: "S = R" by (rule ri_proc_subst_unique, rule graph0, rule g)
  have h': "ri_proc_subst G (ri_demand_target G T ?e) G T id (ri_demand_subst (dom ?e) v) B R" by (fact h[unfolded eq])
  have qpair: "ri_proc_wf G T ?F \<and> ri_proc_wf G T Q'"
    by (rule ri_completion_wf_par_components, rule ri_sc_target, rule sc)
  have q: "ri_proc_wf G T Q'" by (rule qpair[THEN conjunct2])
  have f: "ri_proc_wf G T ?F" by (rule qpair[THEN conjunct1])
  have vw: "ri_proc_wf G T ?V" by (rule ri_demand_providers_wf, rule fg, rule ft, rule pay, unfold sz, rule subset_refl)
  have filj: "filter (\<lambda>x. x \<notin> ?J) js = []" by (rule ri_completion_filter_selected, rule subset_refl)
  have filz: "filter (\<lambda>x. x \<notin> ?J) zs = zs" by (rule ri_completion_filter_remaining, rule dis)
  have rem: "zs = filter (\<lambda>x. x \<notin> ?J) (js @ zs)" by (simp only: filter_append filj filz append_Nil)
  have part: "ri_sc G T ?All (RIPPar (ri_demand_providers ?j ?w js) (ri_demand_providers ?e ?w zs))"
    by (rule ri_demand_providers_partition(1), rule fg, rule ft, rule merged, rule da, rule sa, rule dj, rule sub, rule rem)
  have jeq: "(ri_demand_providers ?j ?w js :: 'd ri_proc) = ?F" by (rule ri_demand_providers_on_agree, simp)
  have veq: "(ri_demand_providers ?e ?w zs :: 'd ri_proc) = ?V"
  proof (rule ri_demand_providers_on_agree)
    fix x assume x: "x \<in> set zs"
    have no: "x \<notin> ?J" using x dis by blast
    show "?w x = v x" by (simp only: no if_False)
  qed
  have split: "ri_sc G T ?All (RIPPar ?F ?V)" by (fact part[unfolded jeq veq])
  have pre: "ri_sc G T (RIPPar ?V (RIPPar P Q)) (RIPPar (RIPPar ?All P) Q')"
    by (rule ri_completion_provider_rearrange, rule p, rule vw, rule f, rule q, rule sc, rule split)
  have rr: "ri_red k G T (RIPPar (RIPPar ?All P) Q') (RIPPar R Q')" by (rule ri_red.ActLeft, rule r, rule q)
  have red: "ri_red k G T (RIPPar ?V (RIPPar P Q)) (RIPPar R Q')"
    by (rule ri_red.RedCong, rule pre, rule rr, rule ri_sc.SCRef, rule ri_red_subject, rule rr)
  have full: "ri_proc_subst G (ri_demand_target G T ?e) G T id (ri_demand_subst (dom ?e) v) (RIPPar B Q') (RIPPar R Q')"
    by (rule ri_demand_full_par, rule h', rule eok, rule pay, rule q)
  show "\<exists>S. ri_proc_subst G (ri_demand_target G T ?e) G T id (ri_demand_subst (dom ?e) v) (RIPPar B Q') S \<and>
    ri_red k G T (RIPPar ?V (RIPPar P Q)) S" by (rule exI[where x="RIPPar R Q'"], rule conjI, rule full, rule red)
qed

end
