theory RI_Boundary_Leaf
  imports RI_Boundary_Indexed_Matching
begin

text \<open>Recover the labelled derivative from the very receive graph
  of the fixed V-Sync instance, not an existentially chosen reduction.
  This local result includes both all-external and mixed leaves.\<close>
lemma ri_boundary_vin_exact:
  fixes G :: "'d::fs ri_nctx"
  assumes dim: "ri_input_dim G e D" and fresh: "x \<notin> dom T"
    and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and pay: "ri_payload_resources G T k e v"
    and recv: "ri_proc_subst G (T(x := Some D)) G T id
      (RI_X(x := ri_aggregate k e v)) P R"
    and d_def: "d = ri_canonical_demand k e z"
    and u_def: "u = v \<circ> inv_into (ri_resources k e) z"
  shows "\<exists>A. ri_lts k G T (RIPVIn e x P) (RIADemand d) A \<and>
      ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
proof -
  have src: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_proc_subst_source, rule recv)
  have dst: "ri_proc_wf G T R" by (rule ri_proc_subst_target, rule recv)
  note fin = ri_proc_wf_finite[OF dst]
  have fg: "finite (dom G)" by (rule fin[THEN conjunct1])
  have ft: "finite (dom T)" by (rule fin[THEN conjunct2])
  have fr0: "z ` ri_resources k e \<inter> dom T = {}" using fr by blast
  have ok: "ri_demand_ok G T d" unfolding d_def by (rule ri_canonical_demand_ok, rule dim, rule inj, rule fr0)
  have du: "ri_demand_assignment G T d u" unfolding d_def u_def
    by (rule ri_boundary_payload_lift, rule inj, rule pay)
  obtain A where first: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T d) id
    (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P A"
    using ri_canonical_receive_exists[OF dim ft inj fr src] unfolding d_def by (elim exE)
  have w: "ri_proc_wf G (ri_demand_target G T d) A" by (rule ri_proc_subst_target, rule first)
  obtain B where full: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A B"
    using ri_demand_full_total[OF ok du w ft] by (elim exE)
  have graph: "ri_proc_subst G (T(x := Some D)) G T id
      (RI_X(x := ri_aggregate k e (u \<circ> z))) P B"
    by (rule ri_canonical_full_receive, rule ok[unfolded d_def], rule first[unfolded d_def], rule full[unfolded d_def])
  have eqagg: "ri_aggregate k e (u \<circ> z) = ri_aggregate k e v" unfolding u_def
    by (rule ri_boundary_payload_aggregate, rule inj)
  have eq: "B = R" by (rule ri_proc_subst_unique, rule graph[unfolded eqagg], rule recv)
  have wf: "ri_proc_wf G T (RIPVIn e x P)" by (rule ri_proc_wf.WFVIn, rule fg, rule ft, rule dim, rule fresh, rule src)
  have ne: "dom d \<noteq> {}" unfolding d_def by (rule ri_canonical_demand_nonempty)
  have form: "ri_lts_ok G T (RIPVIn e x P) (RIADemand d) A"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, rule wf, rule conjI, rule conjI, rule ok, rule ne, rule w)
  have step: "ri_lts k G T (RIPVIn e x P) (RIADemand d) A"
    unfolding d_def by (rule ri_lts.LVIn, rule dim, rule fresh, rule inj, rule fr,
      rule first[unfolded d_def], rule form[unfolded d_def])
  show ?thesis by (rule exI[where x=A], rule conjI, rule step, rule full[unfolded eq])
qed

lemma ri_boundary_partial_full_graph:
  assumes ok: "ri_demand_ok G T d" and sub: "J \<subseteq> dom d"
    and pay: "ri_demand_assignment G T d u"
    and first: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - J))) id (ri_demand_subst J u) A B"
    and full: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
  shows "ri_proc_subst G (ri_demand_target G T (ri_demand_restrict d (dom d - J))) G T id
    (ri_demand_subst (dom (ri_demand_restrict d (dom d - J))) u) B R"
proof -
  let ?e = "ri_demand_restrict d (dom d - J)"
  have eok: "ri_demand_ok G T ?e" by (rule ri_demand_ok_restrict, rule ok)
  have epay: "ri_demand_assignment G T ?e u" by (rule ri_demand_assignment_restrict, rule pay)
  have w: "ri_proc_wf G (ri_demand_target G T ?e) B" by (rule ri_proc_subst_target, rule first)
  have rw: "ri_proc_wf G T R" by (rule ri_proc_subst_target, rule full)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], rule rw)
  obtain S where g: "ri_proc_subst G (ri_demand_target G T ?e) G T id (ri_demand_subst (dom ?e) u) B S"
    using ri_demand_full_total[OF eok epay w ft] by (elim exE)
  have jp: "ri_demand_assignment G T (ri_demand_restrict d J) u" by (rule ri_demand_assignment_restrict, rule pay)
  have comp: "ri_proc_subst G (ri_demand_target G T d) G T id
    (ri_demand_subst (dom d) (\<lambda>x. if x \<in> J then u x else u x)) A S"
    by (rule ri_demand_full_merge_graph, rule ok, rule sub, rule jp, rule first, rule g)
  have eqmap: "(\<lambda>x. if x \<in> J then u x else u x) = u" by (rule ext, simp)
  have eq: "S = R" by (rule ri_proc_subst_unique, rule comp[unfolded eqmap], rule full)
  show ?thesis by (fact g[unfolded eq])
qed

text \<open>Mixed leaf: the selected internal provider list is concrete,
  and its consumption uses LVFill with the actual partial graph. The
  residual full graph terminates at the original receive result.\<close>
lemma ri_boundary_vfill_exact:
  fixes G :: "'d::fs ri_nctx"
  assumes step: "ri_lts k G T P (RIADemand d) A"
    and pay: "ri_demand_assignment G T d u"
    and full: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and sc: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and b_def: "b = ri_demand_restrict d (dom d - set js)"
  shows "\<exists>B. ri_lts k G T (RIPPar P Q) (RIADemand b) (RIPPar B Q') \<and>
    ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) (RIPPar B Q') (RIPPar R Q')"
proof -
  have jp: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    by (rule ri_demand_assignment_restrict, rule pay)
  obtain B where first: "ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T b) id (ri_demand_subst (set js) u) A B"
    and out: "ri_lts k G T (RIPPar P Q) (RIADemand b) (RIPPar B Q')"
    using ri_lts_vfill_exists[OF step dist ne proper jp sc] unfolding b_def by (elim exE conjE)
  have ok: "ri_demand_ok G T d" by (rule ri_lts_demand_ok, rule step)
  have sub: "set js \<subseteq> dom d" by (rule ri_completion_proper_subset, rule proper)
  have rest: "ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) B R"
    unfolding b_def by (rule ri_boundary_partial_full_graph, rule ok, rule sub, rule pay, rule first[unfolded b_def], rule full)
  have q: "ri_proc_wf G T Q'" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, rule sc)
  have bok: "ri_demand_ok G T b" unfolding b_def by (rule ri_demand_ok_restrict, rule ok)
  have bp: "ri_demand_assignment G T b u" unfolding b_def by (rule ri_demand_assignment_restrict, rule pay)
  have g: "ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) (RIPPar B Q') (RIPPar R Q')"
    by (rule ri_demand_full_par, rule rest, rule bok, rule bp, rule q)
  show ?thesis by (rule exI[where x=B], rule conjI, rule out, rule g)
qed

end
