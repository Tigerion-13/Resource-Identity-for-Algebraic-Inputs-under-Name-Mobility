theory RI_Demand_Completion
  imports RI_Demand_Completion_Fill
begin

lemma ri_lts_ok_demand_ok:
  assumes form: "ri_lts_ok G T P (RIADemand d) Q"
  shows "ri_demand_ok G T d"
proof -
  have label: "ri_action_wf G T (RIADemand d)"
    by (rule ri_lts_ok_label, rule form)
  show ?thesis by (rule label[unfolded ri_action_wf.simps, THEN conjunct1])
qed

lemma ri_lts_demand_ok:
  "ri_lts k G T P (RIADemand d) Q \<Longrightarrow> ri_demand_ok G T d"
  by (rule ri_lts_ok_demand_ok, rule ri_lts_formation, assumption)

lemma ri_completion_proper_subset:
  "A \<subset> B \<Longrightarrow> A \<subseteq> B"
  by blast

text \<open>General completion by induction on the actual raw LTS
  derivation. The five non-demand terminal rules are eliminated by
  constructor disjointness; all five possible demand-producing rules
  are handled by the preceding lemmas. No new operational rule.\<close>
lemma ri_lts_demand_completion_aux:
  assumes step: "ri_lts k G T P l Q" and eq: "l = RIADemand d"
  shows "ri_demand_completion k G T P d Q"
  using step eq
proof (induction arbitrary: d rule: ri_lts.induct)
  case LNIn then show ?case by simp
next
  case LVIn
  note c = ri_demand_completion_vin[OF LVIn.hyps(1,2,3,4,5)]
  note deq = LVIn.prems[unfolded ri_action.inject]
  show ?case by (rule c[unfolded deq])
next
  case LVOut then show ?case by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  note st = LPar.hyps(1)[unfolded LPar.prems]
  show ?case by (rule ri_demand_completion_par, rule LPar.IH, rule LPar.prems,
      rule ri_lts_demand_ok, rule st, rule LPar.hyps(2))
next
  case LRes
  note form = LRes.hyps(6)[unfolded LRes.prems]
  note no = LRes.hyps(5)[unfolded LRes.prems ri_action_names.simps]
  show ?case by (rule ri_demand_completion_res, rule LRes.IH, rule LRes.prems,
      rule ri_lts_ok_demand_ok, rule form, rule LRes.hyps(1), rule LRes.hyps(2), rule LRes.hyps(3), rule no)
next
  case LOpen then show ?case by simp
next
  case LCong
  note st = LCong.hyps(2)[unfolded LCong.prems]
  note post = LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps]
  show ?case by (rule ri_demand_completion_cong, rule LCong.IH, rule LCong.prems,
      rule ri_lts_demand_ok, rule st, rule LCong.hyps(1), rule post)
next
  case LTau then show ?case by simp
next
  case LVFill
  note ih = LVFill.IH[OF refl]
  note ok = ri_lts_demand_ok[OF LVFill.hyps(1)]
  note src = ri_lts_source[OF LVFill.hyps(1)]
  note sub = ri_completion_proper_subset[OF LVFill.hyps(4)]
  note c = ri_demand_completion_fill[OF ih ok src LVFill.hyps(2) sub LVFill.hyps(5,6,7)]
  note deq = LVFill.prems[unfolded ri_action.inject]
  show ?case by (rule c[unfolded deq])
qed

lemma ri_lts_demand_completion:
  assumes step: "ri_lts k G T P (RIADemand d) Q"
  shows "ri_demand_completion k G T P d Q"
  by (rule ri_lts_demand_completion_aux, rule step, rule refl)

text \<open>Public theorem with no auxiliary completion predicate in
  its statement: every indexed realization gives one original reduction
  to the full instantiation of the actual derivative.\<close>
theorem ri_lts_demand_full_exists:
  assumes step: "ri_lts k G T P (RIADemand d) Q"
    and pay: "ri_demand_assignment G T d u" and dz: "distinct zs" and sz: "set zs = dom d"
  shows "\<exists>R. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q R \<and>
      ri_red k G T (RIPPar (ri_demand_providers d u zs) P) R"
  by (rule ri_demand_completion_at, rule ri_lts_demand_completion, rule step, rule pay, rule dz, rule sz)

text \<open>No choice of full graph can change the conclusion. This
  version is the interface for consumers holding an actual graph.\<close>
theorem ri_lts_demand_full_red:
  assumes step: "ri_lts k G T P (RIADemand d) Q"
    and pay: "ri_demand_assignment G T d u" and dz: "distinct zs" and sz: "set zs = dom d"
    and full: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q R"
  shows "ri_red k G T (RIPPar (ri_demand_providers d u zs) P) R"
proof -
  obtain S where g: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q S"
    and r: "ri_red k G T (RIPPar (ri_demand_providers d u zs) P) S"
    using ri_lts_demand_full_exists[OF step pay dz sz] by (elim exE conjE)
  have eq: "S = R" by (rule ri_proc_subst_unique, rule g, rule full)
  show ?thesis by (fact r[unfolded eq])
qed

end
