theory RI_Boundary_Active_Transport
  imports RI_Boundary_Exposed_Partition RI_Reduction_Exposure
begin

text \<open>Transport the reconstructed label and its actual full graph
  together through an arbitrary typed active path. The outer assignment
  must be well typed; a local restriction cannot leak a private subject.
  This lemma does not establish that the source SC of an arbitrary
  reduction preserves a selected occurrence matching.\<close>
lemma ri_boundary_subjects_declared:
  assumes ok: "ri_demand_ok G T d"
  shows "ri_demand_subjects d \<subseteq> dom G"
proof (rule subsetI)
  fix a assume a: "a \<in> ri_demand_subjects d"
  obtain z where at: "d z = Some a" using a unfolding ri_demand_subjects_def by blast
  obtain D where dec: "G a = Some (RIValueKind D)" using ok at unfolding ri_demand_ok_def by blast
  show "a \<in> dom G" using dec by (simp add: dom_def)
qed

lemma ri_boundary_ok_extend:
  assumes ok: "ri_demand_ok G T d" and fr: "n \<notin> dom G"
  shows "ri_demand_ok (G(n := Some K)) T d"
proof -
  have fin: "finite (dom d)" by (rule ok[unfolded ri_demand_ok_def, THEN conjunct1])
  have dis: "dom d \<inter> dom T = {}" by (rule ok[unfolded ri_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have dec: "\<forall>z a. d z = Some a \<longrightarrow> (\<exists>D. (G(n := Some K)) a = Some (RIValueKind D))"
  proof (intro allI impI)
    fix z a assume at: "d z = Some a"
    obtain D where a: "G a = Some (RIValueKind D)" using ok at unfolding ri_demand_ok_def by blast
    have b: "(G(n := Some K)) a = Some (RIValueKind D)"
      by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, rule fr, rule a)
    show "\<exists>D. (G(n := Some K)) a = Some (RIValueKind D)" by (rule exI[where x=D], rule b)
  qed
  show ?thesis unfolding ri_demand_ok_def by (rule conjI, rule fin, rule conjI, rule dis, rule dec)
qed

lemma ri_boundary_par_right:
  assumes step: "ri_lts k G T P (RIADemand d) A"
    and pay: "ri_demand_assignment G T d u"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    and q: "ri_proc_wf G T Q"
  shows "ri_lts k G T (RIPPar Q P) (RIADemand d) (RIPPar Q A)"
    and "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar Q A) (RIPPar Q R)"
proof -
  have p: "ri_proc_wf G T P" by (rule ri_lts_source, rule step)
  have s: "ri_lts k G T (RIPPar P Q) (RIADemand d) (RIPPar A Q)"
    by (rule ri_lts_par_intro, rule step, rule q)
  have pre: "ri_sc G T (RIPPar Q P) (RIPPar P Q)" by (rule ri_sc_par_comm_wf, rule q, rule p)
  have w: "ri_proc_wf G (ri_demand_target G T d) (RIPPar A Q)"
    by (rule ri_lts_subject[OF s, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  note parts = ri_completion_wf_par_components[OF w]
  have post: "ri_sc G (ri_demand_target G T d) (RIPPar A Q) (RIPPar Q A)"
    by (rule ri_sc_par_comm_wf, rule parts[THEN conjunct1], rule parts[THEN conjunct2])
  show "ri_lts k G T (RIPPar Q P) (RIADemand d) (RIPPar Q A)"
    by (rule ri_boundary_lts_cong, rule s, rule pre, unfold ri_action_nctx.simps ri_action_vctx.simps, rule post)
  have ok: "ri_demand_ok G T d" by (rule ri_lts_demand_ok, rule step)
  have passive_graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q Q"
    by (rule ri_demand_full_passive, rule ok, rule pay, rule q)
  show "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar Q A) (RIPPar Q R)"
    by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, rule graph, rule passive_graph, rule graph)
qed

lemma ri_boundary_res_lift:
  fixes G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and ok: "ri_demand_ok G T d" and pay: "ri_demand_assignment G T d u"
    and step: "ri_lts k (G(n := Some K)) T P (RIADemand d) A"
    and graph: "ri_proc_subst (G(n := Some K)) (ri_demand_target (G(n := Some K)) T d)
      (G(n := Some K)) T id (ri_demand_subst (dom d) u) A R"
  shows "ri_lts k G T (RIPNew n K P) (RIADemand d) (RIPNew n K A)"
    and "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPNew n K A) (RIPNew n K R)"
proof -
  let ?H = "G(n := Some K)"
  let ?U = "ri_demand_target G T d"
  have sub: "ri_demand_subjects d \<subseteq> dom G" by (rule ri_boundary_subjects_declared, rule ok)
  have no: "n \<notin> ri_demand_subjects d" using sub fr by blast
  have names: "n \<notin> ri_action_names (RIADemand d :: 'd ri_action)" unfolding ri_action_names.simps by (rule no)
  have teq: "ri_demand_target ?H T d = ?U" by (rule ri_demand_target_fresh_name, rule no)
  have p: "ri_proc_wf ?H T P" by (rule ri_lts_source, rule step)
  have a: "ri_proc_wf ?H ?U A"
    by (rule ri_lts_subject[OF step, unfolded ri_action_nctx.simps ri_action_vctx.simps teq])
  have fu: "finite (dom ?U)" by (rule ri_demand_target_finite, rule ok, rule ft)
  have src: "ri_proc_wf G T (RIPNew n K P)" by (rule ri_proc_wf.WFNew, rule fg, rule ft, rule fr, rule p)
  have dst: "ri_proc_wf G ?U (RIPNew n K A)" by (rule ri_proc_wf.WFNew, rule fg, rule fu, rule fr, rule a)
  have label: "ri_action_wf ?H T (RIADemand d :: 'd ri_action)" by (rule ri_lts_label, rule step)
  have ne: "dom d \<noteq> {}" by (rule label[unfolded ri_action_wf.simps, THEN conjunct2])
  have form: "ri_lts_ok G T (RIPNew n K P) (RIADemand d) (RIPNew n K A)"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, rule src, rule conjI, rule conjI, rule ok, rule ne, rule dst)
  show "ri_lts k G T (RIPNew n K P) (RIADemand d) (RIPNew n K A)"
    by (rule ri_lts.LRes, rule fg, rule ft, rule fr, rule step, rule names, rule form)
  have pair: "ri_subst_pair G ?U G T id (ri_demand_subst (dom d) u)"
    by (rule ri_demand_full_pair, rule ok, rule fg, rule ft, rule pay)
  have ideq: "(id(n := n) :: ri_name \<Rightarrow> ri_name) = id" by (rule ext, simp add: fun_upd_apply)
  show "ri_proc_subst G ?U G T id (ri_demand_subst (dom d) u) (RIPNew n K A) (RIPNew n K R)"
    by (rule ri_proc_subst.PSNew, rule pair, rule fr, rule fr, unfold ideq, rule graph[unfolded teq])
qed

lemma ri_boundary_active_lift:
  assumes c: "ri_act_wf G T C H U"
    and ok: "ri_demand_ok G T d" and pay: "ri_demand_assignment G T d u"
    and step: "ri_lts k H U P (RIADemand d) A"
    and graph: "ri_proc_subst H (ri_demand_target H U d) H U id (ri_demand_subst (dom d) u) A R"
  shows "ri_lts k G T (ri_act_plug C P) (RIADemand d) (ri_act_plug C A) \<and>
    ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (ri_act_plug C A) (ri_act_plug C R)"
  using c ok pay step graph
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule conjI, rule AHole.prems(3), rule AHole.prems(4))
next
  case ALeft
  note ih = ALeft.IH[OF ALeft.prems]
  note step = ih[THEN conjunct1]
  note graph = ih[THEN conjunct2]
  show ?case unfolding ri_act_plug.simps
    by (rule conjI, rule ri_lts_par_intro, rule step, rule ALeft.hyps(2),
      rule ri_demand_full_par, rule graph, rule ALeft.prems(1), rule ALeft.prems(2), rule ALeft.hyps(2))
next
  case ARight
  note ih = ARight.IH[OF ARight.prems]
  note facts = ri_boundary_par_right[OF ih[THEN conjunct1] ARight.prems(2) ih[THEN conjunct2] ARight.hyps(1)]
  show ?case unfolding ri_act_plug.simps by (rule conjI, rule facts(1), rule facts(2))
next
  case (ANew G0 T0 n K C0 H0 U0)
  have ok': "ri_demand_ok (G0(n := Some K)) T0 d" by (rule ri_boundary_ok_extend, rule ANew.prems(1), rule ANew.hyps(3))
  have pay': "ri_demand_assignment (G0(n := Some K)) T0 d u" by (rule ri_demand_assignment_name_extend, rule ANew.prems(2), rule ANew.hyps(3))
  note ih = ANew.IH[OF ok' pay' ANew.prems(3,4)]
  note facts = ri_boundary_res_lift[OF ANew.hyps(1,2,3) ANew.prems(1,2) ih[THEN conjunct1] ih[THEN conjunct2]]
  show ?case unfolding ri_act_plug.simps by (rule conjI, rule facts(1), rule facts(2))
qed

text \<open>Endpoint closure uses the actual target-side graph; no
  arbitrary change to the receive result is permitted.\<close>
lemma ri_boundary_endpoint_cong:
  assumes step: "ri_lts k G T P (RIADemand d) A"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    and pre: "ri_sc G T S P" and post: "ri_sc G T R Q"
  shows "ri_lts k G T S (RIADemand d) A \<and>
    ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R \<and> ri_sc G T R Q"
proof -
  have a: "ri_proc_wf G (ri_demand_target G T d) A" by (rule ri_proc_subst_source, rule graph)
  have ref: "ri_sc G (ri_demand_target G T d) A A" by (rule ri_sc.SCRef, rule a)
  have s: "ri_lts k G T S (RIADemand d) A"
    by (rule ri_boundary_lts_cong, rule step, rule pre, unfold ri_action_nctx.simps ri_action_vctx.simps, rule ref)
  show ?thesis by (rule conjI, rule s, rule conjI, rule graph, rule post)
qed

end
