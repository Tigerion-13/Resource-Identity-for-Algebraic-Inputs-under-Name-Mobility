theory RI_Seal_Fill_Provider_Factor
  imports RI_Seal_Demand_Discharge
begin

text \<open>LVFill's concrete finite provider packet has no active
restriction. Its enumeration and values are kept literally fixed.\<close>
lemma ri_owner_demand_provider_no_extract:
  "\<not> ri_owner_extract G T n K (ri_demand_providers d v zs) A"
  unfolding ri_demand_providers_def
proof (induction zs arbitrary: A)
  case Nil
  show ?case unfolding ri_test_list.simps by (rule ri_owner_extract_zero_impossible)
next
  case (Cons z zs)
  show ?case
  proof
    assume at: "ri_owner_extract G T n K (ri_test_list (\<lambda>z. RIPVOut (the (d z)) (v z)) (z # zs)) A"
    from ri_owner_extract_par_inv[OF at[unfolded ri_test_list.simps]] Cons.IH
    show False using ri_owner_extract_vout_impossible by blast
  qed
qed

text \<open>Factor the actual provider leg of LVFill, when the selected
owner occurs in its provider-side source. The proof does not select new
rows or change the original supply. The residue can become vacuous.\<close>
lemma ri_owner_fill_provider_factor:
  fixes G :: "'d::fs ri_nctx"
  assumes ext_at: "ri_owner_extract G T n K Q A"
    and sc_at: "ri_sc G T Q (RIPPar (ri_demand_providers d v zs) Q')"
  shows "\<exists>S. ri_sc (G(n := Some K)) T A (RIPPar (ri_demand_providers d v zs) S) \<and>
    ri_sc G T Q' (RIPNew n K S)"
proof -
  let ?B = "ri_demand_providers d v zs"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  have parw: "ri_proc_wf G T (RIPPar ?B Q')" by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF parw]
  note fin_at = ri_proc_wf_finite[OF parw]
  show ?thesis
  proof (cases "n \<in> ri_proc_names A")
    case True
    from ri_owner_extract_sc_transport[OF sc_at ext_at True] obtain D where
      ed: "ri_owner_extract G T n K (RIPPar ?B Q') D"
      and ad: "ri_sc (G(n := Some K)) T A D" by (elim exE conjE)
    from ri_owner_extract_par_inv[OF ed] show ?thesis
    proof (rule disjE)
      assume bad_at: "\<exists>S. D = RIPPar S Q' \<and> ri_owner_extract G T n K ?B S"
      from bad_at obtain S where bad: "ri_owner_extract G T n K ?B S" by (elim exE conjE)
      from ri_owner_demand_provider_no_extract bad show ?thesis by (rule notE)
    next
      assume right_at: "\<exists>S. D = RIPPar ?B S \<and> ri_owner_extract G T n K Q' S"
      from right_at obtain S where eq_at: "D = RIPPar ?B S"
        and ext_s: "ri_owner_extract G T n K Q' S" by (elim exE conjE)
      have post_at: "ri_sc G T Q' (RIPNew n K S)" by (rule ri_owner_extract_reclose, fact ext_s)
      show ?thesis by (rule exI[where x=S], rule conjI, fact ad[unfolded eq_at], fact post_at)
    qed
  next
    case False
    have vac_at: "ri_sc G T Q A" by (rule ri_owner_extract_vacuous(2), fact ext_at, fact False)
    have lower: "ri_sc G T A (RIPPar ?B Q')"
      by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact vac_at, fact sc_at)
    have big_at: "ri_sc (G(n := Some K)) T A (RIPPar ?B Q')"
      by (rule ri_sc_weaken, fact lower, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1],
          fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
    have post_at: "ri_sc G T Q' (RIPNew n K Q')"
      by (rule ri_sc.SCSym, rule ri_sc_vacuous_new, fact parts_at[THEN conjunct2], fact nf)
    show ?thesis by (rule exI[where x=Q'], rule conjI, fact big_at, fact post_at)
  qed
qed

end
