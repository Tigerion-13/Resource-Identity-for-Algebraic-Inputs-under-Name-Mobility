theory RI_Causal_Visible_Output_Split
  imports RI_Causal_Fresh_Challenge_Absorption
begin

text \<open>Output exposure, followed by the exact residual of its selected
root occurrence. The cut on the source is fixed by the inverse route.
A residual SC is obtained for that very occurrence, not by cancellation
of a common output (which would not identify a selected occurrence).\<close>
lemma ri_causal_output_cut_terminal:
  assumes route: "ri_all_sc_route G T (RIPPar B V) X c M"
    and root: "[] \<in> ri_all_positions B" and pair_at: "([RIBLeft],i) \<in> M"
    and cut: "ri_all_cut G T X i W"
  shows "ri_sc G T W V"
proof -
  note parts = ri_completion_wf_par_components[OF ri_sc_source[OF ri_all_sc_route_forget[OF route]]]
  have base: "ri_all_cut G T B [] RIPZero" by (rule ri_all_cut_root, fact parts[THEN conjunct1], fact root)
  have lifted: "ri_all_cut G T (RIPPar B V) [RIBLeft] (RIPPar RIPZero V)"
    by (rule ri_all_cut_left, fact base, fact parts[THEN conjunct2])
  from ri_all_sc_route_cut_residual[OF route pair_at lifted cut] obtain d where
    residual: "ri_all_sc_route G T (RIPPar RIPZero V) W d (M - {([RIBLeft],i)})" by (elim exE)
  have sc: "ri_sc G T (RIPPar RIPZero V) W" by (rule ri_all_sc_route_forget, fact residual)
  show ?thesis by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact sc, rule ri_sc.SCSym, rule ri_colour_left_unit, fact parts[THEN conjunct2])
qed

lemma ri_causal_nout_split:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_lts k G T (RIPPar F P) (RIANOut a m) V"
  shows "(\<exists>S. ri_lts k G T F (RIANOut a m) S \<and> ri_sc G T (RIPPar S P) V) \<or>
    (\<exists>S. ri_lts k G T P (RIANOut a m) S \<and> ri_sc G T (RIPPar F S) V)"
proof -
  let ?B = "RIPNOut a m :: 'd ri_proc"
  have sc: "ri_sc G T (RIPPar ?B V) (RIPPar F P)" by (rule ri_sc.SCSym, rule ri_lts_nout_exposure, fact st)
  from ri_sc_route_exists[OF sc] obtain c N where old: "ri_sc_route G T (RIPPar ?B V) (RIPPar F P) c N" by (elim exE)
  from ri_all_sc_route_lift[OF old] obtain M where route: "ri_all_sc_route G T (RIPPar ?B V) (RIPPar F P) c M" by (elim exE)
  note bij = ri_sc_prefix_route_bij[OF old, where t=RITagNOut]
  note parts = ri_route_bij_parts[OF bij]
  have pos: "[RIBLeft] \<in> ri_prefix_positions RITagNOut (RIPPar ?B V)" unfolding ri_prefix_positions_par ri_path_prefix_def by simp
  have dm: "[RIBLeft] \<in> Domain (ri_prefix_route RITagNOut c)" unfolding parts(1) by (fact pos)
  from dm obtain i where ij: "([RIBLeft],i) \<in> ri_prefix_route RITagNOut c" by (elim DomainE)
  have pair_at: "([RIBLeft],i) \<in> M" by (rule subsetD, rule ri_all_sc_route_contains, fact route, fact ij)
  have ip: "i \<in> ri_prefix_positions RITagNOut (RIPPar F P)" unfolding parts(2)[symmetric] by (rule RangeI, fact ij)
  have sub_at: "ri_nport_public (RIPPar F P) i False a"
    by (rule ri_sc_nport_public[OF route pair_at, THEN iffD1], simp)
  have pay_at: "ri_nport_public (RIPPar F P) i True m"
    by (rule ri_sc_nport_public[OF route pair_at, THEN iffD1], simp)
  note wf = ri_completion_wf_par_components[OF ri_lts_source[OF st]]
  have root: "[] \<in> ri_all_positions ?B" by simp
  from ip have sides: "(\<exists>j. i = RIBLeft # j \<and> j \<in> ri_prefix_positions RITagNOut F) \<or>
    (\<exists>j. i = RIBRight # j \<and> j \<in> ri_prefix_positions RITagNOut P)"
    unfolding ri_prefix_positions_par ri_path_prefix_def by auto
  from sides show ?thesis
  proof (rule disjE)
    assume left_at: "\<exists>j. i = RIBLeft # j \<and> j \<in> ri_prefix_positions RITagNOut F"
    from left_at obtain j where ie: "i = RIBLeft # j" and jp: "j \<in> ri_prefix_positions RITagNOut F" by (elim exE conjE)
    have sa: "ri_nport_public F j False a" using sub_at unfolding ie by simp
    have pm: "ri_nport_public F j True m" using pay_at unfolding ie by simp
    from ri_causal_selected_nout_cut[OF wf[THEN conjunct1] jp sa pm] obtain S where
      cut: "ri_all_cut G T F j S" and expose: "ri_sc G T F (RIPPar ?B S)" by (elim exE conjE)
    have lc: "ri_all_cut G T (RIPPar F P) i (RIPPar S P)" unfolding ie by (rule ri_all_cut_left, fact cut, fact wf[THEN conjunct2])
    have residual: "ri_sc G T (RIPPar S P) V" by (rule ri_causal_output_cut_terminal, fact route, fact root, fact pair_at, fact lc)
    have edge: "ri_lts k G T F (RIANOut a m) S" by (rule ri_nout_exposure_lts, fact expose)
    show ?thesis by (rule disjI1, rule exI[where x=S], rule conjI, fact edge, fact residual)
  next
    assume right_at: "\<exists>j. i = RIBRight # j \<and> j \<in> ri_prefix_positions RITagNOut P"
    from right_at obtain j where ie: "i = RIBRight # j" and jp: "j \<in> ri_prefix_positions RITagNOut P" by (elim exE conjE)
    have sa: "ri_nport_public P j False a" using sub_at unfolding ie by simp
    have pm: "ri_nport_public P j True m" using pay_at unfolding ie by simp
    from ri_causal_selected_nout_cut[OF wf[THEN conjunct2] jp sa pm] obtain S where
      cut: "ri_all_cut G T P j S" and expose: "ri_sc G T P (RIPPar ?B S)" by (elim exE conjE)
    have rc: "ri_all_cut G T (RIPPar F P) i (RIPPar F S)" unfolding ie by (rule ri_all_cut_right, fact cut, fact wf[THEN conjunct1])
    have residual: "ri_sc G T (RIPPar F S) V" by (rule ri_causal_output_cut_terminal, fact route, fact root, fact pair_at, fact rc)
    have edge: "ri_lts k G T P (RIANOut a m) S" by (rule ri_nout_exposure_lts, fact expose)
    show ?thesis by (rule disjI2, rule exI[where x=S], rule conjI, fact edge, fact residual)
  qed
qed

text \<open>The selected value can differ syntactically from the label;
restore exactly that label with the original typed AlgOut rule.\<close>
lemma ri_causal_value_cut_output:
  assumes cut: "ri_boundary_cut G T P i S" and look: "ri_public_output_at P i a w"
    and decl: "G a = Some (RIValueKind D)" and ve: "ri_value_eq T D v w"
  shows "ri_lts k G T P (RIAVOut a v) S"
proof -
  have expose: "ri_sc G T P (RIPPar (RIPVOut a w) S)" by (rule ri_cpar_public_cut_exposure, fact cut, fact look)
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF expose]]
  note fin = ri_proc_wf_finite[OF parts[THEN conjunct1]]
  have av: "ri_value_adm T v D" by (fact ve[unfolded ri_value_eq_def, THEN conjunct1])
  have wv: "ri_proc_wf G T (RIPVOut a v)" by (rule ri_proc_wf.WFVOut, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact decl, fact av)
  have same: "ri_sc G T (RIPVOut a v) (RIPVOut a w)"
    by (rule ri_sc.SCAlgOut, fact decl, fact ve, fact wv, fact parts[THEN conjunct1])
  have sc: "ri_sc G T P (RIPPar (RIPVOut a v) S)"
    by (rule ri_sc.SCTrans, fact expose, rule ri_sc_par_left, rule ri_sc.SCSym, fact same, fact parts[THEN conjunct2])
  show ?thesis by (rule ri_vout_exposure_lts, fact sc)
qed

lemma ri_causal_vout_split:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_lts k G T (RIPPar F P) (RIAVOut a v) V"
  shows "(\<exists>S. ri_lts k G T F (RIAVOut a v) S \<and> ri_sc G T (RIPPar S P) V) \<or>
    (\<exists>S. ri_lts k G T P (RIAVOut a v) S \<and> ri_sc G T (RIPPar F S) V)"
proof -
  let ?B = "RIPVOut a v :: 'd ri_proc"
  have sc: "ri_sc G T (RIPPar ?B V) (RIPPar F P)" by (rule ri_sc.SCSym, rule ri_lts_vout_exposure, fact st)
  from ri_sc_route_exists[OF sc] obtain c N where old: "ri_sc_route G T (RIPPar ?B V) (RIPPar F P) c N" by (elim exE)
  from ri_all_sc_route_lift[OF old] obtain M where route: "ri_all_sc_route G T (RIPPar ?B V) (RIPPar F P) c M" by (elim exE)
  note parts = ri_route_bij_parts[OF ri_sc_route_bij[OF old]]
  have pos: "[RIBLeft] \<in> ri_output_positions (RIPPar ?B V)" unfolding ri_output_positions_par ri_path_prefix_def by simp
  have dm: "[RIBLeft] \<in> Domain N" unfolding parts(1) by (fact pos)
  from dm obtain i where ij: "([RIBLeft],i) \<in> N" by (elim DomainE)
  have vi: "([RIBLeft],i) \<in> ri_prefix_route RITagVOut c" unfolding ri_prefix_route_value_exact[OF old] by (fact ij)
  have pair_at: "([RIBLeft],i) \<in> M" by (rule subsetD, rule ri_all_sc_route_contains, fact route, fact vi)
  have ip: "i \<in> ri_output_positions (RIPPar F P)" unfolding parts(2)[symmetric] by (rule RangeI, fact ij)
  have pub: "ri_public_output_at (RIPPar ?B V) [RIBLeft] a v" by simp
  from ri_sc_route_public_typed[OF old ij pub] obtain w D where look: "ri_public_output_at (RIPPar F P) i a w"
    and decl: "G a = Some (RIValueKind D)" and ve: "ri_value_eq T D v w" by (elim exE conjE)
  note wf = ri_completion_wf_par_components[OF ri_lts_source[OF st]]
  have root: "[] \<in> ri_all_positions ?B" by simp
  from ri_cpar_output_position_partition[OF ip] show ?thesis
  proof (rule disjE)
    assume left_at: "\<exists>j. i = RIBLeft # j \<and> j \<in> ri_output_positions F"
    from left_at obtain j where ie: "i = RIBLeft # j" and jp: "j \<in> ri_output_positions F" by (elim exE conjE)
    have lookup: "ri_public_output_at F j a w" using look unfolding ie by simp
    from ri_boundary_cut_exists[OF wf[THEN conjunct1] jp] obtain S where cut: "ri_boundary_cut G T F j S" by (elim exE)
    have lc: "ri_all_cut G T (RIPPar F P) i (RIPPar S P)" unfolding ie
      by (rule ri_all_cut_left, rule ri_boundary_cut_is_all_cut, fact cut, fact wf[THEN conjunct2])
    have residual: "ri_sc G T (RIPPar S P) V" by (rule ri_causal_output_cut_terminal, fact route, fact root, fact pair_at, fact lc)
    have edge: "ri_lts k G T F (RIAVOut a v) S" by (rule ri_causal_value_cut_output, fact cut, fact lookup, fact decl, fact ve)
    show ?thesis by (rule disjI1, rule exI[where x=S], rule conjI, fact edge, fact residual)
  next
    assume right_at: "\<exists>j. i = RIBRight # j \<and> j \<in> ri_output_positions P"
    from right_at obtain j where ie: "i = RIBRight # j" and jp: "j \<in> ri_output_positions P" by (elim exE conjE)
    have lookup: "ri_public_output_at P j a w" using look unfolding ie by simp
    from ri_boundary_cut_exists[OF wf[THEN conjunct2] jp] obtain S where cut: "ri_boundary_cut G T P j S" by (elim exE)
    have rc: "ri_all_cut G T (RIPPar F P) i (RIPPar F S)" unfolding ie
      by (rule ri_all_cut_right, rule ri_boundary_cut_is_all_cut, fact cut, fact wf[THEN conjunct1])
    have residual: "ri_sc G T (RIPPar F S) V" by (rule ri_causal_output_cut_terminal, fact route, fact root, fact pair_at, fact rc)
    have edge: "ri_lts k G T P (RIAVOut a v) S" by (rule ri_causal_value_cut_output, fact cut, fact lookup, fact decl, fact ve)
    show ?thesis by (rule disjI2, rule exI[where x=S], rule conjI, fact edge, fact residual)
  qed
qed

end
