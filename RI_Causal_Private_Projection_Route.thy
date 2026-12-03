theory RI_Causal_Private_Projection_Route
  imports RI_Causal_Private_Factor
begin

lemma ri_causal_colour_left_erase:
  assumes route: "ri_all_sc_route G T (RIPPar F P) X c M"
    and dx: "distinct xs" and sx: "set xs = ri_colour_side RIBLeft M"
    and cut: "ri_all_cuts G T X xs R"
  shows "ri_sc G T P R"
proof -
  note w = ri_completion_wf_par_components[OF ri_sc_source[OF ri_all_sc_route_forget[OF route]]]
  let ?S = "ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P)) \<union>
    ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions F))"
  have comm: "ri_all_sc_route G T (RIPPar P F) (RIPPar F P) (RIBCParComm G T P F) ?S"
    by (rule ri_all_sc_route.SCParComm, rule ri_colour_par_wf, fact w[THEN conjunct2], fact w[THEN conjunct1],
        rule ri_colour_par_wf, fact w[THEN conjunct1], fact w[THEN conjunct2])
  have swapped: "ri_all_sc_route G T (RIPPar P F) X (RIBCTrans (RIBCParComm G T P F) c) (ri_route_comp ?S M)"
    by (rule ri_all_sc_route.SCTrans, fact comm, fact route)
  have shape: "\<And>i j. (RIBRight # i,j) \<in> ?S \<Longrightarrow> j = RIBLeft # i"
    unfolding ri_route_prefix_def ri_route_id_def by auto
  have swap_at: "\<And>i. i \<in> ri_all_positions F \<Longrightarrow> (RIBRight # i,RIBLeft # i) \<in> ?S"
  proof -
    fix i assume i: "i \<in> ri_all_positions F"
    have ii: "(i,i) \<in> ri_route_id (ri_all_positions F)" using i unfolding ri_route_id_def by blast
    show "(RIBRight # i,RIBLeft # i) \<in> ?S"
      by (rule UnI2, unfold ri_route_prefix_def, rule image_eqI[where x="(i,i)"], simp, fact ii)
  qed
  have side: "ri_colour_side RIBRight (ri_route_comp ?S M) = ri_colour_side RIBLeft M"
  proof (rule equalityI)
    show "ri_colour_side RIBRight (ri_route_comp ?S M) \<subseteq> ri_colour_side RIBLeft M"
      using shape unfolding ri_colour_side_def ri_route_comp_def by blast
    show "ri_colour_side RIBLeft M \<subseteq> ri_colour_side RIBRight (ri_route_comp ?S M)"
    proof (rule subsetI)
      fix j assume j: "j \<in> ri_colour_side RIBLeft M"
      from j obtain i where ij: "(RIBLeft # i,j) \<in> M" unfolding ri_colour_side_def by blast
      note dom_eq = ri_route_bij_parts(1)[OF ri_all_sc_route_bij[OF route]]
      have dm: "RIBLeft # i \<in> Domain M" by (rule DomainI, fact ij)
      have at: "i \<in> ri_all_positions F" using dm unfolding dom_eq ri_all_positions_par ri_path_prefix_def by auto
      have sw: "(RIBRight # i,RIBLeft # i) \<in> ?S" by (rule swap_at, fact at)
      have pair: "(RIBRight # i,j) \<in> ri_route_comp ?S M" unfolding ri_route_comp_def using sw ij by blast
      show "j \<in> ri_colour_side RIBRight (ri_route_comp ?S M)" unfolding ri_colour_side_def using pair by blast
    qed
  qed
  have s: "set xs = ri_colour_side RIBRight (ri_route_comp ?S M)" unfolding side by (fact sx)
  show ?thesis by (rule ri_colour_right_erase, fact swapped, fact dx, fact s, fact cut)
qed

text \<open>Unlike live-owner transport, this extraction also permits an
owner that is vacuous in one projection or in the terminal continuation.
The frame being removed is fixed by the actual typed path.\<close>
lemma ri_causal_open_extract_any:
  assumes ctx: "ri_act_wf G T C J U" and bound: "m \<in> ri_boundary_binders C"
    and decl: "J m = Some K" and bw: "ri_proc_wf J U B"
  shows "ri_owner_extract G T m K (ri_act_plug C B) (ri_act_plug (ri_open_selected_frame m C) B)"
  using ctx bound decl bw
proof (induction rule: ri_act_wf.induct)
  case AHole show ?case using AHole.prems(1) by simp
next
  case ALeft
  show ?case unfolding ri_act_plug.simps ri_open_selected_frame.simps
    by (rule ri_owner_extract.OELeft, rule ALeft.IH, fact ALeft.prems(1)[unfolded ri_boundary_binders.simps],
        fact ALeft.prems(2), fact ALeft.prems(3), fact ALeft.hyps(2))
next
  case ARight
  show ?case unfolding ri_act_plug.simps ri_open_selected_frame.simps
    by (rule ri_owner_extract.OERight, fact ARight.hyps(1), rule ARight.IH,
        fact ARight.prems(1)[unfolded ri_boundary_binders.simps], fact ARight.prems(2), fact ARight.prems(3))
next
  case (ANew G T n L C J U)
  show ?case
  proof (cases "m = n")
    case True
    have decl: "J n = Some L"
      by (rule ri_ctx_extends_at, rule ri_act_name_extension, fact ANew.hyps(4), simp)
    have kl: "K = L" using decl ANew.prems(2) True by simp
    have w: "ri_proc_wf (G(n := Some L)) T (ri_act_plug C B)"
      by (rule ri_act_plug_wf, fact ANew.hyps(4), fact ANew.prems(3))
    have opened_n: "ri_open_selected_frame n (RIANew n L # C) = C" by simp
    have extracted: "ri_owner_extract G T n L (RIPNew n L (ri_act_plug C B)) (ri_act_plug C B)"
      by (rule ri_owner_extract.OEHere, fact ANew.hyps(3), fact w)
    show ?thesis
      by (simp only: True kl opened_n ri_act_plug.simps, rule extracted)
  next
    case False
    have b: "m \<in> ri_boundary_binders C" using ANew.prems(1) False by simp
    have op: "ri_open_selected_frame m (RIANew n L # C) = RIANew n L # ri_open_selected_frame m C" using False by simp
    show ?thesis unfolding op ri_act_plug.simps
      by (rule ri_owner_extract.OENew, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3),
        rule ANew.IH, fact b, fact ANew.prems(2), fact ANew.prems(3))
  qed
qed

end
