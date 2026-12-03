theory RI_Causal_Visible_Bound_Split
  imports RI_Causal_Visible_Output_Matching
begin

text \<open>The selected bound-output occurrence retains its actual origin.
  The opposite projection cannot contain the opened owner.\<close>
lemma ri_causal_colour_root_exact:
  assumes w: "ri_proc_wf G T P" and root: "[] \<in> ri_all_positions P"
  shows "ri_colour_fact G T P [[]] [] P RIPZero"
    and "ri_colour_fact G T P [] [[]] RIPZero P"
proof -
  have z: "ri_proc_wf G T RIPZero" by (rule ri_colour_zero_wf, fact w)
  have self: "ri_all_cuts G T P [] P" by (rule ri_all_cuts.BCNil, fact w)
  have erase: "ri_all_cuts G T P [[]] RIPZero"
    by (rule ri_all_cuts.BCCons, rule ri_all_cut_root, fact w, fact root, rule ri_all_cuts.BCNil, fact z)
  have sc1: "ri_sc G T P (RIPPar P RIPZero)" by (rule ri_sc.SCSym, rule ri_sc_par_unit, fact w)
  have sc2: "ri_sc G T P (RIPPar RIPZero P)" by (rule ri_colour_left_unit, fact w)
  show "ri_colour_fact G T P [[]] [] P RIPZero"
    unfolding ri_colour_fact_def using self erase sc1 by (simp add: ri_leaf_public_root[OF root] ri_names_zero)
  show "ri_colour_fact G T P [] [[]] RIPZero P"
    unfolding ri_colour_fact_def using self erase sc2 by (simp add: ri_leaf_public_root[OF root] ri_names_zero)
qed

lemma ri_causal_bout_split:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_lts k G T (RIPPar F P) (RIABOut a m K) V"
  shows "(\<exists>S. ri_lts k G T F (RIABOut a m K) S \<and> ri_sc (G(m := Some K)) T (RIPPar S P) V) \<or>
    (\<exists>S. ri_lts k G T P (RIABOut a m K) S \<and> ri_sc (G(m := Some K)) T (RIPPar F S) V)"
proof -
  let ?J = "G(m := Some K)"
  let ?Out = "RIPNOut a m :: 'd ri_proc"
  let ?Body = "RIPPar ?Out V"
  let ?X = "RIPNew m K ?Body"
  have lab: "ri_action_wf G T (RIABOut a m K)" by (rule ri_lts_label, fact st)
  have mf: "m \<notin> dom G" by (fact lab[unfolded ri_action_wf.simps, THEN conjunct2])
  note fin = ri_proc_wf_finite[OF ri_lts_source[OF st]]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have sc: "ri_sc G T (RIPPar F P) ?X" by (rule ri_lts_bout_exposure, fact st)
  from ri_sc_route_exists[OF sc] obtain c N where old: "ri_sc_route G T (RIPPar F P) ?X c N" by (elim exE)
  from ri_all_sc_route_lift[OF old] obtain M where route: "ri_all_sc_route G T (RIPPar F P) ?X c M" by (elim exE)
  have finite_pos: "finite (ri_all_positions ?X)" by (rule ri_all_positions_finite, rule ri_sc_target, fact sc)
  have xl: "ri_colour_side RIBLeft M \<subseteq> ri_all_positions ?X" using ri_colour_side_partition(2)[OF route] by blast
  have yr: "ri_colour_side RIBRight M \<subseteq> ri_all_positions ?X" using ri_colour_side_partition(2)[OF route] by blast
  have fl: "finite (ri_colour_side RIBLeft M)" by (rule finite_subset, fact xl, fact finite_pos)
  have fr: "finite (ri_colour_side RIBRight M)" by (rule finite_subset, fact yr, fact finite_pos)
  from ri_all_finite_list[OF fl] obtain xs where dx: "distinct xs" and sx: "set xs = ri_colour_side RIBLeft M" by (elim exE conjE)
  from ri_all_finite_list[OF fr] obtain ys where dy: "distinct ys" and sy: "set ys = ri_colour_side RIBRight M" by (elim exE conjE)
  have ok: "ri_colour_ok ?X xs ys" by (rule ri_colour_routed_ok, fact route, fact dx, fact dy, fact sx, fact sy)
  let ?xs = "ri_colour_paths RIBBody xs"
  let ?ys = "ri_colour_paths RIBBody ys"
  let ?ox = "ri_colour_paths RIBLeft ?xs"
  let ?oy = "ri_colour_paths RIBLeft ?ys"
  have body_ok: "ri_colour_ok ?Body ?xs ?ys" by (rule ri_colour_new_ok, fact ok)
  have out_ok: "ri_colour_ok ?Out ?ox ?oy" by (rule ri_colour_par_ok(1), fact body_ok)
  have v_ok: "ri_colour_ok V (ri_colour_paths RIBRight ?xs) (ri_colour_paths RIBRight ?ys)" by (rule ri_colour_par_ok(2), fact body_ok)
  note wf = ri_completion_wf_par_components[OF ri_bout_exposure_body_wf[OF st]]
  have ow: "ri_proc_wf ?J T ?Out" by (fact wf[THEN conjunct1])
  have vw: "ri_proc_wf ?J T V" by (fact wf[THEN conjunct2])
  from ri_colour_factor[OF vw v_ok] obtain A B where vf: "ri_colour_fact ?J T V (ri_colour_paths RIBRight ?xs) (ri_colour_paths RIBRight ?ys) A B" by (elim exE)
  note vc = vf[unfolded ri_colour_fact_def]
  have aw: "ri_proc_wf ?J T A" by (rule ri_all_cuts_typed, fact vc[THEN conjunct1])
  have bw: "ri_proc_wf ?J T B" by (rule ri_all_cuts_typed, fact vc[THEN conjunct2, THEN conjunct1])
  have vsc: "ri_sc ?J T (RIPPar A B) V" by (rule ri_sc.SCSym, fact vc[THEN conjunct2, THEN conjunct2, THEN conjunct1])
  have root: "[] \<in> ri_all_positions ?Out" by simp
  have live: "m \<in> ri_proc_names ?Out" by (simp add: ri_names_nout)
  have none: "G m = None" using mf unfolding dom_def by simp
  from ri_colour_root_lists[OF out_ok root] show ?thesis
  proof (rule disjE)
    assume branch: "?ox = [[]] \<and> ?oy = []"
    have ofact: "ri_colour_fact ?J T ?Out ?ox ?oy ?Out RIPZero"
      unfolding branch[THEN conjunct1] branch[THEN conjunct2] by (rule ri_causal_colour_root_exact(1), fact ow, fact root)
    have body_fact: "ri_colour_fact ?J T ?Body ?xs ?ys (RIPPar ?Out A) (RIPPar RIPZero B)"
      by (rule ri_colour_par_fact, fact body_ok, fact ofact, fact vf)
    note bc = body_fact[unfolded ri_colour_fact_def]
    have sep: "m \<notin> ri_proc_names (RIPPar ?Out A) \<or> m \<notin> ri_proc_names (RIPPar RIPZero B)"
      by (rule ri_colour_new_separation, fact ok, fact bc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1], fact bc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2])
    have live_sender: "m \<in> ri_proc_names (RIPPar ?Out A)" using live unfolding ri_names_par by blast
    have unused: "m \<notin> ri_proc_names B" using sep live_sender unfolding ri_names_par by blast
    have passive_w: "ri_proc_wf G T B" by (rule ri_proc_wf_drop_name, fact bw, fact mf, fact unused)
    have whole: "ri_colour_fact G T ?X xs ys (RIPNew m K (RIPPar ?Out A)) (RIPNew m K (RIPPar RIPZero B))"
      by (rule ri_colour_new_fact, fact fg, fact ft, fact mf, fact ok, fact body_fact)
    note wc = whole[unfolded ri_colour_fact_def]
    have fsc: "ri_sc G T F (RIPNew m K (RIPPar ?Out A))" by (rule ri_colour_right_erase, fact route, fact dy, fact sy, fact wc[THEN conjunct1])
    have psc: "ri_sc G T P (RIPNew m K (RIPPar RIPZero B))" by (rule ri_causal_colour_left_erase, fact route, fact dx, fact sx, fact wc[THEN conjunct2, THEN conjunct1])
    have passive_sc: "ri_sc G T P B"
      by (rule ri_sc.SCTrans, fact psc, rule ri_sc.SCTrans,
          rule ri_sc.SCNew, fact fg, fact ft, fact mf, rule ri_sc.SCSym, rule ri_colour_left_unit, fact bw,
          rule ri_sc_vacuous_new, fact passive_w, fact mf)
    have passive_big: "ri_sc ?J T P B" by (rule ri_causal_open_update_sc, fact passive_sc, rule disjI1, fact none)
    have edge: "ri_lts k G T F (RIABOut a m K) A" by (rule ri_bout_exposure_lts, fact fsc, fact lab)
    have final_sc: "ri_sc ?J T (RIPPar A P) V"
      by (rule ri_sc.SCTrans, rule ri_sc_par_right, fact aw, fact passive_big, fact vsc)
    show ?thesis by (rule disjI1, rule exI[where x=A], rule conjI, fact edge, fact final_sc)
  next
    assume branch: "?ox = [] \<and> ?oy = [[]]"
    have ofact: "ri_colour_fact ?J T ?Out ?ox ?oy RIPZero ?Out"
      unfolding branch[THEN conjunct1] branch[THEN conjunct2] by (rule ri_causal_colour_root_exact(2), fact ow, fact root)
    have body_fact: "ri_colour_fact ?J T ?Body ?xs ?ys (RIPPar RIPZero A) (RIPPar ?Out B)"
      by (rule ri_colour_par_fact, fact body_ok, fact ofact, fact vf)
    note bc = body_fact[unfolded ri_colour_fact_def]
    have sep: "m \<notin> ri_proc_names (RIPPar RIPZero A) \<or> m \<notin> ri_proc_names (RIPPar ?Out B)"
      by (rule ri_colour_new_separation, fact ok, fact bc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1], fact bc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2])
    have live_sender: "m \<in> ri_proc_names (RIPPar ?Out B)" using live unfolding ri_names_par by blast
    have unused: "m \<notin> ri_proc_names A" using sep live_sender unfolding ri_names_par by blast
    have passive_w: "ri_proc_wf G T A" by (rule ri_proc_wf_drop_name, fact aw, fact mf, fact unused)
    have whole: "ri_colour_fact G T ?X xs ys (RIPNew m K (RIPPar RIPZero A)) (RIPNew m K (RIPPar ?Out B))"
      by (rule ri_colour_new_fact, fact fg, fact ft, fact mf, fact ok, fact body_fact)
    note wc = whole[unfolded ri_colour_fact_def]
    have fsc: "ri_sc G T F (RIPNew m K (RIPPar RIPZero A))" by (rule ri_colour_right_erase, fact route, fact dy, fact sy, fact wc[THEN conjunct1])
    have psc: "ri_sc G T P (RIPNew m K (RIPPar ?Out B))" by (rule ri_causal_colour_left_erase, fact route, fact dx, fact sx, fact wc[THEN conjunct2, THEN conjunct1])
    have passive_sc: "ri_sc G T F A"
      by (rule ri_sc.SCTrans, fact fsc, rule ri_sc.SCTrans,
          rule ri_sc.SCNew, fact fg, fact ft, fact mf, rule ri_sc.SCSym, rule ri_colour_left_unit, fact aw,
          rule ri_sc_vacuous_new, fact passive_w, fact mf)
    have passive_big: "ri_sc ?J T F A" by (rule ri_causal_open_update_sc, fact passive_sc, rule disjI1, fact none)
    have edge: "ri_lts k G T P (RIABOut a m K) B" by (rule ri_bout_exposure_lts, fact psc, fact lab)
    have final_sc: "ri_sc ?J T (RIPPar F B) V"
      by (rule ri_sc.SCTrans, rule ri_sc_par_left, fact passive_big, fact bw, fact vsc)
    show ?thesis by (rule disjI2, rule exI[where x=B], rule conjI, fact edge, fact final_sc)
  qed
qed

end
