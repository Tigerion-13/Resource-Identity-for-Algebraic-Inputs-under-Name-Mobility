theory RI_Causal_Closure_Complete
  imports RI_Causal_Fresh_Challenge_Absorption
begin

section \<open>Causal Visible Output Split\<close>

(* Source theory: RI_Causal_Visible_Output_Split (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Causal Visible Output Matching\<close>

(* Source theory: RI_Causal_Visible_Output_Matching (v1.1.0). Original body follows. *)

lemma ri_causal_output_split:
  assumes lab: "ri_sem_output_label l"
    and st: "ri_lts k G T (RIPPar F P) (ri_nb_realize c l) V"
  shows "(\<exists>S. ri_lts k G T F (ri_nb_realize c l) S \<and> ri_sc G T (RIPPar S P) V) \<or>
    (\<exists>S. ri_lts k G T P (ri_nb_realize c l) S \<and> ri_sc G T (RIPPar F S) V)"
proof (cases l)
  case RISNTau
  from lab show ?thesis unfolding RISNTau by simp
next
  case (RISNVOut u v)
  show ?thesis unfolding RISNVOut ri_nb_realize.simps
    by (rule ri_causal_vout_split, fact st[unfolded RISNVOut ri_nb_realize.simps])
next
  case (RISNNOut u w)
  show ?thesis unfolding RISNNOut ri_nb_realize.simps
    by (rule ri_causal_nout_split, fact st[unfolded RISNNOut ri_nb_realize.simps])
next
  case (RISNDemand d)
  from lab show ?thesis unfolding RISNDemand by simp
qed

lemma ri_causal_output_right_lift:
  assumes lab: "ri_sem_output_label l" and ok: "ri_nb_ok G H T l"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and st: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q"
  shows "ri_lts k (ri_chart_env G H c) T (RIPPar F P) (ri_nb_realize c l) (RIPPar F Q)"
proof -
  let ?E = "ri_chart_env G H c"
  have target: "ri_nb_target G H T l = T" by (rule ri_sem_output_target, fact lab)
  have nctx: "ri_action_nctx ?E (ri_nb_realize c l) = ?E" by (rule ri_nb_realize_nctx)
  have vctx: "ri_action_vctx ?E T (ri_nb_realize c l) = T"
    by (rule trans, rule ri_nb_realize_vctx, rule ri_config_rep_chart, fact cf, fact ok, fact target)
  have cq: "ri_config_rep G H T c Q" by (fact ri_nb_endpoint[OF cp ok st, unfolded target])
  have first: "ri_sc ?E T (RIPPar F P) (RIPPar P F)"
    by (rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cf, rule ri_config_rep_proc, fact cp)
  have last: "ri_sc ?E T (RIPPar Q F) (RIPPar F Q)"
    by (rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cq, rule ri_config_rep_proc, fact cf)
  have mid: "ri_lts k ?E T (RIPPar P F) (ri_nb_realize c l) (RIPPar Q F)"
    by (rule ri_lts_par_intro, fact st, rule ri_config_rep_proc, fact cf)
  show ?thesis by (rule ri_boundary_lts_cong, fact mid, fact first, unfold nctx vctx, fact last)
qed

lemma ri_causal_weak_output_right_lift:
  assumes lab: "ri_sem_output_label l" and ok: "ri_nb_ok G H T l"
    and cf: "ri_config_rep G H T c F" and cq: "ri_config_rep G H T c Q"
    and weak_at: "ri_sem_weak_out k G H T (ri_config_class G H T c Q) l Z"
  shows "\<exists>Q'. ri_config_rep G H T c Q' \<and> Z = ri_config_class G H T c Q' \<and>
    ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar F Q)) l (ri_config_class G H T c (RIPPar F Q'))"
proof -
  let ?E = "ri_chart_env G H c"
  from ri_sem_weak_out_rep[OF cq lab ok, THEN iffD1, OF weak_at] obtain A B Q' where
    pre: "ri_red_star k ?E T Q A" and vis: "ri_lts k ?E T A (ri_nb_realize c l) B"
    and post: "ri_red_star k ?E T B Q'" and ze: "Z = ri_config_class G H T c Q'" by (elim exE conjE)
  have target: "ri_nb_target G H T l = T" by (rule ri_sem_output_target, fact lab)
  have ca: "ri_config_rep G H T c A" by (rule ri_cpar_star_rep, fact cq, fact pre)
  have cb: "ri_config_rep G H T c B" by (fact ri_nb_endpoint[OF ca ok vis, unfolded target])
  have cq': "ri_config_rep G H T c Q'" by (rule ri_cpar_star_rep, fact cb, fact post)
  have pre_new: "ri_red_star k ?E T (RIPPar F Q) (RIPPar F A)"
    by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cf, fact pre)
  have vis_new: "ri_lts k ?E T (RIPPar F A) (ri_nb_realize c l) (RIPPar F B)"
    by (rule ri_causal_output_right_lift, fact lab, fact ok, fact cf, fact ca, fact vis)
  have post_new: "ri_red_star k ?E T (RIPPar F B) (RIPPar F Q')"
    by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cf, fact post)
  have weak_new: "ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar F Q)) l (ri_config_class G H T c (RIPPar F Q'))"
    by (rule ri_sem_weak_out_rep[THEN iffD2], rule ri_cpar_rep, fact cf, fact cq, fact lab, fact ok,
      rule exI[where x="RIPPar F A"], rule exI[where x="RIPPar F B"], rule exI[where x="RIPPar F Q'"],
      rule conjI, fact pre_new, rule conjI, fact vis_new, rule conjI, fact post_new, rule refl)
  show ?thesis by (rule exI[where x=Q'], rule conjI, fact cq', rule conjI, fact ze, fact weak_new)
qed

lemma ri_cpar_output_match_image:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and lab: "ri_sem_output_label l"
    and step_at: "ri_nb_class_step k G H T (ri_config_class G H T c (RIPPar F P)) l A"
  shows "\<exists>B. ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar F Q)) l B \<and> ri_cpar_image R G H T A B"
proof -
  let ?E = "ri_chart_env G H c"
  have both: "ri_config_rep G H T c (RIPPar F P)" by (rule ri_cpar_rep, fact cf, fact cp)
  have bothq: "ri_config_rep G H T c (RIPPar F Q)" by (rule ri_cpar_rep, fact cf, fact cq)
  have ok: "ri_nb_ok G H T l" by (fact step_at[unfolded ri_nb_class_step_def, THEN conjunct1])
  have target: "ri_nb_target G H T l = T" by (rule ri_sem_output_target, fact lab)
  from ri_nb_class_step_rep[OF both ok, THEN iffD1, OF step_at] obtain V where
    raw: "ri_lts k ?E T (RIPPar F P) (ri_nb_realize c l) V"
    and ae0: "A = ri_config_class G H (ri_nb_target G H T l) c V" by (elim exE conjE)
  have ae: "A = ri_config_class G H T c V" by (fact ae0[unfolded target])
  from ri_causal_output_split[OF lab raw] show ?thesis
  proof (rule disjE)
    assume left_at: "\<exists>S. ri_lts k ?E T F (ri_nb_realize c l) S \<and> ri_sc ?E T (RIPPar S P) V"
    from left_at obtain S where edge: "ri_lts k ?E T F (ri_nb_realize c l) S" and sc: "ri_sc ?E T (RIPPar S P) V" by (elim exE conjE)
    have cs: "ri_config_rep G H T c S" by (fact ri_nb_endpoint[OF cf ok edge, unfolded target])
    have aeq: "A = ri_config_class G H T c (RIPPar S P)"
      unfolding ae by (rule sym, rule ri_cpar_sc_class, rule ri_cpar_rep, fact cs, fact cp, fact sc)
    have edgeq: "ri_lts k ?E T (RIPPar F Q) (ri_nb_realize c l) (RIPPar S Q)"
      by (rule ri_lts_par_intro, fact edge, rule ri_config_rep_proc, fact cq)
    have weak: "ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar F Q)) l (ri_config_class G H T c (RIPPar S Q))"
      by (rule ri_sem_weak_out_rep[THEN iffD2], fact bothq, fact lab, fact ok,
        rule exI[where x="RIPPar F Q"], rule exI[where x="RIPPar S Q"], rule exI[where x="RIPPar S Q"],
        rule conjI, rule rtranclp.rtrancl_refl, rule conjI, fact edgeq, rule conjI, rule rtranclp.rtrancl_refl, rule refl)
    have end_rel: "ri_cpar_image R G H T A (ri_config_class G H T c (RIPPar S Q))"
      unfolding aeq by (rule ri_cpar_imageI, fact cs, fact cp, fact cq, fact rel)
    show ?thesis by (rule exI, rule conjI, fact weak, fact end_rel)
  next
    assume right_at: "\<exists>S. ri_lts k ?E T P (ri_nb_realize c l) S \<and> ri_sc ?E T (RIPPar F S) V"
    from right_at obtain S where edge: "ri_lts k ?E T P (ri_nb_realize c l) S" and sc: "ri_sc ?E T (RIPPar F S) V" by (elim exE conjE)
    have cs: "ri_config_rep G H T c S" by (fact ri_nb_endpoint[OF cp ok edge, unfolded target])
    have aeq: "A = ri_config_class G H T c (RIPPar F S)"
      unfolding ae by (rule sym, rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cs, fact sc)
    have sem0: "ri_nb_class_step k G H T (ri_config_class G H T c P) l (ri_config_class G H (ri_nb_target G H T l) c S)"
      by (rule ri_nb_class_step_intro, fact cp, fact ok, fact edge)
    have sem: "ri_nb_class_step k G H T (ri_config_class G H T c P) l (ri_config_class G H T c S)" by (fact sem0[unfolded target])
    have field: "ri_nwss_out_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
      by (rule ri_nwss_obligations_parts(4), rule ri_nwss_parts(4), fact nw, fact rel)
    from field lab sem obtain Z where weak: "ri_sem_weak_out k G H T (ri_config_class G H T c Q) l Z"
      and related: "R G H T (ri_config_class G H T c S) Z" unfolding ri_nwss_out_at_def by blast
    from ri_causal_weak_output_right_lift[OF lab ok cf cq weak] obtain Q' where cq': "ri_config_rep G H T c Q'"
      and ze: "Z = ri_config_class G H T c Q'"
      and run: "ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar F Q)) l (ri_config_class G H T c (RIPPar F Q'))" by (elim exE conjE)
    have end_rel: "ri_cpar_image R G H T A (ri_config_class G H T c (RIPPar F Q'))"
      unfolding aeq by (rule ri_cpar_imageI, fact cf, fact cs, fact cq', fact related[unfolded ze])
    show ?thesis by (rule exI, rule conjI, fact run, fact end_rel)
  qed
qed

lemma ri_cpar_nwss_out_field_unary:
  assumes nw: "ri_nwss k R" and image_at: "ri_cpar_image R G H T X Y"
  shows "ri_nwss_out_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y"
proof -
  from image_at obtain c F P Q where cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)" and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  show ?thesis unfolding x y ri_nwss_out_at_def
  proof (intro allI impI)
    fix l A assume lab: "ri_sem_output_label l" and st: "ri_nb_class_step k G H T (ri_config_class G H T c (RIPPar F P)) l A"
    from ri_cpar_output_match_image[OF nw cf cp cq rel lab st] obtain B where
      run: "ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar F Q)) l B" and end_rel: "ri_cpar_image R G H T A B" by (elim exE conjE)
    show "\<exists>B. ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar F Q)) l B \<and> ri_unary_closure (ri_cpar_image R) G H T A B"
      by (rule exI[where x=B], rule conjI, fact run, rule ri_unary_closure_base, fact end_rel)
  qed
qed


section \<open>Causal Visible Bound Split\<close>

(* Source theory: RI_Causal_Visible_Bound_Split (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Causal Visible Bound Matching\<close>

(* Source theory: RI_Causal_Visible_Bound_Matching (v1.1.0). Original body follows. *)

lemma ri_causal_bout_passive_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and ref_at: "ri_config_rep G (H(h := Some K)) T (c(h := m)) V"
    and env: "ri_chart_env G (H(h := Some K)) (c(h := m)) = (ri_chart_env G H c)(m := Some K)"
    and mf: "m \<notin> dom (ri_chart_env G H c)"
  shows "ri_config_rep G (H(h := Some K)) T (c(h := m)) P"
  by (rule ri_causal_rep_from_wf, fact ref_at, unfold env, rule ri_owner_weaken_one, rule ri_config_rep_proc, fact cp, fact mf)

lemma ri_causal_bout_right_lift:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cf: "ri_proc_wf G T F" and st: "ri_lts k G T P (RIABOut a m K) S"
  shows "ri_lts k G T (RIPPar F P) (RIABOut a m K) (RIPPar F S)"
proof -
  have mf: "m \<notin> dom G" by (fact ri_lts_label[OF st, unfolded ri_action_wf.simps, THEN conjunct2])
  have mid: "ri_lts k G T (RIPPar P F) (RIABOut a m K) (RIPPar S F)" by (rule ri_lts_par_intro, fact st, fact cf)
  have pre: "ri_sc G T (RIPPar F P) (RIPPar P F)" by (rule ri_sc_par_comm_wf, fact cf, rule ri_lts_source, fact st)
  have sw: "ri_proc_wf (G(m := Some K)) T S" by (fact ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have post: "ri_sc (G(m := Some K)) T (RIPPar S F) (RIPPar F S)"
    by (rule ri_sc_par_comm_wf, fact sw, rule ri_owner_weaken_one, fact cf, fact mf)
  show ?thesis by (rule ri_boundary_lts_cong, fact mid, fact pre, unfold ri_action_nctx.simps ri_action_vctx.simps, fact post)
qed

text \<open>After an actual bound output, the non-emitting component is
  weakened into the opened world. The two opened targets are compared
  at precisely the handle requested in the original NWSS clause.\<close>
theorem ri_cpar_bout_match_unary:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and step_at: "ri_bout_res_step k G H T (ri_config_class G H T c (RIPPar F P)) u K C"
    and hf: "h \<notin> dom H"
  shows "\<exists>D A B. ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar F Q)) u K D \<and>
    ri_handle_res_open G H T K C h A \<and> ri_handle_res_open G H T K D h B \<and>
    ri_unary_closure (ri_cpar_image R) G (H(h := Some K)) T A B"
proof -
  let ?E = "ri_chart_env G H c"
  let ?a = "ri_realize_ref c u"
  have both: "ri_config_rep G H T c (RIPPar F P)" by (rule ri_cpar_rep, fact cf, fact cp)
  have bothq: "ri_config_rep G H T c (RIPPar F Q)" by (rule ri_cpar_rep, fact cf, fact cq)
  have um: "u \<in> ri_refs G H" using step_at unfolding ri_bout_res_step_def ri_bout_class_step_def by blast
  from ri_bout_res_step_rep[OF both um hf, THEN iffD1, OF step_at] obtain m V where
    raw: "ri_lts k ?E T (RIPPar F P) (RIABOut ?a m K) V"
    and ce: "C = ri_handle_res_class G H T K h (ri_config_class G (H(h := Some K)) T (c(h := m)) V)" by (elim exE conjE)
  let ?H = "H(h := Some K)"
  let ?c = "c(h := m)"
  let ?J = "?E(m := Some K)"
  let ?V = "ri_config_class G ?H T ?c V"
  have mf: "m \<notin> dom ?E" by (fact ri_lts_label[OF raw, unfolded ri_action_wf.simps, THEN conjunct2])
  have cv: "ri_config_rep G ?H T ?c V" by (rule ri_bout_endpoint, fact both, fact hf, fact raw)
  have env: "ri_chart_env G ?H ?c = ?J" by (rule ri_chart_handle_single_env, rule ri_config_rep_chart, fact cp, fact hf, fact mf)
  have fp: "ri_config_rep G ?H T ?c F" by (rule ri_causal_bout_passive_rep, fact cf, fact cv, fact env, fact mf)
  have pp: "ri_config_rep G ?H T ?c P" by (rule ri_causal_bout_passive_rep, fact cp, fact cv, fact env, fact mf)
  have qp: "ri_config_rep G ?H T ?c Q" by (rule ri_causal_bout_passive_rep, fact cq, fact cv, fact env, fact mf)
  have open_v: "ri_handle_res_open G H T K C h ?V" unfolding ce ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, fact cv)
  from ri_causal_bout_split[OF raw] show ?thesis
  proof (rule disjE)
    assume left_at: "\<exists>S. ri_lts k ?E T F (RIABOut ?a m K) S \<and> ri_sc ?J T (RIPPar S P) V"
    from left_at obtain S where edge: "ri_lts k ?E T F (RIABOut ?a m K) S" and sc: "ri_sc ?J T (RIPPar S P) V" by (elim exE conjE)
    have cs: "ri_config_rep G ?H T ?c S" by (rule ri_bout_endpoint, fact cf, fact hf, fact edge)
    have nf: "m \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact mf)
    let ?G = "G(m := Some K)"
    have at: "?c h = m" by (rule fun_upd_same)
    have rep_iff_at: "\<And>A. ri_config_rep ?G H T ?c A \<longleftrightarrow> ri_config_rep G ?H T ?c A"
    proof -
      fix A
      show "ri_config_rep ?G H T ?c A \<longleftrightarrow> ri_config_rep G ?H T ?c A"
        by (rule ri_prom_rep_iff[where G=G and H=H and T=T and c="?c"
              and n=m and h=h and K=K and P=A], fact nf, fact hf, fact at)
    qed
    have rp: "ri_config_rep ?G H T ?c P" by (rule rep_iff_at[THEN iffD2], fact pp)
    have rq: "ri_config_rep ?G H T ?c Q" by (rule rep_iff_at[THEN iffD2], fact qp)
    have rs: "ri_config_rep ?G H T ?c S" by (rule rep_iff_at[THEN iffD2], fact cs)
    have xp: "ri_public_extension G H T ?G (ri_config_class G H T c P) (ri_config_class ?G H T ?c P)"
      by (rule ri_hw_factor_rep(1), fact cp, fact hf, fact mf)
    have xq: "ri_public_extension G H T ?G (ri_config_class G H T c Q) (ri_config_class ?G H T ?c Q)"
      by (rule ri_hw_factor_rep(1), fact cq, fact hf, fact mf)
    have mon_rel: "R ?G H T (ri_config_class ?G H T ?c P) (ri_config_class ?G H T ?c Q)"
      by (rule ri_nwss_mon_apply, fact nw, fact rel, fact xp, fact xq)
    have par_at: "ri_unary_closure (ri_cpar_image R) ?G H T
      (ri_config_class ?G H T ?c (RIPPar S P)) (ri_config_class ?G H T ?c (RIPPar S Q))"
      by (rule ri_unary_closure_base, rule ri_cpar_imageI, fact rs, fact rp, fact rq, fact mon_rel)
    have prom_p: "ri_promotion G H T m h K (ri_config_class ?G H T ?c (RIPPar S P)) (ri_config_class G ?H T ?c (RIPPar S P))"
      by (rule ri_promotionI, fact nf, fact hf, fact at, rule ri_cpar_rep, fact rs, fact rp)
    have prom_q: "ri_promotion G H T m h K (ri_config_class ?G H T ?c (RIPPar S Q)) (ri_config_class G ?H T ?c (RIPPar S Q))"
      by (rule ri_promotionI, fact nf, fact hf, fact at, rule ri_cpar_rep, fact rs, fact rq)
    have eq: "ri_config_class G ?H T ?c (RIPPar S P) = ?V"
      by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cs, fact pp, unfold env, fact sc)
    let ?B = "ri_config_class G ?H T ?c (RIPPar S Q)"
    let ?D = "ri_handle_res_class G H T K h ?B"
    have edgeq: "ri_lts k ?E T (RIPPar F Q) (RIABOut ?a m K) (RIPPar S Q)" by (rule ri_lts_par_intro, fact edge, rule ri_config_rep_proc, fact cq)
    have strongq: "ri_bout_res_step k G H T (ri_config_class G H T c (RIPPar F Q)) u K ?D"
      by (rule ri_bout_res_step_rep[OF bothq um hf, THEN iffD2], rule exI[where x=m], rule exI[where x="RIPPar S Q"], rule conjI, fact edgeq, rule refl)
    have weakq: "ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar F Q)) u K ?D" by (rule ri_bout_res_is_weak, fact strongq)
    have open_q: "ri_handle_res_open G H T K ?D h ?B" unfolding ri_handle_res_open_rep
      by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, rule ri_cpar_rep, fact cs, fact qp)
    have end_rel: "ri_unary_closure (ri_cpar_image R) G ?H T ?V ?B"
      by (rule ri_unary_closure_prom, fact par_at, fact prom_p[unfolded eq], fact prom_q)
    show ?thesis by (rule exI[where x="?D"], rule exI[where x="?V"], rule exI[where x="?B"], rule conjI, fact weakq, rule conjI, fact open_v, rule conjI, fact open_q, fact end_rel)
  next
    assume right_at: "\<exists>S. ri_lts k ?E T P (RIABOut ?a m K) S \<and> ri_sc ?J T (RIPPar F S) V"
    from right_at obtain S where edge: "ri_lts k ?E T P (RIABOut ?a m K) S" and sc: "ri_sc ?J T (RIPPar F S) V" by (elim exE conjE)
    have cs: "ri_config_rep G ?H T ?c S" by (rule ri_bout_endpoint, fact cp, fact hf, fact edge)
    let ?S = "ri_config_class G ?H T ?c S"
    let ?C = "ri_handle_res_class G H T K h ?S"
    have child_step: "ri_bout_res_step k G H T (ri_config_class G H T c P) u K ?C"
      by (rule ri_bout_res_step_rep[OF cp um hf, THEN iffD2], rule exI[where x=m], rule exI[where x=S], rule conjI, fact edge, rule refl)
    have carrier: "?C \<in> ri_handle_res_carrier G H T K" by (rule ri_handle_res_carrier_intro, fact hf, rule ri_config_class_member, fact cs)
    have open_s: "ri_handle_res_open G H T K ?C h ?S" unfolding ri_handle_res_open_rep
      by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, fact cs)
    from ri_nwss_bout_match[OF nw rel child_step hf] obtain D0 A0 Z where
      weak_at: "ri_weak_bout_res k G H T (ri_config_class G H T c Q) u K D0"
      and oa: "ri_handle_res_open G H T K ?C h A0" and oz: "ri_handle_res_open G H T K D0 h Z" and related: "R G ?H T A0 Z" by (elim exE conjE)
    have uniq: "\<exists>!U. ri_handle_res_open G H T K ?C h U" by (rule ri_handle_res_open_total_unique, fact carrier, fact hf)
    have ae: "A0 = ?S" using uniq oa open_s by blast
    have weak_open: "ri_weak_bout_at k G H T (ri_config_class G H T c Q) u K h Z"
      by (rule ri_weak_bout_res_open_iff[THEN iffD1], rule ri_weak_bout_res_target, fact weak_at, fact oz, fact weak_at)
    from ri_causal_weak_bout_fixed[OF cq um hf mf weak_open] obtain M N Q' where
      pre: "ri_red_star k ?E T Q M" and visible: "ri_lts k ?E T M (RIABOut ?a m K) N"
      and post: "ri_red_star k ?J T N Q'" and cq': "ri_config_rep G ?H T ?c Q'"
      and ze: "Z = ri_config_class G ?H T ?c Q'" by (elim exE conjE)
    have pre_new: "ri_red_star k ?E T (RIPPar F Q) (RIPPar F M)" by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cf, fact pre)
    have vis_new: "ri_lts k ?E T (RIPPar F M) (RIABOut ?a m K) (RIPPar F N)" by (rule ri_causal_bout_right_lift, rule ri_config_rep_proc, fact cf, fact visible)
    have post_new: "ri_red_star k (ri_chart_env G ?H ?c) T (RIPPar F N) (RIPPar F Q')"
      unfolding env by (rule ri_cpar_red_star_right, fact ri_config_rep_proc[OF fp, unfolded env], fact post)
    let ?B = "ri_config_class G ?H T ?c (RIPPar F Q')"
    let ?D = "ri_handle_res_class G H T K h ?B"
    have weak_new: "ri_weak_bout_at k G H T (ri_config_class G H T c (RIPPar F Q)) u K h ?B"
      by (rule ri_weak_bout_at_rep[OF bothq um hf, THEN iffD2], rule exI[where x="RIPPar F M"], rule exI[where x=m], rule exI[where x="RIPPar F N"], rule exI[where x="RIPPar F Q'"],
        rule conjI, fact pre_new, rule conjI, fact vis_new, rule conjI, fact post_new, rule refl)
    have weakq: "ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar F Q)) u K ?D" unfolding ri_weak_bout_res_def
      by (rule exI[where x=h], rule exI[where x="?B"], rule conjI, fact weak_new, rule refl)
    have open_q: "ri_handle_res_open G H T K ?D h ?B" unfolding ri_handle_res_open_rep
      by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, rule ri_cpar_rep, fact fp, fact cq')
    have eq: "ri_config_class G ?H T ?c (RIPPar F S) = ?V"
      by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact fp, fact cs, unfold env, fact sc)
    have end_rel: "ri_unary_closure (ri_cpar_image R) G ?H T ?V ?B" unfolding eq[symmetric]
      by (rule ri_unary_closure_base, rule ri_cpar_imageI, fact fp, fact cs, fact cq', fact related[unfolded ae ze])
    show ?thesis by (rule exI[where x="?D"], rule exI[where x="?V"], rule exI[where x="?B"], rule conjI, fact weakq, rule conjI, fact open_v, rule conjI, fact open_q, fact end_rel)
  qed
qed

lemma ri_cpar_nwss_bout_field_unary:
  assumes nw: "ri_nwss k R" and image_at: "ri_cpar_image R G H T X Y"
  shows "ri_nwss_bout_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y"
proof -
  from image_at obtain c F P Q where cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)" and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  show ?thesis unfolding x y ri_nwss_bout_at_def
  proof (intro allI impI)
    fix u K C h assume st: "ri_bout_res_step k G H T (ri_config_class G H T c (RIPPar F P)) u K C" and hf: "h \<notin> dom H"
    from ri_cpar_bout_match_unary[OF nw cf cp cq rel st hf] obtain D A B where
      weakq: "ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar F Q)) u K D"
      and oa: "ri_handle_res_open G H T K C h A" and ob: "ri_handle_res_open G H T K D h B"
      and end_rel: "ri_unary_closure (ri_cpar_image R) G (H(h := Some K)) T A B" by (elim exE conjE)
    show "\<exists>D A B. ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar F Q)) u K D \<and>
      ri_handle_res_open G H T K C h A \<and> ri_handle_res_open G H T K D h B \<and>
      ri_unary_closure (ri_cpar_image R) G (H(h := Some K)) T A B"
      by (rule exI[where x=D], rule exI[where x=A], rule exI[where x=B], rule conjI, fact weakq, rule conjI, fact oa, rule conjI, fact ob, fact end_rel)
  qed
qed


section \<open>Causal Closure Complete\<close>

(* Source theory: RI_Causal_Closure_Complete (v1.1.0). Original body follows. *)

text \<open>Discharge the four visible premises of the finite-budget
induction. The child is NWSS; its one-layer image is not assumed NWSS.\<close>
theorem ri_cpar_visible_contract_complete:
  fixes R :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes nw: "ri_nwss k R"
  shows "ri_cpar_visible_contract k R"
  unfolding ri_cpar_visible_contract_def
proof (intro allI impI)
  fix G H T X Y assume img: "ri_cpar_image R G H T X Y"
  show "ri_nwss_nin_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y \<and>
    ri_nwss_vin_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y \<and>
    ri_nwss_out_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y \<and>
    ri_nwss_bout_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y"
    by (rule conjI, rule ri_cpar_nwss_nin_field_unary, fact nw, fact img,
      rule conjI, rule ri_cpar_nwss_vin_field_unary, fact nw, fact img,
      rule conjI, rule ri_cpar_nwss_out_field_unary, fact nw, fact img,
      rule ri_cpar_nwss_bout_field_unary, fact nw, fact img)
qed

theorem ri_causal_budget_nwss:
  fixes R :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes nw: "ri_nwss k R"
  shows "ri_nwss k (ri_causal_budget R b)"
  by (rule ri_causal_budget_nwss_if_visible, fact nw, rule ri_cpar_visible_contract_complete, assumption)

theorem ri_causal_closure_nwss:
  fixes R :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes nw: "ri_nwss k R"
  shows "ri_nwss k (ri_causal R)"
  by (rule ri_causal_closure_if_visible, fact nw, rule ri_cpar_visible_contract_complete, assumption)

corollary ri_causal_equiv_closed:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_causal (ri_nwss_equiv k) G H T X Y"
  shows "ri_nwss_equiv k G H T X Y"
  by (rule ri_nwss_equiv_greatest, rule ri_causal_closure_nwss, rule ri_nwss_equiv_is_nwss, fact rel)

corollary ri_cpar_equiv_closed:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_cpar_image (ri_nwss_equiv k) G H T X Y"
  shows "ri_nwss_equiv k G H T X Y"
proof -
  from rel obtain c F P Q where cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and child: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)" and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  have base_at: "ri_causal (ri_nwss_equiv k) G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_causal.CBase, fact child, rule ri_config_class_member, fact cp, rule ri_config_class_member, fact cq)
  have causal: "ri_causal (ri_nwss_equiv k) G H T X Y" unfolding x y
    by (rule ri_causal.CPar, fact base_at, fact cp, fact cq, fact cf)
  show ?thesis by (rule ri_causal_equiv_closed, fact causal)
qed

end
