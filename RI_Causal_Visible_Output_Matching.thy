theory RI_Causal_Visible_Output_Matching
  imports RI_Causal_Visible_Output_Split
begin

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
  fixes G :: "'d::fs ri_nctx"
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

end
