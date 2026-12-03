theory RI_Replication_Outputs
  imports RI_Replication_Challenges
begin

lemma ri_rep_output_match:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and lab: "ri_sem_output_label l"
    and step_at: "ri_nb_class_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) l A"
  shows "\<exists>B. ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) l B \<and> ri_rep_image k G H T A B"
proof -
  let ?E = "ri_chart_env G H c"
  have both: "ri_config_rep G H T c (RIPPar (RIPRep P) F)" by (rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf)
  have bothq: "ri_config_rep G H T c (RIPPar (RIPRep Q) L)" by (rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
  have ok: "ri_nb_ok G H T l" by (fact step_at[unfolded ri_nb_class_step_def, THEN conjunct1])
  have target: "ri_nb_target G H T l = T" by (rule ri_sem_output_target, fact lab)
  from ri_nb_class_step_rep[OF both ok, THEN iffD1, OF step_at] obtain V where
    raw: "ri_lts k ?E T (RIPPar (RIPRep P) F) (ri_nb_realize c l) V"
    and ae0: "A = ri_config_class G H (ri_nb_target G H T l) c V" by (elim exE conjE)
  have ae: "A = ri_config_class G H T c V" by (fact ae0[unfolded target])
  from ri_causal_output_split[OF lab raw] show ?thesis
  proof (rule disjE)
    assume left_at: "\<exists>S. ri_lts k ?E T (RIPRep P) (ri_nb_realize c l) S \<and> ri_sc ?E T (RIPPar S F) V"
    from left_at obtain S where edge: "ri_lts k ?E T (RIPRep P) (ri_nb_realize c l) S" by (elim exE conjE)
    have tau: "(ri_nb_realize c l :: 'd ri_action) = RITau"
      by (fact ri_isolated_rep_action[OF edge])
    from lab tau show ?thesis by (cases l) simp_all
  next
    assume right_at: "\<exists>S. ri_lts k ?E T F (ri_nb_realize c l) S \<and> ri_sc ?E T (RIPPar (RIPRep P) S) V"
    from right_at obtain S where edge: "ri_lts k ?E T F (ri_nb_realize c l) S" and sc: "ri_sc ?E T (RIPPar (RIPRep P) S) V" by (elim exE conjE)
    have cs: "ri_config_rep G H T c S" by (fact ri_nb_endpoint[OF cf ok edge, unfolded target])
    have aeq: "A = ri_config_class G H T c (RIPPar (RIPRep P) S)"
      unfolding ae by (rule sym, rule ri_cpar_sc_class, rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cs, fact sc)
    have sem0: "ri_nb_class_step k G H T (ri_config_class G H T c F) l (ri_config_class G H (ri_nb_target G H T l) c S)"
      by (rule ri_nb_class_step_intro, fact cf, fact ok, fact edge)
    have sem: "ri_nb_class_step k G H T (ri_config_class G H T c F) l (ri_config_class G H T c S)" by (fact sem0[unfolded target])
    have field: "ri_nwss_out_at k (ri_nwss_equiv k) G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
      by (rule ri_nwss_obligations_parts(4), rule ri_nwss_equiv_parts(4), fact fronts)
    from field lab sem obtain Z where weak: "ri_sem_weak_out k G H T (ri_config_class G H T c L) l Z"
      and related: "ri_nwss_equiv k G H T (ri_config_class G H T c S) Z" unfolding ri_nwss_out_at_def by blast
    from ri_causal_weak_output_right_lift[OF lab ok ri_rep_config[OF cq] cl weak] obtain L' where cl': "ri_config_rep G H T c L'"
      and ze: "Z = ri_config_class G H T c L'"
      and run: "ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) l (ri_config_class G H T c (RIPPar (RIPRep Q) L'))" by (elim exE conjE)
    have end_rel: "ri_rep_image k G H T A (ri_config_class G H T c (RIPPar (RIPRep Q) L'))"
      unfolding aeq by (rule ri_rep_imageI, fact cp, fact cq, fact cs, fact cl', fact bodies, fact related[unfolded ze])
    show ?thesis by (rule exI, rule conjI, fact run, fact end_rel)
  qed
qed


theorem ri_rep_bout_match:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and step_at: "ri_bout_res_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) u K C"
    and hf: "h \<notin> dom H"
  shows "\<exists>D A B. ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) u K D \<and>
    ri_handle_res_open G H T K C h A \<and> ri_handle_res_open G H T K D h B \<and>
    ri_rep_image k G (H(h := Some K)) T A B"
proof -
  let ?E = "ri_chart_env G H c"
  let ?a = "ri_realize_ref c u"
  have both: "ri_config_rep G H T c (RIPPar (RIPRep P) F)" by (rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf)
  have bothq: "ri_config_rep G H T c (RIPPar (RIPRep Q) L)" by (rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
  have um: "u \<in> ri_refs G H" using step_at unfolding ri_bout_res_step_def ri_bout_class_step_def by blast
  from ri_bout_res_step_rep[OF both um hf, THEN iffD1, OF step_at] obtain m V where
    raw: "ri_lts k ?E T (RIPPar (RIPRep P) F) (RIABOut ?a m K) V"
    and ce: "C = ri_handle_res_class G H T K h (ri_config_class G (H(h := Some K)) T (c(h := m)) V)" by (elim exE conjE)
  let ?H = "H(h := Some K)"
  let ?c = "c(h := m)"
  let ?J = "?E(m := Some K)"
  let ?V = "ri_config_class G ?H T ?c V"
  have mf: "m \<notin> dom ?E" by (fact ri_lts_label[OF raw, unfolded ri_action_wf.simps, THEN conjunct2])
  have cv: "ri_config_rep G ?H T ?c V" by (rule ri_bout_endpoint, fact both, fact hf, fact raw)
  have env: "ri_chart_env G ?H ?c = ?J" by (rule ri_chart_handle_single_env, rule ri_config_rep_chart, fact cp, fact hf, fact mf)
  have pp: "ri_config_rep G ?H T ?c P" by (rule ri_causal_bout_passive_rep, fact cp, fact cv, fact env, fact mf)
  have qp: "ri_config_rep G ?H T ?c Q" by (rule ri_causal_bout_passive_rep, fact cq, fact cv, fact env, fact mf)
  have bodies_new: "ri_nwss_equiv k G ?H T (ri_config_class G ?H T ?c P) (ri_config_class G ?H T ?c Q)"
    by (rule ri_nwss_equiv_hw_rep, fact cp, fact cq, fact bodies, fact hf, fact mf)
  have open_v: "ri_handle_res_open G H T K C h ?V" unfolding ce ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, fact cv)
  from ri_causal_bout_split[OF raw] show ?thesis
  proof (rule disjE)
    assume left_at: "\<exists>S. ri_lts k ?E T (RIPRep P) (RIABOut ?a m K) S \<and> ri_sc ?J T (RIPPar S F) V"
    from left_at obtain S where edge: "ri_lts k ?E T (RIPRep P) (RIABOut ?a m K) S" by (elim exE conjE)
    have impossible: "RIABOut ?a m K = RITau" by (rule ri_isolated_rep_action, fact edge)
    from impossible show ?thesis by simp
  next
    assume right_at: "\<exists>S. ri_lts k ?E T F (RIABOut ?a m K) S \<and> ri_sc ?J T (RIPPar (RIPRep P) S) V"
    from right_at obtain S where edge: "ri_lts k ?E T F (RIABOut ?a m K) S" and sc: "ri_sc ?J T (RIPPar (RIPRep P) S) V" by (elim exE conjE)
    have cs: "ri_config_rep G ?H T ?c S" by (rule ri_bout_endpoint, fact cf, fact hf, fact edge)
    let ?S = "ri_config_class G ?H T ?c S"
    let ?C = "ri_handle_res_class G H T K h ?S"
    have child_step: "ri_bout_res_step k G H T (ri_config_class G H T c F) u K ?C"
      by (rule ri_bout_res_step_rep[OF cf um hf, THEN iffD2], rule exI[where x=m], rule exI[where x=S], rule conjI, fact edge, rule refl)
    have carrier: "?C \<in> ri_handle_res_carrier G H T K" by (rule ri_handle_res_carrier_intro, fact hf, rule ri_config_class_member, fact cs)
    have open_s: "ri_handle_res_open G H T K ?C h ?S" unfolding ri_handle_res_open_rep
      by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, fact cs)
    from ri_nwss_bout_match[OF ri_nwss_equiv_is_nwss fronts child_step hf] obtain D0 A0 Z where
      weak_at: "ri_weak_bout_res k G H T (ri_config_class G H T c L) u K D0"
      and oa: "ri_handle_res_open G H T K ?C h A0" and oz: "ri_handle_res_open G H T K D0 h Z"
      and related: "ri_nwss_equiv k G ?H T A0 Z" by (elim exE conjE)
    have uniq: "\<exists>!U. ri_handle_res_open G H T K ?C h U" by (rule ri_handle_res_open_total_unique, fact carrier, fact hf)
    have ae: "A0 = ?S" using uniq oa open_s by blast
    have weak_open: "ri_weak_bout_at k G H T (ri_config_class G H T c L) u K h Z"
      by (rule ri_weak_bout_res_open_iff[THEN iffD1], rule ri_weak_bout_res_target, fact weak_at, fact oz, fact weak_at)
    from ri_causal_weak_bout_fixed[OF cl um hf mf weak_open] obtain M N L' where
      pre: "ri_red_star k ?E T L M" and visible: "ri_lts k ?E T M (RIABOut ?a m K) N"
      and post: "ri_red_star k ?J T N L'" and cl': "ri_config_rep G ?H T ?c L'"
      and ze: "Z = ri_config_class G ?H T ?c L'" by (elim exE conjE)
    have pre_new: "ri_red_star k ?E T (RIPPar (RIPRep Q) L) (RIPPar (RIPRep Q) M)"
      by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, rule ri_rep_config, fact cq, fact pre)
    have vis_new: "ri_lts k ?E T (RIPPar (RIPRep Q) M) (RIABOut ?a m K) (RIPPar (RIPRep Q) N)"
      by (rule ri_causal_bout_right_lift, rule ri_config_rep_proc, rule ri_rep_config, fact cq, fact visible)
    have post_new: "ri_red_star k (ri_chart_env G ?H ?c) T (RIPPar (RIPRep Q) N) (RIPPar (RIPRep Q) L')"
      by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, rule ri_rep_config, fact qp, fact post[folded env])
    let ?B = "ri_config_class G ?H T ?c (RIPPar (RIPRep Q) L')"
    let ?D = "ri_handle_res_class G H T K h ?B"
    have weak_new: "ri_weak_bout_at k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) u K h ?B"
      by (rule ri_weak_bout_at_rep[OF bothq um hf, THEN iffD2], rule exI[where x="RIPPar (RIPRep Q) M"], rule exI[where x=m], rule exI[where x="RIPPar (RIPRep Q) N"], rule exI[where x="RIPPar (RIPRep Q) L'"],
        rule conjI, fact pre_new, rule conjI, fact vis_new, rule conjI, fact post_new, rule refl)
    have weakq: "ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) u K ?D" unfolding ri_weak_bout_res_def
      by (rule exI[where x=h], rule exI[where x="?B"], rule conjI, fact weak_new, rule refl)
    have open_q: "ri_handle_res_open G H T K ?D h ?B" unfolding ri_handle_res_open_rep
      by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, rule ri_cpar_rep, rule ri_rep_config, fact qp, fact cl')
    have eq: "ri_config_class G ?H T ?c (RIPPar (RIPRep P) S) = ?V"
      by (rule ri_cpar_sc_class, rule ri_cpar_rep, rule ri_rep_config, fact pp, fact cs, unfold env, fact sc)
    have end_rel: "ri_rep_image k G ?H T ?V ?B" unfolding eq[symmetric]
      by (rule ri_rep_imageI, fact pp, fact qp, fact cs, fact cl', fact bodies_new, fact related[unfolded ae ze])
    show ?thesis by (rule exI[where x="?D"], rule exI[where x="?V"], rule exI[where x="?B"], rule conjI, fact weakq, rule conjI, fact open_v, rule conjI, fact open_q, fact end_rel)
  qed
qed

end
