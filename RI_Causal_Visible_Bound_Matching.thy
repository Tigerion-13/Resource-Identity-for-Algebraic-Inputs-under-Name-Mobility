theory RI_Causal_Visible_Bound_Matching
  imports RI_Causal_Visible_Bound_Split
begin

lemma ri_causal_bout_passive_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and ref_at: "ri_config_rep G (H(h := Some K)) T (c(h := m)) V"
    and env: "ri_chart_env G (H(h := Some K)) (c(h := m)) = (ri_chart_env G H c)(m := Some K)"
    and mf: "m \<notin> dom (ri_chart_env G H c)"
  shows "ri_config_rep G (H(h := Some K)) T (c(h := m)) P"
  by (rule ri_causal_rep_from_wf, fact ref_at, unfold env, rule ri_owner_weaken_one, rule ri_config_rep_proc, fact cp, fact mf)

lemma ri_causal_bout_right_lift:
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
