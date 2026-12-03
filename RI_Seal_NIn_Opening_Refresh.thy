theory RI_Seal_NIn_Opening_Refresh
  imports RI_Seal_Raw_NIn_Inversion
begin

text \<open>Refresh the concrete input binder, not the source class.
The input residual is the same name-residual class after refresh.\<close>
lemma ri_seal_nin_opening_refresh:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H"
    and df: "d \<notin> dom (ri_chart_env G H c)"
    and edge_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m L) Q"
  shows "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) d L) ((atom m \<rightleftharpoons> atom d) \<bullet> Q)"
    and "ri_name_res_class G H T L m (ri_config_class (G(m := Some L)) H T c Q) =
      ri_name_res_class G H T L d (ri_config_class (G(d := Some L)) H T c ((atom m \<rightleftharpoons> atom d) \<bullet> Q))"
proof -
  let ?p = "(atom m \<rightleftharpoons> atom d)"
  let ?E = "ri_chart_env G H c"
  have mf: "m \<notin> dom ?E" by (fact ri_lts_label[OF edge_at, unfolded ri_action_wf.simps, THEN conjunct2])
  have r: "ri_chart_refresh G H T c c ?p" by (rule ri_seal_bout_swap_refresh, fact mf, fact df)
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have env_at: "?p \<bullet> ?E = ?E" by (rule ri_chart_refresh_env, fact r, fact chart_at, fact chart_at)
  have vals_at: "?p \<bullet> T = T" by (rule ri_base_contexts_fixed(2), fact r[unfolded ri_chart_refresh_def, THEN conjunct1])
  have ref_eq: "?p \<bullet> ri_realize_ref c u = ri_realize_ref c u" by (rule ri_chart_refresh_ref, fact r, fact ref_at)
  have fixed_at: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact cp, fact mf, fact df)
  have pm: "?p \<bullet> m = d" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have moved: "ri_lts k (?p \<bullet> ?E) (?p \<bullet> T) (?p \<bullet> P)
    (ri_action_move ?p (RIANIn (ri_realize_ref c u) m L)) (?p \<bullet> Q)"
    by (rule ri_lts_move_forward, fact edge_at)
  show new_edge: "ri_lts k ?E T P (RIANIn (ri_realize_ref c u) d L) (?p \<bullet> Q)"
    by (fact moved[unfolded env_at vals_at fixed_at ri_action_move.simps ref_eq pm])
  note cq = ri_nin_endpoint[OF cp edge_at]
  note dq = ri_nin_endpoint[OF cp new_edge]
  have mG: "m \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact chart_at, fact mf)
  have dG: "d \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact chart_at, fact df)
  have realize_mid: "ri_iso_realizes (G(m := Some L)) H (ri_single_move m (?p \<bullet> m)) id c c ?p"
    by (rule ri_nin_refresh_realizes, fact r, fact mG)
  have realize_at: "ri_iso_realizes (G(m := Some L)) H (ri_single_move m d) id c c ?p"
    by (fact realize_mid[unfolded pm])
  let ?A = "ri_config_class (G(m := Some L)) H T c Q"
  let ?B = "ri_config_class (G(d := Some L)) H T c (?p \<bullet> Q)"
  have act: "ri_world_action (G(m := Some L)) H T (G(d := Some L)) H (ri_single_move m d) id ?A ?B"
    by (rule ri_world_action_intro, rule ri_name_res_iso, fact mG, fact dG, fact cq,
        rule ri_config_rep_chart, fact dq, fact realize_at)
  have al: "ri_name_res_alpha G H T L m ?A d ?B" unfolding ri_name_res_alpha_def
    by (rule conjI, fact mG, rule conjI, fact dG, fact act)
  show "ri_name_res_class G H T L m ?A = ri_name_res_class G H T L d ?B"
    by (rule ri_name_res_class_eq[THEN iffD2], fact mG, rule ri_config_class_member, fact cq,
        fact dG, rule ri_config_class_member, fact dq, fact al)
qed

lemma ri_seal_nin_res_fresh_raw:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H"
    and fin_at: "finite F"
    and st: "ri_nin_res_step k G H T (ri_config_class G H T c P) u L C"
  shows "\<exists>m Q. m \<notin> F \<and> ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m L) Q \<and>
    C = ri_name_res_class G H T L m (ri_config_class (G(m := Some L)) H T c Q)"
proof -
  have ex_at: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m L) Q \<and>
    C = ri_name_res_class G H T L m (ri_config_class (G(m := Some L)) H T c Q)"
    by (rule ri_nin_res_step_rep[THEN iffD1], fact cp, fact ref_at, fact st)
  from ex_at obtain m Q where
    raw_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m L) Q"
    and cc: "C = ri_name_res_class G H T L m (ri_config_class (G(m := Some L)) H T c Q)" by (elim exE conjE)
  note fin_w = ri_proc_wf_finite[OF ri_config_rep_proc[OF cp]]
  have fin: "finite (atom ` (F \<union> dom (ri_chart_env G H c)))" using fin_at fin_w[THEN conjunct1] by simp
  obtain d :: ri_name where d_at: "atom d \<notin> atom ` (F \<union> dom (ri_chart_env G H c))" by (rule obtain_at_base[OF fin])
  have df: "d \<notin> dom (ri_chart_env G H c)" and avoid: "d \<notin> F" using d_at by auto+
  let ?Q = "(atom m \<rightleftharpoons> atom d) \<bullet> Q"
  note edge_new = ri_seal_nin_opening_refresh(1)[OF cp ref_at df raw_at]
  note eq_at = ri_seal_nin_opening_refresh(2)[OF cp ref_at df raw_at]
  have cc_new: "C = ri_name_res_class G H T L d (ri_config_class (G(d := Some L)) H T c ?Q)" by (rule trans, fact cc, fact eq_at)
  show ?thesis by (rule exI[where x=d], rule exI[where x="?Q"], rule conjI, fact avoid, rule conjI, fact edge_new, fact cc_new)
qed

end
