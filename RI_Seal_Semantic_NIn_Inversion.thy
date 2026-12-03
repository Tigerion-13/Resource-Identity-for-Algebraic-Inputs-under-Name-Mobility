theory RI_Seal_Semantic_NIn_Inversion
  imports RI_Seal_NIn_Opening_Refresh
begin

text \<open>Reflect any outer name-input residual, with a common fresh
public opening for the reflected inner residual. The opening can avoid
any additional finite set, including the concrete sealed coordinate.
The original outer residual is preserved, not replaced by a new one.\<close>
lemma ri_seal_nin_res_inversion:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U"
    and st: "ri_nin_res_step k G H T U u L C"
    and finite_at: "finite F"
  shows "\<exists>D b A B. b \<notin> F \<and> b \<notin> dom G \<and>
    ri_nin_res_step k G (H(h := Some K)) T X u L D \<and>
    ri_name_res_open G (H(h := Some K)) T L D b A \<and>
    ri_name_res_open G H T L C b B \<and>
    ri_handle_seal (G(b := Some L)) H T h K A B"
proof -
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have chart: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have chart_small: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, fact chart)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have ref_at: "u \<in> ri_refs G H" by (fact st[unfolded ri_nin_res_step_def, THEN conjunct1])
  have ref_big: "u \<in> ri_refs G (H(h := Some K))" using ref_at unfolding ri_refs_def ri_scope_dom_update by auto
  have fin: "finite (insert (c h) F)" using finite_at by simp
  have ex_at: "\<exists>b Q. b \<notin> insert (c h) F \<and>
    ri_lts k ?E T (RIPNew (c h) K P) (RIANIn (ri_realize_ref c u) b L) Q \<and>
    C = ri_name_res_class G H T L b (ri_config_class (G(b := Some L)) H T c Q)"
    by (rule ri_seal_nin_res_fresh_raw, fact small_at, fact ref_at, fact fin, fact st[unfolded uu])
  from ex_at obtain b Q where avoid_at: "b \<notin> insert (c h) F"
    and raw_at: "ri_lts k ?E T (RIPNew (c h) K P) (RIANIn (ri_realize_ref c u) b L) Q"
    and cc: "C = ri_name_res_class G H T L b (ri_config_class (G(b := Some L)) H T c Q)" by (elim exE conjE)
  have nb: "c h \<noteq> b" and bF: "b \<notin> F" using avoid_at by auto+
  from ri_seal_raw_nin_inversion[OF nf nb raw_at] obtain S where
    child: "ri_lts k (?E(c h := Some K)) T P (RIANIn (ri_realize_ref c u) b L) S"
    and post_at: "ri_sc (?E(b := Some L)) T Q (RIPNew (c h) K S)" by (elim exE conjE)
  have child_at: "ri_lts k ?J T P (RIANIn (ri_realize_ref c u) b L) S" unfolding env_eq by (fact child)
  let ?G = "G(b := Some L)"
  let ?A = "ri_config_class ?G (H(h := Some K)) T c S"
  let ?B = "ri_config_class ?G H T c Q"
  let ?D = "ri_name_res_class G (H(h := Some K)) T L b ?A"
  have step_at: "ri_nin_res_step k G (H(h := Some K)) T X u L ?D" unfolding xx
    by (rule ri_nin_res_step_rep[THEN iffD2], fact cp, fact ref_big,
        rule exI[where x=b], rule exI[where x=S], rule conjI, fact child_at, rule refl)
  note open_inner = ri_nin_raw_open_at(3)[OF cp child_at]
  note open_outer = ri_nin_raw_open_at(3)[OF small_at raw_at]
  note cs = ri_nin_raw_open_at(1)[OF cp child_at]
  note cq = ri_nin_raw_open_at(1)[OF small_at raw_at]
  note bf = ri_nin_raw_open_at(2)[OF small_at raw_at]
  have open_c: "ri_name_res_open G H T L C b ?B" unfolding cc by (fact open_outer)
  have concrete_fresh: "b \<notin> dom ?E" by (fact ri_lts_label[OF raw_at, unfolded ri_action_wf.simps, THEN conjunct2])
  have tgt_env: "ri_chart_env ?G H c = ?E(b := Some L)" by (rule ri_chart_public_single_env, fact concrete_fresh)
  have post_big: "ri_sc (ri_chart_env ?G H c) T Q (RIPNew (c h) K S)" unfolding tgt_env by (fact post_at)
  have orb: "ri_config_orbit ?G H T c Q c (RIPNew (c h) K S)" by (rule ri_config_orbit_sc, fact cq, fact post_big)
  have eq_at: "?B = ri_config_class ?G H T c (RIPNew (c h) K S)"
    by (rule ri_config_class_eq[THEN iffD2], fact cq, rule ri_config_orbit_rep(2), fact orb, fact orb)
  have seal_at: "ri_handle_seal ?G H T h K ?A ?B" unfolding eq_at by (rule ri_handle_sealI, fact hf, fact cs)
  show ?thesis by (rule exI[where x="?D"], rule exI[where x=b], rule exI[where x="?A"], rule exI[where x="?B"],
      rule conjI, fact bF, rule conjI, fact bf, rule conjI, fact step_at,
      rule conjI, fact open_inner, rule conjI, fact open_c, fact seal_at)
qed


text \<open>Common opening certificates imply certificates at every
public fresh opening, even when the requested coordinate coincides
with a concrete chart name in some earlier representative.\<close>
lemma ri_seal_nin_open_transport:
  fixes G :: "'d::fs ri_nctx"
  assumes ic: "D \<in> ri_name_res_carrier G (H(h := Some K)) T L"
    and oc: "C \<in> ri_name_res_carrier G H T L"
    and oi: "ri_name_res_open G (H(h := Some K)) T L D b A"
    and oo: "ri_name_res_open G H T L C b B"
    and seal_at: "ri_handle_seal (G(b := Some L)) H T h K A B"
    and oi2: "ri_name_res_open G (H(h := Some K)) T L D e A'"
    and oo2: "ri_name_res_open G H T L C e B'"
  shows "ri_handle_seal (G(e := Some L)) H T h K A' B'"
proof -
  note inner_eq = ri_name_res_open_data(3)[OF ic oi]
  note outer_eq = ri_name_res_open_data(3)[OF oc oo]
  have alpha_i: "ri_name_res_alpha G (H(h := Some K)) T L b A e A'"
    by (fact oi2[unfolded inner_eq ri_name_res_open_rep])
  have alpha_o: "ri_name_res_alpha G H T L b B e B'"
    by (fact oo2[unfolded outer_eq ri_name_res_open_rep])
  note act_i = ri_name_res_alpha_parts(3)[OF alpha_i]
  note act_o = ri_name_res_alpha_parts(3)[OF alpha_o]
  have hf: "h \<notin> dom H" by (fact seal_at[unfolded ri_handle_seal_def, THEN conjunct1])
  have ac: "A' \<in> ri_config_carrier (G(e := Some L)) (H(h := Some K)) T"
    by (rule ri_name_res_alpha_target, fact alpha_i)
  from ri_handle_seal_total[OF hf ac] obtain Z where z: "ri_handle_seal (G(e := Some L)) H T h K A' Z" by (elim exE)
  have act_ext: "ri_world_action (G(b := Some L)) (H(h := Some K)) T (G(e := Some L)) (H(h := Some K))
    (ri_single_move b e) (id(h := h)) A A'"
    unfolding ri_id_update_self by (fact act_i)
  have eq_at: "B' = Z" by (rule ri_seal_world_naturality, fact seal_at, fact act_ext, fact act_o, fact z)
  show ?thesis unfolding eq_at by (fact z)
qed

lemma ri_seal_nin_res_inversion_all_openings:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U"
    and st: "ri_nin_res_step k G H T U u L C"
  shows "\<exists>D. ri_nin_res_step k G (H(h := Some K)) T X u L D \<and>
    (\<forall>e A B. ri_name_res_open G (H(h := Some K)) T L D e A \<longrightarrow>
      ri_name_res_open G H T L C e B \<longrightarrow>
      ri_handle_seal (G(e := Some L)) H T h K A B)"
proof -
  have ex_at: "\<exists>D b A B. b \<notin> {} \<and> b \<notin> dom G \<and>
    ri_nin_res_step k G (H(h := Some K)) T X u L D \<and>
    ri_name_res_open G (H(h := Some K)) T L D b A \<and>
    ri_name_res_open G H T L C b B \<and>
    ri_handle_seal (G(b := Some L)) H T h K A B"
    by (rule ri_seal_nin_res_inversion, fact sx, fact st, simp)
  from ex_at obtain D b A B where
    inner_at: "ri_nin_res_step k G (H(h := Some K)) T X u L D"
    and oi: "ri_name_res_open G (H(h := Some K)) T L D b A"
    and oo: "ri_name_res_open G H T L C b B"
    and seal_at: "ri_handle_seal (G(b := Some L)) H T h K A B" by (elim exE conjE)
  note ic = ri_nin_res_step_target[OF inner_at]
  note oc = ri_nin_res_step_target[OF st]
  show ?thesis
  proof (rule exI[where x=D], rule conjI, fact inner_at, intro allI impI)
    fix e A' B'
    assume oi2: "ri_name_res_open G (H(h := Some K)) T L D e A'"
      and oo2: "ri_name_res_open G H T L C e B'"
    show "ri_handle_seal (G(e := Some L)) H T h K A' B'"
      by (rule ri_seal_nin_open_transport, fact ic, fact oc, fact oi, fact oo, fact seal_at, fact oi2, fact oo2)
  qed
qed

end
