theory RI_RC_A_Pack_Discharge
  imports RI_RC_A_EWBC_Discharge
begin

text \<open>Pack discharge at arbitrary handle worlds. The exact class graphs
are aligned at the chart of the original Pack witness; no injectivity
assumption on the receive map. The only outstanding semantic assumption
is the corresponding private beta contract. The canonical Pack predicate
and all its existing witnesses are unchanged.\<close>

lemma ri_rc_a_pack_pdis_witness:
  fixes G :: "'d::fs ri_nctx"
  assumes beta: "ri_rc_a_nbeta_contract k TYPE('d)"
    and rel: "ri_pack_candidate k (G(n := Some K)) H T X Y"
    and dx: "ri_public_discharge G H T n K b X A"
    and dy: "ri_public_discharge G H T n K b Y B"
  shows "ri_pack_candidate k G H T A B"
proof -
  let ?J = "G(n := Some K)"
  note nf = dx[unfolded ri_public_discharge_def, THEN conjunct1]
  note dec = dx[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1]
  from rel obtain c P Q t hs where cp: "ri_config_rep ?J H T c P"
    and cq: "ri_config_rep ?J H T c Q"
    and xx: "X = ri_config_class ?J H T c P" and yy: "Y = ri_config_class ?J H T c Q"
    and tok: "ri_pack_trigger_ok ?J H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env ?J H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  from ri_public_discharge_rep[OF dx cp xx] obtain P' where gp: "ri_public_discharge_raw G H T n K b c P P'"
    and ca: "ri_config_rep G H T c P'" and aa: "A = ri_config_class G H T c P'" by (elim exE conjE)
  from ri_public_discharge_rep[OF dy cq yy] obtain Q' where gq: "ri_public_discharge_raw G H T n K b c Q Q'"
    and cb: "ri_config_rep G H T c Q'" and bb: "B = ri_config_class G H T c Q'" by (elim exE conjE)
  let ?E = "ri_pack_env G H t"
  have tc: "ri_chart_ok (ri_chart_env ?J H c) H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  have chart: "ri_chart_ok ?J H c" by (rule ri_config_rep_chart, fact cp)
  have ext: "ri_ctx_extends (ri_chart_env G H c) (ri_chart_env ?J H c)"
    by (rule ri_chart_public_env_extends, rule ri_ctx_fresh_extend, fact nf, fact chart)
  have tc': "ri_chart_ok (ri_chart_env G H c) H t" by (rule ri_chart_public_shrink, fact ext, fact tc)
  have tok': "ri_pack_trigger_ok G H c P' Q' t" by (rule ri_pack_trigger_chart[OF ca cb, THEN iffD2], fact tc')
  have nt: "n \<notin> t ` dom H" using tc unfolding ri_chart_ok_def ri_chart_env_dom ri_scope_dom_update by blast
  have ne: "n \<notin> dom ?E" using nf nt unfolding ri_pack_env_dom by blast
  have bt: "b \<notin> t ` dom H" using tc' dec unfolding ri_chart_ok_def ri_chart_env_dom by (auto intro: domI)
  have be: "?E b = Some K" using dec bt unfolding ri_pack_env_def by simp
  have ee: "ri_pack_env ?J H t = ?E(n := Some K)" by (rule ri_pack_env_update_outside, fact nt)
  note pgraph = ri_pack_actual_public_discharge[OF cp nf dec tc dist sets gp, unfolded ee]
  note qgraph = ri_pack_actual_public_discharge[OF cq nf dec tc dist sets gq, unfolded ee]
  have ew': "ri_ewbc k ?E T (ri_pack_process H c t hs P') (ri_pack_process H c t hs Q')"
    by (rule ri_rc_a_ewbc_pdis_if_beta, fact beta, fact ew[unfolded ee], fact ne, fact be, fact pgraph, fact qgraph)
  show ?thesis unfolding ri_pack_candidate_def
    by (rule exI[where x=c], rule exI[where x=P'], rule exI[where x=Q'], rule exI[where x=t], rule exI[where x=hs],
        rule conjI, fact ca, rule conjI, fact cb, rule conjI, fact aa, rule conjI, fact bb,
        rule conjI, fact tok', rule conjI, fact dist, rule conjI, fact sets, fact ew')
qed

lemma ri_rc_a_pack_vdis_witness:
  fixes G :: "'d::fs ri_nctx"
  assumes beta: "ri_rc_a_vbeta_contract k TYPE('d)"
    and rel: "ri_pack_candidate k G H (T(x := Some D)) X Y"
    and dx: "ri_value_discharge G H T x D v X A"
    and dy: "ri_value_discharge G H T x D v Y B"
  shows "ri_pack_candidate k G H T A B"
proof -
  let ?U = "T(x := Some D)"
  note xf = dx[unfolded ri_value_discharge_def, THEN conjunct1]
  note adm = dx[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1]
  from rel obtain c P Q t hs where cp: "ri_config_rep G H ?U c P"
    and cq: "ri_config_rep G H ?U c Q"
    and xx: "X = ri_config_class G H ?U c P" and yy: "Y = ri_config_class G H ?U c Q"
    and tok: "ri_pack_trigger_ok G H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) ?U (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  from ri_value_discharge_rep[OF dx cp xx] obtain P' where gp: "ri_value_discharge_raw G H T x D v c P P'"
    and ca: "ri_config_rep G H T c P'" and aa: "A = ri_config_class G H T c P'" by (elim exE conjE)
  from ri_value_discharge_rep[OF dy cq yy] obtain Q' where gq: "ri_value_discharge_raw G H T x D v c Q Q'"
    and cb: "ri_config_rep G H T c Q'" and bb: "B = ri_config_class G H T c Q'" by (elim exE conjE)
  have tc: "ri_chart_ok (ri_chart_env G H c) H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  have tok': "ri_pack_trigger_ok G H c P' Q' t" by (rule ri_pack_trigger_chart[OF ca cb, THEN iffD2], fact tc)
  note pgraph = ri_pack_actual_value_discharge[OF cp xf adm tc dist sets gp]
  note qgraph = ri_pack_actual_value_discharge[OF cq xf adm tc dist sets gq]
  have ew': "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P') (ri_pack_process H c t hs Q')"
    by (rule ri_rc_a_ewbc_vdis_if_beta, fact beta, fact ew, fact xf, fact adm, fact pgraph, fact qgraph)
  show ?thesis unfolding ri_pack_candidate_def
    by (rule exI[where x=c], rule exI[where x=P'], rule exI[where x=Q'], rule exI[where x=t], rule exI[where x=hs],
        rule conjI, fact ca, rule conjI, fact cb, rule conjI, fact aa, rule conjI, fact bb,
        rule conjI, fact tok', rule conjI, fact dist, rule conjI, fact sets, fact ew')
qed

theorem ri_rc_a_pack_candidate_pdis_if_beta:
  fixes G :: "'d::fs ri_nctx"
  assumes beta: "ri_rc_a_nbeta_contract k TYPE('d)" and rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_pdis_at (ri_pack_candidate k) G H T X Y"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J n K b A B
  assume eq: "G = J(n := Some K)" and dx: "ri_public_discharge J H T n K b X A"
    and dy: "ri_public_discharge J H T n K b Y B"
  show "ri_pack_candidate k J H T A B"
    by (rule ri_rc_a_pack_pdis_witness, fact beta, fact rel[unfolded eq], fact dx, fact dy)
qed

theorem ri_rc_a_pack_candidate_vdis_if_beta:
  fixes G :: "'d::fs ri_nctx"
  assumes beta: "ri_rc_a_vbeta_contract k TYPE('d)" and rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_vdis_at (ri_pack_candidate k) G H T X Y"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix U x D v A B
  assume eq: "T = U(x := Some D)" and dx: "ri_value_discharge G H U x D v X A"
    and dy: "ri_value_discharge G H U x D v Y B"
  show "ri_pack_candidate k G H U A B"
    by (rule ri_rc_a_pack_vdis_witness, fact beta, fact rel[unfolded eq], fact dx, fact dy)
qed

end
