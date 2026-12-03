theory RI_Seal_Semantic_BOut_Inversion
  imports RI_Seal_BOut_Opening_Refresh
begin

text \<open>Endpoint inversion at a common opening fresh also in the
inner world. The outer transition and its opened target are given,
not chosen by the inversion. The underlying existential decomposition
is sufficient for the NWSS field; no derivation-ID claim is made.\<close>
lemma ri_seal_bout_class_inversion:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U"
    and bf: "b \<notin> dom (H(h := Some K))"
    and st: "ri_bout_class_step k G H T U u L b M"
  shows "(K = L \<and> (\<exists>A. ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A \<and>
      ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) A M)) \<or>
    (\<exists>A. ri_bout_class_step k G (H(h := Some K)) T X u L b A \<and>
      ri_handle_seal G (H(b := Some L)) T h K A M)"
proof -
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  let ?l = "RISNNOut u (RIHandle h)"
  have bf0: "b \<notin> dom H" and bh: "b \<noteq> h" using bf unfolding ri_scope_dom_update by auto+
  have hf2: "h \<notin> dom (H(b := Some L))" using hf bh unfolding ri_scope_dom_update by auto
  have comm_at: "(H(b := Some L))(h := Some K) = (H(h := Some K))(b := Some L)"
    by (rule ri_prom_distinct_updates, fact bh)
  have ref_at: "u \<in> ri_refs G H" by (fact st[unfolded ri_bout_class_step_def, THEN conjunct1])
  have ref_big: "u \<in> ri_refs G (H(h := Some K))" using ref_at unfolding ri_refs_def ri_scope_dom_update by auto
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have ok_at: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have small_ok: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, fact ok_at)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact ok_at, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact ok_at, fact hf)
  have ex_at: "\<exists>m Q. m \<notin> {c h} \<and> ri_lts k ?E T (RIPNew (c h) K P) (RIABOut (ri_realize_ref c u) m L) Q \<and>
      M = ri_config_class G (H(b := Some L)) T (c(b := m)) Q"
    by (rule ri_seal_bout_class_fresh_raw, fact small_at, fact ref_at, fact bf0, simp, fact st[unfolded uu])
  from ex_at obtain m Q where avoid: "m \<notin> {c h}"
    and raw_at: "ri_lts k ?E T (RIPNew (c h) K P) (RIABOut (ri_realize_ref c u) m L) Q"
    and mm: "M = ri_config_class G (H(b := Some L)) T (c(b := m)) Q" by (elim exE conjE)
  have nm: "c h \<noteq> m" using avoid by auto
  have cq: "ri_config_rep G (H(b := Some L)) T (c(b := m)) Q" by (rule ri_bout_endpoint, fact small_at, fact bf0, fact raw_at)
  have label_at: "ri_action_wf ?E T (RIABOut (ri_realize_ref c u) m L)" by (rule ri_lts_label, fact raw_at)
  have mf: "m \<notin> dom ?E" by (fact label_at[unfolded ri_action_wf.simps, THEN conjunct2])
  have decomp: "(K = L \<and> ri_lts k (?E(c h := Some K)) T P (RIANOut (ri_realize_ref c u) (c h))
        ((- (atom (c h) \<rightleftharpoons> atom m)) \<bullet> Q)) \<or>
      (\<exists>S. ri_lts k (?E(c h := Some K)) T P (RIABOut (ri_realize_ref c u) m L) S \<and>
        ri_sc (?E(m := Some L)) T Q (RIPNew (c h) K S))"
    by (rule ri_seal_raw_bout_inversion_distinct, fact nf, fact nm, fact raw_at)
  from decomp show ?thesis
  proof (rule disjE)
    let ?p = "(atom (c h) \<rightleftharpoons> atom m)"
    let ?S = "(- ?p) \<bullet> Q"
    assume own_at: "K = L \<and> ri_lts k (?E(c h := Some K)) T P (RIANOut (ri_realize_ref c u) (c h)) ?S"
    have kinds: "K = L" by (fact own_at[THEN conjunct1])
    have child_at: "ri_lts k ?J T P (RIANOut (ri_realize_ref c u) (c h)) ?S" unfolding env_eq by (fact own_at[THEN conjunct2])
    have child: "ri_lts k ?J T P (ri_nb_realize c ?l) ?S" unfolding ri_nb_realize.simps ri_realize_ref.simps by (fact child_at)
    have child_lab: "ri_action_wf ?J T (RIANOut (ri_realize_ref c u) (c h))" by (rule ri_lts_label, fact child_at)
    have chan_at: "?J (ri_realize_ref c u) = Some RINameKind" by (fact child_lab[unfolded ri_action_wf.simps, THEN conjunct1])
    have chart_kind: "?J (ri_realize_ref c u) = ri_ref_kind G (H(h := Some K)) u"
      by (rule ri_chart_ref_at, fact ok_at, fact ref_big)
    have ref_kind: "ri_ref_kind G (H(h := Some K)) u = Some RINameKind" by (fact chan_at[unfolded chart_kind])
    have h_ref: "RIHandle h \<in> ri_refs G (H(h := Some K))" unfolding ri_refs_def ri_scope_dom_update by auto
    have nb_ok: "ri_nb_ok G (H(h := Some K)) T ?l" unfolding ri_nb_ok.simps by (rule conjI, fact ref_kind, fact h_ref)
    let ?A = "ri_config_class G (H(h := Some K)) T c ?S"
    have child_step: "ri_nb_class_step k G (H(h := Some K)) T X ?l ?A" unfolding xx
      by (rule ri_nb_class_step_rep[THEN iffD2], fact cp, fact nb_ok, rule exI[where x="?S"], rule conjI, fact child, simp only: ri_nb_target.simps)
    have cs_mid: "ri_config_rep G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T ?l) c ?S" by (rule ri_nb_endpoint, fact cp, fact nb_ok, fact child)
    have cs: "ri_config_rep G (H(h := Some K)) T c ?S" by (fact cs_mid[unfolded ri_nb_target.simps])
    let ?B = "ri_config_class G (H(b := Some K)) T (c(b := c h)) ?S"
    have move_at: "ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) ?A ?B"
      by (rule ri_seal_handle_recoordinate, fact hf, fact bf0, fact cs)
    have r: "ri_chart_refresh G H T c c ?p" by (rule ri_seal_bout_swap_refresh, fact nf, fact mf)
    have pm: "?p \<bullet> c h = m" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    have rb_mid: "ri_chart_refresh G (H(b := Some L)) T (c(b := c h)) (c(b := ?p \<bullet> c h)) ?p"
      by (rule ri_chart_refresh_handle_single, fact r)
    have rb: "ri_chart_refresh G (H(b := Some L)) T (c(b := c h)) (c(b := m)) ?p" by (fact rb_mid[unfolded pm])
    have ri: "ri_chart_refresh G (H(b := Some L)) T (c(b := m)) (c(b := c h)) (- ?p)" by (rule ri_chart_refresh_inverse, fact rb)
    have new_ok: "ri_chart_ok G (H(b := Some L)) (c(b := c h))" by (rule ri_chart_handle_single, fact small_ok, fact bf0, fact nf)
    have orb: "ri_config_orbit G (H(b := Some L)) T (c(b := m)) Q (c(b := c h)) ?S" by (rule ri_config_refresh_rep, fact cq, fact new_ok, fact ri)
    have eq_at: "ri_config_class G (H(b := Some L)) T (c(b := m)) Q = ri_config_class G (H(b := Some L)) T (c(b := c h)) ?S"
      by (rule ri_config_class_eq[THEN iffD2], fact cq, rule ri_config_orbit_rep(2), fact orb, fact orb)
    have m_eq_mid: "M = ri_config_class G (H(b := Some L)) T (c(b := c h)) ?S"
      by (rule trans, fact mm, fact eq_at)
    have m_eq: "M = ?B" unfolding kinds by (fact m_eq_mid)
    have move_new: "ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) ?A M" unfolding m_eq by (fact move_at)
    show ?thesis by (rule disjI1, rule conjI, fact kinds, rule exI[where x="?A"], rule conjI, fact child_step, fact move_new)
  next
    assume foreign_at: "\<exists>S. ri_lts k (?E(c h := Some K)) T P (RIABOut (ri_realize_ref c u) m L) S \<and>
      ri_sc (?E(m := Some L)) T Q (RIPNew (c h) K S)"
    from foreign_at obtain S where child_raw: "ri_lts k (?E(c h := Some K)) T P (RIABOut (ri_realize_ref c u) m L) S"
      and post_at: "ri_sc (?E(m := Some L)) T Q (RIPNew (c h) K S)" by (elim exE conjE)
    have child: "ri_lts k ?J T P (RIABOut (ri_realize_ref c u) m L) S" unfolding env_eq by (fact child_raw)
    let ?A = "ri_config_class G ((H(h := Some K))(b := Some L)) T (c(b := m)) S"
    have step_at: "ri_bout_class_step k G (H(h := Some K)) T X u L b ?A" unfolding xx
      by (rule ri_bout_class_step_rep[THEN iffD2], fact cp, fact ref_big, fact bf, rule exI[where x=m], rule exI[where x=S], rule conjI, fact child, rule refl)
    have cs: "ri_config_rep G ((H(h := Some K))(b := Some L)) T (c(b := m)) S" by (rule ri_bout_endpoint, fact cp, fact bf, fact child)
    have cs2: "ri_config_rep G ((H(b := Some L))(h := Some K)) T (c(b := m)) S" unfolding comm_at by (fact cs)
    have coord: "(c(b := m)) h = c h" using bh by simp
    let ?B = "ri_config_class G (H(b := Some L)) T (c(b := m)) (RIPNew (c h) K S)"
    have seal_mid: "ri_handle_seal G (H(b := Some L)) T h K
      (ri_config_class G ((H(b := Some L))(h := Some K)) T (c(b := m)) S)
      (ri_config_class G (H(b := Some L)) T (c(b := m)) (RIPNew ((c(b := m)) h) K S))"
      by (rule ri_handle_sealI, fact hf2, fact cs2)
    have seal_at: "ri_handle_seal G (H(b := Some L)) T h K ?A ?B" by (fact seal_mid[unfolded comm_at coord])
    have env_new: "ri_chart_env G (H(b := Some L)) (c(b := m)) = ?E(m := Some L)"
      by (rule ri_chart_handle_single_env, fact small_ok, fact bf0, fact mf)
    have post_new: "ri_sc (ri_chart_env G (H(b := Some L)) (c(b := m))) T Q (RIPNew (c h) K S)" unfolding env_new by (fact post_at)
    have orb: "ri_config_orbit G (H(b := Some L)) T (c(b := m)) Q (c(b := m)) (RIPNew (c h) K S)"
      by (rule ri_config_orbit_sc, fact cq, fact post_new)
    have eq_at: "ri_config_class G (H(b := Some L)) T (c(b := m)) Q = ?B"
      by (rule ri_config_class_eq[THEN iffD2], fact cq, rule ri_config_orbit_rep(2), fact orb, fact orb)
    have m_eq: "M = ?B" by (rule trans, fact mm, fact eq_at)
    have seal_new: "ri_handle_seal G (H(b := Some L)) T h K ?A M" unfolding m_eq by (fact seal_at)
    show ?thesis by (rule disjI2, rule exI[where x="?A"], rule conjI, fact step_at, fact seal_new)
  qed
qed

end
