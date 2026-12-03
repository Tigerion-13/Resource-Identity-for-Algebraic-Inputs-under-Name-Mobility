theory RI_Seal_Foreign_Open
  imports RI_Seal_Tau_Forward
begin

text \<open>FV157 B.131: the old restriction survives a selected foreign
bound output. The actual fresh object is distinct from the old owner
by action typing. This does not invert an arbitrary outer derivation.\<close>
lemma ri_seal_raw_foreign_open:
  assumes fg: "finite (dom E)" and ft: "finite (dom T)"
    and nf: "n \<notin> dom E" and subj: "a \<in> dom E"
    and edge_at: "ri_lts k (E(n := Some K)) T P (RIABOut a m L) Q"
  shows "ri_lts k E T (RIPNew n K P) (RIABOut a m L) (RIPNew n K Q)"
proof -
  have lab: "ri_action_wf (E(n := Some K)) T (RIABOut a m L)"
    by (rule ri_lts_label, fact edge_at)
  have mf_big: "m \<notin> dom (E(n := Some K))"
    by (fact lab[unfolded ri_action_wf.simps, THEN conjunct2])
  have mf: "m \<notin> dom E" and mn: "m \<noteq> n"
    using mf_big unfolding ri_scope_dom_update by auto+
  have an: "a \<noteq> n" using subj nf by auto
  have chan_big: "(E(n := Some K)) a = Some RINameKind"
    by (fact lab[unfolded ri_action_wf.simps, THEN conjunct1])
  have chan: "E a = Some RINameKind" using chan_big an by simp
  have avoid: "n \<notin> ri_action_names (RIABOut a m L)" using an mn by auto
  have src: "ri_proc_wf (E(n := Some K)) T P" by (rule ri_lts_source, fact edge_at)
  have src_new: "ri_proc_wf E T (RIPNew n K P)"
    by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact nf, fact src)
  have tgt_mid: "ri_proc_wf (ri_action_nctx (E(n := Some K)) (RIABOut a m L))
    (ri_action_vctx (E(n := Some K)) T (RIABOut a m L)) Q"
    by (rule ri_lts_subject, fact edge_at)
  have comm_at: "(E(m := Some L))(n := Some K) = (E(n := Some K))(m := Some L)"
    by (rule ri_prom_distinct_updates, fact mn)
  have tgt: "ri_proc_wf ((E(m := Some L))(n := Some K)) T Q"
    unfolding comm_at by (fact tgt_mid[unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have fin_m: "finite (dom (E(m := Some L)))" unfolding ri_scope_dom_update using fg by simp
  have fresh_n: "n \<notin> dom (E(m := Some L))" unfolding ri_scope_dom_update using nf mn by auto
  have tgt_new: "ri_proc_wf (E(m := Some L)) T (RIPNew n K Q)"
    by (rule ri_proc_wf.WFNew, fact fin_m, fact ft, fact fresh_n, fact tgt)
  have form_at: "ri_lts_ok E T (RIPNew n K P) (RIABOut a m L) (RIPNew n K Q)"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact src_new, rule conjI, rule conjI, fact chan, fact mf, fact tgt_new)
  show ?thesis by (rule ri_lts.LRes, fact fg, fact ft, fact nf, fact edge_at, fact avoid, fact form_at)
qed

lemma ri_seal_strong_foreign_open:
  fixes G :: "'d::fs ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X U"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom (H(h := Some K))"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T X u L a Y"
  shows "\<exists>V. ri_bout_class_step k G H T U u L a V \<and>
    ri_handle_seal G (H(a := Some L)) T h K Y V"
proof -
  from sealed obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have af0: "a \<notin> dom H" and ah: "a \<noteq> h" using af unfolding ri_scope_dom_update by auto+
  have hf2: "h \<notin> dom (H(a := Some L))" using hf ah unfolding ri_scope_dom_update by auto
  have comm_at: "(H(a := Some L))(h := Some K) = (H(h := Some K))(a := Some L)"
    by (rule ri_prom_distinct_updates, fact ah)
  have ref_big: "u \<in> ri_refs G (H(h := Some K))"
    using ref_at unfolding ri_refs_def ri_scope_dom_update by auto
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)"
    by (rule ri_handle_seal_rep, fact sealed, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)"
    by (rule ri_config_seal_rep, fact cp, fact hf)
  have ok_at: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact ok_at, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact ok_at, fact hf)
  have im_at: "ri_realize_ref c u \<in> ri_realize_ref c ` ri_refs G H" by (rule imageI, fact ref_at)
  have mem_at: "ri_realize_ref c u \<in> dom ?E" by (fact im_at[unfolded ri_chart_ref_image])
  have ex_at: "\<exists>m Q. ri_lts k ?J T P (RIABOut (ri_realize_ref c u) m L) Q \<and>
    Y = ri_config_class G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q"
    by (rule ri_bout_class_step_rep[THEN iffD1], fact cp, fact ref_big, fact af, fact edge_at[unfolded xx])
  from ex_at obtain m Q where raw_at: "ri_lts k ?J T P (RIABOut (ri_realize_ref c u) m L) Q"
    and yy: "Y = ri_config_class G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q"
    by (elim exE conjE)
  have cq: "ri_config_rep G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q"
    by (rule ri_bout_endpoint, fact cp, fact af, fact raw_at)
  have cq2: "ri_config_rep G ((H(a := Some L))(h := Some K)) T (c(a := m)) Q"
    unfolding comm_at by (fact cq)
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact small_at)
  have fg: "finite (dom ?E)" by (rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world_at,
    rule ri_world_finite_parts(2), fact world_at)
  have ft: "finite (dom T)" by (rule ri_world_finite_parts(3), fact world_at)
  have raw_new: "ri_lts k ?E T (RIPNew (c h) K P) (RIABOut (ri_realize_ref c u) m L) (RIPNew (c h) K Q)"
    by (rule ri_seal_raw_foreign_open, fact fg, fact ft, fact nf, fact mem_at, fact raw_at[unfolded env_eq])
  let ?V = "ri_config_class G (H(a := Some L)) T (c(a := m)) (RIPNew (c h) K Q)"
  have step_new: "ri_bout_class_step k G H T U u L a ?V" unfolding uu
    by (rule ri_bout_class_step_rep[THEN iffD2], fact small_at, fact ref_at, fact af0,
      rule exI[where x=m], rule exI[where x="RIPNew (c h) K Q"], rule conjI, fact raw_new, rule refl)
  have coord: "(c(a := m)) h = c h" using ah by simp
  have seal_mid: "ri_handle_seal G (H(a := Some L)) T h K
      (ri_config_class G ((H(a := Some L))(h := Some K)) T (c(a := m)) Q)
      (ri_config_class G (H(a := Some L)) T (c(a := m)) (RIPNew ((c(a := m)) h) K Q))"
    by (rule ri_handle_sealI, fact hf2, fact cq2)
  have seal_new: "ri_handle_seal G (H(a := Some L)) T h K Y ?V"
    unfolding yy by (fact seal_mid[unfolded comm_at coord])
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact step_new, fact seal_new)
qed

end
