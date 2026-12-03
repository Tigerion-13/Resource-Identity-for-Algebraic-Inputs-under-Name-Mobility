theory RI_Causal_Output_Replay
  imports RI_Causal_Tau_Cases RI_Value_Output_Exposure
begin

text \<open>All replay takes place on the original shared chart. A visible
  output is not a reduction: its exposure SC retains the provider, and
  only the surrounding finite Tau paths are replayed.\<close>
lemma ri_causal_rep_from_wf:
  assumes cp: "ri_config_rep G H T c P" and wf: "ri_proc_wf (ri_chart_env G H c) T Q"
  shows "ri_config_rep G H T c Q"
  unfolding ri_config_rep_def
  by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp, fact wf)

lemma ri_causal_sem_star_par:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q"
    and run: "ri_sem_tau_star k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
proof -
  let ?G = "ri_chart_env G H c"
  from ri_sem_tau_star_rep[OF cp, THEN iffD1, OF run] obtain A where
    raw: "ri_red_star k ?G T P A" and eq: "ri_config_class G H T c Q = ri_config_class G H T c A"
    by (elim exE conjE)
  have ca: "ri_config_rep G H T c A" by (rule ri_cpar_star_rep, fact cp, fact raw)
  have lifted: "ri_red_star k ?G T (RIPPar F P) (RIPPar F A)"
    by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cf, fact raw)
  have path: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F A))"
    by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact cf, fact cp, fact lifted)
  have end_eq: "ri_config_class G H T c (RIPPar F Q) = ri_config_class G H T c (RIPPar F A)"
    by (rule ri_cpar_representative, fact cq, fact cf, fact ca, fact eq)
  show ?thesis unfolding end_eq by (fact path)
qed

lemma ri_causal_replay_one:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and exposed: "ri_sc (ri_chart_env G H c) T P (RIPPar (RIPVOut a v) S)"
    and field: "ri_nwss_out_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (RIPVOut a v) Q'))"
proof -
  let ?G = "ri_chart_env G H c"
  let ?O = "RIPVOut a v :: 'd ri_proc"
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF exposed]]
  have wo: "ri_proc_wf ?G T ?O" by (fact parts[THEN conjunct1])
  have co: "ri_config_rep G H T c ?O" by (rule ri_causal_rep_from_wf, fact cp, fact wo)
  obtain D where chan: "?G a = Some (RIValueKind D)" and adm: "ri_value_adm T v D"
    using wo by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cp] chan] obtain u where
    real: "ri_realize_ref c u = a" and decl: "ri_ref_kind G H u = Some (RIValueKind D)" by (elim exE conjE)
  let ?l = "RISNVOut u v"
  have ok: "ri_nb_ok G H T ?l" unfolding ri_nb_ok.simps
    by (rule exI[where x=D], rule conjI, fact decl, fact adm)
  have label: "ri_sem_output_label ?l" by simp
  have raw_out: "ri_lts k ?G T P (RIAVOut a v) S" by (rule ri_vout_exposure_lts, fact exposed)
  have raw_label: "ri_lts k ?G T P (ri_nb_realize c ?l) S" by (simp only: ri_nb_realize.simps real, fact raw_out)
  have attack0: "ri_nb_class_step k G H T (ri_config_class G H T c P) ?l
    (ri_config_class G H (ri_nb_target G H T ?l) c S)"
    by (rule ri_nb_class_step_intro, fact cp, fact ok, fact raw_label)
  have attack: "ri_nb_class_step k G H T (ri_config_class G H T c P) ?l (ri_config_class G H T c S)"
    by (fact attack0[unfolded ri_nb_target.simps])
  from field label attack obtain Z where weak: "ri_sem_weak_out k G H T (ri_config_class G H T c Q) ?l Z"
    and rel: "R G H T (ri_config_class G H T c S) Z" unfolding ri_nwss_out_at_def by blast
  from ri_sem_weak_out_rep[OF cq label ok, THEN iffD1, OF weak] obtain A B Q' where
    pre: "ri_red_star k ?G T Q A" and visible0: "ri_lts k ?G T A (ri_nb_realize c ?l) B"
    and post: "ri_red_star k ?G T B Q'" and eq: "Z = ri_config_class G H T c Q'" by (elim exE conjE)
  have visible: "ri_lts k ?G T A (RIAVOut a v) B" by (fact visible0[unfolded ri_nb_realize.simps real])
  have ca: "ri_config_rep G H T c A" by (rule ri_cpar_star_rep, fact cq, fact pre)
  have expose: "ri_sc ?G T A (RIPPar ?O B)" by (rule ri_lts_vout_exposure, fact visible)
  have cb: "ri_config_rep G H T c B"
    by (rule ri_causal_rep_from_wf, fact ca, rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, fact expose)
  have cq': "ri_config_rep G H T c Q'" by (rule ri_cpar_star_rep, fact cb, fact post)
  have eq_a: "ri_config_class G H T c A = ri_config_class G H T c (RIPPar ?O B)"
    by (rule ri_cpar_sc_class, fact ca, fact expose)
  have p0: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c A)"
    by (rule ri_sem_tau_star_raw_reverse, fact cq, fact pre)
  have p1: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?O B))
    (ri_config_class G H T c (RIPPar ?O Q'))"
    by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact co, fact cb,
        rule ri_cpar_red_star_right, fact wo, fact post)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?O Q'))"
    by (rule ri_sem_tau_star_trans, fact p0[unfolded eq_a], fact p1)
  show ?thesis by (rule exI[where x=Q'], rule conjI, fact cq', rule conjI, fact rel[unfolded eq], fact run)
qed

end
