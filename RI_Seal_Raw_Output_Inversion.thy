theory RI_Seal_Raw_Output_Inversion
  imports RI_Value_Output_Exposure
begin

lemma ri_owner_retained_vout_factor:
  fixes G :: "'d::fs ri_nctx"
  assumes cf: "c \<notin> dom G" and sc_at: "ri_sc G T (RIPNew c K B) (RIPPar (RIPVOut a v) Q)"
  shows "\<exists>S. ri_sc (G(c := Some K)) T B (RIPPar (RIPVOut a v) S) \<and>
    ri_sc G T Q (RIPNew c K S)"
proof -
  have bw: "ri_proc_wf (G(c := Some K)) T B"
    by (rule ri_boundary_wf_new_body, rule ri_sc_source, fact sc_at, fact cf)
  have parw: "ri_proc_wf G T (RIPPar (RIPVOut a v) Q)" by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF parw]
  note fin_at = ri_proc_wf_finite[OF parw]
  show ?thesis
  proof (cases "c \<in> ri_proc_names B")
    case True
    have open_at: "ri_owner_extract G T c K (RIPNew c K B) B" by (rule ri_owner_extract.OEHere, fact cf, fact bw)
    from ri_owner_extract_sc_transport[OF sc_at open_at True] obtain D where
      ed: "ri_owner_extract G T c K (RIPPar (RIPVOut a v) Q) D"
      and bd: "ri_sc (G(c := Some K)) T B D" by (elim exE conjE)
    from ri_owner_extract_par_inv[OF ed] show ?thesis
    proof (rule disjE)
      assume bad_at: "\<exists>S. D = RIPPar S Q \<and> ri_owner_extract G T c K (RIPVOut a v) S"
      from bad_at obtain S where bad: "ri_owner_extract G T c K (RIPVOut a v) S" by (elim exE conjE)
      from ri_owner_extract_vout_impossible bad show ?thesis by (rule notE)
    next
      assume right_at: "\<exists>S. D = RIPPar (RIPVOut a v) S \<and> ri_owner_extract G T c K Q S"
      from right_at obtain S where eq_at: "D = RIPPar (RIPVOut a v) S"
        and ext_s: "ri_owner_extract G T c K Q S" by (elim exE conjE)
      have post_at: "ri_sc G T Q (RIPNew c K S)" by (rule ri_owner_extract_reclose, fact ext_s)
      show ?thesis by (rule exI[where x=S], rule conjI, fact bd[unfolded eq_at], fact post_at)
    qed
  next
    case False
    have small: "ri_proc_wf G T B" by (rule ri_proc_wf_drop_name, fact bw, fact cf, fact False)
    have vac_at: "ri_sc G T (RIPNew c K B) B" by (rule ri_sc_vacuous_new, fact small, fact cf)
    have lower: "ri_sc G T B (RIPPar (RIPVOut a v) Q)"
      by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact vac_at, fact sc_at)
    have big_at: "ri_sc (G(c := Some K)) T B (RIPPar (RIPVOut a v) Q)"
      by (rule ri_sc_weaken, fact lower, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1],
          fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact cf, simp add: ri_ctx_extends_def)
    have post_at: "ri_sc G T Q (RIPNew c K Q)"
      by (rule ri_sc.SCSym, rule ri_sc_vacuous_new, fact parts_at[THEN conjunct2], fact cf)
    show ?thesis by (rule exI[where x=Q], rule conjI, fact big_at, fact post_at)
  qed
qed


lemma ri_seal_raw_nout_inversion:
  assumes nf: "n \<notin> dom G" and st: "ri_lts k G T (RIPNew n K P) (RIANOut a b) Q"
  shows "\<exists>S. ri_lts k (G(n := Some K)) T P (RIANOut a b) S \<and> ri_sc G T Q (RIPNew n K S)"
proof -
  have sc_at: "ri_sc G T (RIPNew n K P) (RIPPar (RIPNOut a b) Q)" by (rule ri_lts_nout_exposure, fact st)
  from ri_owner_retained_output_factor[OF nf sc_at] obtain S where
    mid_at: "ri_sc (G(n := Some K)) T P (RIPPar (RIPNOut a b) S)"
    and post_at: "ri_sc G T Q (RIPNew n K S)" by (elim exE conjE)
  show ?thesis by (rule exI[where x=S], rule conjI, rule ri_nout_exposure_lts, fact mid_at, fact post_at)
qed

lemma ri_seal_raw_vout_inversion:
  assumes nf: "n \<notin> dom G" and st: "ri_lts k G T (RIPNew n K P) (RIAVOut a v) Q"
  shows "\<exists>S. ri_lts k (G(n := Some K)) T P (RIAVOut a v) S \<and> ri_sc G T Q (RIPNew n K S)"
proof -
  have sc_at: "ri_sc G T (RIPNew n K P) (RIPPar (RIPVOut a v) Q)" by (rule ri_lts_vout_exposure, fact st)
  from ri_owner_retained_vout_factor[OF nf sc_at] obtain S where
    mid_at: "ri_sc (G(n := Some K)) T P (RIPPar (RIPVOut a v) S)"
    and post_at: "ri_sc G T Q (RIPNew n K S)" by (elim exE conjE)
  show ?thesis by (rule exI[where x=S], rule conjI, rule ri_vout_exposure_lts, fact mid_at, fact post_at)
qed

lemma ri_seal_raw_output_inversion:
  assumes nf: "n \<notin> dom G" and lab: "ri_sem_output_label l"
    and st: "ri_lts k G T (RIPNew n K P) (ri_nb_realize c l) Q"
  shows "\<exists>S. ri_lts k (G(n := Some K)) T P (ri_nb_realize c l) S \<and> ri_sc G T Q (RIPNew n K S)"
proof (cases l)
  case RISNTau
  with lab show ?thesis by simp
next
  case (RISNVOut u v)
  show ?thesis unfolding RISNVOut ri_nb_realize.simps
    by (rule ri_seal_raw_vout_inversion, fact nf, fact st[unfolded RISNVOut ri_nb_realize.simps])
next
  case (RISNNOut u w)
  show ?thesis unfolding RISNNOut ri_nb_realize.simps
    by (rule ri_seal_raw_nout_inversion, fact nf, fact st[unfolded RISNNOut ri_nb_realize.simps])
next
  case RISNDemand
  with lab show ?thesis by simp
qed

end
