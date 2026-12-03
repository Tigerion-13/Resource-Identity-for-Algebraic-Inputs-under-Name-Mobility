theory RI_Bound_Output_Exposure_Converse
  imports RI_Bound_Output_Exposure
begin

text \<open>Reconstruct a literal BOut endpoint from an exposed source
  equation, using LNOut, Par, Cong and Open. The complete action formation
  is essential: an output on a private subject is not an external BOut.\<close>

lemma ri_bout_exposure_lts:
  fixes G :: "'d::fs ri_nctx"
  assumes sc_at: "ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    and lab_at: "ri_action_wf G T (RIABOut a m L)"
  shows "ri_lts k G T P (RIABOut a m L) Q"
proof -
  have mf: "m \<notin> dom G" by (fact lab_at[unfolded ri_action_wf.simps, THEN conjunct2])
  have chan_at: "G a = Some RINameKind" by (fact lab_at[unfolded ri_action_wf.simps, THEN conjunct1])
  have an: "a \<noteq> m" using mf chan_at by (auto intro: domI)
  have src_at: "ri_proc_wf G T (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    by (rule ri_sc_target, fact sc_at)
  have both_at: "ri_proc_wf (G(m := Some L)) T (RIPPar (RIPNOut a m) Q)"
    by (rule ri_boundary_wf_new_body, fact src_at, fact mf)
  have dst_at: "ri_proc_wf (G(m := Some L)) T Q"
    by (rule ri_completion_wf_par_components[THEN conjunct2], fact both_at)
  have child_at: "ri_lts k (G(m := Some L)) T (RIPPar (RIPNOut a m) Q) (RIANOut a m) Q"
    by (rule ri_nout_exposure_lts, rule ri_sc.SCRef, fact both_at)
  have form_at: "ri_lts_ok G T (RIPNew m L (RIPPar (RIPNOut a m) Q)) (RIABOut a m L) Q"
    unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact src_at, rule conjI, fact lab_at, fact dst_at)
  have edge_at: "ri_lts k G T (RIPNew m L (RIPPar (RIPNOut a m) Q)) (RIABOut a m L) Q"
    by (rule ri_lts.LOpen, fact mf, fact an, fact child_at, fact form_at)
  show ?thesis by (rule ri_lts_source_sc, fact sc_at, fact edge_at)
qed

lemma ri_lts_bout_exposure_iff:
  fixes G :: "'d::fs ri_nctx"
  shows "ri_lts k G T P (RIABOut a m L) Q \<longleftrightarrow>
    ri_action_wf G T (RIABOut a m L) \<and>
    ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
proof (rule iffI)
  assume edge_at: "ri_lts k G T P (RIABOut a m L) Q"
  show "ri_action_wf G T (RIABOut a m L) \<and>
    ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    by (rule conjI, rule ri_lts_label, fact edge_at, rule ri_lts_bout_exposure, fact edge_at)
next
  assume both_at: "ri_action_wf G T (RIABOut a m L) \<and>
    ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
  show "ri_lts k G T P (RIABOut a m L) Q"
    by (rule ri_bout_exposure_lts, fact both_at[THEN conjunct2], fact both_at[THEN conjunct1])
qed

text \<open>A first actual outer-to-child inversion covering a vacuous
  retained owner, even through arbitrary original Cong. No conclusion
  about a live owner is inferred from this lemma.\<close>
lemma ri_sc_vacuous_new:
  fixes G :: "'d::fs ri_nctx"
  assumes wf_at: "ri_proc_wf G T P" and nf: "n \<notin> dom G"
  shows "ri_sc G T (RIPNew n K P) P"
proof -
  note fin_at = ri_proc_wf_finite[OF wf_at]
  have fg: "finite (dom G)" by (fact fin_at[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin_at[THEN conjunct2])
  let ?J = "G(n := Some K)"
  have fj: "finite (dom ?J)" unfolding ri_scope_dom_update using fg by simp
  have big_at: "ri_proc_wf ?J T P"
    by (rule ri_proc_wf_weaken, fact wf_at, fact fj, fact ft, rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
  have zero_at: "ri_proc_wf ?J T RIPZero" by (rule ri_proc_wf.WFZero, fact fj, fact ft)
  have unused_at: "n \<notin> ri_proc_names P" using ri_proc_wf_names[OF wf_at] nf by blast
  have first_at: "ri_sc G T (RIPNew n K P) (RIPNew n K (RIPPar P RIPZero))"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact nf, rule ri_sc.SCSym, rule ri_sc_par_unit, fact big_at)
  have second_at: "ri_sc G T (RIPNew n K (RIPPar P RIPZero)) (RIPPar P (RIPNew n K RIPZero))"
    by (rule ri_sc_extrusion, fact nf, fact unused_at, fact big_at, fact zero_at)
  have third_at: "ri_sc G T (RIPPar P (RIPNew n K RIPZero)) (RIPPar P RIPZero)"
    by (rule ri_sc_par_right, fact wf_at, rule ri_sc_new_unit, fact fg, fact ft, fact nf)
  show ?thesis by (rule ri_sc.SCTrans, fact first_at, rule ri_sc.SCTrans, fact second_at,
      rule ri_sc.SCTrans, fact third_at, rule ri_sc_par_unit, fact wf_at)
qed

lemma ri_seal_raw_bout_vacuous_inversion:
  fixes G :: "'d::fs ri_nctx"
  assumes wf_at: "ri_proc_wf G T P" and nf: "n \<notin> dom G" and nm: "n \<noteq> m"
    and outer_at: "ri_lts k G T (RIPNew n K P) (RIABOut a m L) Q"
  shows "ri_lts k (G(n := Some K)) T P (RIABOut a m L) Q"
    and "ri_sc (G(m := Some L)) T Q (RIPNew n K Q)"
proof -
  note lab_at = ri_lts_label[OF outer_at, unfolded ri_action_wf.simps]
  have mf: "m \<notin> dom G" by (fact lab_at[THEN conjunct2])
  have chan_at: "G a = Some RINameKind" by (fact lab_at[THEN conjunct1])
  have na: "n \<noteq> a" using chan_at nf by (auto intro: domI)
  have chan_big: "(G(n := Some K)) a = Some RINameKind" using na chan_at by simp
  have mf_big: "m \<notin> dom (G(n := Some K))" using mf nm unfolding ri_scope_dom_update by auto
  have lab_big: "ri_action_wf (G(n := Some K)) T (RIABOut a m L)"
    unfolding ri_action_wf.simps by (rule conjI, fact chan_big, fact mf_big)
  have vac_at: "ri_sc G T (RIPNew n K P) P" by (rule ri_sc_vacuous_new, fact wf_at, fact nf)
  have exp_at: "ri_sc G T (RIPNew n K P) (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    by (rule ri_lts_bout_exposure, fact outer_at)
  have sc_at: "ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact vac_at, fact exp_at)
  note fin_at = ri_proc_wf_finite[OF wf_at]
  have fg: "finite (dom (G(n := Some K)))" unfolding ri_scope_dom_update using fin_at[THEN conjunct1] by simp
  have big_at: "ri_sc (G(n := Some K)) T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    by (rule ri_sc_weaken, fact sc_at, fact fg, fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
  show "ri_lts k (G(n := Some K)) T P (RIABOut a m L) Q"
    by (rule ri_bout_exposure_lts, fact big_at, fact lab_big)
  have dst_at: "ri_proc_wf (G(m := Some L)) T Q"
    by (fact ri_lts_subject[OF outer_at, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have nf_new: "n \<notin> dom (G(m := Some L))" using nf nm unfolding ri_scope_dom_update by simp
  show "ri_sc (G(m := Some L)) T Q (RIPNew n K Q)"
    by (rule ri_sc.SCSym, rule ri_sc_vacuous_new, fact dst_at, fact nf_new)
qed

lemma ri_seal_raw_bout_vacuous_refresh:
  fixes G :: "'d::fs ri_nctx"
  assumes wf_at: "ri_proc_wf G T P" and nf: "n \<notin> dom G"
    and outer_at: "ri_lts k G T (RIPNew n K P) (RIABOut a m L) Q"
  shows "\<exists>c. c \<notin> dom G \<and> c \<noteq> m \<and>
    RIPNew n K P = RIPNew c K P \<and>
    ri_lts k (G(c := Some K)) T P (RIABOut a m L) Q \<and>
    ri_sc (G(m := Some L)) T Q (RIPNew c K Q)"
proof -
  note fin_at = ri_proc_wf_finite[OF wf_at]
  have fg: "finite (dom G)" by (fact fin_at[THEN conjunct1])
  have atoms_at: "finite (atom ` insert m (dom G))" using fg by simp
  obtain c :: ri_name where atom_at: "atom c \<notin> atom ` insert m (dom G)"
    by (rule obtain_at_base[OF atoms_at])
  have outside_at: "c \<notin> insert m (dom G)" using atom_at by auto
  have cf: "c \<notin> dom G" and cm: "c \<noteq> m" using outside_at by auto+
  have fbig: "finite (dom (G(n := Some K)))" unfolding ri_scope_dom_update using fg by simp
  have big_at: "ri_proc_wf (G(n := Some K)) T P"
    by (rule ri_proc_wf_weaken, fact wf_at, fact fbig, fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
  have alpha_at: "RIPNew n K P = RIPNew c K ((atom n \<rightleftharpoons> atom c) \<bullet> P)"
    by (rule ri_new_typed_alpha, fact big_at, fact cf)
  have fixed_at: "(atom n \<rightleftharpoons> atom c) \<bullet> P = P"
    by (rule ri_name_swap_proc_fixed, fact wf_at, fact nf, fact cf)
  have eq_at: "RIPNew n K P = RIPNew c K P" by (fact alpha_at[unfolded fixed_at])
  have moved_at: "ri_lts k G T (RIPNew c K P) (RIABOut a m L) Q"
    by (fact outer_at[unfolded eq_at])
  have child_at: "ri_lts k (G(c := Some K)) T P (RIABOut a m L) Q"
    by (rule ri_seal_raw_bout_vacuous_inversion(1), fact wf_at, fact cf, fact cm, fact moved_at)
  have post_at: "ri_sc (G(m := Some L)) T Q (RIPNew c K Q)"
    by (rule ri_seal_raw_bout_vacuous_inversion(2), fact wf_at, fact cf, fact cm, fact moved_at)
  show ?thesis by (rule exI[where x=c], rule conjI, fact cf, rule conjI, fact cm,
      rule conjI, fact eq_at, rule conjI, fact child_at, fact post_at)
qed

end
