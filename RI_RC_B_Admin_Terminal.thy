theory RI_RC_B_Admin_Terminal
  imports RI_RC_B_Bilateral_Terminal RI_RC_A_Discharge_Complete
begin

text \<open>Administrative equivalence is used only for comparing already
extracted endpoints. The actual typed SC certificates remain premises;
a beta contraction is not asserted to be structural congruence.
The identity branch permits either endpoint to need no contraction.\<close>
lemma ri_rc_b_admin_witness_ewbc:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T U"
    and witness: "U = A \<or> ri_rc_a_name_witness G T U A \<or> ri_rc_a_value_witness G T U A"
  shows "ri_ewbc k G T U A"
  using witness wf unfolding ri_rc_a_name_witness_def ri_rc_a_value_witness_def
  by (blast intro: ri_weak_equiv_refl ri_rc_a_nbeta_ewbc ri_rc_a_vbeta_ewbc)

lemma ri_rc_b_admin_terminal_compare:
  fixes J :: "'d::fs ri_nctx"
  assumes ew: "ri_ewbc k J T U V"
    and left_sc: "ri_sc J T U U0" and right_sc: "ri_sc J T V V0"
    and left_admin: "U0 = A \<or> ri_rc_a_name_witness J T U0 A \<or> ri_rc_a_value_witness J T U0 A"
    and right_admin: "V0 = B \<or> ri_rc_a_name_witness J T V0 B \<or> ri_rc_a_value_witness J T V0 B"
  shows "ri_ewbc k J T A B"
proof -
  have old: "ri_ewbc k J T U0 V0" by (rule ri_pack_ewbc_sc_replace[OF ew left_sc right_sc])
  have lu: "ri_ewbc k J T U0 A" by (rule ri_rc_b_admin_witness_ewbc[OF ri_sc_target[OF left_sc] left_admin])
  have rv: "ri_ewbc k J T V0 B" by (rule ri_rc_b_admin_witness_ewbc[OF ri_sc_target[OF right_sc] right_admin])
  have mid: "ri_ewbc k J T A V0" by (rule ri_weak_equiv_trans, rule ri_weak_equiv_sym, fact lu, fact old)
  show ?thesis by (rule ri_weak_equiv_trans[OF mid rv])
qed

text \<open>The original comparison edge can be composed with a certified
administrative contraction at either end. After that comparison, the
original bilateral chart alignment and fresh-lock removal apply as
before. This lemma neither constructs the terminal operational
certificates nor licenses replacing a selected reduction by EWBC.\<close>
lemma ri_rc_b_bilateral_admin_repack:
  fixes G :: "'d::fs ri_nctx"
  assumes ca: "ri_config_rep G H T c A" and cb: "ri_config_rep G H T d B"
    and tl: "ri_pack_trigger_ok G H c A A t" and tr: "ri_pack_trigger_ok G H d B B t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and lf: "l \<notin> dom (ri_pack_env G H t)"
    and sl: "ri_sc ((ri_pack_env G H t)(l := Some RINameKind)) T U U0"
    and sr: "ri_sc ((ri_pack_env G H t)(l := Some RINameKind)) T V V0"
    and ew: "ri_ewbc k ((ri_pack_env G H t)(l := Some RINameKind)) T U V"
    and al: "U0 = ri_pack_process H c t hs A \<or>
      ri_rc_a_name_witness ((ri_pack_env G H t)(l := Some RINameKind)) T U0 (ri_pack_process H c t hs A) \<or>
      ri_rc_a_value_witness ((ri_pack_env G H t)(l := Some RINameKind)) T U0 (ri_pack_process H c t hs A)"
    and ar: "V0 = ri_pack_process H d t hs B \<or>
      ri_rc_a_name_witness ((ri_pack_env G H t)(l := Some RINameKind)) T V0 (ri_pack_process H d t hs B) \<or>
      ri_rc_a_value_witness ((ri_pack_env G H t)(l := Some RINameKind)) T V0 (ri_pack_process H d t hs B)"
  shows "ri_pack_candidate k G H T (ri_config_class G H T c A) (ri_config_class G H T d B)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?PublicLock = "?J(l := Some RINameKind)"
  let ?PA = "ri_pack_process H c t hs A"
  let ?PB = "ri_pack_process H d t hs B"
  have clean_ew: "ri_ewbc k ?PublicLock T ?PA ?PB"
    by (rule ri_rc_b_admin_terminal_compare[OF ew sl sr al ar])
  have aw: "ri_proc_wf ?J T ?PA" by (rule ri_pack_process_wf[OF ca tl dist sets])
  have bw: "ri_proc_wf ?J T ?PB" by (rule ri_pack_process_wf[OF cb tr dist sets])
  note fin = ri_proc_wf_finite[OF aw]
  have fj: "finite (dom ?PublicLock)" by (rule ri_ctx_update_finite, fact fin[THEN conjunct1])
  have ext: "ri_ctx_extends ?J ?PublicLock" by (rule ri_ctx_fresh_extend, fact lf)
  have vt: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have aw_big: "ri_proc_wf ?PublicLock T ?PA"
    by (rule ri_proc_wf_weaken, fact aw, fact fj, fact fin[THEN conjunct2], fact ext, fact vt)
  have bw_big: "ri_proc_wf ?PublicLock T ?PB"
    by (rule ri_proc_wf_weaken, fact bw, fact fj, fact fin[THEN conjunct2], fact ext, fact vt)
  have sca: "ri_sc ?PublicLock T ?PA ?PA" by (rule ri_sc.SCRef, fact aw_big)
  have scb: "ri_sc ?PublicLock T ?PB ?PB" by (rule ri_sc.SCRef, fact bw_big)
  show ?thesis by (rule ri_rc_b_bilateral_terminal_repack[OF ca cb tl tr dist sets lf sca scb clean_ew])
qed

end
