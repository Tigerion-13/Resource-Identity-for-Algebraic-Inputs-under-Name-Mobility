theory RI_Name_Challenge_Completion
  imports RI_Name_Input_Finite_Extension
begin

lemma ri_nin_raw_open_at:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and st_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) Q"
  shows "ri_config_rep (G(n := Some K)) H T c Q"
    and "n \<notin> dom G"
    and "ri_name_res_open G H T K (ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c Q)) n (ri_config_class (G(n := Some K)) H T c Q)"
proof -
  show rep_at: "ri_config_rep (G(n := Some K)) H T c Q" by (rule ri_nin_endpoint, fact cp, fact st_at)
  have fresh_at: "n \<notin> dom (ri_chart_env G H c)" by (fact ri_lts_label[OF st_at, unfolded ri_action_wf.simps, THEN conjunct2])
  show nf: "n \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact fresh_at)
  show "ri_name_res_open G H T K (ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c Q)) n (ri_config_class (G(n := Some K)) H T c Q)"
    unfolding ri_name_res_open_rep by (rule ri_name_res_alpha_refl, fact nf, rule ri_config_class_member, fact rep_at)
qed

lemma ri_nin_step_source_parts:
  assumes st_at: "ri_nin_res_step k G H T X u K C"
  shows "X \<in> ri_config_carrier G H T" "ri_ref_kind G H u = Some RINameKind"
proof -
  from st_at obtain c P n Q where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    and raw_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) n K) Q" and um: "u \<in> ri_refs G H"
    unfolding ri_nin_res_step_def by (elim exE conjE)
  show "X \<in> ri_config_carrier G H T" unfolding xx by (rule ri_config_class_member, fact cp)
  have chan_at: "ri_chart_env G H c (ri_realize_ref c u) = Some RINameKind" by (fact ri_lts_label[OF raw_at, unfolded ri_action_wf.simps, THEN conjunct1])
  have ref_at: "ri_chart_env G H c (ri_realize_ref c u) = ri_ref_kind G H u" by (rule ri_chart_ref_at, rule ri_config_rep_chart, fact cp, fact um)
  show "ri_ref_kind G H u = Some RINameKind" by (fact chan_at[unfolded ref_at])
qed

lemma ri_known_challenge_completion:
  fixes G :: "'d::fs ri_nctx"
  assumes st_at: "ri_nin_res_step k G H T X u K C"
    and recv_at: "ri_known_receive_res G H T K w C Z"
    and ch_at: "ri_known_challenge G H T u w K X B"
  shows "ri_sem_tau k G H T B Z"
proof -
  from st_at obtain c P n Q where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    and raw_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) n K) Q"
    and cc: "C = ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c Q)"
    unfolding ri_nin_res_step_def by (elim exE conjE)
  note val_at = ch_at[unfolded ri_known_challenge_def, THEN conjunct2, THEN conjunct1]
  have wm: "w \<in> ri_refs G H" unfolding ri_refs_declared using val_at by simp
  have decl_at: "ri_chart_env G H c (ri_realize_ref c w) = Some K"
    by (subst ri_chart_ref_at, rule ri_config_rep_chart, fact cp, fact wm, fact val_at)
  have rep_q: "ri_config_rep (G(n := Some K)) H T c Q" by (rule ri_nin_raw_open_at(1), fact cp, fact raw_at)
  have open_at: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c Q)"
    unfolding cc by (rule ri_nin_raw_open_at(3), fact cp, fact raw_at)
  have inst_at: "ri_known_receive G H T n K w (ri_config_class (G(n := Some K)) H T c Q) Z"
    by (rule ri_known_receive_res_open, fact recv_at, fact open_at)
  obtain R where graph_at: "ri_known_receive_raw G H T n K w c Q R" and zz: "Z = ri_config_class G H T c R"
    using ri_known_receive_rep[OF inst_at rep_q refl] by (elim exE conjE)
  have red_at: "ri_red k (ri_chart_env G H c) T (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) P) R"
    by (rule ri_lts_nin_full_red, fact raw_at, fact decl_at, fact graph_at[unfolded ri_known_receive_raw_def])
  have bb: "B = ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) P)"
    by (rule ri_known_challenge_rep, fact ch_at, fact cp, fact xx)
  have rep_b: "ri_config_rep G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) P)"
    by (rule ri_known_challenge_rep_wf, fact cp, rule ri_nin_step_source_parts(2), fact st_at, fact val_at)
  show ?thesis unfolding bb zz by (rule ri_sem_tau_rep[THEN iffD2], fact rep_b, rule exI[where x=R], rule conjI, fact red_at, rule refl)
qed

text \<open>Fresh completion uses a finite avoidance set for the actual
LTS, followed by one simultaneous swap of the CLOSED reduction. In
particular d may coincide with a restriction representative of P or
with the original input binder. No strengthening of the freshness
condition in FV157 is made.\<close>
lemma ri_fresh_challenge_completion_raw:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and raw_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) n K) Q"
    and df: "d \<notin> dom (ri_chart_env G H c)"
  shows "\<exists>R. ri_red k (ri_chart_env G H c) T (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) P)) R \<and>
    ri_config_class G H T c R = ri_config_class G H T c (RIPNew n K Q)"
proof -
  let ?E = "ri_chart_env G H c"
  let ?a = "ri_realize_ref c u"
  have fg: "finite (dom ?E)" by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_config_rep_proc, fact cp)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], rule ri_config_rep_proc, fact cp)
  have rep_q: "ri_config_rep (G(n := Some K)) H T c Q" by (rule ri_nin_raw_open_at(1), fact cp, fact raw_at)
  have nf: "n \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact cp, fact raw_at)
  have aux_at: "\<exists>e. e \<notin> {d} \<and> e \<notin> dom ?E \<and> e \<noteq> n \<and> ri_lts k (?E(e := Some K)) T P (RIANIn ?a n K) Q"
    by (rule ri_lts_nin_auxiliary_name, fact raw_at, simp)
  from aux_at obtain e where ef: "e \<notin> dom ?E" and en: "e \<noteq> n" and st_big: "ri_lts k (?E(e := Some K)) T P (RIANIn ?a n K) Q" by (elim exE conjE)
  let ?J = "?E(e := Some K)"
  have decl_at: "?J e = Some K" by simp
  have en_big: "n \<notin> dom ?J" by (fact ri_lts_label[OF st_big, unfolded ri_action_wf.simps, THEN conjunct2])
  have graph_ex: "\<exists>R. ri_proc_subst (?E(n := Some K)) T ?J T (id(n := e)) RI_X Q R \<and>
    ri_config_rep (G(e := Some K)) H T c R \<and>
    ri_config_class G H T c (RIPNew n K Q) = ri_config_class G H T c (RIPNew e K R)"
    by (rule ri_fresh_receive_subst, fact rep_q, fact nf, fact ef)
  from graph_ex obtain R where graph_at: "ri_proc_subst (?E(n := Some K)) T ?J T (id(n := e)) RI_X Q R"
    and rep_r: "ri_config_rep (G(e := Some K)) H T c R" and eq_at: "ri_config_class G H T c (RIPNew n K Q) = ri_config_class G H T c (RIPNew e K R)" by (elim exE conjE)
  have pair_at: "ri_subst_pair (?J(n := Some K)) T ?J T (id(n := e)) RI_X"
    by (rule ri_name_completion_pair, rule ri_ctx_update_finite, fact fg, fact ft, fact en_big, fact decl_at)
  have same_maps: "ri_maps_agree (?E(n := Some K)) T (id(n := e)) RI_X (id(n := e)) RI_X" unfolding ri_maps_agree_def by simp
  have graph_big: "ri_proc_subst (?J(n := Some K)) T ?J T (id(n := e)) RI_X Q R"
    by (rule ri_proc_subst_context_extension, fact graph_at, fact pair_at, rule ri_ctx_extends_update_same,
        rule ri_ctx_fresh_extend, fact ef, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, fact same_maps)
  have red_big: "ri_red k ?J T (RIPPar (RIPNOut ?a e) P) R" by (rule ri_lts_nin_full_red, fact st_big, fact decl_at, fact graph_big)
  have closed_at: "ri_red k ?E T (RIPNew e K (RIPPar (RIPNOut ?a e) P)) (RIPNew e K R)"
    by (rule ri_red.ActNew, fact fg, fact ft, fact ef, fact red_big)
  let ?p = "(atom e \<rightleftharpoons> atom d)"
  have env_at: "?p \<bullet> ?E = ?E" by (rule ri_name_swap_outer(1), fact fg, fact ft, fact ef, fact df)
  have val_at: "?p \<bullet> T = T" by (rule ri_name_swap_outer(2), fact fg, fact ft, fact ef, fact df)
  have pe: "?p \<bullet> e = d" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have decl_a: "?E ?a = Some RINameKind" by (fact ri_lts_label[OF raw_at, unfolded ri_action_wf.simps, THEN conjunct1])
  have am: "?a \<in> dom ?E" by (rule domI, fact decl_a)
  have ea: "atom e \<noteq> atom ?a" using ef am by auto
  have da: "atom d \<noteq> atom ?a" using df am by auto
  have pa: "?p \<bullet> ?a = ?a" by (rule ri_swap_fix_atom, fact ea, fact da)
  have pp: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact cp, fact ef, fact df)
  have pr: "?p \<bullet> RIPNew e K R = RIPNew e K R"
    by (rule ri_name_swap_proc_fixed, rule ri_red_subject, fact closed_at, fact ef, fact df)
  have source_move: "?p \<bullet> RIPNew e K (RIPPar (RIPNOut ?a e) P) = RIPNew d K (RIPPar (RIPNOut ?a d) P)"
    unfolding ri_proc.perm_simps permute_pure pe pa pp by (rule refl)
  have final_at: "ri_red k ?E T (RIPNew d K (RIPPar (RIPNOut ?a d) P)) (RIPNew e K R)"
    by (fact ri_red_perm_forward[OF closed_at, where p="?p", unfolded env_at val_at source_move pr])
  show ?thesis by (rule exI[where x="RIPNew e K R"], rule conjI, fact final_at, fact eq_at[symmetric])
qed

lemma ri_fresh_challenge_completion:
  fixes G :: "'d::fs ri_nctx"
  assumes st_at: "ri_nin_res_step k G H T X u K C" and recv_at: "ri_fresh_receive G H T K C Z"
    and ch_at: "ri_fresh_challenge G H T u d K X B"
  shows "ri_sem_tau k G H T B Z"
proof -
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nin_step_source_parts(1), fact st_at)
  have df: "d \<notin> dom G" by (fact ch_at[unfolded ri_fresh_challenge_def, THEN conjunct1])
  have ex_at: "\<exists>c P Q. ri_config_rep G H T c P \<and> ri_config_rep G H T c Q \<and> X = ri_config_class G H T c P \<and>
    X = ri_config_class G H T c Q \<and> d \<notin> dom (ri_chart_env G H c)" by (rule ri_nwss_pair_fresh_chart, fact xc, fact xc, fact df)
  from ex_at obtain c P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P" and df_c: "d \<notin> dom (ri_chart_env G H c)" by (elim exE conjE)
  have um: "u \<in> ri_refs G H" by (fact st_at[unfolded ri_nin_res_step_def, THEN conjunct1])
  have step_ex: "\<exists>n Q. ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) n K) Q \<and>
    C = ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c Q)"
    by (rule ri_nin_res_step_rep[THEN iffD1], fact cp, fact um, fact st_at[unfolded xx])
  from step_ex obtain n Q where raw_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) n K) Q"
    and cc: "C = ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c Q)" by (elim exE conjE)
  have rep_q: "ri_config_rep (G(n := Some K)) H T c Q" by (rule ri_nin_raw_open_at(1), fact cp, fact raw_at)
  have open_at: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c Q)"
    unfolding cc by (rule ri_nin_raw_open_at(3), fact cp, fact raw_at)
  have close_at: "ri_name_close_at G H T n K (ri_config_class (G(n := Some K)) H T c Q) Z"
    by (rule ri_fresh_receive_open, fact recv_at, fact open_at)
  have zz: "Z = ri_config_class G H T c (RIPNew n K Q)" by (rule ri_name_close_at_rep, fact close_at, fact rep_q, rule refl)
  let ?P = "RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) P)"
  have bb: "B = ri_config_class G H T c ?P" by (rule ri_fresh_challenge_rep, fact ch_at, fact cp, fact xx, fact df_c)
  obtain R where red_at: "ri_red k (ri_chart_env G H c) T ?P R" and rr: "ri_config_class G H T c R = ri_config_class G H T c (RIPNew n K Q)"
    using ri_fresh_challenge_completion_raw[OF cp raw_at df_c] by (elim exE conjE)
  have rep_b: "ri_config_rep G H T c ?P" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp, rule ri_red_source, fact red_at)
  show ?thesis unfolding bb by (rule ri_sem_tau_rep[THEN iffD2], fact rep_b, rule exI[where x=R], rule conjI, fact red_at, rule trans, fact zz, fact rr[symmetric])
qed

end
