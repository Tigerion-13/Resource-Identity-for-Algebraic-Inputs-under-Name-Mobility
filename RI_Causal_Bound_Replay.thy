theory RI_Causal_Bound_Replay
  imports RI_Causal_Fresh_Input_Open
begin

text \<open>Exposure before communication. The scope is hoisted around
  the receiver and the sender residual, not duplicated.\<close>
lemma ri_causal_bout_par_expose:
  fixes G :: "'d::fs ri_nctx"
  assumes bout: "ri_lts k G T F (RIABOut a m K) S" and qw: "ri_proc_wf G T Q"
  shows "ri_sc G T (RIPPar F Q) (RIPNew m K (RIPPar S (RIPPar (RIPNOut a m) Q)))"
proof -
  let ?J = "G(m := Some K)"
  let ?Out = "RIPNOut a m :: 'd ri_proc"
  have mf: "m \<notin> dom G" by (fact ri_lts_label[OF bout, unfolded ri_action_wf.simps, THEN conjunct2])
  have exp_at: "ri_sc G T F (RIPNew m K (RIPPar ?Out S))" by (rule ri_lts_bout_exposure, fact bout)
  have body: "ri_proc_wf ?J T (RIPPar ?Out S)" by (rule ri_bout_exposure_body_wf, fact bout)
  note parts = ri_completion_wf_par_components[OF body]
  have qj: "ri_proc_wf ?J T Q" by (rule ri_owner_weaken_one, fact qw, fact mf)
  have pre: "ri_sc G T (RIPPar F Q) (RIPPar (RIPNew m K (RIPPar ?Out S)) Q)"
    by (rule ri_sc_par_left, fact exp_at, fact qw)
  have hoist: "ri_sc G T (RIPPar (RIPNew m K (RIPPar ?Out S)) Q) (RIPNew m K (RIPPar (RIPPar ?Out S) Q))"
    by (rule ri_owner_hoist_left, fact mf, fact body, fact qw)
  have assoc: "ri_sc ?J T (RIPPar (RIPPar ?Out S) Q) (RIPPar ?Out (RIPPar S Q))"
    by (rule ri_sc_par_assoc_wf, fact parts[THEN conjunct1], fact parts[THEN conjunct2], fact qj)
  have swap: "ri_sc ?J T (RIPPar ?Out (RIPPar S Q)) (RIPPar S (RIPPar ?Out Q))"
    by (rule ri_sc_par_swap_heads, fact parts[THEN conjunct1], fact parts[THEN conjunct2], fact qj)
  note fin = ri_proc_wf_finite[OF qw]
  have close_at: "ri_sc G T (RIPNew m K (RIPPar (RIPPar ?Out S) Q)) (RIPNew m K (RIPPar S (RIPPar ?Out Q)))"
    by (rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf, rule ri_sc.SCTrans, fact assoc, fact swap)
  show ?thesis by (rule ri_sc.SCTrans, fact pre, rule ri_sc.SCTrans, fact hoist, fact close_at)
qed

text \<open>A weak bound output can be realized at the prescribed concrete
  payload of the attack. Only the fresh opening and its entire suffix are
  moved. The closed pre-path stays literally the same.\<close>
lemma ri_causal_weak_bout_fixed:
  fixes G :: "'d::fs ri_nctx"
  assumes cq: "ri_config_rep G H T c Q" and um: "u \<in> ri_refs G H"
    and hf: "h \<notin> dom H" and mf: "m \<notin> dom (ri_chart_env G H c)"
    and weak_at: "ri_weak_bout_at k G H T (ri_config_class G H T c Q) u K h Z"
  shows "\<exists>A B Q'. ri_red_star k (ri_chart_env G H c) T Q A \<and>
    ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B \<and>
    ri_red_star k ((ri_chart_env G H c)(m := Some K)) T B Q' \<and>
    ri_config_rep G (H(h := Some K)) T (c(h := m)) Q' \<and>
    Z = ri_config_class G (H(h := Some K)) T (c(h := m)) Q'"
proof -
  let ?E = "ri_chart_env G H c"
  let ?a = "ri_realize_ref c u"
  from ri_weak_bout_at_rep[OF cq um hf, THEN iffD1, OF weak_at] obtain A b B W where
    pre: "ri_red_star k ?E T Q A" and vis: "ri_lts k ?E T A (RIABOut ?a b K) B"
    and post: "ri_red_star k (ri_chart_env G (H(h := Some K)) (c(h := b))) T B W"
    and eq: "Z = ri_config_class G (H(h := Some K)) T (c(h := b)) W" by (elim exE conjE)
  have ca: "ri_config_rep G H T c A" by (rule ri_cpar_star_rep, fact cq, fact pre)
  have bf: "b \<notin> dom ?E" by (fact ri_lts_label[OF vis, unfolded ri_action_wf.simps, THEN conjunct2])
  have ok: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cq)
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cq]]
  let ?p = "(atom b \<rightleftharpoons> atom m)"
  note fixed_at = ri_name_swap_outer[OF fin[THEN conjunct1] fin[THEN conjunct2] bf mf]
  have pb: "?p \<bullet> b = m" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have pa: "?p \<bullet> ?a = ?a"
  proof -
    have ga: "?E ?a = Some RINameKind" by (fact ri_lts_label[OF vis, unfolded ri_action_wf.simps, THEN conjunct1])
    have ad: "?a \<in> dom ?E" by (rule domI, fact ga)
    have ab: "?a \<noteq> b" and am: "?a \<noteq> m" using ad bf mf by auto+
    show ?thesis by (rule ri_public_name_swap_fixed, fact ab, fact am)
  qed
  have af: "?p \<bullet> A = A" by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact ca, fact bf, fact mf)
  have visible: "ri_lts k ?E T A (RIABOut ?a m K) (?p \<bullet> B)"
    by (fact ri_lts_move_forward[OF vis, where p="?p", unfolded fixed_at af ri_action_move.simps pa pb])
  have env_b: "ri_chart_env G (H(h := Some K)) (c(h := b)) = ?E(b := Some K)"
    by (rule ri_chart_handle_single_env, fact ok, fact hf, fact bf)
  have env_p: "?p \<bullet> (?E(b := Some K)) = ?E(m := Some K)"
    by (simp only: ri_ctx_update_perm fixed_at(1) pb)
  have moved: "ri_red_star k (?E(m := Some K)) T (?p \<bullet> B) (?p \<bullet> W)"
    by (fact ri_red_star_perm_forward[OF post, where p="?p", unfolded env_b env_p fixed_at(2)])
  have cb: "ri_config_rep G (H(h := Some K)) T (c(h := b)) B" by (rule ri_bout_endpoint, fact ca, fact hf, fact vis)
  have cw: "ri_config_rep G (H(h := Some K)) T (c(h := b)) W" by (rule ri_cpar_star_rep, fact cb, fact post)
  have base: "ri_base_fixes ?p G T"
    by (rule ri_chart_swap_fixes, rule ri_chart_fresh_decl(1), fact ok, fact bf, rule ri_chart_fresh_decl(1), fact ok, fact mf)
  have chart_fixed: "\<forall>g\<in>dom H. ?p \<bullet> c g = c g"
  proof (rule ballI)
    fix g assume gd: "g \<in> dom H"
    have im: "c g \<in> c ` dom H" by (rule imageI, fact gd)
    have gb: "c g \<noteq> b" and gm: "c g \<noteq> m" using im ri_chart_fresh_decl(2)[OF ok bf] ri_chart_fresh_decl(2)[OF ok mf] by auto+
    show "?p \<bullet> c g = c g" by (rule ri_public_name_swap_fixed, fact gb, fact gm)
  qed
  have refresh: "ri_chart_refresh G H T c c ?p" unfolding ri_chart_refresh_def
    by (rule conjI, fact base, rule conjI, fact chart_fixed, rule ri_name_only_swap)
  have refresh_big: "ri_chart_refresh G (H(h := Some K)) T (c(h := b)) (c(h := m)) ?p"
    by (fact ri_chart_refresh_handle_single[OF refresh, where h=h and K=K and m=b, unfolded pb])
  have target_chart: "ri_chart_ok G (H(h := Some K)) (c(h := m))"
    by (rule ri_chart_handle_single, fact ok, fact hf, fact mf)
  have orb: "ri_config_orbit G (H(h := Some K)) T (c(h := b)) W (c(h := m)) (?p \<bullet> W)"
    by (rule ri_config_refresh_rep, fact cw, fact target_chart, fact refresh_big)
  have cw': "ri_config_rep G (H(h := Some K)) T (c(h := m)) (?p \<bullet> W)" by (rule ri_config_orbit_rep(2), fact orb)
  have same: "ri_config_class G (H(h := Some K)) T (c(h := b)) W = ri_config_class G (H(h := Some K)) T (c(h := m)) (?p \<bullet> W)"
    by (rule ri_config_class_eq[THEN iffD2], fact cw, fact cw', fact orb)
  have ze: "Z = ri_config_class G (H(h := Some K)) T (c(h := m)) (?p \<bullet> W)" by (rule trans, fact eq, fact same)
  show ?thesis by (rule exI[where x=A], rule exI[where x="?p \<bullet> B"], rule exI[where x="?p \<bullet> W"],
    rule conjI, fact pre, rule conjI, fact visible, rule conjI, fact moved, rule conjI, fact cw', fact ze)
qed

end
