theory RI_Causal_Complete_Tau
  imports RI_Causal_Private_Close
begin

section \<open>Causal Fresh Input Open\<close>

(* Source theory: RI_Causal_Fresh_Input_Open (v1.1.0). Original body follows. *)

text \<open>Do not close the receiving derivative before adding the sender's
  residual. Use public monotonicity followed by the known-input clause in
  the enlarged world. This preserves the actual fresh-receive graph.\<close>
lemma ri_causal_public_open_rep:
  assumes cp: "ri_config_rep G H T c P" and mf: "m \<notin> dom (ri_chart_env G H c)"
  shows "ri_config_rep (G(m := Some K)) H T c P"
    and "ri_public_extension G H T (G(m := Some K)) (ri_config_class G H T c P)
      (ri_config_class (G(m := Some K)) H T c P)"
proof -
  have nf: "m \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact mf)
  have ex_at: "ri_ctx_extends G (G(m := Some K))" by (rule ri_ctx_fresh_extend, fact nf)
  have fin: "finite (dom (G(m := Some K)))"
    by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have chart: "ri_chart_ok (G(m := Some K)) H c" by (rule ri_chart_public_single, rule ri_config_rep_chart, fact cp, fact mf)
  show "ri_config_rep (G(m := Some K)) H T c P"
    by (rule ri_config_public_rep, fact cp, fact ex_at, fact fin, fact chart)
  show "ri_public_extension G H T (G(m := Some K)) (ri_config_class G H T c P)
      (ri_config_class (G(m := Some K)) H T c P)"
    unfolding ri_public_extension_def
    by (rule conjI, fact ex_at, rule conjI, fact fin, rule exI[where x=c], rule exI[where x=P],
        rule conjI, fact cp, rule conjI, fact chart, rule conjI, rule refl, rule refl)
qed

lemma ri_causal_fresh_input_graph_open:
  assumes step: "ri_lts k G T P (RIANIn a n K) X"
    and mf: "m \<notin> dom G" and nm: "n \<noteq> m"
    and graph: "ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y"
  shows "ri_lts k (G(m := Some K)) T P (RIANIn a n K) X"
    and "ri_proc_subst ((G(m := Some K))(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y"
proof -
  let ?J = "G(m := Some K)"
  have nf: "n \<notin> dom G" by (fact ri_lts_label[OF step, unfolded ri_action_wf.simps, THEN conjunct2])
  show "ri_lts k ?J T P (RIANIn a n K) X"
    by (rule ri_lts_nin_weaken_one, fact step, fact mf, rule not_sym, fact nm)
  note fin = ri_proc_wf_finite[OF ri_lts_source[OF step]]
  have nb: "n \<notin> dom ?J" using nf nm unfolding ri_scope_dom_update by auto
  have pair_at: "ri_subst_pair (?J(n := Some K)) T ?J T (id(n := m)) RI_X"
    by (rule ri_name_completion_pair, rule ri_ctx_update_finite, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact nb, rule fun_upd_same)
  show "ri_proc_subst (?J(n := Some K)) T ?J T (id(n := m)) RI_X X Y"
    by (rule ri_proc_subst_context_extension, fact graph, fact pair_at,
      rule ri_ctx_extends_update_same, rule ri_ctx_fresh_extend, fact mf,
      simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_maps_agree_def)
qed

lemma ri_causal_open_input_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and mf: "m \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
  shows "\<exists>Q'. ri_config_rep (G(m := Some K)) H T c Q' \<and>
    R (G(m := Some K)) H T (ri_config_class (G(m := Some K)) H T c Y) (ri_config_class (G(m := Some K)) H T c Q') \<and>
    ri_red_star k ((ri_chart_env G H c)(m := Some K)) T (RIPPar (RIPNOut a m) Q) Q'"
proof -
  let ?J = "G(m := Some K)"
  let ?E = "ri_chart_env G H c"
  have env: "ri_chart_env ?J H c = ?E(m := Some K)" by (rule ri_chart_public_single_env, fact mf)
  have cpj: "ri_config_rep ?J H T c P" by (rule ri_causal_public_open_rep(1), fact cp, fact mf)
  have cqj: "ri_config_rep ?J H T c Q" by (rule ri_causal_public_open_rep(1), fact cq, fact mf)
  have mon: "ri_nwss_mon_at R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_nwss_obligations_parts(8), rule ri_nwss_parts(4), fact nw, fact rel)
  have px: "ri_public_extension G H T ?J (ri_config_class G H T c P) (ri_config_class ?J H T c P)"
    by (rule ri_causal_public_open_rep(2), fact cp, fact mf)
  have qx: "ri_public_extension G H T ?J (ri_config_class G H T c Q) (ri_config_class ?J H T c Q)"
    by (rule ri_causal_public_open_rep(2), fact cq, fact mf)
  have relj: "R ?J H T (ri_config_class ?J H T c P) (ri_config_class ?J H T c Q)"
    using mon[unfolded ri_nwss_mon_at_def] px qx by blast
  have stepj: "ri_lts k (ri_chart_env ?J H c) T P (RIANIn a n K) X"
    unfolding env by (rule ri_causal_fresh_input_graph_open(1), fact step, fact mf, fact nm, fact graph)
  have graphj: "ri_proc_subst ((ri_chart_env ?J H c)(n := Some K)) T (ri_chart_env ?J H c) T (id(n := m)) RI_X X Y"
    unfolding env by (rule ri_causal_fresh_input_graph_open(2), fact step, fact mf, fact nm, fact graph)
  have ga: "ri_chart_env ?J H c a = Some RINameKind"
    by (fact ri_lts_label[OF stepj, unfolded ri_action_wf.simps, THEN conjunct1])
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cpj] ga] obtain u where
    ua: "ri_realize_ref c u = a" and uk: "ri_ref_kind ?J H u = Some RINameKind" by (elim exE conjE)
  have um: "u \<in> ri_refs ?J H" unfolding ri_refs_declared using uk by simp
  have mk: "ri_ref_kind ?J H (RIPublic m) = Some K" by simp
  let ?A = "ri_config_class (?J(n := Some K)) H T c X"
  let ?C = "ri_name_res_class ?J H T K n ?A"
  let ?Y = "ri_config_class ?J H T c Y"
  note opened = ri_nin_raw_open_at[OF cpj stepj]
  have input: "ri_nin_res_step k ?J H T (ri_config_class ?J H T c P) u K ?C"
    by (rule ri_nin_res_step_rep[OF cpj um, THEN iffD2], rule exI[where x=n], rule exI[where x=X],
        rule conjI, fact stepj[folded ua], rule refl)
  have raw: "ri_known_receive_raw ?J H T n K (RIPublic m) c X Y"
    unfolding ri_known_receive_raw_def ri_realize_ref.simps by (fact graphj)
  have recv0: "ri_known_receive ?J H T n K (RIPublic m) ?A ?Y"
    by (rule ri_known_receiveI, fact opened(2), fact mk, fact opened(1), fact raw)
  have recv: "ri_known_receive_res ?J H T K (RIPublic m) ?C ?Y"
    unfolding ri_known_receive_res_def
    by (rule conjI, rule ri_name_res_carrier_intro, fact opened(2), rule ri_config_class_member, fact opened(1),
        rule exI[where x=n], rule exI[where x="?A"], rule conjI, fact opened(3), fact recv0)
  have field: "ri_nwss_nin_at k R ?J H T (ri_config_class ?J H T c P) (ri_config_class ?J H T c Q)"
    by (rule ri_nwss_obligations_parts(2), rule ri_nwss_parts(4), fact nw, fact relj)
  have ex: "\<exists>A B Z. ri_known_receive_res ?J H T K (RIPublic m) ?C A \<and>
    ri_known_challenge ?J H T u (RIPublic m) K (ri_config_class ?J H T c Q) B \<and>
    ri_sem_tau_star k ?J H T B Z \<and> R ?J H T A Z"
    using field input mk unfolding ri_nwss_nin_at_def by blast
  from ex obtain A B Z where recv1: "ri_known_receive_res ?J H T K (RIPublic m) ?C A"
    and ch: "ri_known_challenge ?J H T u (RIPublic m) K (ri_config_class ?J H T c Q) B"
    and run: "ri_sem_tau_star k ?J H T B Z" and related: "R ?J H T A Z" by (elim exE conjE)
  have ae: "A = ?Y" by (rule ri_known_receive_res_unique, fact recv1, fact recv)
  have be0: "B = ri_config_class ?J H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c (RIPublic m))) Q)"
    by (rule ri_known_challenge_rep, fact ch, fact cqj, rule refl)
  have be: "B = ri_config_class ?J H T c (RIPPar (RIPNOut a m) Q)"
    by (fact be0[unfolded ua ri_realize_ref.simps])
  have packet0: "ri_config_rep ?J H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c (RIPublic m))) Q)"
    by (rule ri_known_challenge_rep_wf, fact cqj, fact uk, fact mk)
  have cpacket: "ri_config_rep ?J H T c (RIPPar (RIPNOut a m) Q)"
    by (fact packet0[unfolded ua ri_realize_ref.simps])
  from ri_sem_tau_star_rep[OF cpacket, THEN iffD1, OF run[unfolded be]] obtain Q' where
    path: "ri_red_star k (ri_chart_env ?J H c) T (RIPPar (RIPNOut a m) Q) Q'"
    and ze: "Z = ri_config_class ?J H T c Q'" by (elim exE conjE)
  have cq': "ri_config_rep ?J H T c Q'" by (rule ri_cpar_star_rep, fact cpacket, fact path)
  show ?thesis by (rule exI[where x=Q'], rule conjI, fact cq', rule conjI, fact related[unfolded ae ze], fact path[unfolded env])
qed


section \<open>Causal Bound Replay\<close>

(* Source theory: RI_Causal_Bound_Replay (v1.1.0). Original body follows. *)

text \<open>Exposure before communication. The scope is hoisted around
  the receiver and the sender residual, not duplicated.\<close>
lemma ri_causal_bout_par_expose:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Causal Private Right Matching\<close>

(* Source theory: RI_Causal_Private_Right_Matching (v1.1.0). Original body follows. *)

lemma ri_cpar_actual_private_input_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and mf: "m \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T F (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_causal R G H T (ri_config_class G H T c V) Z"
proof -
  let ?J = "G(m := Some K)"
  let ?E = "ri_chart_env G H c"
  let ?D = "?E(m := Some K)"
  let ?Out = "RIPNOut a m :: 'd ri_proc"
  have nf: "m \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cq, fact mf)
  have env: "ri_chart_env ?J H c = ?D" by (rule ri_chart_public_single_env, fact mf)
  have cqj: "ri_config_rep ?J H T c Q" by (rule ri_causal_public_open_rep(1), fact cq, fact mf)
  have cs: "ri_config_rep ?J H T c S"
    by (rule ri_causal_rep_from_wf, fact cqj, unfold env,
      fact ri_lts_subject[OF bout, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have cy: "ri_config_rep ?J H T c Y"
    by (rule ri_causal_rep_from_wf, fact cqj, unfold env, rule ri_proc_subst_target, fact graph)
  from ri_causal_open_input_match[OF nw cp cq rel mf nm step graph] obtain Q' where
    cq': "ri_config_rep ?J H T c Q'"
    and related: "R ?J H T (ri_config_class ?J H T c Y) (ri_config_class ?J H T c Q')"
    and path: "ri_red_star k ?D T (RIPPar ?Out Q) Q'" by (elim exE conjE)
  have inner_run: "ri_red_star k ?D T (RIPPar S (RIPPar ?Out Q)) (RIPPar S Q')"
    by (rule ri_cpar_red_star_right, fact ri_config_rep_proc[OF cs, unfolded env], fact path)
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cq]]
  have outer_run: "ri_red_star k ?E T (RIPNew m K (RIPPar S (RIPPar ?Out Q))) (RIPNew m K (RIPPar S Q'))"
    by (rule ri_seal_red_star_new, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf, fact inner_run)
  have expose: "ri_sc ?E T (RIPPar F Q) (RIPNew m K (RIPPar S (RIPPar ?Out Q)))"
    by (rule ri_causal_bout_par_expose, fact bout, rule ri_config_rep_proc, fact cq)
  have src: "ri_config_rep G H T c (RIPNew m K (RIPPar S (RIPPar ?Out Q)))"
    by (rule ri_causal_rep_from_wf, fact cq, rule ri_sc_target, fact expose)
  have eq: "ri_config_class G H T c (RIPPar F Q) = ri_config_class G H T c (RIPNew m K (RIPPar S (RIPPar ?Out Q)))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cq, fact expose)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPNew m K (RIPPar S Q')))"
    unfolding eq by (rule ri_sem_tau_star_raw_reverse, fact src, fact outer_run)
  have causal_at: "ri_causal R ?J H T (ri_config_class ?J H T c Y) (ri_config_class ?J H T c Q')"
    by (rule ri_causal_base_nwss, fact nw, fact related)
  have closed: "ri_causal R G H T (ri_config_class G H T c (RIPNew m K (RIPPar S Y)))
      (ri_config_class G H T c (RIPNew m K (RIPPar S Q')))"
    by (rule ri_causal_common_par_close, fact nf, fact cy, fact cq', fact cs, fact causal_at)
  have end_eq: "ri_config_class G H T c (RIPNew m K (RIPPar S Y)) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_name_close_rep_wf, fact nf, rule ri_cpar_rep, fact cs, fact cy, fact terminal)
  have final_rel: "ri_causal R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPNew m K (RIPPar S Q')))"
    by (fact closed[unfolded end_eq])
  show ?thesis by (rule exI, rule conjI, fact run, fact final_rel)
qed

theorem ri_cpar_record_private_ncom_right_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and mf: "m \<notin> dom (ri_chart_env G H c)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_causal R G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_private_ncom_raw[OF red leaf sender receiver mf] obtain S X Y where
    ga: "ri_chart_env G H c a = Some RINameKind" and nf: "n \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T F (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V" by (elim exE conjE)
  show ?thesis by (rule ri_cpar_actual_private_input_match, fact nw, fact cf, fact cp, fact cq, fact rel,
    fact mf, fact nm, fact bout, fact step, fact graph, fact terminal)
qed


section \<open>Causal Private Left Matching\<close>

(* Source theory: RI_Causal_Private_Left_Matching (v1.1.0). Original body follows. *)

text \<open>Use the bound-output field at a common fresh handle. Replay
  the actual opened suffix only AFTER placing the receiver under the same
  scope and performing the actual name-input substitution.\<close>
lemma ri_cpar_actual_private_output_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and mf: "m \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T P (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_causal R G H T (ri_config_class G H T c V) Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?D = "?E(m := Some K)"
  let ?Out = "RIPNOut a m :: 'd ri_proc"
  have ga: "?E a = Some RINameKind" by (fact ri_lts_label[OF bout, unfolded ri_action_wf.simps, THEN conjunct1])
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cp] ga] obtain u where
    ua: "ri_realize_ref c u = a" and uk: "ri_ref_kind G H u = Some RINameKind" by (elim exE conjE)
  have um: "u \<in> ri_refs G H" unfolding ri_refs_declared using uk by simp
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
  obtain h :: ri_handle where ah: "atom h \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
  have hf: "h \<notin> dom H" using ah by auto
  let ?H = "H(h := Some K)"
  let ?c = "c(h := m)"
  let ?S = "ri_config_class G ?H T ?c S"
  let ?C = "ri_handle_res_class G H T K h ?S"
  have cs: "ri_config_rep G ?H T ?c S" by (rule ri_bout_endpoint, fact cp, fact hf, fact bout)
  have vis: "ri_bout_class_step k G H T (ri_config_class G H T c P) u K h ?S"
    by (rule ri_bout_class_step_rep[OF cp um hf, THEN iffD2], rule exI[where x=m], rule exI[where x=S],
      rule conjI, fact bout[folded ua], rule refl)
  have strong_at: "ri_bout_res_step k G H T (ri_config_class G H T c P) u K ?C"
    unfolding ri_bout_res_step_def by (rule exI[where x=h], rule exI[where x="?S"], rule conjI, fact vis, rule refl)
  have carrier: "?C \<in> ri_handle_res_carrier G H T K"
    by (rule ri_handle_res_carrier_intro, fact hf, rule ri_config_class_member, fact cs)
  have open_at: "ri_handle_res_open G H T K ?C h ?S"
    unfolding ri_handle_res_open_rep by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, fact cs)
  from ri_nwss_bout_match[OF nw rel strong_at hf] obtain D A Z where
    weak_at: "ri_weak_bout_res k G H T (ri_config_class G H T c Q) u K D"
    and oa: "ri_handle_res_open G H T K ?C h A"
    and oz: "ri_handle_res_open G H T K D h Z" and related: "R G ?H T A Z" by (elim exE conjE)
  have uniq: "\<exists>!U. ri_handle_res_open G H T K ?C h U" by (rule ri_handle_res_open_total_unique, fact carrier, fact hf)
  have ae: "A = ?S" using uniq oa open_at by blast
  have weak_open: "ri_weak_bout_at k G H T (ri_config_class G H T c Q) u K h Z"
    by (rule ri_weak_bout_res_open_iff[THEN iffD1], rule ri_weak_bout_res_target, fact weak_at, fact oz, fact weak_at)
  from ri_causal_weak_bout_fixed[OF cq um hf mf weak_open] obtain M N Q' where
    pre: "ri_red_star k ?E T Q M" and visible: "ri_lts k ?E T M (RIABOut (ri_realize_ref c u) m K) N"
    and tail_at: "ri_red_star k ?D T N Q'" and cq': "ri_config_rep G ?H T ?c Q'"
    and ze: "Z = ri_config_class G ?H T ?c Q'" by (elim exE conjE)
  have cm: "ri_config_rep G H T c M" by (rule ri_cpar_star_rep, fact cq, fact pre)
  have bout_m: "ri_lts k ?E T M (RIABOut a m K) N" by (fact visible[unfolded ua])
  have cn: "ri_config_rep G ?H T ?c N" by (rule ri_bout_endpoint, fact cm, fact hf, fact bout_m)
  have env: "ri_chart_env G ?H ?c = ?D" by (rule ri_chart_handle_single_env, rule ri_config_rep_chart, fact cp, fact hf, fact mf)
  have cy: "ri_config_rep G ?H T ?c Y"
    by (rule ri_causal_rep_from_wf, fact cs, unfold env, rule ri_proc_subst_target, fact graph)
  have raw_in: "ri_lts k ?D T F (RIANIn a n K) X"
    by (rule ri_causal_fresh_input_graph_open(1), fact step, fact mf, fact nm, fact graph)
  have raw_graph: "ri_proc_subst (?D(n := Some K)) T ?D T (id(n := m)) RI_X X Y"
    by (rule ri_causal_fresh_input_graph_open(2), fact step, fact mf, fact nm, fact graph)
  have comm_at: "ri_red k ?D T (RIPPar ?Out F) Y"
    by (rule ri_lts_nin_full_red, fact raw_in, rule fun_upd_same, fact raw_graph)
  have edge: "ri_red k ?D T (RIPPar N (RIPPar ?Out F)) (RIPPar N Y)"
    by (rule ri_red.ActRight, fact ri_config_rep_proc[OF cn, unfolded env], fact comm_at)
  have suffix: "ri_red_star k ?D T (RIPPar N Y) (RIPPar Q' Y)"
    by (rule ri_cpar_red_star_left, fact ri_config_rep_proc[OF cy, unfolded env], fact tail_at)
  have one_at: "ri_red_star k ?D T (RIPPar N (RIPPar ?Out F)) (RIPPar N Y)"
    by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, fact edge)
  have inside: "ri_red_star k ?D T (RIPPar N (RIPPar ?Out F)) (RIPPar Q' Y)"
    by (rule rtranclp_trans, fact one_at, fact suffix)
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cf]]
  have outside: "ri_red_star k ?E T (RIPNew m K (RIPPar N (RIPPar ?Out F))) (RIPNew m K (RIPPar Q' Y))"
    by (rule ri_seal_red_star_new, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf, fact inside)
  have exposure: "ri_sc ?E T (RIPPar F M) (RIPNew m K (RIPPar N (RIPPar ?Out F)))"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cf, rule ri_config_rep_proc, fact cm,
        rule ri_causal_bout_par_expose, fact bout_m, rule ri_config_rep_proc, fact cf)
  have src: "ri_config_rep G H T c (RIPNew m K (RIPPar N (RIPPar ?Out F)))"
    by (rule ri_causal_rep_from_wf, fact cf, rule ri_sc_target, fact exposure)
  have eq: "ri_config_class G H T c (RIPPar F M) = ri_config_class G H T c (RIPNew m K (RIPPar N (RIPPar ?Out F)))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cm, fact exposure)
  have pre_run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F M))"
    by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact cf, fact cq,
        rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cf, fact pre)
  have middle_run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F M))
      (ri_config_class G H T c (RIPNew m K (RIPPar Q' Y)))"
    unfolding eq by (rule ri_sem_tau_star_raw_reverse, fact src, fact outside)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPNew m K (RIPPar Q' Y)))"
    by (rule ri_sem_tau_star_trans, fact pre_run, fact middle_run)
  have child: "ri_causal R G ?H T ?S (ri_config_class G ?H T ?c Q')"
    by (rule ri_causal_base_nwss, fact nw, fact related[unfolded ae ze])
  have par_at: "ri_causal R G ?H T (ri_config_class G ?H T ?c (RIPPar Y S)) (ri_config_class G ?H T ?c (RIPPar Y Q'))"
    by (rule ri_causal.CPar, fact child, fact cs, fact cq', fact cy)
  have hm: "?c h = m" by (rule fun_upd_same)
  have sx: "ri_handle_seal G H T h K (ri_config_class G ?H T ?c (RIPPar Y S)) (ri_config_class G H T ?c (RIPNew m K (RIPPar Y S)))"
    using ri_handle_sealI[OF hf ri_cpar_rep[OF cy cs]] unfolding hm by assumption
  have sy: "ri_handle_seal G H T h K (ri_config_class G ?H T ?c (RIPPar Y Q')) (ri_config_class G H T ?c (RIPNew m K (RIPPar Y Q')))"
    using ri_handle_sealI[OF hf ri_cpar_rep[OF cy cq']] unfolding hm by assumption
  have closed: "ri_causal R G H T (ri_config_class G H T ?c (RIPNew m K (RIPPar Y S))) (ri_config_class G H T ?c (RIPNew m K (RIPPar Y Q')))"
    by (rule ri_causal.CSeal, fact par_at, fact sx, fact sy)
  have chart_points: "\<forall>g\<in>dom H. (0::perm) \<bullet> (?c g) = c g"
  proof (rule ballI)
    fix g assume gd: "g \<in> dom H"
    have gh: "g \<noteq> h" using gd hf by auto
    show "(0::perm) \<bullet> (?c g) = c g" using gh by (simp add: permute_zero)
  qed
  have same_chart: "ri_chart_refresh G H T ?c c 0"
    unfolding ri_chart_refresh_def
    by (rule conjI, rule ri_base_fixes_zero, rule conjI, fact chart_points, rule ri_name_only_zero)
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cf)
  have cs_closed: "ri_config_rep G H T ?c (RIPNew m K (RIPPar Y S))"
    using ri_config_seal_rep[OF ri_cpar_rep[OF cy cs] hf] unfolding hm by assumption
  have cq_closed: "ri_config_rep G H T ?c (RIPNew m K (RIPPar Y Q'))"
    using ri_config_seal_rep[OF ri_cpar_rep[OF cy cq'] hf] unfolding hm by assumption
  have os: "ri_config_orbit G H T ?c (RIPNew m K (RIPPar Y S)) c (0 \<bullet> RIPNew m K (RIPPar Y S))"
    by (rule ri_config_refresh_rep, fact cs_closed, fact chart, fact same_chart)
  have oq: "ri_config_orbit G H T ?c (RIPNew m K (RIPPar Y Q')) c (0 \<bullet> RIPNew m K (RIPPar Y Q'))"
    by (rule ri_config_refresh_rep, fact cq_closed, fact chart, fact same_chart)
  have os0: "ri_config_orbit G H T ?c (RIPNew m K (RIPPar Y S)) c (RIPNew m K (RIPPar Y S))"
    by (fact os[unfolded permute_zero])
  have oq0: "ri_config_orbit G H T ?c (RIPNew m K (RIPPar Y Q')) c (RIPNew m K (RIPPar Y Q'))"
    by (fact oq[unfolded permute_zero])
  have eqs: "ri_config_class G H T ?c (RIPNew m K (RIPPar Y S)) = ri_config_class G H T c (RIPNew m K (RIPPar Y S))"
    by (rule ri_config_class_eq[THEN iffD2], fact cs_closed, rule ri_config_orbit_rep(2), fact os0, fact os0)
  have eqq: "ri_config_class G H T ?c (RIPNew m K (RIPPar Y Q')) = ri_config_class G H T c (RIPNew m K (RIPPar Y Q'))"
    by (rule ri_config_class_eq[THEN iffD2], fact cq_closed, rule ri_config_orbit_rep(2), fact oq0, fact oq0)
  have scs: "ri_sc ?E T (RIPNew m K (RIPPar Y S)) V"
    by (rule ri_sc.SCTrans, rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf,
      rule ri_sc_par_comm_wf, fact ri_config_rep_proc[OF cy, unfolded env], fact ri_config_rep_proc[OF cs, unfolded env], fact terminal)
  have scq: "ri_sc ?E T (RIPNew m K (RIPPar Y Q')) (RIPNew m K (RIPPar Q' Y))"
    by (rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf,
      rule ri_sc_par_comm_wf, fact ri_config_rep_proc[OF cy, unfolded env], fact ri_config_rep_proc[OF cq', unfolded env])
  have cps: "ri_config_rep G H T c (RIPNew m K (RIPPar Y S))" by (rule ri_causal_rep_from_wf, fact cf, rule ri_sc_source, fact scs)
  have cpq: "ri_config_rep G H T c (RIPNew m K (RIPPar Y Q'))" by (rule ri_causal_rep_from_wf, fact cf, rule ri_sc_source, fact scq)
  have es: "ri_config_class G H T c (RIPNew m K (RIPPar Y S)) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, fact cps, fact scs)
  have eq_end: "ri_config_class G H T c (RIPNew m K (RIPPar Y Q')) = ri_config_class G H T c (RIPNew m K (RIPPar Q' Y))"
    by (rule ri_cpar_sc_class, fact cpq, fact scq)
  have final_rel: "ri_causal R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPNew m K (RIPPar Q' Y)))"
    by (fact closed[unfolded eqs eqq es eq_end])
  show ?thesis by (rule exI, rule conjI, fact run, fact final_rel)
qed

theorem ri_cpar_record_private_ncom_left_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
    and mf: "m \<notin> dom (ri_chart_env G H c)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_causal R G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_private_ncom_raw_swapped[OF red leaf sender receiver mf] obtain S X Y where
    ga: "ri_chart_env G H c a = Some RINameKind" and nf: "n \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T P (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V" by (elim exE conjE)
  show ?thesis by (rule ri_cpar_actual_private_output_match, fact nw, fact cf, fact cp, fact cq, fact rel,
    fact mf, fact nm, fact bout, fact step, fact graph, fact terminal)
qed


section \<open>Causal Complete Tau\<close>

(* Source theory: RI_Causal_Complete_Tau (v1.1.0). Original body follows. *)

lemma ri_cpar_base_image_causal:
  assumes nw: "ri_nwss k R" and image_at: "ri_cpar_image R G H T X Y"
  shows "ri_causal R G H T X Y"
proof -
  from image_at obtain c F P Q where cf: "ri_config_rep G H T c F"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)"
    and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  have child: "ri_causal R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_causal_base_nwss, fact nw, fact rel)
  show ?thesis unfolding x y by (rule ri_causal.CPar, fact child, fact cp, fact cq, fact cf)
qed

text \<open>All actual Tau cases of one common-parallel constructor with
  an NWSS child. The conclusion is the causal family, NOT the single
  common-parallel image: a private communication may share a new owner.
  This is not yet a structural induction on arbitrary causal children.\<close>
theorem ri_cpar_nwss_tau_causal:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F P)) X"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and> ri_causal R G H T X Z"
proof -
  from ri_cpar_nwss_tau_or_private_crossing_record[OF nw cf cp cq rel attack] show ?thesis
  proof (rule disjE)
    assume matched: "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and> ri_cpar_image R G H T X Z"
    from matched obtain Z where run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z"
      and image_at: "ri_cpar_image R G H T X Z" by (elim exE conjE)
    have end_rel: "ri_causal R G H T X Z" by (rule ri_cpar_base_image_causal, fact nw, fact image_at)
    show ?thesis by (rule exI[where x=Z], rule conjI, fact run, fact end_rel)
  next
    assume private_at: "\<exists>V r J U L W a m n K A B i j.
      X = ri_config_class G H T c V \<and>
      ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r \<and>
      ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B) \<and>
      m \<notin> dom (ri_chart_env G H c) \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j))"
    from private_at obtain V r J U L W a m n K A B i j where
      eq: "X = ri_config_class G H T c V"
      and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
      and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
      and mf: "m \<notin> dom (ri_chart_env G H c)"
      and sides: "(ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)" by (elim exE conjE)
    from sides have result_at: "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
      ri_causal R G H T (ri_config_class G H T c V) Z"
    proof (rule disjE)
      assume lr: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
      show ?thesis by (rule ri_cpar_record_private_ncom_right_match, fact nw, fact cf, fact cp, fact cq, fact rel,
        fact red, fact leaf, fact lr[THEN conjunct1], fact lr[THEN conjunct2], fact mf)
    next
      assume rl: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
      show ?thesis by (rule ri_cpar_record_private_ncom_left_match, fact nw, fact cf, fact cp, fact cq, fact rel,
        fact red, fact leaf, fact rl[THEN conjunct1], fact rl[THEN conjunct2], fact mf)
    qed
    show ?thesis unfolding eq by (fact result_at)
  qed
qed

lemma ri_cpar_nwss_tau_field_causal:
  assumes nw: "ri_nwss k R" and image_at: "ri_cpar_image R G H T X Y"
  shows "ri_nwss_tau_at k (ri_causal R) G H T X Y"
proof -
  from image_at obtain c F P Q where cf: "ri_config_rep G H T c F"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)"
    and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  show ?thesis unfolding x y ri_nwss_tau_at_def
  proof (intro allI impI)
    fix A assume attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F P)) A"
    show "\<exists>B. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) B \<and> ri_causal R G H T A B"
      by (rule ri_cpar_nwss_tau_causal, fact nw, fact cf, fact cp, fact cq, fact rel, fact attack)
  qed
qed

end
