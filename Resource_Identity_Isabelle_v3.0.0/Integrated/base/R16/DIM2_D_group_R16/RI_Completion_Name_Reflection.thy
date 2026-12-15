theory RI_Completion_Name_Reflection
  imports RI_Completion_Value_Field
    RI_Discharge_Beta_Admin
    RI_Causal_Closure_Complete
begin

section \<open>Name Observer\<close>

(* Source theory: RI_RC_B_Name_Observer (v1.1.0). Original body follows. *)

text \<open>The optional terminal output distinguishes free and bound tests.
The receive graph is typed between different environments. In particular
neither the input binder nor the lock binder is assumed distinct from an
as yet unknown private payload. The target lock binder is chosen fresh.
\<close>
fun ri_rc_b_name_tail :: "ri_name option \<Rightarrow> ri_name \<Rightarrow> 'd::fs ri_proc" where
  "ri_rc_b_name_tail None m = RIPZero"
| "ri_rc_b_name_tail (Some s) m = RIPNOut s m"

definition ri_rc_b_name_observer where
  "ri_rc_b_name_observer a x K g l b opt =
    RIPNIn a x K (RIPNGuard g (RIPNIn l b RINameKind (ri_rc_b_name_tail opt x)))"

lemma ri_rc_b_name_receive_pair:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and fj: "finite (dom J)" and ft: "finite (dom T)"
    and ext: "ri_ctx_extends G J" and xf: "x \<notin> dom G" and dm: "J m = Some K"
  shows "ri_subst_pair (G(x := Some K)) T J T (id(x := m)) RI_X"
proof -
  have at: "\<forall>a L. (G(x := Some K)) a = Some L \<longrightarrow> J ((id(x := m)) a) = Some L"
  proof (intro allI impI)
    fix a L assume decl: "(G(x := Some K)) a = Some L"
    show "J ((id(x := m)) a) = Some L"
    proof (cases "a = x")
      case True then show ?thesis using decl dm by simp
    next
      case False
      have old: "G a = Some L" using False decl by simp
      have big: "J a = Some L" by (rule ri_ctx_extends_at[OF ext old])
      show ?thesis using False big by simp
    qed
  qed
  have source_fin: "finite (dom (G(x := Some K)))" by (rule ri_ctx_update_finite, fact fg)
  show ?thesis unfolding ri_subst_pair_def ri_typed_map_def
    by (intro conjI, fact source_fin, fact fj, fact at, rule ri_typed_vsubst_id, fact ft)
qed

lemma ri_rc_b_name_observer_wf:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and subj: "G a = Some RINameKind" and lock: "G l = Some RINameKind"
    and guard: "ri_ncond_wf (G(x := Some K)) g"
    and trigger: "\<forall>s. opt = Some s \<longrightarrow> G s = Some RINameKind"
  shows "ri_proc_wf G T (ri_rc_b_name_observer a x K g l b opt)"
proof -
  let ?I = "G(x := Some K)"
  let ?J = "?I(b := Some RINameKind)"
  have fi: "finite (dom ?I)" by (rule ri_ctx_update_finite, fact fg)
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact fi)
  have bi: "b \<notin> dom ?I" using bf bx by (simp add: ri_scope_dom_update)
  have lx: "l \<noteq> x" using lock xf by auto
  have il: "?I l = Some RINameKind" using lock lx by simp
  have tw: "ri_proc_wf ?J T (ri_rc_b_name_tail opt x)"
  proof (cases opt)
    case None show ?thesis unfolding None ri_rc_b_name_tail.simps by (rule ri_proc_wf.WFZero, fact fj, fact ft)
  next
    case (Some s)
    have sd: "G s = Some RINameKind" using trigger Some by blast
    have sx: "s \<noteq> x" and sb: "s \<noteq> b" using sd xf bf by auto+
    have sj: "?J s = Some RINameKind" using sd sx sb by simp
    have xj: "?J x = Some K" using bx by simp
    show ?thesis unfolding Some ri_rc_b_name_tail.simps by (rule ri_proc_wf.WFNOut, fact fj, fact ft, fact sj, fact xj)
  qed
  have gw: "ri_proc_wf ?I T (RIPNIn l b RINameKind (ri_rc_b_name_tail opt x))"
    by (rule ri_proc_wf.WFNIn, fact fi, fact ft, fact il, fact bi, fact tw)
  show ?thesis unfolding ri_rc_b_name_observer_def
    by (rule ri_proc_wf.WFNIn, fact fg, fact ft, fact subj, fact xf, rule ri_proc_wf.WFNGuard, fact fi, fact ft, fact guard, fact gw)
qed

lemma ri_rc_b_name_guard_graph:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and fj: "finite (dom J)" and ft: "finite (dom T)"
    and ext: "ri_ctx_extends G J" and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and dm: "J m = Some K" and lock: "G l = Some RINameKind" and zf: "z \<notin> dom J"
    and guard: "ri_ncond_wf (G(x := Some K)) g"
    and trigger: "\<forall>s. opt = Some s \<longrightarrow> G s = Some RINameKind"
  shows "ri_proc_subst (G(x := Some K)) T J T (id(x := m)) RI_X
    (RIPNGuard g (RIPNIn l b RINameKind (ri_rc_b_name_tail opt x)))
    (RIPNGuard (ri_ncond_rename (id(x := m)) g) (RIPNIn l z RINameKind (ri_rc_b_name_tail opt m)))"
proof -
  let ?I = "G(x := Some K)"
  let ?Sub = "id(x := m)"
  let ?B = "(?I(b := Some RINameKind))"
  let ?D = "J(z := Some RINameKind)"
  let ?Lift = "?Sub(b := z)"
  have pair: "ri_subst_pair ?I T J T ?Sub RI_X" by (rule ri_rc_b_name_receive_pair[OF fg fj ft ext xf dm])
  have bi: "b \<notin> dom ?I" using bf bx by (simp add: ri_scope_dom_update)
  have lift: "ri_subst_pair ?B T ?D T ?Lift RI_X" by (rule ri_subst_pair_name_lift[OF pair bi zf])
  have lx: "l \<noteq> x" using lock xf by auto
  have il: "?I l = Some RINameKind" using lock lx by simp
  have tail_graph: "ri_proc_subst ?B T ?D T ?Lift RI_X (ri_rc_b_name_tail opt x) (ri_rc_b_name_tail opt m)"
  proof (cases opt)
    case None show ?thesis unfolding None ri_rc_b_name_tail.simps by (rule ri_proc_subst.PSZero, fact lift)
  next
    case (Some s)
    have sd: "G s = Some RINameKind" using trigger Some by blast
    have sx: "s \<noteq> x" and sb: "s \<noteq> b" using sd xf bf by auto+
    have si: "?B s = Some RINameKind" using sd sx sb by simp
    have xi: "?B x = Some K" using bx by simp
    have ms: "?Lift s = s" using sx sb by simp
    have mx: "?Lift x = m" using bx by simp
    have graph_at: "ri_proc_subst ?B T ?D T ?Lift RI_X (RIPNOut s x) (RIPNOut (?Lift s) (?Lift x))"
      by (rule ri_proc_subst.PSNOut, fact lift, fact si, fact xi)
    show ?thesis unfolding Some ri_rc_b_name_tail.simps by (fact graph_at[unfolded ms mx])
  qed
  have gate_graph: "ri_proc_subst ?I T J T ?Sub RI_X
    (RIPNIn l b RINameKind (ri_rc_b_name_tail opt x))
    (RIPNIn (?Sub l) z RINameKind (ri_rc_b_name_tail opt m))"
    by (rule ri_proc_subst.PSNIn, fact pair, fact il, fact bi, fact zf, fact tail_graph)
  have ls: "?Sub l = l" using lx by simp
  show ?thesis by (rule ri_proc_subst.PSNGuard, fact pair, fact guard, fact gate_graph[unfolded ls])
qed

text \<open>Cross-environment isolated reception, including private output.
Refresh only the SOURCE of the intended graph, not its target. This
works even when the syntactic input representative equals the payload.
\<close>
lemma ri_rc_b_isolated_receive_cross:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_lts k G T (RIPNIn a x K Body) (RIANIn a n K) X"
    and xf: "x \<notin> dom G"
    and intended: "ri_proc_subst (G(x := Some K)) T J T (id(x := m)) RI_X Body A"
    and actual: "ri_proc_subst (G(n := Some K)) T J T (id(n := m)) RI_X X Y"
  shows "ri_sc J T Y A"
proof -
  let ?p = "(atom x \<rightleftharpoons> atom n)"
  have nf: "n \<notin> dom G" by (fact ri_lts_label[OF edge, unfolded ri_action_wf.simps, THEN conjunct2])
  have bw: "ri_proc_wf (G(x := Some K)) T Body" by (rule ri_proc_subst_source, fact intended)
  note fin = ri_proc_wf_finite[OF ri_lts_source[OF edge]]
  note fixed = ri_name_swap_outer[OF fin[THEN conjunct1] fin[THEN conjunct2] xf nf]
  have pn: "?p \<bullet> n = x" by (rule swap_at_base_simps(2), rule sort_of_atom_eq)
  have px: "?p \<bullet> x = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env: "?p \<bullet> (G(n := Some K)) = G(x := Some K)" by (simp only: ri_ctx_update_perm fixed(1) pn)
  have residual: "ri_sc (G(n := Some K)) T X (?p \<bullet> Body)" by (rule ri_isolated_nin_residual[OF edge xf bw])
  have moved_wf: "ri_proc_wf (G(n := Some K)) T (?p \<bullet> Body)" by (rule ri_sc_target, fact residual)
  have twice: "?p \<bullet> (?p \<bullet> Body) = Body" by simp
  have name_perm: "ri_name_only_perm ?p" by (rule ri_name_only_swap)
  have vars: "(\<lambda>v::ri_vvar. RI_X (?p \<bullet> v)) = RI_X"
  proof (rule ext)
    fix v :: ri_vvar
    have fixed_v: "?p \<bullet> v = v" by (rule ri_name_only_var, fact name_perm)
    show "RI_X (?p \<bullet> v) = RI_X v" by (simp only: fixed_v)
  qed
  have inverse_graph: "ri_proc_subst (G(n := Some K)) T (G(x := Some K)) T (\<lambda>a. ?p \<bullet> a) RI_X (?p \<bullet> Body) Body"
    by (fact ri_rc_a_perm_graph[OF moved_wf, where p="?p", unfolded env fixed(2) vars twice])
  have composite: "ri_proc_subst (G(n := Some K)) T J T ((id(x := m)) \<circ> (\<lambda>a. ?p \<bullet> a)) RI_X (?p \<bullet> Body) A"
    by (fact ri_proc_subst_comp[OF inverse_graph intended, unfolded ri_vmap_comp_left_id])
  have agree: "ri_maps_agree (G(n := Some K)) T ((id(x := m)) \<circ> (\<lambda>a. ?p \<bullet> a)) RI_X (id(n := m)) RI_X"
    unfolding ri_maps_agree_def
  proof (rule conjI)
    show "\<forall>a\<in>dom (G(n := Some K)). ((id(x := m)) \<circ> (\<lambda>a. ?p \<bullet> a)) a = (id(n := m)) a"
    proof (rule ballI)
      fix a assume ad: "a \<in> dom (G(n := Some K))"
      show "((id(x := m)) \<circ> (\<lambda>a. ?p \<bullet> a)) a = (id(n := m)) a"
      proof (cases "a = n")
        case True show ?thesis unfolding True comp_apply pn by simp
      next
        case False
        have ag: "a \<in> dom G" using ad False by (simp add: ri_scope_dom_update)
        have ax: "a \<noteq> x" using ag xf by blast
        have fixed_a: "?p \<bullet> a = a" by (rule ri_public_name_swap_fixed, fact ax, fact False)
        show ?thesis using False ax by (simp add: comp_apply fixed_a)
      qed
    qed
    show "\<forall>v\<in>dom T. RI_X v = RI_X v" by simp
  qed
  have aligned: "ri_proc_subst (G(n := Some K)) T J T (id(n := m)) RI_X (?p \<bullet> Body) A"
    by (rule ri_proc_subst_agree[OF composite agree])
  show ?thesis by (rule ri_sc_subst[OF residual actual aligned])
qed

lemma ri_rc_b_name_tail_gate_graph:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T (ri_rc_b_name_tail opt m)" and zf: "z \<notin> dom G" and lock: "G l = Some RINameKind"
  shows "ri_proc_subst (G(z := Some RINameKind)) T G T (id(z := l)) RI_X (ri_rc_b_name_tail opt m) (ri_rc_b_name_tail opt m)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have pair: "ri_subst_pair (G(z := Some RINameKind)) T G T (id(z := l)) RI_X"
    by (rule ri_name_completion_pair, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact zf, fact lock)
  show ?thesis
  proof (cases opt)
    case None show ?thesis unfolding None ri_rc_b_name_tail.simps by (rule ri_proc_subst.PSZero, fact pair)
  next
    case (Some s)
    have ow: "ri_proc_wf G T (RIPNOut s m)" by (fact wf[unfolded Some ri_rc_b_name_tail.simps])
    obtain K where sd: "G s = Some RINameKind" and md: "G m = Some K" using ow by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
    have zs: "s \<noteq> z" and zm: "m \<noteq> z" using zf sd md by auto+
    have su: "(G(z := Some RINameKind)) s = Some RINameKind" and mu: "(G(z := Some RINameKind)) m = Some K" using zs zm sd md by simp_all
    have gr: "ri_proc_subst (G(z := Some RINameKind)) T G T (id(z := l)) RI_X (RIPNOut s m) (RIPNOut ((id(z := l)) s) ((id(z := l)) m))"
      by (rule ri_proc_subst.PSNOut, fact pair, fact su, fact mu)
    show ?thesis using gr zs zm unfolding Some ri_rc_b_name_tail.simps by simp
  qed
qed


section \<open>Name Packet\<close>

(* Source theory: RI_RC_B_Name_Packet (v1.1.0). Original body follows. *)

lemma ri_rc_b_packet_exposed_subject:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sc: "ri_sc G T (ri_pack_outputs c t hs) P"
    and pos: "i \<in> ri_all_positions P" and port: "ri_nport_public P i False a"
  shows "a \<in> t ` set hs"
proof -
  from ri_sc_route_exists[OF sc] obtain f M where route: "ri_sc_route G T (ri_pack_outputs c t hs) P f M" by (elim exE)
  from ri_all_sc_route_lift[OF route] obtain N where all_at: "ri_all_sc_route G T (ri_pack_outputs c t hs) P f N" by (elim exE)
  note range_at = ri_route_bij_parts(2)[OF ri_all_sc_route_bij[OF all_at]]
  have ran: "i \<in> Range N" unfolding range_at by (fact pos)
  from ran obtain j where at: "(j,i) \<in> N" by (elim RangeE)
  have old: "ri_nport_public (ri_pack_outputs c t hs :: 'd ri_proc) j False a"
    by (rule ri_sc_nport_public[OF all_at at, THEN iffD2], fact port)
  show ?thesis by (rule ri_pack_outputs_subject, fact old)
qed

lemma ri_rc_b_packet_bout_subject:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes out: "ri_lts k G T (ri_pack_outputs c t hs) (RIABOut a m K) R"
  shows "a \<in> t ` set hs"
proof -
  let ?P = "RIPNew m K (RIPPar (RIPNOut a m) R)"
  have sc: "ri_sc G T (ri_pack_outputs c t hs) ?P" by (rule ri_lts_bout_exposure, fact out)
  note lab = ri_lts_label[OF out, unfolded ri_action_wf.simps]
  have ne: "a \<noteq> m" using lab by auto
  have port: "ri_nport_public ?P [RIBBody,RIBLeft] False a"
    by (rule ri_nport_public.RPNew, rule ri_nport_public.RPLeft, simp, fact ne)
  have at: "[RIBBody,RIBLeft] \<in> ri_all_positions ?P"
    by (simp add: ri_all_positions_new ri_all_positions_par ri_path_prefix_def)
  show ?thesis by (rule ri_rc_b_packet_exposed_subject[OF sc at port])
qed

text \<open>Reflect the actual name crossing after acquisition. The full
selected mixed residual is used in both branches. In the public branch
its cut is transported at the actual source address. In the private
branch the original private raw residual is split by the existing
bound-exposure colour theorem; no new mixed communication is chosen.
\<close>
lemma ri_rc_b_selected_name_packet:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes chosen: "ri_rc_b_selected_name k G T (RIPPar (ri_pack_outputs c t hs) P) a x K Body V r"
    and af: "a \<notin> t ` set hs"
  shows "\<exists>J U L W m n A B q j R X Y.
    ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B) \<and>
    ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # RIBRight # q \<and>
    ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j \<and>
    ri_lts k G T (RIPNIn a x K Body) (RIANIn a n K) X \<and>
    ((G m = Some K \<and> ri_all_cut G T P q R \<and> ri_lts k G T P (RIANOut a m) R \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) R) Y) V) \<or>
     (m \<notin> dom G \<and> J m = Some K \<and> m \<in> ri_boundary_binders (ri_red_path r) \<and>
      n \<noteq> m \<and> ri_lts k G T P (RIABOut a m K) R \<and>
      ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y \<and>
      ri_sc G T (RIPNew m K (RIPPar (RIPPar (ri_pack_outputs c t hs) R) Y)) V))"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?I = "RIPNIn a x K Body"
  from chosen obtain J U L W m n A B i j S X Y where
    edge: "ri_red_cert k G T (RIPPar (RIPPar ?F P) ?I) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and send: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and input: "ri_lts k G T ?I (RIANIn a n K) X"
    and kind_cases: "(G m = Some K \<and> ri_all_cut G T (RIPPar ?F P) i S \<and> ri_lts k G T (RIPPar ?F P) (RIANOut a m) S \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y \<and> ri_sc G T (RIPPar S Y) V) \<or>
      (m \<notin> dom G \<and> J m = Some K \<and> m \<in> ri_boundary_binders (ri_red_path r) \<and> n \<noteq> m \<and>
       ri_lts k G T (RIPPar ?F P) (RIABOut a m K) S \<and>
       ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y \<and>
       ri_sc G T (RIPNew m K (RIPPar S Y)) V)"
    unfolding ri_rc_b_selected_name_def by (elim exE conjE)
  from ri_cpar_ncom_boundary[OF edge leaf send recv] obtain c0 q0 M where
    sub: "ri_nport_public (RIPPar ?F P) i False a"
    and payload: "if m \<in> ri_boundary_binders (ri_red_path r) then m \<notin> dom G \<and> J m = Some K
      else G m = Some K \<and> ri_nport_public (RIPPar ?F P) i True m \<and>
        \<not> ri_leaf_shared (ri_act_plug (ri_red_path r) L) (ri_active_address (ri_red_path r) @ [RIBLeft]) (ri_active_address (ri_red_path r) @ [RIBLeft])"
    by (elim exE conjE)
  from ri_nport_par_cases[OF sub] have right_at: "\<exists>q. i = RIBRight # q \<and> ri_nport_public P q False a"
  proof (elim disjE)
    assume old: "\<exists>q. i = RIBLeft # q \<and> ri_nport_public ?F q False a"
    from old obtain q where port: "ri_nport_public ?F q False a" by (elim exE conjE)
    have hit: "a \<in> t ` set hs" by (rule ri_pack_outputs_subject, fact port)
    show ?thesis by (rule FalseE, rule notE[OF af hit])
  next
    assume branch: "\<exists>q. i = RIBRight # q \<and> ri_nport_public P q False a"
    show ?thesis by (fact branch)
  qed
  from right_at obtain q where ie: "i = RIBRight # q" and subject: "ri_nport_public P q False a" by (elim exE conjE)
  have origin: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # RIBRight # q" by (fact send[unfolded ie])
  note whole = ri_completion_wf_par_components[OF ri_red_source[OF ri_red_cert_forget[OF edge]]]
  note parts = ri_completion_wf_par_components[OF whole[THEN conjunct1]]
  have fw: "ri_proc_wf G T ?F" by (fact parts[THEN conjunct1])
  have pw: "ri_proc_wf G T P" by (fact parts[THEN conjunct2])
  from kind_cases show ?thesis
  proof (elim disjE)
    assume public_branch: "G m = Some K \<and> ri_all_cut G T (RIPPar ?F P) i S \<and> ri_lts k G T (RIPPar ?F P) (RIANOut a m) S \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y \<and> ri_sc G T (RIPPar S Y) V"
    from public_branch have gm: "G m = Some K" and cut: "ri_all_cut G T (RIPPar ?F P) i S"
      and graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y"
      and terminal_sc: "ri_sc G T (RIPPar S Y) V" by blast+
    have pay: "ri_nport_public P q True m" using payload gm unfolding ie by (auto split: if_splits)
    have slot: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
    have pos0: "RIBLeft # RIBRight # q \<in> ri_prefix_positions RITagNOut (RIPPar (RIPPar ?F P) ?I)"
      by (fact ri_record_prefix_slot_pair(3)[OF edge leaf slot, unfolded origin])
    have pos: "q \<in> ri_prefix_positions RITagNOut P"
      using pos0 unfolding ri_prefix_positions_par ri_path_prefix_def by auto
    from ri_causal_selected_nout_cut[OF pw pos subject pay] obtain R where body_cut: "ri_all_cut G T P q R"
      and expose: "ri_sc G T P (RIPPar (RIPNOut a m) R)" by (elim exE conjE)
    have joined: "ri_all_cut G T (RIPPar ?F P) i (RIPPar ?F R)" unfolding ie by (rule ri_all_cut_right, fact body_cut, fact fw)
    have se: "S = RIPPar ?F R" by (rule ri_all_cut_unique[OF cut joined])
    have out: "ri_lts k G T P (RIANOut a m) R" by (rule ri_nout_exposure_lts, fact expose)
    show ?thesis by (rule exI[where x=J], rule exI[where x=U], rule exI[where x=L], rule exI[where x=W], rule exI[where x=m], rule exI[where x=n], rule exI[where x=A], rule exI[where x=B], rule exI[where x=q], rule exI[where x=j], rule exI[where x=R], rule exI[where x=X], rule exI[where x=Y],
        rule conjI, fact leaf, rule conjI, fact origin, rule conjI, fact recv, rule conjI, fact input, rule disjI1,
        rule conjI, fact gm, rule conjI, fact body_cut, rule conjI, fact out, rule conjI, fact graph, fact terminal_sc[unfolded se])
  next
    assume private_branch: "m \<notin> dom G \<and> J m = Some K \<and> m \<in> ri_boundary_binders (ri_red_path r) \<and> n \<noteq> m \<and>
       ri_lts k G T (RIPPar ?F P) (RIABOut a m K) S \<and>
       ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y \<and>
       ri_sc G T (RIPNew m K (RIPPar S Y)) V"
    from private_branch have mf: "m \<notin> dom G" and jm: "J m = Some K"
      and own: "m \<in> ri_boundary_binders (ri_red_path r)" and nm: "n \<noteq> m"
      and out: "ri_lts k G T (RIPPar ?F P) (RIABOut a m K) S"
      and graph: "ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y"
      and terminal_sc: "ri_sc G T (RIPNew m K (RIPPar S Y)) V" by blast+
    from ri_causal_bout_split[OF out] have split: "\<exists>R. ri_lts k G T P (RIABOut a m K) R \<and> ri_sc (G(m := Some K)) T (RIPPar ?F R) S"
    proof (elim disjE)
      assume wrong: "\<exists>R. ri_lts k G T ?F (RIABOut a m K) R \<and> ri_sc (G(m := Some K)) T (RIPPar R P) S"
      from wrong obtain R where bad: "ri_lts k G T ?F (RIABOut a m K) R" by (elim exE conjE)
      have hit: "a \<in> t ` set hs" by (rule ri_rc_b_packet_bout_subject[OF bad])
      show ?thesis by (rule FalseE, rule notE[OF af hit])
    next
      assume right_branch: "\<exists>R. ri_lts k G T P (RIABOut a m K) R \<and> ri_sc (G(m := Some K)) T (RIPPar ?F R) S"
      show ?thesis by (fact right_branch)
    qed
    from split obtain R where visible: "ri_lts k G T P (RIABOut a m K) R"
      and residual_sc: "ri_sc (G(m := Some K)) T (RIPPar ?F R) S" by (elim exE conjE)
    note fin = ri_proc_wf_finite[OF pw]
    have yw: "ri_proc_wf (G(m := Some K)) T Y" by (rule ri_proc_subst_target, fact graph)
    have final_sc: "ri_sc G T (RIPNew m K (RIPPar (RIPPar ?F R) Y)) V"
      by (rule ri_sc.SCTrans, rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf,
          rule ri_sc_par_left, fact residual_sc, fact yw, fact terminal_sc)
    show ?thesis by (rule exI[where x=J], rule exI[where x=U], rule exI[where x=L], rule exI[where x=W], rule exI[where x=m], rule exI[where x=n], rule exI[where x=A], rule exI[where x=B], rule exI[where x=q], rule exI[where x=j], rule exI[where x=R], rule exI[where x=X], rule exI[where x=Y],
        rule conjI, fact leaf, rule conjI, fact origin, rule conjI, fact recv, rule conjI, fact input, rule disjI2,
        rule conjI, fact mf, rule conjI, fact jm, rule conjI, fact own, rule conjI, fact nm, rule conjI, fact visible, rule conjI, fact graph, fact final_sc)
  qed
qed

text \<open>Pending packet and name receiver; the original record is wrapped
with the supplied pre-SC. Internal steps cannot consume the packet.
\<close>
lemma ri_rc_b_packet_name_step:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pending: "\<exists>Q. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (RIPNIn a x K Body)) S"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    and edge: "ri_red_cert k G T S W r"
  shows "(\<exists>Q. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (RIPNIn a x K Body)) W) \<or>
    (\<exists>Q f M g N. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (RIPNIn a x K Body)) S \<and>
      ri_rc_b_selected_name k G T (RIPPar (ri_pack_outputs c t hs) Q) a x K Body W (RIBRCong f M r g N))"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?I = "RIPNIn a x K Body"
  from pending obtain Q where body: "ri_red_star k G T P Q" and pre: "ri_sc G T (RIPPar (RIPPar ?F Q) ?I) S" by (elim exE conjE)
  from ri_rc_b_record_pre_sc[OF pre edge] obtain f M g N where moved: "ri_red_cert k G T (RIPPar (RIPPar ?F Q) ?I) W (RIBRCong f M r g N)" by (elim exE)
  from ri_rc_b_pending_name_step[OF moved] show ?thesis
  proof (elim disjE)
    assume internal: "\<exists>A. ri_red k G T (RIPPar ?F Q) A \<and> ri_sc G T (RIPPar A ?I) W"
    from internal obtain A where step_at: "ri_red k G T (RIPPar ?F Q) A" and sc: "ri_sc G T (RIPPar A ?I) W" by (elim exE conjE)
    have qfresh: "t ` set hs \<inter> ri_proc_names Q = {}" using fresh ri_red_star_names_subset[OF body] by blast
    from ri_pack_outputs_red_reflect[OF step_at qfresh] obtain R where body_step: "ri_red k G T Q R" and packed: "ri_sc G T (RIPPar ?F R) A" by (elim exE conjE)
    have iw: "ri_proc_wf G T ?I" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_source, fact sc)
    have endpoint: "ri_sc G T (RIPPar (RIPPar ?F R) ?I) W" by (rule ri_sc.SCTrans, rule ri_sc_par_left, fact packed, fact iw, fact sc)
    have more: "ri_red_star k G T P R" by (rule rtranclp.rtrancl_into_rtrancl[OF body body_step])
    show ?thesis by (rule disjI1, rule exI[where x=R], rule conjI, fact more, fact endpoint)
  next
    assume selected: "ri_rc_b_selected_name k G T (RIPPar ?F Q) a x K Body W (RIBRCong f M r g N)"
    show ?thesis by (rule disjI2, rule exI[where x=Q], rule exI[where x=f], rule exI[where x=M], rule exI[where x=g], rule exI[where x=N], rule conjI, fact body, rule conjI, fact pre, fact selected)
  qed
qed

lemma ri_rc_b_first_packet_name:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes initial: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (RIPNIn a x K Body)) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and run: "ri_rc_b_record_path k G T Start rs V" and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>pre r post S W Q f M g N. rs = pre @ [r] @ post \<and>
    ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W r \<and> ri_rc_b_record_path k G T W post V \<and>
    ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) (RIPNIn a x K Body)) S \<and>
    ri_rc_b_selected_name k G T (RIPPar (ri_pack_outputs c t (h # hs)) Q) a x K Body W (RIBRCong f M r g N)"
proof -
  let ?F = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?I = "RIPNIn a x K Body"
  let ?Pending = "\<lambda>S. \<exists>Q. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar ?F Q) ?I) S"
  let ?Selected = "\<lambda>S W r. \<exists>Q f M g N. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar ?F Q) ?I) S \<and> ri_rc_b_selected_name k G T (RIPPar ?F Q) a x K Body W (RIBRCong f M r g N)"
  have init: "?Pending Start" by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, fact initial)
  have phase_step: "\<And>S W r. ?Pending S \<Longrightarrow> ri_red_cert k G T S W r \<Longrightarrow> ?Pending W \<or> ?Selected S W r"
  proof -
    fix S W r assume pend: "?Pending S" and ed: "ri_red_cert k G T S W r"
    show "?Pending W \<or> ?Selected S W r"
      by (rule ri_rc_b_packet_name_step[where G=G and T=T and k=k and c=c and t=t and hs="h # hs" and P=P and a=a and x=x and K=K and Body=Body and S=S and W=W and r=r], fact pend, fact fresh, fact ed)
  qed
  have classified: "?Pending V \<or> (\<exists>pre r post S W. rs = pre @ [r] @ post \<and> ri_rc_b_record_path k G T Start pre S \<and> ?Pending S \<and> ri_red_cert k G T S W r \<and> ?Selected S W r \<and> ri_rc_b_record_path k G T W post V)"
    by (rule ri_rc_b_record_first_event[where I="?Pending" and D="?Selected" and P=Start and rs=rs and V=V], fact init, fact phase_step, fact run)
  from classified show ?thesis
  proof (elim disjE)
    assume pend: "?Pending V"
    from pend obtain Q where sc: "ri_sc G T (RIPPar (RIPPar ?F Q) ?I) V" by (elim exE conjE)
    have hit: "ri_barb G T V (t h)" by (rule ri_rc_b_pending_lock_barb[OF sc])
    show ?thesis by (rule FalseE, rule notE[OF absent hit])
  next
    assume success: "\<exists>pre r post S W. rs = pre @ [r] @ post \<and> ri_rc_b_record_path k G T Start pre S \<and> ?Pending S \<and> ri_red_cert k G T S W r \<and> ?Selected S W r \<and> ri_rc_b_record_path k G T W post V"
    from success obtain pre r post S W Qpending Q f M g N where split_at: "rs = pre @ [r] @ post"
      and prefix_path: "ri_rc_b_record_path k G T Start pre S" and ed: "ri_red_cert k G T S W r" and suffix: "ri_rc_b_record_path k G T W post V"
      and unused_pre: "ri_red_star k G T P Qpending" and unused_sc: "ri_sc G T (RIPPar (RIPPar ?F Qpending) ?I) S"
      and body: "ri_red_star k G T P Q" and sc: "ri_sc G T (RIPPar (RIPPar ?F Q) ?I) S"
      and selected: "ri_rc_b_selected_name k G T (RIPPar ?F Q) a x K Body W (RIBRCong f M r g N)" by (elim exE conjE)
    show ?thesis by (rule exI[where x=pre], rule exI[where x=r], rule exI[where x=post], rule exI[where x=S], rule exI[where x=W], rule exI[where x=Q], rule exI[where x=f], rule exI[where x=M], rule exI[where x=g], rule exI[where x=N], rule conjI, fact split_at, rule conjI, fact prefix_path, rule conjI, fact ed, rule conjI, fact suffix, rule conjI, fact body, rule conjI, fact sc, fact selected)
  qed
qed


section \<open>Name Success\<close>

(* Source theory: RI_RC_B_Name_Success (v1.1.0). Original body follows. *)

lemma ri_rc_b_name_eq_receive:
  assumes "v \<noteq> x"
  shows "ri_ncond_rename (id(x := m)) (ri_name_eq_atom x v) = ri_name_eq_atom m v"
  using assms by (simp add: ri_ncond_rename_def RI_Guard_Syntax.ri_guard_map.simps ri_natom_rename.simps)

lemma ri_rc_b_name_output_names:
  assumes out: "ri_lts k G T P (RIANOut a m) R"
  shows "ri_proc_names R \<subseteq> ri_proc_names P"
  using ri_sc_names[OF ri_lts_nout_exposure[OF out]] by (auto simp: ri_names_par)

lemma ri_rc_b_bound_output_names:
  assumes out: "ri_lts k G T P (RIABOut a m K) R"
  shows "ri_proc_names R \<subseteq> insert m (ri_proc_names P)"
  using ri_sc_names[OF ri_lts_bout_exposure[OF out]] by (auto simp: ri_names_par ri_names_new)

text \<open>Direct-L in the already opened environment. The gate event, its
source SC, its target SC and the unmodified actual suffix are returned
by the same guard/gate inversion. No administrative equivalence is used.\<close>
lemma ri_rc_b_name_direct_l:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes initial: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P)
       (RIPNGuard g (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m)))) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and zf: "z \<notin> dom G" and gm: "G (c h) = Some RINameKind"
    and tail_wf: "ri_proc_wf G T (ri_rc_b_name_tail opt m)"
    and run: "ri_rc_b_record_path k G T Start rs V" and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>pre rg middle rl post S W U Z Q R.
    rs = pre @ [rg] @ middle @ [rl] @ post \<and>
    ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W rg \<and>
    ri_rc_b_guard_event k G T c t (h # hs) P Q (RIGName g) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m)) S W rg \<and>
    ri_nverdict G g = RITrue \<and> ri_red_star k G T P Q \<and>
    ri_rc_b_record_path k G T W middle U \<and> ri_red_cert k G T U Z rl \<and>
    ri_rc_b_gate_event k G T c t h hs Q R z RINameKind (ri_rc_b_name_tail opt m) (ri_rc_b_name_tail opt m) U Z rl \<and>
    ri_red_star k G T Q R \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) R) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m))) U \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) R) (ri_rc_b_name_tail opt m)) Z \<and>
    ri_rc_b_record_path k G T Z post V"
proof -
  let ?Tail = "ri_rc_b_name_tail opt m :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) z RINameKind ?Tail"
  have graph: "ri_proc_subst (G(z := Some RINameKind)) T G T (id(z := c h)) RI_X ?Tail ?Tail"
    by (rule ri_rc_b_name_tail_gate_graph[OF tail_wf zf gm])
  have sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_guard_wrap (RIGName g) ?Gate)) Start"
    unfolding ri_guard_wrap.simps by (fact initial)
  from ri_rc_b_guard_gate_success[OF sc fresh inj dist zf gm graph run absent] obtain pre rg middle rl post S W U Z Q R where
    split_at: "rs = pre @ [rg] @ middle @ [rl] @ post" and prefix_path: "ri_rc_b_record_path k G T Start pre S" and guard_edge: "ri_red_cert k G T S W rg"
    and guard_event: "ri_rc_b_guard_event k G T c t (h # hs) P Q (RIGName g) ?Gate S W rg"
    and truth: "ri_guard_verdict G T (RIGName g) = RITrue" and body_pre: "ri_red_star k G T P Q"
    and gate_sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) ?Gate) W"
    and mid: "ri_rc_b_record_path k G T W middle U" and gate_edge: "ri_red_cert k G T U Z rl"
    and gate_event: "ri_rc_b_gate_event k G T c t h hs Q R z RINameKind ?Tail ?Tail U Z rl"
    and body_more: "ri_red_star k G T Q R" and terminal: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) R) ?Tail) Z"
    and suffix: "ri_rc_b_record_path k G T Z post V" by (elim exE conjE)
  have source: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) R) ?Gate) U"
    using gate_event unfolding ri_rc_b_gate_event_def by blast
  show ?thesis by (rule exI[where x=pre], rule exI[where x=rg], rule exI[where x=middle], rule exI[where x=rl], rule exI[where x=post], rule exI[where x=S], rule exI[where x=W], rule exI[where x=U], rule exI[where x=Z], rule exI[where x=Q], rule exI[where x=R],
    rule conjI, fact split_at, rule conjI, fact prefix_path, rule conjI, fact guard_edge, rule conjI, fact guard_event,
    rule conjI, fact truth[unfolded ri_guard_verdict.simps], rule conjI, fact body_pre, rule conjI, fact mid, rule conjI, fact gate_edge, rule conjI, fact gate_event,
    rule conjI, fact body_more, rule conjI, fact source, rule conjI, fact terminal, fact suffix)
qed

text \<open>Post-L is ordinary inert packet reflection. A bound test adds
exactly one new output, not a second copy of the old packet.\<close>
lemma ri_rc_b_name_post_l:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) (ri_rc_b_name_tail opt m)) Start"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    and new_fresh: "\<forall>s. opt = Some s \<longrightarrow> s \<notin> ri_proc_names P"
    and jf: "j \<notin> set hs"
    and run: "ri_rc_b_record_path k G T Start rs V"
  shows "\<exists>Y ss. ri_rc_b_record_path k G T P ss Y \<and>
     map ri_red_leaf ss = map ri_red_leaf rs \<and>
     ri_sc G T (RIPPar (case opt of None \<Rightarrow> ri_pack_outputs c t hs | Some s \<Rightarrow> ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  note parts = ri_completion_wf_par_components[OF ri_sc_source[OF sc]]
  note inside = ri_completion_wf_par_components[OF parts[THEN conjunct1]]
  have fw: "ri_proc_wf G T ?F" by (fact inside[THEN conjunct1])
  have pw: "ri_proc_wf G T P" by (fact inside[THEN conjunct2])
  show ?thesis
  proof (cases opt)
    case None
    have pre: "ri_sc G T (RIPPar ?F P) Start"
      by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule ri_sc_par_unit, fact parts[THEN conjunct1], fact sc[unfolded None ri_rc_b_name_tail.simps])
    show ?thesis unfolding None option.case by (rule ri_rc_b_packet_record_path[OF pre fresh run])
  next
    case (Some s)
    have ow: "ri_proc_wf G T (RIPNOut s m)" by (fact parts[THEN conjunct2, unfolded Some ri_rc_b_name_tail.simps])
    have old: "ri_pack_outputs (c(j := m)) (t(j := s)) hs = ?F"
      using jf by (induction hs) auto
    have packet: "ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs) = RIPPar (RIPNOut s m) ?F"
      by (simp only: ri_pack_outputs.simps fun_upd_same old)
    have arrange: "ri_sc G T (RIPPar (RIPPar (RIPNOut s m) ?F) P) (RIPPar (RIPPar ?F P) (RIPNOut s m))"
      by (rule ri_sc.SCTrans, rule ri_sc_par_assoc_wf[OF ow fw pw], rule ri_sc_par_comm_wf, fact ow, fact parts[THEN conjunct1])
    have pre: "ri_sc G T (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) P) Start"
      unfolding packet by (rule ri_sc.SCTrans, fact arrange, fact sc[unfolded Some ri_rc_b_name_tail.simps])
    have tf: "(t(j := s)) ` set (j # hs) \<inter> ri_proc_names P = {}" using fresh new_fresh Some jf by auto
    show ?thesis unfolding Some option.case by (rule ri_rc_b_packet_record_path[OF pre tf run])
  qed
qed

text \<open>The selected owner is opened only at the actual receiving edge.
The old environment and its public lock remain fixed; the actual suffix
is transported once under that owner, with a pointwise primitive-core
certificate and reclosure at the original endpoint.\<close>
lemma ri_rc_b_name_open_suffix:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes mf: "m \<notin> dom G" and sc: "ri_sc G T (RIPNew m K A) Start"
    and run: "ri_rc_b_record_path k G T Start rs V" and lock: "l \<in> dom G"
    and absent: "\<not> ri_barb G T V l"
  shows "\<exists>B ss. ri_rc_b_record_path k (G(m := Some K)) T A ss B \<and>
    list_all2 (ri_rc_b_leaf_core (dom G)) (map ri_red_leaf rs) (map ri_red_leaf ss) \<and>
    ri_sc G T (RIPNew m K B) V \<and> \<not> ri_barb (G(m := Some K)) T B l"
proof -
  from ri_rc_b_open_record_path[OF mf sc run subset_refl] obtain B ss where path: "ri_rc_b_record_path k (G(m := Some K)) T A ss B"
    and cores: "list_all2 (ri_rc_b_leaf_core (dom G)) (map ri_red_leaf rs) (map ri_red_leaf ss)"
    and endpoint: "ri_sc G T (RIPNew m K B) V" by (elim exE conjE)
  note fin = ri_proc_wf_finite[OF ri_sc_source[OF endpoint]]
  have noB: "\<not> ri_barb (G(m := Some K)) T B l"
  proof
    assume hit: "ri_barb (G(m := Some K)) T B l"
    have closed: "ri_barb G T (RIPNew m K B) l" by (rule ri_barb_under_new[OF hit lock mf fin[THEN conjunct1] fin[THEN conjunct2]])
    have bad: "ri_barb G T V l" by (rule ri_barb_sc[OF endpoint closed])
    show False by (rule notE[OF absent bad])
  qed
  show ?thesis by (rule exI[where x=B], rule exI[where x=ss], rule conjI, fact path, rule conjI, fact cores, rule conjI, fact endpoint, fact noB)
qed

text \<open>Exact receive continuation in either world. This is a common
component of Free Name Out and Bound Out: the kind of the received name
is not used to decide success before the guard is run.\<close>
lemma ri_rc_b_received_name_sc:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fin: "finite (dom G)" "finite (dom J)" "finite (dom T)"
    and ext: "ri_ctx_extends G J" and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and dm: "J m = Some K" and lock: "G l = Some RINameKind" and zf: "z \<notin> dom J"
    and guard: "ri_ncond_wf (G(x := Some K)) g" and trigger: "\<forall>s. opt = Some s \<longrightarrow> G s = Some RINameKind"
    and edge: "ri_lts k G T (ri_rc_b_name_observer a x K g l b opt) (RIANIn a n K) X"
    and actual: "ri_proc_subst (G(n := Some K)) T J T (id(n := m)) RI_X X Y"
  shows "ri_sc J T Y (RIPNGuard (ri_ncond_rename (id(x := m)) g) (RIPNIn l z RINameKind (ri_rc_b_name_tail opt m)))"
proof -
  note intended = ri_rc_b_name_guard_graph[OF fin ext xf bf bx dm lock zf guard trigger]
  show ?thesis by (rule ri_rc_b_isolated_receive_cross, fact edge[unfolded ri_rc_b_name_observer_def], fact xf, fact intended, fact actual)
qed

lemma ri_rc_b_name_tail_wf:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and dm: "G m = Some K"
    and trig: "\<forall>s. opt = Some s \<longrightarrow> G s = Some RINameKind"
  shows "ri_proc_wf G T (ri_rc_b_name_tail opt m)"
proof (cases opt)
  case None show ?thesis unfolding None ri_rc_b_name_tail.simps by (rule ri_proc_wf.WFZero, fact fg, fact ft)
next
  case (Some s)
  have d: "G s = Some RINameKind" using trig Some by blast
  show ?thesis unfolding Some ri_rc_b_name_tail.simps by (rule ri_proc_wf.WFNOut, fact fg, fact ft, fact d, fact dm)
qed

text \<open>Same suffix from the received continuation to the actual
terminal. Return the actual lock source/target through direct-L, then
reflect the remaining supplied suffix as an inert packet.\<close>
lemma ri_rc_b_name_after_receive:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes initial: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P)
       (RIPNGuard g (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m)))) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and zf: "z \<notin> dom G" and gm: "G (c h) = Some RINameKind"
    and tail_wf: "ri_proc_wf G T (ri_rc_b_name_tail opt m)"
    and nf: "\<forall>s. opt = Some s \<longrightarrow> s \<notin> ri_proc_names P"
    and jf: "j \<notin> set hs"
    and run: "ri_rc_b_record_path k G T Start rs V" and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>Y pre rg middle rl post S W U Z Q R ss.
    ri_nverdict G g = RITrue \<and> ri_red_star k G T P Y \<and>
    rs = pre @ [rg] @ middle @ [rl] @ post \<and>
    ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W rg \<and>
    ri_rc_b_guard_event k G T c t (h # hs) P Q (RIGName g) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m)) S W rg \<and>
    ri_rc_b_record_path k G T W middle U \<and> ri_red_cert k G T U Z rl \<and>
    ri_rc_b_gate_event k G T c t h hs Q R z RINameKind (ri_rc_b_name_tail opt m) (ri_rc_b_name_tail opt m) U Z rl \<and>
    ri_rc_b_record_path k G T Z post V \<and> ri_rc_b_record_path k G T R ss Y \<and>
    map ri_red_leaf ss = map ri_red_leaf post \<and>
    ri_sc G T (RIPPar (case opt of None \<Rightarrow> ri_pack_outputs c t hs | Some s \<Rightarrow> ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V"
proof -
  from ri_rc_b_name_direct_l[OF initial fresh inj dist zf gm tail_wf run absent] obtain pre rg middle rl post S W U Z Q R where
    split_at: "rs = pre @ [rg] @ middle @ [rl] @ post" and prefix_path: "ri_rc_b_record_path k G T Start pre S" and guard_edge: "ri_red_cert k G T S W rg"
    and guard_event: "ri_rc_b_guard_event k G T c t (h # hs) P Q (RIGName g) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m)) S W rg"
    and truth: "ri_nverdict G g = RITrue" and body_pre: "ri_red_star k G T P Q"
    and mid: "ri_rc_b_record_path k G T W middle U" and gate_edge: "ri_red_cert k G T U Z rl"
    and gate_event: "ri_rc_b_gate_event k G T c t h hs Q R z RINameKind (ri_rc_b_name_tail opt m) (ri_rc_b_name_tail opt m) U Z rl"
    and body_more: "ri_red_star k G T Q R"
    and gate_source: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) R) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m))) U"
    and terminal: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) R) (ri_rc_b_name_tail opt m)) Z"
    and suffix: "ri_rc_b_record_path k G T Z post V" by (elim exE conjE)
  have body_to_l: "ri_red_star k G T P R" by (rule rtranclp_trans[OF body_pre body_more])
  have rf: "t ` set hs \<inter> ri_proc_names R = {}" using fresh ri_red_star_names_subset[OF body_to_l] by auto
  have nf': "\<forall>s. opt = Some s \<longrightarrow> s \<notin> ri_proc_names R" using nf ri_red_star_names_subset[OF body_to_l] by blast
  from ri_rc_b_name_post_l[OF terminal rf nf' jf suffix] obtain Y ss where body_path: "ri_rc_b_record_path k G T R ss Y"
    and leaves: "map ri_red_leaf ss = map ri_red_leaf post"
    and endpoint: "ri_sc G T (RIPPar (case opt of None \<Rightarrow> ri_pack_outputs c t hs | Some s \<Rightarrow> ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V" by (elim exE conjE)
  have body: "ri_red_star k G T P Y" by (rule rtranclp_trans, fact body_to_l, rule ri_rc_b_record_path_forget, fact body_path)
  show ?thesis by (rule exI[where x=Y], rule exI[where x=pre], rule exI[where x=rg], rule exI[where x=middle], rule exI[where x=rl], rule exI[where x=post], rule exI[where x=S], rule exI[where x=W], rule exI[where x=U], rule exI[where x=Z], rule exI[where x=Q], rule exI[where x=R], rule exI[where x=ss],
    rule conjI, fact truth, rule conjI, fact body, rule conjI, fact split_at, rule conjI, fact prefix_path, rule conjI, fact guard_edge, rule conjI, fact guard_event, rule conjI, fact mid, rule conjI, fact gate_edge, rule conjI, fact gate_event, rule conjI, fact suffix, rule conjI, fact body_path, rule conjI, fact leaves, fact endpoint)
qed


section \<open>Name Reflection\<close>

(* Source theory: RI_RC_B_Name_Reflection (v1.1.0). Original body follows. *)

text \<open>The test is not assumed to accept a public or a private payload.
The actual selected receive determines which environment is used. In the
private branch, open exactly its owner over the supplied remaining record
list, and reclose the terminal. Guard success is an output of this proof.
\<close>
theorem ri_rc_b_name_reflect:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes initial: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_rc_b_name_observer a x K g (t h) b opt)) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and rows: "\<forall>i\<in>set (h # hs). G (t i) = Some RINameKind \<and> G (c i) \<noteq> None"
    and af: "a \<notin> t ` set (h # hs)"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and lock: "G (t h) = Some RINameKind" and gm: "G (c h) = Some RINameKind"
    and guard: "ri_ncond_wf (G(x := Some K)) g"
    and trigger: "\<forall>s. opt = Some s \<longrightarrow> G s = Some RINameKind \<and> s \<notin> ri_proc_names P"
    and jf: "j \<notin> set hs"
    and run: "ri_rc_b_record_path k G T Start rs V" and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>Q R m Y pre r post S W f M d N.
    rs = pre @ [r] @ post \<and> ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W r \<and>
    ri_rc_b_record_path k G T W post V \<and> ri_red_star k G T P Q \<and>
    ri_rc_b_selected_name k G T (RIPPar (ri_pack_outputs c t (h # hs)) Q) a x K
      (RIPNGuard g (RIPNIn (t h) b RINameKind (ri_rc_b_name_tail opt x))) W (RIBRCong f M r d N) \<and>
    ((G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_ncond_rename (id(x := m)) g) = RITrue \<and>
      ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (case opt of None \<Rightarrow> ri_pack_outputs c t hs | Some s \<Rightarrow> ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V) \<or>
     (m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and>
      ri_nverdict (G(m := Some K)) (ri_ncond_rename (id(x := m)) g) = RITrue \<and>
      ri_red_star k (G(m := Some K)) T R Y \<and>
      ri_sc G T (RIPNew m K (RIPPar (case opt of None \<Rightarrow> ri_pack_outputs c t hs | Some s \<Rightarrow> ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y)) V))"
proof -
  let ?F = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?Body = "RIPNGuard g (RIPNIn (t h) b RINameKind (ri_rc_b_name_tail opt x))"
  let ?I = "RIPNIn a x K ?Body"
  let ?Packet = "(\<lambda>m. (case opt of None \<Rightarrow> ri_pack_outputs c t hs | Some s \<Rightarrow> ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs))) :: ri_name \<Rightarrow> 'd ri_proc"
  note fin = ri_proc_wf_finite[OF ri_sc_source[OF initial]]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have trig: "\<forall>s. opt = Some s \<longrightarrow> G s = Some RINameKind" using trigger by blast
  from ri_rc_b_first_packet_name[OF initial[unfolded ri_rc_b_name_observer_def] fresh run absent] obtain pre r post S W Q f M d N where
    split_at: "rs = pre @ [r] @ post" and prefix_path: "ri_rc_b_record_path k G T Start pre S" and receive_edge: "ri_red_cert k G T S W r"
    and suffix: "ri_rc_b_record_path k G T W post V" and body_pre: "ri_red_star k G T P Q"
    and pre_sc: "ri_sc G T (RIPPar (RIPPar ?F Q) ?I) S"
    and selected: "ri_rc_b_selected_name k G T (RIPPar ?F Q) a x K ?Body W (RIBRCong f M r d N)" by (elim exE conjE)
  from ri_rc_b_selected_name_packet[OF selected af] obtain J U L Wprim m n A B q i R X Yrecv where
    leaf_at: "ri_red_leaf (RIBRCong f M r d N) = (J,U,L,Wprim,RIBPNCom a m n K A B)"
    and send_at: "ri_record_prefix_origin (RIBRCong f M r d N) RITagNOut [RIBLeft] = RIBLeft # RIBRight # q"
    and recv_at: "ri_record_prefix_origin (RIBRCong f M r d N) RITagNIn [RIBRight] = RIBRight # i"
    and input: "ri_lts k G T ?I (RIANIn a n K) X"
    and branches: "(G m = Some K \<and> ri_all_cut G T Q q R \<and> ri_lts k G T Q (RIANOut a m) R \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Yrecv \<and> ri_sc G T (RIPPar (RIPPar ?F R) Yrecv) W) \<or>
      (m \<notin> dom G \<and> J m = Some K \<and> m \<in> ri_boundary_binders (ri_red_path (RIBRCong f M r d N)) \<and> n \<noteq> m \<and>
       ri_lts k G T Q (RIABOut a m K) R \<and> ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Yrecv \<and>
       ri_sc G T (RIPNew m K (RIPPar (RIPPar ?F R) Yrecv)) W)" by (elim exE conjE)
  have input_at: "ri_lts k G T (ri_rc_b_name_observer a x K g (t h) b opt) (RIANIn a n K) X" unfolding ri_rc_b_name_observer_def by (fact input)
  have qnames: "ri_proc_names Q \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact body_pre)
  have qf: "t ` set (h # hs) \<inter> ri_proc_names Q = {}" using fresh qnames by blast
  have success: "\<exists>Y. (G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_ncond_rename (id(x := m)) g) = RITrue \<and>
      ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (?Packet m) Y) V) \<or>
     (m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and> ri_nverdict (G(m := Some K)) (ri_ncond_rename (id(x := m)) g) = RITrue \<and>
      ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (?Packet m) Y)) V)"
  using branches
  proof (elim disjE)
    assume public_branch: "G m = Some K \<and> ri_all_cut G T Q q R \<and> ri_lts k G T Q (RIANOut a m) R \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Yrecv \<and> ri_sc G T (RIPPar (RIPPar ?F R) Yrecv) W"
    from public_branch have dm: "G m = Some K" and out: "ri_lts k G T Q (RIANOut a m) R"
      and actual: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Yrecv"
      and mix: "ri_sc G T (RIPPar (RIPPar ?F R) Yrecv) W" by blast+
    have ext: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
    have rnames: "ri_proc_names R \<subseteq> ri_proc_names Q" by (rule ri_rc_b_name_output_names, fact out)
    have rf: "t ` set (h # hs) \<inter> ri_proc_names R = {}" using qf rnames by blast
    have nf: "\<forall>s. opt = Some s \<longrightarrow> s \<notin> ri_proc_names R" using trigger qnames rnames by blast
    from ri_subst_fresh_decl[OF fg] obtain z where zf: "z \<notin> dom G" by (elim exE)
    note receive = ri_rc_b_received_name_sc[OF fg fg ft ext xf bf bx dm lock zf guard trig input_at actual]
    let ?Guard = "RIPNGuard (ri_ncond_rename (id(x := m)) g) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m))"
    have packet_wf: "ri_proc_wf G T (RIPPar ?F R)" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_source, fact mix)
    have initial_guard: "ri_sc G T (RIPPar (RIPPar ?F R) ?Guard) W" by (rule ri_sc.SCTrans, rule ri_sc_par_right, fact packet_wf, rule ri_sc.SCSym, fact receive, fact mix)
    have tail_wf: "ri_proc_wf G T (ri_rc_b_name_tail opt m)" by (rule ri_rc_b_name_tail_wf[OF fg ft dm trig])
    note success_at = ri_rc_b_name_after_receive[where j=j, OF initial_guard rf inj dist zf gm tail_wf nf jf suffix absent]
    from success_at have assembled: "\<exists>Z. ri_nverdict G (ri_ncond_rename (id(x := m)) g) = RITrue \<and> ri_red_star k G T R Z \<and> ri_sc G T (RIPPar (?Packet m) Z) V" by blast
    from assembled obtain Z where truth: "ri_nverdict G (ri_ncond_rename (id(x := m)) g) = RITrue" and body_post: "ri_red_star k G T R Z" and terminal: "ri_sc G T (RIPPar (?Packet m) Z) V" by (elim exE conjE)
    show ?thesis by (rule exI[where x=Z], rule disjI1, rule conjI, fact dm, rule conjI, fact out, rule conjI, fact truth, rule conjI, fact body_post, fact terminal)
  next
    assume private_branch: "m \<notin> dom G \<and> J m = Some K \<and> m \<in> ri_boundary_binders (ri_red_path (RIBRCong f M r d N)) \<and> n \<noteq> m \<and>
       ri_lts k G T Q (RIABOut a m K) R \<and> ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Yrecv \<and>
       ri_sc G T (RIPNew m K (RIPPar (RIPPar ?F R) Yrecv)) W"
    let ?Opened = "G(m := Some K)"
    from private_branch have mf: "m \<notin> dom G" and out: "ri_lts k G T Q (RIABOut a m K) R"
      and actual: "ri_proc_subst (G(n := Some K)) T ?Opened T (id(n := m)) RI_X X Yrecv"
      and mix: "ri_sc G T (RIPNew m K (RIPPar (RIPPar ?F R) Yrecv)) W" by blast+
    have fj: "finite (dom ?Opened)" by (rule ri_ctx_update_finite, fact fg)
    have ext: "ri_ctx_extends G ?Opened" by (rule ri_ctx_fresh_extend, fact mf)
    have dm: "?Opened m = Some K" by simp
    have lock_open: "?Opened (t h) = Some RINameKind" by (rule ri_ctx_extends_at[OF ext lock])
    have gm_open: "?Opened (c h) = Some RINameKind" by (rule ri_ctx_extends_at[OF ext gm])
    have trig_open: "\<forall>s. opt = Some s \<longrightarrow> ?Opened s = Some RINameKind" using trig ri_ctx_extends_at[OF ext] by blast
    have maux: "m \<notin> t ` set (h # hs)"
      using mf rows by auto
    have rnames: "ri_proc_names R \<subseteq> insert m (ri_proc_names Q)" by (rule ri_rc_b_bound_output_names, fact out)
    have rf: "t ` set (h # hs) \<inter> ri_proc_names R = {}" using qf rnames maux by blast
    have nf: "\<forall>s. opt = Some s \<longrightarrow> s \<notin> ri_proc_names R"
    proof (intro allI impI)
      fix s
      assume opt_at: "opt = Some s"
      have decl: "G s = Some RINameKind" using trigger opt_at by blast
      have pfree: "s \<notin> ri_proc_names P" using trigger opt_at by blast
      have sdom: "s \<in> dom G" by (rule domI, fact decl)
      have sm: "s \<noteq> m"
      proof
        assume eq: "s = m"
        have mdom: "m \<in> dom G" by (fact sdom[unfolded eq])
        show False by (rule notE[OF mf mdom])
      qed
      show "s \<notin> ri_proc_names R"
      proof
        assume mem: "s \<in> ri_proc_names R"
        have in_insert: "s \<in> insert m (ri_proc_names Q)"
          by (rule subsetD[OF rnames mem])
        have qmem: "s \<in> ri_proc_names Q"
          using in_insert sm by simp
        have pmem: "s \<in> ri_proc_names P" by (rule subsetD[OF qnames qmem])
        show False by (rule notE[OF pfree pmem])
      qed
    qed
    from ri_subst_fresh_decl[OF fj] obtain z where zf: "z \<notin> dom ?Opened" by (elim exE)
    note receive = ri_rc_b_received_name_sc[OF fg fj ft ext xf bf bx dm lock zf guard trig input_at actual]
    let ?Guard = "RIPNGuard (ri_ncond_rename (id(x := m)) g) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m))"
    have lock_dom: "t h \<in> dom G" using lock by auto
    from ri_rc_b_name_open_suffix[OF mf mix suffix lock_dom absent] obtain Vopen opened_records where
      opened_path: "ri_rc_b_record_path k ?Opened T (RIPPar (RIPPar ?F R) Yrecv) opened_records Vopen"
      and cores: "list_all2 (ri_rc_b_leaf_core (dom G)) (map ri_red_leaf post) (map ri_red_leaf opened_records)"
      and reclose: "ri_sc G T (RIPNew m K Vopen) V" and no_open: "\<not> ri_barb ?Opened T Vopen (t h)" by (elim exE conjE)
    have packet_wf: "ri_proc_wf ?Opened T (RIPPar ?F R)"
    proof -
      have rows_open: "\<forall>i\<in>set (h # hs). ?Opened (t i) = Some RINameKind \<and> ?Opened (c i) \<noteq> None" using rows ri_ctx_extends_at[OF ext] by (auto simp: dom_def)
      have fw: "ri_proc_wf ?Opened T ?F" by (rule ri_pack_outputs_wf[OF fj ft rows_open])
      have rw: "ri_proc_wf ?Opened T R" by (fact ri_lts_subject[OF out, unfolded ri_action_nctx.simps ri_action_vctx.simps])
      show ?thesis by (rule ri_colour_par_wf[OF fw rw])
    qed
    have initial_guard: "ri_sc ?Opened T (RIPPar (RIPPar ?F R) ?Guard) (RIPPar (RIPPar ?F R) Yrecv)" by (rule ri_sc_par_right, fact packet_wf, rule ri_sc.SCSym, fact receive)
    have tail_wf: "ri_proc_wf ?Opened T (ri_rc_b_name_tail opt m)" by (rule ri_rc_b_name_tail_wf[OF fj ft dm trig_open])
    note success_at = ri_rc_b_name_after_receive[where j=j, OF initial_guard rf inj dist zf gm_open tail_wf nf jf opened_path no_open]
    from success_at have assembled: "\<exists>Z. ri_nverdict ?Opened (ri_ncond_rename (id(x := m)) g) = RITrue \<and> ri_red_star k ?Opened T R Z \<and> ri_sc ?Opened T (RIPPar (?Packet m) Z) Vopen" by blast
    from assembled obtain Z where truth: "ri_nverdict ?Opened (ri_ncond_rename (id(x := m)) g) = RITrue" and body_post: "ri_red_star k ?Opened T R Z" and terminal: "ri_sc ?Opened T (RIPPar (?Packet m) Z) Vopen" by (elim exE conjE)
    have end_at: "ri_sc G T (RIPNew m K (RIPPar (?Packet m) Z)) V" by (rule ri_sc.SCTrans, rule ri_sc.SCNew, fact fg, fact ft, fact mf, fact terminal, fact reclose)
    show ?thesis by (rule exI[where x=Z], rule disjI2, rule conjI, fact mf, rule conjI, fact out, rule conjI, fact truth, rule conjI, fact body_post, fact end_at)
  qed
  from success obtain Z where result: "(G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_ncond_rename (id(x := m)) g) = RITrue \<and> ri_red_star k G T R Z \<and> ri_sc G T (RIPPar (?Packet m) Z) V) \<or>
     (m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and> ri_nverdict (G(m := Some K)) (ri_ncond_rename (id(x := m)) g) = RITrue \<and> ri_red_star k (G(m := Some K)) T R Z \<and> ri_sc G T (RIPNew m K (RIPPar (?Packet m) Z)) V)" by (elim exE)
  show ?thesis by (rule exI[where x=Q], rule exI[where x=R], rule exI[where x=m], rule exI[where x=Z], rule exI[where x=pre], rule exI[where x=r], rule exI[where x=post], rule exI[where x=S], rule exI[where x=W], rule exI[where x=f], rule exI[where x=M], rule exI[where x=d], rule exI[where x=N], rule conjI, fact split_at, rule conjI, fact prefix_path, rule conjI, fact receive_edge, rule conjI, fact suffix, rule conjI, fact body_pre, rule conjI, fact selected, fact result)
qed

end
