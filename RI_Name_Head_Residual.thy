theory RI_Name_Head_Residual
  imports RI_Name_Head_Route
begin

lemma ri_nin_view_body_wf:
  assumes view: "ri_nin_view B T P i (RIPNIn a n K A)" and nf: "n \<notin> dom B"
  shows "ri_proc_wf (B(n := Some K)) T A"
proof -
  from view obtain L where eq: "ri_nin_head_eq B T L (RIPNIn a n K A)"
    unfolding ri_nin_view_def by blast
  have head: "ri_nin_head_eq B T (RIPNIn a n K A) L" by (rule ri_nin_head_eq_sym, fact eq)
  from ri_nin_head_eq_align[OF head nf] obtain X where sc: "ri_sc (B(n := Some K)) T A X" by blast
  show ?thesis by (rule ri_sc_source, fact sc)
qed

text \<open>The fixed small environment B is retained across all active
restriction frames. Only the raw action binder is added to B. The
continuation is not assumed equal to the actual derivative: SC of the
actual derivative is proved by induction over every original LTS rule.\<close>
lemma ri_lts_single_nin_view_aux:
  fixes G :: "'d::fs ri_nctx"
  assumes edge: "ri_lts k G T P l Q" and eq: "l = RIANIn a n K"
    and ext: "ri_ctx_extends B G" and one: "ri_all_positions P = {i}"
    and view: "ri_nin_view B T P i (RIPNIn a n K A)"
  shows "ri_sc (G(n := Some K)) T Q A"
  using edge eq ext one view
proof (induction arbitrary: a n K i rule: ri_lts.induct)
  case (LNIn G0 a0 n0 T0 K0 P0 k0)
  have aa: "a0 = a" and nn: "n0 = n" and kk: "K0 = K" using LNIn.prems(1) by simp_all
  have head: "ri_nin_head_eq B T0 (RIPNIn a n K P0) (RIPNIn a n K A)"
    using LNIn.prems(4) unfolding aa nn kk by (simp add: ri_nin_view_root)
  have nf: "n \<notin> dom G0" by (fact LNIn.hyps(2)[unfolded nn])
  have nb: "n \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact LNIn.prems(2), fact nf)
  have small: "ri_sc (B(n := Some K)) T0 P0 A" by (rule ri_nin_head_eq_body, fact head, fact nb)
  note fin = ri_proc_wf_finite[OF ri_lts_ok_target[OF LNIn.hyps(3)], unfolded ri_action_nctx.simps ri_action_vctx.simps nn kk]
  show ?case by (rule ri_sc_weaken, fact small, fact fin[THEN conjunct1], fact fin[THEN conjunct2],
      rule ri_ctx_extends_update_same, fact LNIn.prems(2), simp add: ri_ctx_extends_def)
next
  case LVIn show ?case using LVIn.prems(1) by simp
next
  case LVOut show ?case using LVOut.prems(1) by simp
next
  case LNOut show ?case using LNOut.prems(1) by simp
next
  case (LPar k0 G0 T0 P0 l0 P1 R0)
  have req: "RITagNIn \<in> ri_active_tags P0"
    using ri_lts_required_tags[OF LPar.hyps(1), unfolded LPar.prems(1)] by simp
  from req obtain j where jm: "j \<in> ri_prefix_positions RITagNIn P0" unfolding ri_active_tags_def by blast
  have ja: "j \<in> ri_all_positions P0" unfolding ri_all_positions_member by (rule exI[where x=RITagNIn], fact jm)
  have left_at: "RIBLeft # j \<in> ri_all_positions (RIPPar P0 R0)"
    using ja unfolding ri_all_positions_par ri_path_prefix_def by auto
  have ix: "i = RIBLeft # j" using left_at LPar.prems(3) by simp
  have one: "ri_all_positions P0 = {j}" and emp: "ri_all_positions R0 = {}"
    using LPar.prems(3) ja unfolding ix ri_all_positions_par ri_path_prefix_def by auto+
  have child_view: "ri_nin_view B T0 P0 j (RIPNIn a n K A)" by (fact LPar.prems(4)[unfolded ix ri_nin_view_left])
  have child: "ri_sc (G0(n := Some K)) T0 P1 A"
    by (rule LPar.IH, fact LPar.prems(1), fact LPar.prems(2), fact one, fact child_view)
  have pass: "ri_sc G0 T0 R0 RIPZero" by (rule ri_all_positions_empty_sc, fact LPar.hyps(2), fact emp)
  have nf: "n \<notin> dom G0" using ri_lts_ok_label[OF LPar.hyps(5), unfolded LPar.prems(1) ri_action_wf.simps] by (rule conjunct2)
  note fin = ri_sc_finite[OF child]
  have pass_big: "ri_sc (G0(n := Some K)) T0 R0 RIPZero"
    by (rule ri_sc_weaken, fact pass, fact fin[THEN conjunct1], fact fin[THEN conjunct2],
        rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
  show ?case by (rule ri_sc.SCTrans, rule ri_sc.SCPar, fact child, fact pass_big,
      rule ri_sc_par_unit, rule ri_sc_target, fact child)
next
  case (LRes G0 T0 r0 k0 L0 P0 l0 P1)
  have pos: "i \<in> ri_all_positions (RIPNew r0 L0 P0)" by (rule ri_nin_view_position, fact LRes.prems(4))
  from pos obtain j where ix: "i = RIBBody # j" and jm: "j \<in> ri_all_positions P0"
    unfolding ri_all_positions_new ri_path_prefix_def by auto
  have one: "ri_all_positions P0 = {j}" using LRes.prems(3) jm unfolding ix ri_all_positions_new ri_path_prefix_def by auto
  have rb: "r0 \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact LRes.prems(2), fact LRes.hyps(3))
  have child_view: "ri_nin_view B T0 P0 j (RIPNIn a n K A)"
    by (fact LRes.prems(4)[unfolded ix ri_nin_view_new[OF rb]])
  have eg: "ri_ctx_extends B (G0(r0 := Some L0))"
    using LRes.prems(2) LRes.hyps(3) unfolding ri_ctx_extends_def dom_def by (auto simp: fun_upd_apply)
  have child: "ri_sc ((G0(r0 := Some L0))(n := Some K)) T0 P1 A"
    by (rule LRes.IH, fact LRes.prems(1), fact eg, fact one, fact child_view)
  have rn: "r0 \<noteq> n" using LRes.hyps(5)[unfolded LRes.prems(1) ri_action_names.simps] by simp
  have env: "(G0(r0 := Some L0))(n := Some K) = (G0(n := Some K))(r0 := Some L0)"
    by (rule ri_sc_update_comm, fact rn)
  have rf: "r0 \<notin> dom (G0(n := Some K))" using rn LRes.hyps(3) unfolding ri_scope_dom_update by simp
  have nf: "n \<notin> dom G0" using ri_lts_ok_label[OF LRes.hyps(6), unfolded LRes.prems(1) ri_action_wf.simps] by (rule conjunct2)
  have nb: "n \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact LRes.prems(2), fact nf)
  have aw: "ri_proc_wf (B(n := Some K)) T0 A" by (rule ri_nin_view_body_wf, fact child_view, fact nb)
  have fg: "finite (dom (G0(n := Some K)))" by (rule ri_ctx_update_finite, fact LRes.hyps(1))
  have big: "ri_proc_wf (G0(n := Some K)) T0 A"
    by (rule ri_proc_wf_weaken, fact aw, fact fg, fact LRes.hyps(2), rule ri_ctx_extends_update_same, fact LRes.prems(2), simp add: ri_ctx_extends_def)
  have close: "ri_sc (G0(n := Some K)) T0 (RIPNew r0 L0 P1) (RIPNew r0 L0 A)"
    by (rule ri_sc.SCNew, fact fg, fact LRes.hyps(2), fact rf, fact child[unfolded env])
  show ?case by (rule ri_sc.SCTrans, fact close, rule ri_sc_vacuous_new, fact big, fact rf)
next
  case LOpen show ?case using LOpen.prems(1) by simp
next
  case (LCong G0 T0 P0 P1 k0 l0 P2 Q0)
  from ri_nin_view_sc_singleton[OF LCong.hyps(1) LCong.prems(2) LCong.prems(4) LCong.prems(3)] obtain j where
    one: "ri_all_positions P1 = {j}" and view: "ri_nin_view B T0 P1 j (RIPNIn a n K A)" by (elim exE conjE)
  have child: "ri_sc (G0(n := Some K)) T0 P2 A"
    by (rule LCong.IH, fact LCong.prems(1), fact LCong.prems(2), fact one, fact view)
  note post = LCong.hyps(3)[unfolded LCong.prems(1) ri_action_nctx.simps ri_action_vctx.simps]
  show ?case by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact post, fact child)
next
  case LTau show ?case using LTau.prems(1) by simp
next
  case LVFill show ?case using LVFill.prems(1) by simp
qed

text \<open>Exact inversion of an actual isolated name-input edge. The
reference binder is refreshed to the actual raw action binder, and the
actual derivative is congruent to that exact continuation.\<close>
theorem ri_isolated_nin_residual_same:
  fixes G :: "'d::fs ri_nctx"
  assumes edge: "ri_lts k G T (RIPNIn a n K P) (RIANIn a n K) Q"
    and pw: "ri_proc_wf (G(n := Some K)) T P"
  shows "ri_sc (G(n := Some K)) T Q P"
proof -
  note label = ri_lts_label[OF edge, unfolded ri_action_wf.simps]
  have rel: "ri_nin_head_eq G T (RIPNIn a n K P) (RIPNIn a n K P)"
    by (rule ri_nin_head_eqI, fact label[THEN conjunct1], fact label[THEN conjunct2], rule ri_sc.SCRef, fact pw)
  have view: "ri_nin_view G T (RIPNIn a n K P) [] (RIPNIn a n K P)" by (simp add: ri_nin_view_root rel)
  have ext: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have one: "ri_all_positions (RIPNIn a n K P) = {[]}" by simp
  show ?thesis by (rule ri_lts_single_nin_view_aux, fact edge, rule refl, fact ext, fact one, fact view)
qed

theorem ri_isolated_nin_residual:
  fixes G :: "'d::fs ri_nctx"
  assumes edge: "ri_lts k G T (RIPNIn a b K P) (RIANIn a n K) Q"
    and bf: "b \<notin> dom G" and pw: "ri_proc_wf (G(b := Some K)) T P"
  shows "ri_sc (G(n := Some K)) T Q ((atom b \<rightleftharpoons> atom n) \<bullet> P)"
proof -
  note label = ri_lts_label[OF edge, unfolded ri_action_wf.simps]
  have nf: "n \<notin> dom G" by (fact label[THEN conjunct2])
  let ?p = "(atom b \<rightleftharpoons> atom n)"
  have alpha: "RIPNIn a b K P = RIPNIn a n K (?p \<bullet> P)" by (rule ri_nin_typed_alpha, fact pw, fact nf)
  note fin = ri_proc_wf_finite[OF ri_lts_source[OF edge]]
  note fixed_at = ri_name_swap_outer[OF fin[THEN conjunct1] fin[THEN conjunct2] bf nf]
  have pn: "?p \<bullet> b = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have body: "ri_proc_wf (G(n := Some K)) T (?p \<bullet> P)"
    by (fact ri_proc_wf_perm_forward[where p="?p", OF pw, unfolded ri_ctx_update_perm fixed_at pn])
  show ?thesis by (rule ri_isolated_nin_residual_same, fact edge[unfolded alpha], fact body)
qed

end
