theory RI_RC_B_Name_Observer
  imports RI_RC_B_Value_Field RI_RC_A_Beta_Admin RI_Causal_Visible_Bound_Split
begin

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
  fixes G J :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G J :: "'d::fs ri_nctx"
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
  fixes G J :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
