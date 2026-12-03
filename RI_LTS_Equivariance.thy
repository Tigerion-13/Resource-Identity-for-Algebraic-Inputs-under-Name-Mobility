theory RI_LTS_Equivariance
  imports RI_Action_Equivariance
begin

text \<open>Transport the actual V-Fill substitution, selected enumeration,
provider decomposition and remainder together. The induction hypothesis
is the transported actual premise transition.\<close>
lemma ri_lts_vfill_move:
  fixes G :: "'d::fs ri_nctx"
  assumes s: "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (RIADemand (ri_demand_move p d)) (p \<bullet> P')"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and sub: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
  shows "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> RIPPar P Q)
      (RIADemand (ri_demand_move p (ri_demand_restrict d (dom d - set js)))) (p \<bullet> RIPPar R Q')"
proof -
  let ?G = "p \<bullet> G" let ?T = "p \<bullet> T"
  let ?d = "ri_demand_move p d" let ?u = "ri_bimap p p u"
  let ?js = "map (\<lambda>x. p \<bullet> x) js"
  let ?J = "set ?js"
  let ?r = "ri_demand_restrict d (dom d - set js)"
  let ?r' = "ri_demand_restrict ?d (dom ?d - ?J)"
  have set_eq: "?J = (\<lambda>x. p \<bullet> x) ` set js" by simp
  have sel_eq: "ri_demand_move p (ri_demand_restrict d (set js)) = ri_demand_restrict ?d ?J"
    by (subst set_eq, rule ri_demand_move_restrict)
  have rem_eq: "ri_demand_move p ?r = ?r'"
    by (subst set_eq, rule ri_demand_move_remainder)
  have dist': "distinct ?js" by (rule ri_boundary_perm_distinct, rule dist)
  have ne': "?J \<noteq> {}" unfolding set_eq using ne by auto
  have proper': "?J \<subset> dom ?d" unfolding set_eq ri_demand_move_dom
    by (rule ri_boundary_perm_proper, rule proper)
  have wf: "ri_proc_wf G T (RIPPar P Q)" by (rule ri_lts_ok_source, rule form)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], rule wf)
  have pay0: "ri_demand_assignment ?G ?T (ri_demand_move p (ri_demand_restrict d (set js))) ?u"
    by (rule ri_demand_assignment_move, rule pay, rule ft)
  have pay': "ri_demand_assignment ?G ?T (ri_demand_restrict ?d ?J) ?u"
    by (fact pay0[unfolded sel_eq])
  have incl: "set js \<subseteq> dom (ri_demand_restrict d (set js))"
    unfolding ri_demand_restrict_dom using proper by blast
  have prov0: "ri_demand_providers (ri_demand_move p (ri_demand_restrict d (set js))) ?u ?js =
      p \<bullet> (ri_demand_providers (ri_demand_restrict d (set js)) u js :: 'd ri_proc)"
    by (rule ri_demand_providers_move, rule incl)
  have prov: "ri_demand_providers (ri_demand_restrict ?d ?J) ?u ?js =
      p \<bullet> (ri_demand_providers (ri_demand_restrict d (set js)) u js :: 'd ri_proc)"
    by (fact prov0[unfolded sel_eq])
  have sc0: "ri_sc ?G ?T (p \<bullet> Q) (p \<bullet> RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    by (rule ri_sc_perm_forward, rule sc)
  have sc': "ri_sc ?G ?T (p \<bullet> Q) (RIPPar (ri_demand_providers (ri_demand_restrict ?d ?J) ?u ?js) (p \<bullet> Q'))"
    by (subst prov, fact sc0[unfolded ri_proc.perm_simps])
  have sub0: "ri_proc_subst ?G (p \<bullet> ri_demand_target G T d) ?G (p \<bullet> ri_demand_target G T ?r)
       (ri_bimap p p id) (ri_bimap p p (ri_demand_subst (set js) u)) (p \<bullet> P') (p \<bullet> R)"
    by (rule ri_proc_subst_bimap, rule sub)
  have sub': "ri_proc_subst ?G (ri_demand_target ?G ?T ?d) ?G (ri_demand_target ?G ?T ?r')
       id (ri_demand_subst ?J ?u) (p \<bullet> P') (p \<bullet> R)"
  proof -
    have ctx_eq: "ri_demand_target ?G ?T ?r' = p \<bullet> ri_demand_target G T ?r"
      by (subst rem_eq[symmetric], rule ri_demand_target_move)
    have map_eq: "ri_bimap p p (ri_demand_subst (set js) u) = ri_demand_subst ?J ?u"
      by (subst set_eq, rule ri_demand_subst_move)
    show ?thesis
      by (subst ctx_eq, subst ri_demand_target_move,
          fact sub0[unfolded ri_bimap_diag_id map_eq])
  qed
  have form0: "ri_lts_ok ?G ?T (p \<bullet> RIPPar P Q) (ri_action_move p (RIADemand ?r)) (p \<bullet> RIPPar R Q')"
    by (rule ri_lts_ok_move, rule form)
  have form': "ri_lts_ok ?G ?T (RIPPar (p \<bullet> P) (p \<bullet> Q)) (RIADemand ?r') (RIPPar (p \<bullet> R) (p \<bullet> Q'))"
    by (fact form0[unfolded ri_proc.perm_simps ri_action_move.simps rem_eq])
  show ?thesis unfolding ri_proc.perm_simps rem_eq
    by (rule ri_lts.LVFill, rule s, rule dist', rule ne', rule proper', rule pay', rule sc', rule sub', rule form')
qed

lemma ri_lts_move_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes step: "ri_lts k G T P l Q"
  shows "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_action_move p l) (p \<bullet> Q)"
  using step
proof (induction rule: ri_lts.induct)
  case LNIn
  note form = ri_lts_ok_move[where p=p, OF LNIn.hyps(3)]
  show ?case unfolding ri_proc.perm_simps ri_action_move.simps permute_pure
    by (rule ri_lts.LNIn, rule ri_ctx_decl_perm, rule LNIn.hyps(1),
        rule ri_ctx_absent_perm, rule LNIn.hyps(2),
        rule form[unfolded ri_proc.perm_simps ri_action_move.simps permute_pure])
next
  case (LVIn G0 e D x T0 z k0 P0 Q0)
  have wf: "ri_proc_wf G0 T0 (RIPVIn e x P0)" by (rule ri_lts_ok_source, rule LVIn.hyps(6))
  have fg: "finite (dom G0)" by (rule ri_proc_wf_finite[THEN conjunct1], rule wf)
  have deq: "ri_canonical_demand k0 (p \<bullet> e) (\<lambda>r. p \<bullet> z r) = ri_demand_move p (ri_canonical_demand k0 e z)"
    by (rule ri_canonical_demand_move, rule LVIn.hyps(3))
  have ok0: "ri_lts_ok (p \<bullet> G0) (p \<bullet> T0) (p \<bullet> RIPVIn e x P0)
       (ri_action_move p (RIADemand (ri_canonical_demand k0 e z))) (p \<bullet> Q0)"
    by (rule ri_lts_ok_move, rule LVIn.hyps(6))
  have ok: "ri_lts_ok (p \<bullet> G0) (p \<bullet> T0) (RIPVIn (p \<bullet> e) (p \<bullet> x) (p \<bullet> P0))
       (RIADemand (ri_canonical_demand k0 (p \<bullet> e) (\<lambda>r. p \<bullet> z r))) (p \<bullet> Q0)"
    unfolding deq by (fact ok0[unfolded ri_proc.perm_simps ri_action_move.simps])
  have st: "ri_lts k0 (p \<bullet> G0) (p \<bullet> T0) (RIPVIn (p \<bullet> e) (p \<bullet> x) (p \<bullet> P0))
       (RIADemand (ri_canonical_demand k0 (p \<bullet> e) (\<lambda>r. p \<bullet> z r))) (p \<bullet> Q0)"
    by (rule ri_lts.LVIn,
        rule ri_input_dim_perm_forward, rule fg, rule LVIn.hyps(1),
        rule ri_ctx_absent_perm, rule LVIn.hyps(2),
        rule ri_canonical_binder_move_inj, rule LVIn.hyps(3),
        rule ri_canonical_binder_move_fresh, rule LVIn.hyps(4),
        rule ri_canonical_receive_move, rule LVIn.hyps(3), rule LVIn.hyps(5), rule ok)
  show ?case unfolding ri_proc.perm_simps ri_action_move.simps by (fact st[unfolded deq])
next
  case (LVOut G0 a D T0 v k0)
  note form = ri_lts_ok_move[where p=p, OF LVOut.hyps(3)]
  have wf: "ri_proc_wf G0 T0 (RIPVOut a v :: 'd ri_proc)" by (rule ri_lts_ok_source, rule LVOut.hyps(3))
  have ft: "finite (dom T0)" by (rule ri_proc_wf_finite[THEN conjunct2], rule wf)
  show ?case unfolding ri_proc.perm_simps ri_action_move.simps
    by (rule ri_lts.LVOut, rule ri_ctx_decl_perm, rule LVOut.hyps(1),
        rule ri_value_adm_perm_forward, rule ft, rule LVOut.hyps(2),
        rule form[unfolded ri_proc.perm_simps ri_action_move.simps])
next
  case LNOut
  note form = ri_lts_ok_move[where p=p, OF LNOut.hyps(3)]
  show ?case unfolding ri_proc.perm_simps ri_action_move.simps
    by (rule ri_lts.LNOut, rule ri_ctx_decl_perm, rule LNOut.hyps(1),
        rule ri_ctx_decl_perm, rule LNOut.hyps(2),
        rule form[unfolded ri_proc.perm_simps ri_action_move.simps])
next
  case LPar
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_lts_par_intro, rule LPar.IH, rule ri_proc_wf_perm_forward, rule LPar.hyps(2))
next
  case (LRes G0 T0 n k0 K P0 l0 P1)
  have no: "p \<bullet> n \<notin> ri_action_names (ri_action_move p l0)"
  proof (rule notI)
    assume mem: "p \<bullet> n \<in> ri_action_names (ri_action_move p l0)"
    have im: "p \<bullet> n \<in> (\<lambda>a. p \<bullet> a) ` ri_action_names l0"
      by (fact mem[unfolded ri_action_names_move])
    have orig: "n \<in> ri_action_names l0"
      by (rule ri_boundary_perm_mem[THEN iffD1], rule im)
    show False by (rule notE, rule LRes.hyps(5), rule orig)
  qed
  have ok: "ri_lts_ok (p \<bullet> G0) (p \<bullet> T0) (p \<bullet> RIPNew n K P0) (ri_action_move p l0) (p \<bullet> RIPNew n K P1)"
    by (rule ri_lts_ok_move, rule LRes.hyps(6))
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_lts.LRes, rule ri_ctx_perm_finite, rule LRes.hyps(1),
        rule ri_ctx_perm_finite, rule LRes.hyps(2), rule ri_ctx_absent_perm, rule LRes.hyps(3),
        rule LRes.IH[unfolded ri_ctx_update_perm], rule no, rule ok[unfolded ri_proc.perm_simps permute_pure])
next
  case (LOpen n G0 a k0 K T0 P0 P1)
  note form = ri_lts_ok_move[where p=p, OF LOpen.hyps(4)]
  have ne: "p \<bullet> a \<noteq> p \<bullet> n"
  proof (rule notI)
    assume eq: "p \<bullet> a = p \<bullet> n"
    have orig: "a = n" by (rule ri_boundary_perm_eq[THEN iffD1], rule eq)
    show False by (rule notE, rule LOpen.hyps(2), rule orig)
  qed
  show ?case unfolding ri_proc.perm_simps ri_action_move.simps permute_pure
    by (rule ri_lts.LOpen, rule ri_ctx_absent_perm, rule LOpen.hyps(1), rule ne,
        rule LOpen.IH[unfolded ri_ctx_update_perm ri_action_move.simps],
        rule form[unfolded ri_proc.perm_simps ri_action_move.simps permute_pure])
next
  case LCong
  show ?case
    by (rule ri_lts.LCong, rule ri_sc_perm_forward, rule LCong.hyps(1), rule LCong.IH,
        unfold ri_action_nctx_move ri_action_vctx_move, rule ri_sc_perm_forward, rule LCong.hyps(3),
        rule ri_lts_ok_move, rule LCong.hyps(4))
next
  case LTau
  show ?case unfolding ri_action_move.simps
    by (rule ri_red_lts_tau, rule ri_red_perm_forward, rule LTau.hyps(1))
next
  case LVFill
  show ?case unfolding ri_action_move.simps
    by (rule ri_lts_vfill_move, rule LVFill.IH[unfolded ri_action_move.simps],
        rule LVFill.hyps(2), rule LVFill.hyps(3), rule LVFill.hyps(4), rule LVFill.hyps(5),
        rule LVFill.hyps(6), rule LVFill.hyps(7), rule LVFill.hyps(8))
qed

lemma ri_lts_move_iff:
  "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_action_move p l) (p \<bullet> Q) \<longleftrightarrow> ri_lts k G T P l Q"
proof (rule iffI)
  assume st: "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_action_move p l) (p \<bullet> Q)"
  have moved: "ri_lts k ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> P))
       (ri_action_move (-p) (ri_action_move p l)) ((-p) \<bullet> (p \<bullet> Q))"
    by (rule ri_lts_move_forward, rule st)
  show "ri_lts k G T P l Q" by (fact moved[unfolded permute_minus_cancel ri_action_move_inverse])
next
  assume st: "ri_lts k G T P l Q"
  show "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_action_move p l) (p \<bullet> Q)"
    by (rule ri_lts_move_forward, rule st)
qed

end
