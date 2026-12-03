theory RI_Value_Head_Residual
  imports RI_Value_Head_Route
begin

lemma ri_demand_target_small_eq:
  assumes ok: "ri_demand_ok B T d" and extension: "ri_ctx_extends B G"
  shows "ri_demand_target G T d = ri_demand_target B T d"
proof (rule ext)
  fix x :: ri_vvar
  show "ri_demand_target G T d x = ri_demand_target B T d x"
  proof (cases "d x")
    case None
    show ?thesis unfolding ri_demand_target_def None by simp
  next
    case (Some a)
    from ok Some obtain D where dec: "B a = Some (RIValueKind D)" unfolding ri_demand_ok_def by blast
    have dec_big: "G a = Some (RIValueKind D)" by (rule ri_ctx_extends_at, fact extension, fact dec)
    have l: "ri_demand_target G T d x = Some D" by (rule ri_demand_target_new, fact Some, fact dec_big)
    have r: "ri_demand_target B T d x = Some D" by (rule ri_demand_target_new, fact Some, fact dec)
    show ?thesis by (rule trans, fact l, rule sym, fact r)
  qed
qed

lemma ri_vin_head_eq_dim:
  assumes h: "ri_vin_head_eq B T (RIPVIn e x P) L" and ext: "ri_ctx_extends B G"
    and dim: "ri_input_dim G e D"
  shows "ri_input_dim B e D"
proof -
  from h obtain f y F A where eq: "RIPVIn e x P = RIPVIn f y A" and df: "ri_input_dim B f F"
    unfolding ri_vin_head_eq_def by blast
  have fe: "f = e" using eq by (simp add: ri_proc.eq_iff)
  have big: "ri_input_dim G e F" by (rule ri_input_dim_weaken, fact df[unfolded fe], fact ext)
  have fd: "F = D" by (rule ri_input_dim_unique, fact big, fact dim)
  show ?thesis by (fact df[unfolded fe fd])
qed

text \<open>The canonical witness retains the original resource assignment
z, the actual input expression, a fresh value binder presentation of the
reference prefix, and a typed symbolic aggregate graph in the small base.
It does not identify indices having the same subject.\<close>
definition ri_vin_residual_at where
  "ri_vin_residual_at k B T L d A \<longleftrightarrow>
    (\<exists>e x D C z. L = RIPVIn e x C \<and> ri_input_dim B e D \<and> x \<notin> dom T \<and>
      inj_on z (ri_resources k e) \<and> z ` ri_resources k e \<inter> insert x (dom T) = {} \<and>
      d = ri_canonical_demand k e z \<and>
      ri_proc_subst B (T(x := Some D)) B (ri_demand_target B T d) id
        (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) C A)"

lemma ri_vin_residual_atI:
  assumes dim: "ri_input_dim B e D" and xf: "x \<notin> dom T" and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and graph: "ri_proc_subst B (T(x := Some D)) B (ri_demand_target B T (ri_canonical_demand k e z)) id
        (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) C A"
  shows "ri_vin_residual_at k B T (RIPVIn e x C) (ri_canonical_demand k e z) A"
  unfolding ri_vin_residual_at_def
  by (rule exI[where x=e], rule exI[where x=x], rule exI[where x=D], rule exI[where x=C], rule exI[where x=z],
      rule conjI, rule refl, rule conjI, fact dim, rule conjI, fact xf, rule conjI, fact inj, rule conjI, fact fr,
      rule conjI, rule refl, fact graph)

lemma ri_vin_residual_at_ok:
  assumes h: "ri_vin_residual_at k B T L d A"
  shows "ri_demand_ok B T d"
proof -
  from h obtain e x D z where dim: "ri_input_dim B e D" and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}" and eq: "d = ri_canonical_demand k e z"
    unfolding ri_vin_residual_at_def by blast
  have fresh: "z ` ri_resources k e \<inter> dom T = {}" using fr by auto
  show ?thesis unfolding eq by (rule ri_canonical_demand_ok, fact dim, fact inj, fact fresh)
qed

lemma ri_vin_residual_at_wf:
  assumes h: "ri_vin_residual_at k B T L d A"
  shows "ri_proc_wf B (ri_demand_target B T d) A"
  using h unfolding ri_vin_residual_at_def by (blast intro: ri_proc_subst_target)

lemma ri_vin_residual_base:
  fixes G :: "'d::fs ri_nctx"
  assumes he: "ri_vin_head_eq B T (RIPVIn e x P) L" and ext: "ri_ctx_extends B G"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T"
    and inj: "inj_on z (ri_resources k e)" and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and graph: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
  shows "\<exists>A. ri_vin_residual_at k B T L (ri_canonical_demand k e z) A \<and>
    ri_sc G (ri_demand_target G T (ri_canonical_demand k e z)) Q A"
proof -
  let ?d = "ri_canonical_demand k e z"
  let ?s = "RI_X(x := ri_aggregate k e (RI_X \<circ> z))"
  have small_dim: "ri_input_dim B e D" by (rule ri_vin_head_eq_dim, fact he, fact ext, fact dim)
  from ri_vin_head_eq_align[OF he xf small_dim] obtain C where eq: "L = RIPVIn e x C"
    and body: "ri_sc B (T(x := Some D)) P C" by (elim exE conjE)
  note fin = ri_sc_finite[OF body]
  have ft: "finite (dom T)" using fin[THEN conjunct2] unfolding ri_scope_dom_update by simp
  have fresh: "z ` ri_resources k e \<inter> dom T = {}" using fr by auto
  have ok: "ri_demand_ok B T ?d" by (rule ri_canonical_demand_ok, fact small_dim, fact inj, fact fresh)
  have target: "ri_demand_target G T ?d = ri_demand_target B T ?d" by (rule ri_demand_target_small_eq, fact ok, fact ext)
  from ri_canonical_receive_exists[OF small_dim ft inj fr ri_sc_target[OF body]] obtain A where
    small: "ri_proc_subst B (T(x := Some D)) B (ri_demand_target B T ?d) id ?s C A" by (elim exE)
  have pair: "ri_subst_pair G (T(x := Some D)) G (ri_demand_target G T ?d) id ?s"
    by (rule ri_proc_subst_pair, fact graph)
  have big: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T ?d) id ?s C A"
    by (rule ri_proc_subst_context_extension, fact small, fact pair, fact ext, simp add: ri_ctx_extends_def,
        fact ext, unfold target, simp add: ri_ctx_extends_def, simp add: ri_maps_agree_def)
  have big_body: "ri_sc G (T(x := Some D)) P C"
    by (rule ri_sc_weaken, fact body, rule ri_proc_wf_finite[THEN conjunct1], rule ri_proc_subst_source, fact graph,
        fact fin[THEN conjunct2], fact ext, simp add: ri_ctx_extends_def)
  have out: "ri_sc G (ri_demand_target G T ?d) Q A" by (rule ri_sc_subst, fact big_body, fact graph, fact big)
  have w: "ri_vin_residual_at k B T L ?d A" unfolding eq
    by (rule ri_vin_residual_atI, fact small_dim, fact xf, fact inj, fact fr, fact small)
  show ?thesis by (rule exI[where x=A], rule conjI, fact w, fact out)
qed

lemma ri_demand_packet_vout_tag:
  assumes ne: "zs \<noteq> []"
  shows "RITagVOut \<in> ri_active_tags (ri_demand_providers d u zs :: 'd::fs ri_proc)"
  using ne unfolding ri_demand_providers_def by (cases zs) (simp_all add: ri_test_list.simps)

lemma ri_demand_fill_provider_tag:
  fixes G :: "'d::fs ri_nctx"
  assumes sc: "ri_sc G T Q (RIPPar (ri_demand_providers d u zs) Q')"
    and ne: "set zs \<noteq> {}"
  shows "RITagVOut \<in> ri_active_tags Q"
proof -
  have nz: "zs \<noteq> []" using ne by auto
  have tag: "RITagVOut \<in> ri_active_tags (ri_demand_providers d u zs :: 'd ri_proc)"
    by (rule ri_demand_packet_vout_tag, fact nz)
  show ?thesis unfolding ri_active_tags_sc[OF sc] ri_active_tags_par using tag by simp
qed

text \<open>All original LTS cases. In particular LVFill cannot occur in a
source with one free value input leaf: its real provider SC entails an
active value-output tag, contradicting the singleton source view.\<close>
theorem ri_lts_single_vin_view_aux:
  fixes G :: "'d::fs ri_nctx"
  assumes edge: "ri_lts k G T P l Q" and eq: "l = RIADemand d"
    and ext: "ri_ctx_extends B G" and one: "ri_all_positions P = {i}"
    and view: "ri_vin_view B T P i (RIPVIn e x C)"
  shows "\<exists>A. ri_vin_residual_at k B T (RIPVIn e x C) d A \<and>
    ri_sc G (ri_demand_target G T d) Q A"
  using edge eq ext one view
proof (induction arbitrary: d i rule: ri_lts.induct)
  case LNIn show ?case using LNIn.prems(1) by simp
next
  case (LVIn G0 f D y T0 z k0 P0 Q0)
  have head: "ri_vin_head_eq B T0 (RIPVIn f y P0) (RIPVIn e x C)"
    using LVIn.prems(4) by (simp add: ri_vin_view_root)
  have deq: "d = ri_canonical_demand k0 f z" using LVIn.prems(1) by simp
  show ?case unfolding deq by (rule ri_vin_residual_base, fact head, fact LVIn.prems(2), fact LVIn.hyps(1),
      fact LVIn.hyps(2), fact LVIn.hyps(3), fact LVIn.hyps(4), fact LVIn.hyps(5))
next
  case LVOut show ?case using LVOut.prems(1) by simp
next
  case LNOut show ?case using LNOut.prems(1) by simp
next
  case (LPar k0 G0 T0 P0 l0 P1 R0)
  have req: "RITagVIn \<in> ri_active_tags P0"
    using ri_lts_required_tags[OF LPar.hyps(1), unfolded LPar.prems(1)] by simp
  from req obtain j where jm: "j \<in> ri_prefix_positions RITagVIn P0" unfolding ri_active_tags_def by blast
  have ja: "j \<in> ri_all_positions P0" unfolding ri_all_positions_member by (rule exI[where x=RITagVIn], fact jm)
  have left_at: "RIBLeft # j \<in> ri_all_positions (RIPPar P0 R0)"
    using ja unfolding ri_all_positions_par ri_path_prefix_def by auto
  have ix: "i = RIBLeft # j" using left_at LPar.prems(3) by simp
  have single: "ri_all_positions P0 = {j}" and emp: "ri_all_positions R0 = {}"
    using LPar.prems(3) ja unfolding ix ri_all_positions_par ri_path_prefix_def by auto+
  have cv: "ri_vin_view B T0 P0 j (RIPVIn e x C)" by (fact LPar.prems(4)[unfolded ix ri_vin_view_left])
  from LPar.IH[OF LPar.prems(1) LPar.prems(2) single cv] obtain A where w: "ri_vin_residual_at k0 B T0 (RIPVIn e x C) d A"
    and child: "ri_sc G0 (ri_demand_target G0 T0 d) P1 A" by (elim exE conjE)
  have passive_sc: "ri_sc G0 T0 R0 RIPZero" by (rule ri_all_positions_empty_sc, fact LPar.hyps(2), fact emp)
  have ok: "ri_demand_ok G0 T0 d" by (rule ri_lts_demand_ok, fact LPar.hyps(1)[unfolded LPar.prems(1)])
  note fin = ri_sc_finite[OF child]
  have pass_big: "ri_sc G0 (ri_demand_target G0 T0 d) R0 RIPZero"
    by (rule ri_sc_weaken, fact passive_sc, fact fin[THEN conjunct1], fact fin[THEN conjunct2], simp add: ri_ctx_extends_def,
        rule ri_demand_target_extends, fact ok)
  have out: "ri_sc G0 (ri_demand_target G0 T0 d) (RIPPar P1 R0) A"
    by (rule ri_sc.SCTrans, rule ri_sc.SCPar, fact child, fact pass_big, rule ri_sc_par_unit, rule ri_sc_target, fact child)
  show ?case by (rule exI[where x=A], rule conjI, fact w, fact out)
next
  case (LRes G0 T0 r0 k0 K0 P0 l0 P1)
  have pos: "i \<in> ri_all_positions (RIPNew r0 K0 P0)" by (rule ri_vin_view_position, fact LRes.prems(4))
  from pos obtain j where ix: "i = RIBBody # j" and jm: "j \<in> ri_all_positions P0"
    unfolding ri_all_positions_new ri_path_prefix_def by auto
  have single: "ri_all_positions P0 = {j}" using LRes.prems(3) jm unfolding ix ri_all_positions_new ri_path_prefix_def by auto
  have rb: "r0 \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact LRes.prems(2), fact LRes.hyps(3))
  have cv: "ri_vin_view B T0 P0 j (RIPVIn e x C)" by (fact LRes.prems(4)[unfolded ix ri_vin_view_new[OF rb]])
  have eg: "ri_ctx_extends B (G0(r0 := Some K0))" by (rule ri_receiver_ctx_extend, fact LRes.prems(2), fact LRes.hyps(3))
  from LRes.IH[OF LRes.prems(1) eg single cv] obtain A where w: "ri_vin_residual_at k0 B T0 (RIPVIn e x C) d A"
    and child: "ri_sc (G0(r0 := Some K0)) (ri_demand_target (G0(r0 := Some K0)) T0 d) P1 A" by (elim exE conjE)
  have ok: "ri_demand_ok G0 T0 d"
    using ri_lts_ok_label[OF LRes.hyps(6), unfolded LRes.prems(1) ri_action_wf.simps] by (rule conjunct1)
  have target: "ri_demand_target (G0(r0 := Some K0)) T0 d = ri_demand_target G0 T0 d"
    by (rule ri_demand_target_extend_name, fact ok, fact LRes.hyps(3))
  have small_ok: "ri_demand_ok B T0 d" by (rule ri_vin_residual_at_ok, fact w)
  have small_target: "ri_demand_target G0 T0 d = ri_demand_target B T0 d" by (rule ri_demand_target_small_eq, fact small_ok, fact LRes.prems(2))
  have aw: "ri_proc_wf B (ri_demand_target B T0 d) A" by (rule ri_vin_residual_at_wf, fact w)
  have fu: "finite (dom (ri_demand_target G0 T0 d))" by (rule ri_demand_target_finite, fact ok, fact LRes.hyps(2))
  have big: "ri_proc_wf G0 (ri_demand_target G0 T0 d) A"
    unfolding small_target by (rule ri_proc_wf_weaken, fact aw, fact LRes.hyps(1), fact fu[unfolded small_target], fact LRes.prems(2), simp add: ri_ctx_extends_def)
  have close: "ri_sc G0 (ri_demand_target G0 T0 d) (RIPNew r0 K0 P1) (RIPNew r0 K0 A)"
    by (rule ri_sc.SCNew, fact LRes.hyps(1), fact fu, fact LRes.hyps(3), fact child[unfolded target])
  have out: "ri_sc G0 (ri_demand_target G0 T0 d) (RIPNew r0 K0 P1) A"
    by (rule ri_sc.SCTrans, fact close, rule ri_sc_vacuous_new, fact big, fact LRes.hyps(3))
  show ?case by (rule exI[where x=A], rule conjI, fact w, fact out)
next
  case LOpen show ?case using LOpen.prems(1) by simp
next
  case (LCong G0 T0 P0 P1 k0 l0 P2 Q0)
  from ri_vin_view_sc_singleton[OF LCong.hyps(1) LCong.prems(2) LCong.prems(4) LCong.prems(3)] obtain j where
    single: "ri_all_positions P1 = {j}" and cv: "ri_vin_view B T0 P1 j (RIPVIn e x C)" by (elim exE conjE)
  from LCong.IH[OF LCong.prems(1) LCong.prems(2) single cv] obtain A where w: "ri_vin_residual_at k0 B T0 (RIPVIn e x C) d A"
    and child: "ri_sc G0 (ri_demand_target G0 T0 d) P2 A" by (elim exE conjE)
  note post = LCong.hyps(3)[unfolded LCong.prems(1) ri_action_nctx.simps ri_action_vctx.simps]
  have out: "ri_sc G0 (ri_demand_target G0 T0 d) Q0 A" by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact post, fact child)
  show ?case by (rule exI[where x=A], rule conjI, fact w, fact out)
next
  case LTau show ?case using LTau.prems(1) by simp
next
  case LVFill
  note src = ri_lts_ok_source[OF LVFill.hyps(8)]
  note whole = ri_vin_view_singleton_sc[OF src LVFill.prems(2) LVFill.prems(3) LVFill.prems(4)]
  note tags = ri_active_tags_sc[OF whole]
  note provider = ri_demand_fill_provider_tag[OF LVFill.hyps(6) LVFill.hyps(3)]
  have tag_at: "RITagVOut \<in> ri_active_tags (RIPVIn e x C)"
    unfolding tags[symmetric] ri_active_tags_par
    by (rule UnI2, fact provider)
  have impossible: "RITagVOut \<in> {RITagVIn}"
    using tag_at by (simp only: ri_active_tags_heads)
  have false_at: False using impossible by simp
  show ?case by (rule FalseE, fact false_at)
qed

theorem ri_isolated_vin_residual:
  fixes G :: "'d::fs ri_nctx"
  assumes edge: "ri_lts k G T (RIPVIn e x P) (RIADemand d) Q"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T"
    and pw: "ri_proc_wf G (T(x := Some D)) P"
  shows "\<exists>A. ri_vin_residual_at k G T (RIPVIn e x P) d A \<and>
    ri_sc G (ri_demand_target G T d) Q A"
proof -
  have he: "ri_vin_head_eq G T (RIPVIn e x P) (RIPVIn e x P)"
    by (rule ri_vin_head_eqI, fact dim, fact xf, rule ri_sc.SCRef, fact pw)
  have view: "ri_vin_view G T (RIPVIn e x P) [] (RIPVIn e x P)" by (simp add: ri_vin_view_root he)
  have ext: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have single: "ri_all_positions (RIPVIn e x P) = {[]}" by simp
  show ?thesis by (rule ri_lts_single_vin_view_aux, fact edge, rule refl, fact ext, fact single, fact view)
qed

end
