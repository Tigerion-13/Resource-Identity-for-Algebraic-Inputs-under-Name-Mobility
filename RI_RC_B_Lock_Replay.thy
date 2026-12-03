theory RI_RC_B_Lock_Replay
  imports RI_RC_B_Lock_Repack
begin

lemma ri_rc_b_gate_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes pw: "ri_proc_wf G T P"
    and rows: "\<forall>j\<in>set (h # hs). G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and gm: "G (c h) = Some K" and bf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body A"
  shows "ri_red k G T
    (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (RIPNIn (t h) b K Body))
    (RIPPar (ri_pack_outputs c t hs) (RIPPar A P))"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?L = "RIPNOut (t h) (c h) :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b K Body"
  have ch: "G (t h) = Some RINameKind" using rows by simp
  have local_edge: "ri_red k G T (RIPPar ?L ?Gate) A"
    by (rule ri_red.Prim, rule ri_prim.NCom, fact ch, fact gm, fact bf, fact graph)
  note parts = ri_completion_wf_par_components[OF ri_red_source[OF local_edge]]
  note fin = ri_proc_wf_finite[OF pw]
  have tail_rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None" using rows by simp
  have fw: "ri_proc_wf G T ?F" by (rule ri_pack_outputs_wf, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact tail_rows)
  have fp: "ri_proc_wf G T (RIPPar ?F P)" by (rule ri_colour_par_wf, fact fw, fact pw)
  have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
  have pre: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) ?Gate) (RIPPar (RIPPar ?L ?Gate) (RIPPar ?F P))"
    unfolding ri_pack_outputs.simps by (rule ri_pack_acquire_shuffle, fact parts[THEN conjunct1], fact fw, fact pw, fact parts[THEN conjunct2])
  have edge: "ri_red k G T (RIPPar (RIPPar ?L ?Gate) (RIPPar ?F P)) (RIPPar A (RIPPar ?F P))"
    by (rule ri_red.ActLeft, fact local_edge, fact fp)
  have post: "ri_sc G T (RIPPar A (RIPPar ?F P)) (RIPPar ?F (RIPPar A P))"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact aw, fact fw, fact pw,
        rule ri_sc.SCTrans, rule ri_sc_par_left, rule ri_sc_par_comm_wf, fact aw, fact fw, fact pw,
        rule ri_sc_par_assoc_wf, fact fw, fact aw, fact pw)
  show ?thesis by (rule ri_red.RedCong, fact pre, fact edge, fact post)
qed

lemma ri_rc_b_restrict_star_forward:
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and path: "ri_red_star k (ri_pack_open_env J H c hs) T P Q"
  shows "ri_red_star k J T (ri_pack_restrict H c hs P) (ri_pack_restrict H c hs Q)"
  using path
proof (induction rule: rtranclp_induct)
  case base show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step A B)
  have edge: "ri_red k J T (ri_pack_restrict H c hs A) (ri_pack_restrict H c hs B)"
    by (rule ri_pack_restrict_red_forward, fact fj, fact ft, fact dist, fact inj, fact dis, fact decl, fact step.hyps(2))
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, fact step.IH, fact edge)
qed

text \<open>Source success is a constructive replay. Even if there are no
  acquisitions, the final lock reception is a genuine reduction, so an
  initial SC presentation can be transported into that edge.\<close>
theorem ri_rc_b_locked_source_replay:
  fixes J :: "'d::fs ri_nctx"
  assumes le: "L = ri_pack_open_env J H c hs"
    and fj: "finite (dom J)" and ft: "finite (dom T)"
    and dc: "distinct hs" and ic: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>j\<in>set hs. H j \<noteq> None"
    and plan: "ri_pack_acquire_plan L T c t rs Z (RIPNIn (t h) b K Body)"
    and pw: "ri_proc_wf L T P"
    and rows: "\<forall>j\<in>set (h # hs). L (t j) = Some RINameKind \<and> L (c j) \<noteq> None"
    and sub: "set rs \<subseteq> set hs"
    and gm: "L (c h) = Some K" and bf: "b \<notin> dom L"
    and graph: "ri_proc_subst (L(b := Some K)) T L T (id(b := c h)) RI_X Body A"
    and pre: "ri_sc J T S (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z))"
  shows "ri_red_star k J T S (ri_pack_process H c t hs (RIPPar A P))"
proof -
  let ?F = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b K Body"
  let ?Start = "ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) Z)"
  let ?End = "ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) ?Gate)"
  have sub0: "set rs \<subseteq> set (h # hs)" using sub by auto
  have acq: "ri_red_star k L T (RIPPar (RIPPar ?F P) Z) (RIPPar (RIPPar ?F P) ?Gate)"
    by (rule ri_pack_acquire_plan_run, fact plan, fact pw, fact rows, fact sub0)
  have opened_edge: "ri_red k L T (RIPPar (RIPPar ?F P) ?Gate) (RIPPar (ri_pack_outputs c t hs) (RIPPar A P))"
    by (rule ri_rc_b_gate_forward, fact pw, fact rows, fact gm, fact bf, fact graph)
  have run: "ri_red_star k J T ?Start ?End"
    by (rule ri_rc_b_restrict_star_forward, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact acq[unfolded le])
  have edge: "ri_red k J T ?End (ri_pack_process H c t hs (RIPPar A P))" unfolding ri_pack_process_def
    by (rule ri_pack_restrict_red_forward, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact opened_edge[unfolded le])
  from ri_rc_b_star_from_sc[OF pre run] obtain W where wrun: "ri_red_star k J T S W"
    and sc: "ri_sc J T W ?End" by (elim exE conjE)
  have final_edge: "ri_red k J T W (ri_pack_process H c t hs (RIPPar A P))"
    by (rule ri_red.RedCong, fact sc, fact edge, rule ri_sc.SCRef, rule ri_red_subject, fact edge)
  show ?thesis by (rule rtranclp.rtrancl_into_rtrancl, fact wrun, fact final_edge)
qed

text \<open>Discharge a fresh public lock from the terminal EWBC edge by
  an exact restriction context and vacuous restriction SC. This does
  not assume EWBC strengthening or administrative contraction.\<close>
lemma ri_rc_b_ewbc_drop_lock:
  fixes J :: "'d::fs ri_nctx"
  assumes ew: "ri_ewbc k (J(l := Some K)) T P Q"
    and pw: "ri_proc_wf J T P" and qw: "ri_proc_wf J T Q"
    and lf: "l \<notin> dom J"
  shows "ri_ewbc k J T P Q"
proof -
  note fin = ri_proc_wf_finite[OF pw]
  have closed: "ri_ewbc k J T (RIPNew l K P) (RIPNew l K Q)"
    by (rule ri_pack_ewbc_public_new, fact ew, fact lf, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  have lp: "ri_sc J T (RIPNew l K P) P" by (rule ri_sc_vacuous_new, fact pw, fact lf)
  have rq: "ri_sc J T (RIPNew l K Q) Q" by (rule ri_sc_vacuous_new, fact qw, fact lf)
  show ?thesis by (rule ri_pack_ewbc_sc_replace, fact closed, fact lp, fact rq)
qed

end
