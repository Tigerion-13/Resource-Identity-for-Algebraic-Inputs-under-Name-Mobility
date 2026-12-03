theory RI_Pack_Acquisition_Outer
  imports RI_Pack_Acquisition_Replay
begin

text \<open>Reflection from an arbitrary SC presentation of a sealed body.
  The reflexive case preserves the initial SC, not an artificial step.\<close>
lemma ri_pack_restrict_star_reflect_from_sc:
  fixes J :: "'d::fs ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and pre: "ri_sc J T (ri_pack_restrict H c hs P) S"
    and path: "ri_red_star k J T S V"
  shows "\<exists>A. ri_red_star k (ri_pack_open_env J H c hs) T P A \<and>
    ri_sc J T (ri_pack_restrict H c hs A) V"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, fact pre)
next
  case (step W V)
  from step.IH obtain A where run: "ri_red_star k (ri_pack_open_env J H c hs) T P A"
    and sc: "ri_sc J T (ri_pack_restrict H c hs A) W" by (elim exE conjE)
  have edge: "ri_red k J T (ri_pack_restrict H c hs A) V"
    by (rule ri_red.RedCong, fact sc, fact step.hyps(2), rule ri_sc.SCRef, rule ri_red_subject, fact step.hyps(2))
  from ri_pack_restrict_red_reflect[OF fj ft dist inj dis decl edge] obtain B where
    e: "ri_red k (ri_pack_open_env J H c hs) T A B"
    and sc0: "ri_sc J T (ri_pack_restrict H c hs B) V" by (elim exE conjE)
  show ?case by (rule exI[where x=B], rule conjI, rule rtranclp.rtrancl_into_rtrancl, fact run, fact e, fact sc0)
qed

lemma ri_pack_pending_outer_sc:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and zw: "ri_proc_wf (ri_pack_env G H t) T Z"
  shows "ri_sc (ri_pack_env G H t) T (RIPPar Z (ri_pack_process H c t hs P))
    (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z))"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  note layout = ri_pack_open_layout[OF cp tok dist sets]
  have fw: "ri_proc_wf ?L T ?F" by (rule ri_pack_outputs_wf, fact layout(6), fact layout(2), fact layout(8))
  have fp: "ri_proc_wf ?L T (RIPPar ?F P)"
    by (rule ri_proc_wf.WFPar, fact layout(6), fact layout(2), fact fw, fact layout(9))
  have pre: "ri_sc ?J T (RIPPar Z (ri_pack_process H c t hs P))
    (ri_pack_restrict H c hs (RIPPar Z (RIPPar ?F P)))"
    unfolding ri_pack_process_def
    by (rule ri_pack_restrict_public_par, fact layout(1), fact layout(2), fact dist,
        fact layout(3), fact layout(4), fact layout(5), fact zw, fact fp)
  have ext: "ri_ctx_extends ?J ?L"
    unfolding ri_ctx_extends_def
  proof (intro allI impI)
    fix a K assume old: "?J a = Some K"
    have mem: "a \<in> dom ?J" by (rule domI, fact old)
    have outside: "a \<notin> c ` set hs" using mem layout(4) by blast
    have eq: "?L a = ?J a" by (rule ri_pack_open_outside, fact outside)
    show "?L a = Some K" by (rule trans, fact eq, fact old)
  qed
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have zo: "ri_proc_wf ?L T Z" by (rule ri_proc_wf_weaken, fact zw, fact layout(6), fact layout(2), fact ext, fact tex)
  have comm: "ri_sc ?L T (RIPPar Z (RIPPar ?F P)) (RIPPar (RIPPar ?F P) Z)"
    by (rule ri_sc_par_comm_wf, fact zo, fact fp)
  have last: "ri_sc ?J T (ri_pack_restrict H c hs (RIPPar Z (RIPPar ?F P)))
    (ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) Z))"
    by (rule ri_pack_restrict_sc, fact layout(1), fact layout(2), fact dist, fact layout(3), fact layout(4), fact layout(5), fact comm)
  show ?thesis by (rule ri_sc.SCTrans, fact pre, fact last)
qed

text \<open>An actual outer observer path can be opened with the original
  enumeration and the original chart. Its exact outer terminal is retained.\<close>
theorem ri_pack_pending_outer_path:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and zw: "ri_proc_wf (ri_pack_env G H t) T Z"
    and path: "ri_red_star k (ri_pack_env G H t) T (RIPPar Z (ri_pack_process H c t hs P)) V"
  shows "\<exists>A. ri_red_star k (ri_pack_open_env (ri_pack_env G H t) H c hs) T
      (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z) A \<and>
    ri_sc (ri_pack_env G H t) T (ri_pack_restrict H c hs A) V"
proof -
  note layout = ri_pack_open_layout[OF cp tok dist sets]
  have pre: "ri_sc (ri_pack_env G H t) T
    (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z))
    (RIPPar Z (ri_pack_process H c t hs P))"
    by (rule ri_sc.SCSym, rule ri_pack_pending_outer_sc, fact cp, fact tok, fact dist, fact sets, fact zw)
  show ?thesis by (rule ri_pack_restrict_star_reflect_from_sc,
    fact layout(1), fact layout(2), fact dist, fact layout(3), fact layout(4), fact layout(5), fact pre, fact path)
qed

text \<open>Closing the exact one-step replay through the original Pack.
  No assumption of EWBC or of a completed Pack9 is made.\<close>
theorem ri_pack_acquire_restore_closed:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H" and hk: "H h = Some K"
    and zw: "ri_proc_wf (ri_pack_env G H t) T
      (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body))"
    and nf: "b \<notin> dom (ri_pack_open_env (ri_pack_env G H t) H c hs)"
    and graph: "ri_proc_subst
      ((ri_pack_open_env (ri_pack_env G H t) H c hs)(b := Some K)) T
      (ri_pack_open_env (ri_pack_env G H t) H c hs) T (id(b := c h)) RI_X Body A"
  shows "ri_red k (ri_pack_env G H t) T
    (RIPPar (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)) (ri_pack_process H c t hs P))
    (ri_pack_process H c t hs (RIPPar P A))"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Z = "RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)"
  note layout = ri_pack_open_layout[OF cp tok dist sets]
  have hh: "h \<in> dom H" by (rule domI, fact hk)
  have hm: "h \<in> set hs" by (fact hh[folded sets])
  have gm: "?L (c h) = Some K"
    by (rule trans, rule ri_pack_open_at, fact dist, fact layout(3), fact hm, fact hk)
  have edge: "ri_red k ?L T (RIPPar (RIPPar ?F P) ?Z) (RIPPar (RIPPar ?F P) A)"
    by (rule ri_pack_acquire_restore_open, fact layout(9), fact layout(8), fact hm, fact gm, fact nf, fact graph)
  have pre: "ri_sc ?J T (RIPPar ?Z (ri_pack_process H c t hs P))
    (ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) ?Z))"
    by (rule ri_pack_pending_outer_sc, fact cp, fact tok, fact dist, fact sets, fact zw)
  have closed: "ri_red k ?J T (ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) ?Z))
    (ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) A))"
    by (rule ri_pack_restrict_red_forward, fact layout(1), fact layout(2), fact dist,
        fact layout(3), fact layout(4), fact layout(5), fact edge)
  have fw: "ri_proc_wf ?L T ?F" by (rule ri_pack_outputs_wf, fact layout(6), fact layout(2), fact layout(8))
  have aw: "ri_proc_wf ?L T A" by (rule ri_proc_subst_target, fact graph)
  have assoc: "ri_sc ?L T (RIPPar (RIPPar ?F P) A) (RIPPar ?F (RIPPar P A))"
    by (rule ri_sc_par_assoc_wf, fact fw, fact layout(9), fact aw)
  have post: "ri_sc ?J T (ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) A))
    (ri_pack_process H c t hs (RIPPar P A))"
    unfolding ri_pack_process_def
    by (rule ri_pack_restrict_sc, fact layout(1), fact layout(2), fact dist,
        fact layout(3), fact layout(4), fact layout(5), fact assoc)
  show ?thesis by (rule ri_red.RedCong, fact pre, fact closed, fact post)
qed

end
