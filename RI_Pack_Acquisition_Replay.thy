theory RI_Pack_Acquisition_Replay
  imports RI_Pack_Acquisition_Phases
begin

lemma ri_pack_acquire_shuffle:
  assumes a: "ri_proc_wf G T A" and b: "ri_proc_wf G T B"
    and p: "ri_proc_wf G T P" and z: "ri_proc_wf G T Z"
  shows "ri_sc G T (RIPPar (RIPPar (RIPPar A B) P) Z)
    (RIPPar (RIPPar A Z) (RIPPar B P))"
proof -
  note fin = ri_proc_wf_finite[OF p]
  have bp: "ri_proc_wf G T (RIPPar B P)"
    by (rule ri_proc_wf.WFPar, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact b, fact p)
  have l: "ri_sc G T (RIPPar (RIPPar (RIPPar A B) P) Z)
    (RIPPar (RIPPar A (RIPPar B P)) Z)"
    by (rule ri_sc_par_left, rule ri_sc_par_assoc_wf, fact a, fact b, fact p, fact z)
  have m: "ri_sc G T (RIPPar (RIPPar A (RIPPar B P)) Z)
    (RIPPar A (RIPPar (RIPPar B P) Z))"
    by (rule ri_sc_par_assoc_wf, fact a, fact bp, fact z)
  have n: "ri_sc G T (RIPPar A (RIPPar (RIPPar B P) Z))
    (RIPPar A (RIPPar Z (RIPPar B P)))"
    by (rule ri_sc_par_right, fact a, rule ri_sc_par_comm_wf, fact bp, fact z)
  have last: "ri_sc G T (RIPPar A (RIPPar Z (RIPPar B P)))
    (RIPPar (RIPPar A Z) (RIPPar B P))"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact a, fact z, fact bp)
  show ?thesis by (rule ri_sc.SCTrans, fact l, rule ri_sc.SCTrans, fact m,
      rule ri_sc.SCTrans, fact n, fact last)
qed

lemma ri_pack_acquire_restore_graph:
  fixes G :: "'d::fs ri_nctx"
  assumes ch: "G a = Some RINameKind" and nf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X Body A"
  shows "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X
    (RIPPar (RIPNOut a b) Body) (RIPPar (RIPNOut a m) A)"
proof -
  have am: "a \<in> dom G" by (rule domI, fact ch)
  have ne: "a \<noteq> b" using am nf by blast
  have ca: "(G(b := Some K)) a = Some RINameKind" using ne ch by simp
  have cb: "(G(b := Some K)) b = Some K" by simp
  note pair = ri_proc_subst_pair[OF graph]
  have raw: "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X
    (RIPNOut a b) (RIPNOut ((id(b := m)) a) ((id(b := m)) b))"
    by (rule ri_proc_subst.PSNOut, fact pair, fact ca, fact cb)
  have fa: "(id(b := m)) a = a" using ne by simp
  have fb: "(id(b := m)) b = m" by simp
  have restore: "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X (RIPNOut a b) (RIPNOut a m)"
    by (fact raw[unfolded fa fb])
  show ?thesis by (rule ri_proc_subst.PSPar, fact pair, fact restore, fact graph)
qed

text \<open>The chosen reader restores the consumed trigger in the very same
  N-Com. This is an exact forward edge, not a weak matching assertion.\<close>
theorem ri_pack_acquire_restore_open:
  fixes G :: "'d::fs ri_nctx"
  assumes pw: "ri_proc_wf G T P"
    and rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and hm: "h \<in> set hs" and gm: "G (c h) = Some K" and nf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body A"
  shows "ri_red k G T
    (RIPPar (RIPPar (ri_pack_outputs c t hs) P)
      (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)))
    (RIPPar (RIPPar (ri_pack_outputs c t hs) P) A)"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Head = "RIPNOut (t h) (c h) :: 'd ri_proc"
  let ?Z = "RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)"
  have ch: "G (t h) = Some RINameKind" using rows hm by blast
  have restored: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X
      (RIPPar (RIPNOut (t h) b) Body) (RIPPar ?Head A)"
    by (rule ri_pack_acquire_restore_graph, fact ch, fact nf, fact graph)
  have local_edge: "ri_red k G T (RIPPar ?Head ?Z) (RIPPar ?Head A)"
    by (rule ri_red.Prim, rule ri_prim.NCom, fact ch, fact gm, fact nf, fact restored)
  note parts = ri_completion_wf_par_components[OF ri_red_source[OF local_edge]]
  have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
  note fin = ri_proc_wf_finite[OF pw]
  from split_list[OF hm] obtain xs ys where shape: "hs = xs @ h # ys" by (elim exE)
  let ?S = "ri_pack_outputs c t (xs @ ys) :: 'd ri_proc"
  have pull0: "ri_sc G T (ri_pack_outputs c t (xs @ h # ys)) (RIPPar ?Head ?S)"
    by (rule ri_pack_outputs_pull, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact rows[unfolded shape])
  have pull: "ri_sc G T ?F (RIPPar ?Head ?S)" by (fact pull0[folded shape])
  have sw: "ri_proc_wf G T ?S" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, fact pull)
  have spw: "ri_proc_wf G T (RIPPar ?S P)"
    by (rule ri_proc_wf.WFPar, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact sw, fact pw)
  have pre: "ri_sc G T (RIPPar (RIPPar ?F P) ?Z) (RIPPar (RIPPar ?Head ?Z) (RIPPar ?S P))"
    by (rule ri_sc.SCTrans, rule ri_sc_par_left, rule ri_sc_par_left, fact pull, fact pw,
        fact parts[THEN conjunct2], rule ri_pack_acquire_shuffle, fact parts[THEN conjunct1], fact sw, fact pw, fact parts[THEN conjunct2])
  have edge: "ri_red k G T (RIPPar (RIPPar ?Head ?Z) (RIPPar ?S P)) (RIPPar (RIPPar ?Head A) (RIPPar ?S P))"
    by (rule ri_red.ActLeft, fact local_edge, fact spw)
  have post: "ri_sc G T (RIPPar (RIPPar ?Head A) (RIPPar ?S P)) (RIPPar (RIPPar ?F P) A)"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule ri_pack_acquire_shuffle,
      fact parts[THEN conjunct1], fact sw, fact pw, fact aw,
      rule ri_sc_par_left, rule ri_sc_par_left, rule ri_sc.SCSym, fact pull, fact pw, fact aw)
  show ?thesis by (rule ri_red.RedCong, fact pre, fact edge, fact post)
qed

inductive ri_pack_acquire_plan :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_chart \<Rightarrow> ri_chart \<Rightarrow>
    ri_handle list \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  Done: "ri_proc_wf G T A \<Longrightarrow> ri_pack_acquire_plan G T c t [] A A"
| Take: "G (c h) = Some K \<Longrightarrow> b \<notin> dom G \<Longrightarrow>
    ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body B \<Longrightarrow>
    ri_pack_acquire_plan G T c t rs B A \<Longrightarrow>
    ri_pack_acquire_plan G T c t (h # rs) (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)) A"

text \<open>A finite acquisition plan restores the full original packet at
  every stage; repeated use of a handle is allowed. The plan records the
  actual capture-avoiding substitution at each stage.\<close>
theorem ri_pack_acquire_plan_run:
  fixes G :: "'d::fs ri_nctx"
  assumes plan: "ri_pack_acquire_plan G T c t rs Z A"
    and pw: "ri_proc_wf G T P"
    and rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and sub: "set rs \<subseteq> set hs"
  shows "ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z)
    (RIPPar (RIPPar (ri_pack_outputs c t hs) P) A)"
  using plan sub
proof (induction rs arbitrary: Z)
  case Nil
  have eq: "Z = A" using Nil.prems(1) by (cases rule: ri_pack_acquire_plan.cases) auto
  show ?case unfolding eq by (rule rtranclp.rtrancl_refl)
next
  case (Cons h rs)
  from Cons.prems(1) obtain K b Body B where gm: "G (c h) = Some K"
    and nf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body B"
    and plan0: "ri_pack_acquire_plan G T c t rs B A"
    and eq: "Z = RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)"
    by (cases rule: ri_pack_acquire_plan.cases) auto
  have hm: "h \<in> set hs" using Cons.prems(2) by simp
  have sub0: "set rs \<subseteq> set hs" using Cons.prems(2) by simp
  have step_at: "ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z)
      (RIPPar (RIPPar (ri_pack_outputs c t hs) P) B)"
    unfolding eq by (rule ri_pack_acquire_restore_open, fact pw, fact rows, fact hm, fact gm, fact nf, fact graph)
  have rest: "ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) B)
    (RIPPar (RIPPar (ri_pack_outputs c t hs) P) A)"
    by (rule Cons.IH, fact plan0, fact sub0)
  show ?case by (rule rtranclp_trans, rule r_into_rtranclp, fact step_at, fact rest)
qed

end
