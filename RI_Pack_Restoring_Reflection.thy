theory RI_Pack_Restoring_Reflection
  imports RI_Name_Receive_Exact
begin

lemma ri_pack_remove1_split:
  assumes absent: "h \<notin> set xs"
  shows "remove1 h (xs @ h # ys) = xs @ ys"
  using absent by (induction xs) auto

lemma ri_pack_pull_remove1:
  fixes G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and hm: "h \<in> set hs" and dist: "distinct hs"
  shows "ri_sc G T (ri_pack_outputs c t hs)
    (RIPPar (RIPNOut (t h) (c h)) (ri_pack_outputs c t (remove1 h hs)))"
proof -
  from split_list[OF hm] obtain xs ys where shape: "hs = xs @ h # ys" by (elim exE)
  have absent: "h \<notin> set xs" using dist unfolding shape by simp
  have cut: "remove1 h (xs @ h # ys) = xs @ ys" by (rule ri_pack_remove1_split, fact absent)
  have pull: "ri_sc G T (ri_pack_outputs c t (xs @ h # ys))
    (RIPPar (RIPNOut (t h) (c h)) (ri_pack_outputs c t (xs @ ys)))"
    by (rule ri_pack_outputs_pull, fact fg, fact ft, fact rows[unfolded shape])
  show ?thesis unfolding shape cut by (fact pull)
qed

text \<open>Exact reconstruction of the full trigger packet at a real
acquisition edge. The cut and the received continuation refer to the
same selected output, and the post-edge SC is derived, not assumed.\<close>
lemma ri_pack_restore_terminal:
  fixes G :: "'d::fs ri_nctx"
  assumes pw: "ri_proc_wf G T P" and aw: "ri_proc_wf G T A"
    and rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and hm: "h \<in> set hs" and dist: "distinct hs"
    and recv: "ri_sc G T Y (RIPPar (RIPNOut (t h) (c h)) A)"
    and terminal: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V"
  shows "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) A) V"
proof -
  let ?Head = "RIPNOut (t h) (c h) :: 'd ri_proc"
  let ?Rest = "ri_pack_outputs c t (remove1 h hs) :: 'd ri_proc"
  note fin = ri_proc_wf_finite[OF pw]
  have pull: "ri_sc G T (ri_pack_outputs c t hs) (RIPPar ?Head ?Rest)"
    by (rule ri_pack_pull_remove1, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact rows, fact hm, fact dist)
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF pull]]
  have pre: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) A)
    (RIPPar (RIPPar (RIPPar ?Head ?Rest) P) A)"
    by (rule ri_sc_par_left, rule ri_sc_par_left, fact pull, fact pw, fact aw)
  have shuffle: "ri_sc G T (RIPPar (RIPPar (RIPPar ?Head ?Rest) P) A)
    (RIPPar (RIPPar ?Head A) (RIPPar ?Rest P))"
    by (rule ri_pack_acquire_shuffle, fact parts[THEN conjunct1], fact parts[THEN conjunct2], fact pw, fact aw)
  have both: "ri_proc_wf G T (RIPPar ?Rest P)" by (rule ri_colour_par_wf, fact parts[THEN conjunct2], fact pw)
  have comm: "ri_sc G T (RIPPar (RIPPar ?Head A) (RIPPar ?Rest P))
    (RIPPar (RIPPar ?Rest P) (RIPPar ?Head A))"
    by (rule ri_sc_par_comm_wf, rule ri_sc_target, fact recv, fact both)
  have rewrite: "ri_sc G T (RIPPar (RIPPar ?Rest P) (RIPPar ?Head A)) (RIPPar (RIPPar ?Rest P) Y)"
    by (rule ri_sc_par_right, fact both, rule ri_sc.SCSym, fact recv)
  show ?thesis by (rule ri_sc.SCTrans, fact pre, rule ri_sc.SCTrans, fact shuffle,
      rule ri_sc.SCTrans, fact comm, rule ri_sc.SCTrans, fact rewrite, fact terminal)
qed

text \<open>One-step reflection of an actual restoring reader. The second
case has the full original packet and the specified graph result; no
arbitrary derivative or residual observer is selected instead.\<close>
theorem ri_pack_restoring_step:
  fixes G :: "'d::fs ri_nctx"
  assumes pw: "ri_proc_wf G T P"
    and rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}" and inj: "inj_on t (set hs)"
    and hm: "h \<in> set hs" and dist: "distinct hs"
    and gm: "G (c h) = Some K" and nf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body A"
    and edge: "ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P)
      (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body))) V"
  shows "(\<exists>P'. ri_red k G T P P' \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P')
        (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body))) V) \<or>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) A) V"
proof -
  let ?Z = "RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)"
  have cases_at: "(\<exists>P'. ri_red k G T P P' \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P') ?Z) V) \<or>
    (\<exists>n X Y. ri_lts k G T ?Z (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V)"
    by (rule ri_pack_pending_step[where G=G and T=T and k=k and P=P and c=c and t=t and hs=hs
      and h=h and b=b and K=K and Body="RIPPar (RIPNOut (t h) b) Body" and V=V],
      fact edge, fact fresh, fact inj, fact hm, fact dist)
  from cases_at show ?thesis
  proof (elim disjE)
    assume pending: "\<exists>P'. ri_red k G T P P' \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P') ?Z) V"
    show ?thesis by (rule disjI1, fact pending)
  next
    assume actual: "\<exists>n X Y. ri_lts k G T ?Z (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V"
    from actual obtain n X Y where st: "ri_lts k G T ?Z (RIANIn (t h) n K) X"
      and graph_at: "ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y"
      and terminal: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V" by (elim exE conjE)
    have ch: "G (t h) = Some RINameKind" using rows hm by blast
    have intended: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X
       (RIPPar (RIPNOut (t h) b) Body) (RIPPar (RIPNOut (t h) (c h)) A)"
      by (rule ri_pack_acquire_restore_graph, fact ch, fact nf, fact graph)
    have recv: "ri_sc G T Y (RIPPar (RIPNOut (t h) (c h)) A)"
      by (rule ri_isolated_nin_receive_exact, fact st, fact nf, fact gm, fact intended, fact graph_at)
    have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
    show ?thesis by (rule disjI2, rule ri_pack_restore_terminal[where h=h and hs=hs and c=c and t=t and P=P and A=A and Y=Y],
        fact pw, fact aw, fact rows, fact hm, fact dist, fact recv, fact terminal)
  qed
qed

end
