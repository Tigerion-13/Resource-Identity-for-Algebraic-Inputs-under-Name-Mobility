theory RI_Pack_Restoring_Plan
  imports RI_Name_Receive_Exact
begin

section \<open>Pack Restoring Reflection\<close>

(* Source theory: RI_Pack_Restoring_Reflection (v1.1.0). Original body follows. *)

lemma ri_pack_remove1_split:
  assumes absent: "h \<notin> set xs"
  shows "remove1 h (xs @ h # ys) = xs @ ys"
  using absent by (induction xs) auto

lemma ri_pack_pull_remove1:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Pack Restoring Plan\<close>

(* Source theory: RI_Pack_Restoring_Plan (v1.1.0). Original body follows. *)

text \<open>Administrative phases record the exact plan edges, each with
its original noninjective graph. These are proof records, not new
operational transitions. The corresponding real edges are provided by
ri_pack_acquire_restore_open.\<close>
inductive ri_pack_acquire_next :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_chart \<Rightarrow> ri_chart \<Rightarrow>
    (ri_handle list \<times> 'd ri_proc) \<Rightarrow> (ri_handle list \<times> 'd ri_proc) \<Rightarrow> bool" where
  Next: "G (c h) = Some K \<Longrightarrow> b \<notin> dom G \<Longrightarrow>
    ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body B \<Longrightarrow>
    ri_pack_acquire_next G T c t (h # rs, RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)) (rs,B)"

lemma ri_pack_plan_empty:
  assumes h: "ri_pack_acquire_plan G T c t [] Z A"
  shows "Z = A"
  using h by (cases rule: ri_pack_acquire_plan.cases) auto

lemma ri_pack_plan_cons:
  assumes h: "ri_pack_acquire_plan G T c t (r # rs) Z A"
  obtains K b Body B where "G (c r) = Some K" "b \<notin> dom G"
    "ri_proc_subst (G(b := Some K)) T G T (id(b := c r)) RI_X Body B"
    "ri_pack_acquire_plan G T c t rs B A"
    "Z = RIPNIn (t r) b K (RIPPar (RIPNOut (t r) b) Body)"
proof -
  from h obtain K b Body B where gm: "G (c r) = Some K"
    and nf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c r)) RI_X Body B"
    and tail: "ri_pack_acquire_plan G T c t rs B A"
    and eq: "Z = RIPNIn (t r) b K (RIPPar (RIPNOut (t r) b) Body)"
    by (cases rule: ri_pack_acquire_plan.cases) auto
  show thesis by (rule that, fact gm, fact nf, fact graph, fact tail, fact eq)
qed

definition ri_pack_acquisition_trace where
  "ri_pack_acquisition_trace k G T c t hs P rs Z A V \<longleftrightarrow>
    (\<exists>P' rem Z'. rem \<noteq> [] \<and> set rem \<subseteq> set hs \<and>
      ri_red_star k G T P P' \<and> rtranclp (ri_pack_acquire_next G T c t) (rs,Z) (rem,Z') \<and>
      ri_pack_acquire_plan G T c t rem Z' A \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P') Z') V) \<or>
    (\<exists>P' W. ri_red_star k G T P P' \<and> rtranclp (ri_pack_acquire_next G T c t) (rs,Z) ([],A) \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P') A) W \<and> ri_red_star k G T W V)"

lemma ri_pack_acquisition_pendingI:
  assumes ne: "rem \<noteq> []" and sub: "set rem \<subseteq> set hs"
    and body_path: "ri_red_star k G T P P'" and phases: "rtranclp (ri_pack_acquire_next G T c t) (rs,Z) (rem,Z')"
    and plan: "ri_pack_acquire_plan G T c t rem Z' A"
    and sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P') Z') V"
  shows "ri_pack_acquisition_trace k G T c t hs P rs Z A V"
  unfolding ri_pack_acquisition_trace_def
  by (rule disjI1, rule exI[where x="P'"], rule exI[where x=rem], rule exI[where x="Z'"],
      rule conjI, fact ne, rule conjI, fact sub, rule conjI, fact body_path, rule conjI, fact phases, rule conjI, fact plan, fact sc)

lemma ri_pack_acquisition_releasedI:
  assumes body_path: "ri_red_star k G T P P'" and phases: "rtranclp (ri_pack_acquire_next G T c t) (rs,Z) ([],A)"
    and sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P') A) W" and suffix: "ri_red_star k G T W V"
  shows "ri_pack_acquisition_trace k G T c t hs P rs Z A V"
  unfolding ri_pack_acquisition_trace_def
  by (rule disjI2, rule exI[where x="P'"], rule exI[where x=W], rule conjI, fact body_path,
      rule conjI, fact phases, rule conjI, fact sc, fact suffix)

text \<open>Every actual finite path through a restoring plan is either
still in a pending phase with the full original packet or has passed
through the exact released continuation. Internal body steps are recorded
separately. After release, an arbitrary real suffix is retained.\<close>
theorem ri_pack_restoring_plan_reflect:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes plan: "ri_pack_acquire_plan G T c t rs Z A"
    and pw: "ri_proc_wf G T P" and wf: "ri_proc_wf G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z)"
    and rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}" and inj: "inj_on t (set hs)"
    and dist: "distinct hs" and sub: "set rs \<subseteq> set hs"
    and path: "ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z) V"
  shows "ri_pack_acquisition_trace k G T c t hs P rs Z A V"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case
  proof (cases "rs = []")
    case True
    have eq: "Z = A" by (rule ri_pack_plan_empty, fact plan[unfolded True])
    show ?thesis unfolding True eq
      by (rule ri_pack_acquisition_releasedI[where P'=P and W="RIPPar (RIPPar (ri_pack_outputs c t hs) P) A"],
        rule rtranclp.rtrancl_refl, rule rtranclp.rtrancl_refl, rule ri_sc.SCRef, fact wf[unfolded eq], rule rtranclp.rtrancl_refl)
  next
    case False
    show ?thesis by (rule ri_pack_acquisition_pendingI[where rem=rs and P'=P and Z'=Z],
        fact False, fact sub, rule rtranclp.rtrancl_refl, rule rtranclp.rtrancl_refl, fact plan, rule ri_sc.SCRef, fact wf)
  qed
next
  case (step W V)
  from step.IH[unfolded ri_pack_acquisition_trace_def] show ?case
  proof (elim disjE)
    assume pending: "\<exists>P' rem Z'. rem \<noteq> [] \<and> set rem \<subseteq> set hs \<and>
      ri_red_star k G T P P' \<and> rtranclp (ri_pack_acquire_next G T c t) (rs,Z) (rem,Z') \<and>
      ri_pack_acquire_plan G T c t rem Z' A \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P') Z') W"
    from pending obtain P' rem Z' where ne: "rem \<noteq> []" and subrem: "set rem \<subseteq> set hs"
      and run: "ri_red_star k G T P P'" and phases: "rtranclp (ri_pack_acquire_next G T c t) (rs,Z) (rem,Z')"
      and pl: "ri_pack_acquire_plan G T c t rem Z' A"
      and sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P') Z') W" by (elim exE conjE)
    from ne obtain h tail where rem_eq: "rem = h # tail" by (cases rem) auto
    from ri_pack_plan_cons[OF pl[unfolded rem_eq]] obtain K b Body B where gm: "G (c h) = Some K"
      and nf: "b \<notin> dom G" and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body B"
      and pl_tail: "ri_pack_acquire_plan G T c t tail B A"
      and z_eq: "Z' = RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)" .
    have hm: "h \<in> set hs" and sub_tail: "set tail \<subseteq> set hs" using subrem unfolding rem_eq by auto+
    have p'w: "ri_proc_wf G T P'" by (rule ri_red_star_subject, fact pw, fact run)
    have names: "ri_proc_names P' \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact run)
    have fresh_at: "t ` set hs \<inter> ri_proc_names P' = {}" using names fresh by blast
    have e: "ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P')
      (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body))) V"
      by (rule ri_red.RedCong, fact sc[unfolded z_eq], fact step.hyps(2), rule ri_sc.SCRef, rule ri_red_subject, fact step.hyps(2))
    have cases_at: "(\<exists>P''. ri_red k G T P' P'' \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P'') Z') V) \<or>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P') B) V"
      unfolding z_eq
      by (rule ri_pack_restoring_step[where G=G and T=T and P=P' and c=c and t=t and hs=hs
            and h=h and b=b and K=K and Body=Body and A=B and V=V],
          fact p'w, fact rows, fact fresh_at, fact inj, fact hm, fact dist, fact gm, fact nf, fact graph, fact e)
    from cases_at show ?thesis
    proof (elim disjE)
      assume internal: "\<exists>P''. ri_red k G T P' P'' \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P'') Z') V"
      from internal obtain P'' where body_edge: "ri_red k G T P' P''" and terminal: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P'') Z') V" by (elim exE conjE)
      have body_path: "ri_red_star k G T P P''" by (rule rtranclp.rtrancl_into_rtrancl, fact run, fact body_edge)
      show ?thesis by (rule ri_pack_acquisition_pendingI, fact ne, fact subrem, fact body_path, fact phases, fact pl, fact terminal)
    next
      assume acquired: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P') B) V"
      have advance: "ri_pack_acquire_next G T c t (rem,Z') (tail,B)" unfolding rem_eq z_eq
        by (rule ri_pack_acquire_next.Next, fact gm, fact nf, fact graph)
      have phases0: "rtranclp (ri_pack_acquire_next G T c t) (rs,Z) (tail,B)"
        by (rule rtranclp.rtrancl_into_rtrancl, fact phases, fact advance)
      show ?thesis
      proof (cases "tail = []")
        case True
        have eq: "B = A" by (rule ri_pack_plan_empty, fact pl_tail[unfolded True])
        show ?thesis by (rule ri_pack_acquisition_releasedI[where W=V], fact run, fact phases0[unfolded True eq],
            fact acquired[unfolded eq], rule rtranclp.rtrancl_refl)
      next
        case False
        show ?thesis by (rule ri_pack_acquisition_pendingI, fact False, fact sub_tail, fact run, fact phases0, fact pl_tail, fact acquired)
      qed
    qed
  next
    assume released: "\<exists>P' U. ri_red_star k G T P P' \<and> rtranclp (ri_pack_acquire_next G T c t) (rs,Z) ([],A) \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P') A) U \<and> ri_red_star k G T U W"
    from released obtain P' U where run: "ri_red_star k G T P P'" and phases: "rtranclp (ri_pack_acquire_next G T c t) (rs,Z) ([],A)"
      and sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P') A) U" and suffix: "ri_red_star k G T U W" by (elim exE conjE)
    have run0: "ri_red_star k G T U V" by (rule rtranclp.rtrancl_into_rtrancl, fact suffix, fact step.hyps(2))
    show ?thesis by (rule ri_pack_acquisition_releasedI, fact run, fact phases, fact sc, fact run0)
  qed
qed

text \<open>Outer reflection uses the original closing restrictions and retains
  the actual external terminal, not a new representative chosen after the run.\<close>
theorem ri_pack_restoring_outer_reflect:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and zw: "ri_proc_wf (ri_pack_env G H t) T Z"
    and plan: "ri_pack_acquire_plan (ri_pack_open_env (ri_pack_env G H t) H c hs) T c t rs Z A"
    and sub: "set rs \<subseteq> set hs"
    and path: "ri_red_star k (ri_pack_env G H t) T (RIPPar Z (ri_pack_process H c t hs P)) V"
  shows "\<exists>W. ri_pack_acquisition_trace k (ri_pack_open_env (ri_pack_env G H t) H c hs) T c t hs P rs Z A W \<and>
    ri_sc (ri_pack_env G H t) T (ri_pack_restrict H c hs W) V"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  note layout = ri_pack_open_layout[OF cp tok dist sets]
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
  have fw: "ri_proc_wf ?L T (ri_pack_outputs c t hs)" by (rule ri_pack_outputs_wf, fact layout(6), fact layout(2), fact layout(8))
  have fp: "ri_proc_wf ?L T (RIPPar (ri_pack_outputs c t hs) P)"
    by (rule ri_proc_wf.WFPar, fact layout(6), fact layout(2), fact fw, fact layout(9))
  have wf: "ri_proc_wf ?L T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z)"
    by (rule ri_proc_wf.WFPar, fact layout(6), fact layout(2), fact fp, fact zo)
  have inj: "inj_on t (set hs)" using tok unfolding sets ri_pack_trigger_ok_def by blast
  have fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    using tok unfolding sets ri_pack_trigger_ok_def ri_pack_forbidden_def by blast
  from ri_pack_pending_outer_path[OF cp tok dist sets zw path] obtain W where
    run: "ri_red_star k ?L T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z) W"
    and terminal: "ri_sc ?J T (ri_pack_restrict H c hs W) V" by (elim exE conjE)
  have trace_at: "ri_pack_acquisition_trace k ?L T c t hs P rs Z A W"
    by (rule ri_pack_restoring_plan_reflect, fact plan, fact layout(9), fact wf, fact layout(8), fact fresh,
        fact inj, fact dist, fact sub, fact run)
  show ?thesis by (rule exI[where x=W], rule conjI, fact trace_at, fact terminal)
qed

end
