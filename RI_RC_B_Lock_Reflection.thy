theory RI_RC_B_Lock_Reflection
  imports RI_RC_B_Plan_Total RI_Barb_Output_Equivalence
begin

text \<open>A public lock is a real provider at the head of a proof-level
  packet. The handle index used to name this provider need not be a
  handle of the semantic world. The old Pack and its world are unchanged.\<close>
lemma ri_rc_b_packet_head_barb:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)"
  shows "ri_barb G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) (t h)"
proof -
  let ?TailPacket = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?L = "RIPNOut (t h) (c h) :: 'd ri_proc"
  note outer = ri_completion_wf_par_components[OF wf]
  note mid = ri_completion_wf_par_components[OF outer[THEN conjunct1]]
  have packet: "ri_proc_wf G T (RIPPar ?L ?TailPacket)"
    by (fact mid[THEN conjunct1, unfolded ri_pack_outputs.simps])
  note parts = ri_completion_wf_par_components[OF packet]
  have out: "ri_output_on (t h) ?L" unfolding ri_output_on_def by blast
  have barb: "ri_barb G T ?L (t h)" by (rule ri_barb_output, fact parts[THEN conjunct1], fact out)
  have fp: "ri_barb G T (RIPPar ?L ?TailPacket) (t h)" by (rule ri_barb_par_right, fact barb, fact parts[THEN conjunct2])
  have body: "ri_barb G T (RIPPar (ri_pack_outputs c t (h # hs)) P) (t h)"
    unfolding ri_pack_outputs.simps by (rule ri_barb_par_right, fact fp, fact mid[THEN conjunct2])
  show ?thesis by (rule ri_barb_par_right, fact body, fact outer[THEN conjunct2])
qed

lemma ri_rc_b_pending_lock_barb:
  assumes sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) V"
  shows "ri_barb G T V (t h)"
  by (rule ri_barb_sc, fact sc, rule ri_rc_b_packet_head_barb, rule ri_sc_source, fact sc)

text \<open>These lemmas use the free-name invariant, not nominal support
  equality, so value-variable cancellation in SC is harmless.\<close>
lemma ri_rc_b_no_weak_barb:
  assumes fresh: "a \<notin> ri_proc_names P"
  shows "\<not> ri_weak_barb k G T P a"
proof
  assume b: "ri_weak_barb k G T P a"
  from b obtain Q where path: "ri_red_star k G T P Q" and hit: "ri_barb G T Q a" by (rule ri_weak_barbE)
  have sub: "ri_proc_names Q \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact path)
  have nm: "a \<in> ri_proc_names Q" by (rule ri_barb_free, fact hit)
  from sub nm fresh show False by blast
qed

lemma ri_rc_b_ewbc_no_barb:
  assumes ew: "ri_ewbc k G T U V" and fresh: "a \<notin> ri_proc_names U"
  shows "\<not> ri_barb G T V a"
proof
  assume b: "ri_barb G T V a"
  have weak: "ri_weak_barb k G T V a" by (rule ri_barb_weak, fact b)
  have old: "ri_weak_barb k G T U a" by (rule ri_weak_equiv_weak_barb_iff[OF ew, THEN iffD2], fact weak)
  show False using ri_rc_b_no_weak_barb[OF fresh] old by contradiction
qed

text \<open>Transport a real finite suffix from an SC presentation. The
  zero-length case is represented by terminal SC, not by a fabricated
  reduction. The nonzero case uses the original first edge via RedCong.\<close>
lemma ri_rc_b_star_from_sc:
  assumes pre: "ri_sc G T A S" and path: "ri_red_star k G T S V"
  shows "\<exists>W. ri_red_star k G T A W \<and> ri_sc G T W V"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x=A], rule conjI, rule rtranclp.rtrancl_refl, fact pre)
next
  case (step X Y)
  from step.IH obtain W where run: "ri_red_star k G T A W" and sc: "ri_sc G T W X" by (elim exE conjE)
  have edge: "ri_red k G T W Y"
    by (rule ri_red.RedCong, fact sc, fact step.hyps(2), rule ri_sc.SCRef, rule ri_red_subject, fact step.hyps(2))
  have run': "ri_red_star k G T A Y" by (rule rtranclp.rtrancl_into_rtrancl, fact run, fact edge)
  show ?case by (rule exI[where x=Y], rule conjI, fact run', rule ri_sc.SCRef, rule ri_red_subject, fact edge)
qed

text \<open>The first half of Locked HI: the Pending alternative of the
  actual restoring trace is impossible at a lock-free endpoint. No new
  successful execution is chosen.\<close>
lemma ri_rc_b_trace_released:
  assumes tr: "ri_pack_acquisition_trace k G T c t (h # hs) P rs Z A V"
    and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>P' W. ri_red_star k G T P P' \<and>
    rtranclp (ri_pack_acquire_next G T c t) (rs,Z) ([],A) \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P') A) W \<and>
    ri_red_star k G T W V"
proof -
  from tr[unfolded ri_pack_acquisition_trace_def] show ?thesis
  proof (elim disjE)
    assume pending: "\<exists>P' rem Z'. rem \<noteq> [] \<and> set rem \<subseteq> set (h # hs) \<and>
      ri_red_star k G T P P' \<and> rtranclp (ri_pack_acquire_next G T c t) (rs,Z) (rem,Z') \<and>
      ri_pack_acquire_plan G T c t rem Z' A \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P') Z') V"
    from pending obtain P' rem Z' where sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P') Z') V" by blast
    have hit: "ri_barb G T V (t h)" by (rule ri_rc_b_pending_lock_barb, fact sc)
    from hit absent show ?thesis by contradiction
  next
    assume released: "\<exists>P' W. ri_red_star k G T P P' \<and>
      rtranclp (ri_pack_acquire_next G T c t) (rs,Z) ([],A) \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P') A) W \<and> ri_red_star k G T W V"
    show ?thesis by (fact released)
  qed
qed

text \<open>One actual finite restoring path followed by one selected lock
  reception. Keep the actual receiver residual and graph, the original
  gate edge, and its suffix. The old packet is never removed. The gate
  continuation is compared by the exact receive theorem, not by choosing
  a different successful gate reduction.\<close>
theorem ri_rc_b_locked_open_reflect:
  fixes G :: "'d::fs ri_nctx"
  assumes plan: "ri_pack_acquire_plan G T c t rs Z (RIPNIn (t h) b K Body)"
    and pw: "ri_proc_wf G T P"
    and wf: "ri_proc_wf G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)"
    and rows: "\<forall>j\<in>set (h # hs). G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and sub: "set rs \<subseteq> set hs"
    and gm: "G (c h) = Some K" and bf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body A"
    and path: "ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) V"
    and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>P' P'' W E n X Y B C.
      ri_red_star k G T P P' \<and>
      rtranclp (ri_pack_acquire_next G T c t) (rs,Z) ([],RIPNIn (t h) b K Body) \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P') (RIPNIn (t h) b K Body)) W \<and>
      ri_red_star k G T W V \<and>
      ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P') (RIPNIn (t h) b K Body)) E \<and>
      ri_sc G T E V \<and>
      ri_red_star k G T P' P'' \<and>
      ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P'') (RIPNIn (t h) b K Body)) B \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P'') A) B \<and>
      ri_red_star k G T B E \<and>
      ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P'') A) C \<and>
      ri_sc G T C V"
proof -
  let ?FullPacket = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?OldPacket = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b K Body"
  have sub0: "set rs \<subseteq> set (h # hs)" using sub by auto
  have tr: "ri_pack_acquisition_trace k G T c t (h # hs) P rs Z ?Gate V"
    by (rule ri_pack_restoring_plan_reflect, fact plan, fact pw, fact wf, fact rows, fact fresh,
        fact inj, fact dist, fact sub0, fact path)
  from ri_rc_b_trace_released[where k=k and G=G and T=T and c=c and t=t and h=h and hs=hs and P=P and rs=rs and Z=Z and A="?Gate" and V=V, OF tr absent] obtain P' W where run: "ri_red_star k G T P P'"
    and phases: "rtranclp (ri_pack_acquire_next G T c t) (rs,Z) ([],?Gate)"
    and pre: "ri_sc G T (RIPPar (RIPPar ?FullPacket P') ?Gate) W"
    and suffix: "ri_red_star k G T W V" by (elim exE conjE)
  from ri_rc_b_star_from_sc[OF pre suffix] obtain E where
    erun: "ri_red_star k G T (RIPPar (RIPPar ?FullPacket P') ?Gate) E" and ev: "ri_sc G T E V" by (elim exE conjE)
  have pnames: "ri_proc_names P' \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact run)
  have pf: "t ` set (h # hs) \<inter> ri_proc_names P' = {}" using pnames fresh by blast
  have ewf: "ri_proc_wf G T (RIPPar (RIPPar ?FullPacket P') ?Gate)" by (rule ri_sc_source, fact pre)
  have hm: "h \<in> set (h # hs)" by simp
  have noE: "\<not> ri_barb G T E (t h)" using absent ev by (blast intro: ri_barb_sc)
  from ri_pack_pending_star_cases[where G=G and T=T and k=k and c=c and t=t and hs="h # hs" and P=P' and h=h and b=b and K=K and Body=Body and V=E, OF ewf pf inj hm dist erun] show ?thesis
  proof (elim disjE)
    assume pend: "\<exists>U. ri_red_star k G T P' U \<and> ri_sc G T (RIPPar (RIPPar ?FullPacket U) ?Gate) E"
    from pend obtain U where sc: "ri_sc G T (RIPPar (RIPPar ?FullPacket U) ?Gate) E" by (elim exE conjE)
    have hit: "ri_barb G T E (t h)" by (rule ri_rc_b_pending_lock_barb, fact sc)
    from hit noE show ?thesis by contradiction
  next
    assume gate_consumed: "\<exists>P'' n X Y B. ri_red_star k G T P' P'' \<and>
      ri_lts k G T ?Gate (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_red k G T (RIPPar (RIPPar ?FullPacket P'') ?Gate) B \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h (h # hs))) P'') Y) B \<and>
      ri_red_star k G T B E"
    have rm: "remove1 h (h # hs) = hs" by simp
    from gate_consumed[unfolded rm] obtain P'' n X Y B where body: "ri_red_star k G T P' P''"
      and st: "ri_lts k G T ?Gate (RIANIn (t h) n K) X"
      and actual: "ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y"
      and edge: "ri_red k G T (RIPPar (RIPPar ?FullPacket P'') ?Gate) B"
      and post: "ri_sc G T (RIPPar (RIPPar ?OldPacket P'') Y) B"
      and tail: "ri_red_star k G T B E" by (elim exE conjE)
    have recv: "ri_sc G T Y A" by (rule ri_isolated_nin_receive_exact, fact st, fact bf, fact gm, fact graph, fact actual)
    note parts = ri_completion_wf_par_components[OF ri_sc_source[OF post]]
    have first: "ri_sc G T (RIPPar (RIPPar ?OldPacket P'') A) (RIPPar (RIPPar ?OldPacket P'') Y)"
      by (rule ri_sc_par_right, fact parts[THEN conjunct1], rule ri_sc.SCSym, fact recv)
    have gate_terminal_sc: "ri_sc G T (RIPPar (RIPPar ?OldPacket P'') A) B" by (rule ri_sc.SCTrans, fact first, fact post)
    from ri_rc_b_star_from_sc[OF gate_terminal_sc tail] obtain C where crun: "ri_red_star k G T (RIPPar (RIPPar ?OldPacket P'') A) C"
      and ce: "ri_sc G T C E" by (elim exE conjE)
    have cv: "ri_sc G T C V" by (rule ri_sc.SCTrans, fact ce, fact ev)
    show ?thesis by (rule exI[where x=P'], rule exI[where x=P''], rule exI[where x=W], rule exI[where x=E],
        rule exI[where x=n], rule exI[where x=X], rule exI[where x=Y], rule exI[where x=B], rule exI[where x=C],
        rule conjI, fact run, rule conjI, fact phases, rule conjI, fact pre, rule conjI, fact suffix,
        rule conjI, fact erun, rule conjI, fact ev, rule conjI, fact body, rule conjI, fact st,
        rule conjI, fact actual, rule conjI, fact edge, rule conjI, fact gate_terminal_sc, rule conjI, fact tail,
        rule conjI, fact crun, fact cv)
  qed
qed

end
