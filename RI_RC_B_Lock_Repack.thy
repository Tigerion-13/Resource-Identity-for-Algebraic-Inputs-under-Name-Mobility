theory RI_RC_B_Lock_Repack
  imports RI_RC_B_Lock_Reflection
begin

lemma ri_rc_b_inert_packet_star:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPPar (ri_pack_outputs c t hs) P)"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    and path: "ri_red_star k G T (RIPPar (ri_pack_outputs c t hs) P) V"
  shows "\<exists>Q. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (ri_pack_outputs c t hs) Q) V"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, rule ri_sc.SCRef, fact wf)
next
  case (step X Y)
  from step.IH obtain Q where run: "ri_red_star k G T P Q"
    and pre: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) Q) X" by (elim exE conjE)
  have names: "ri_proc_names Q \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact run)
  have qf: "t ` set hs \<inter> ri_proc_names Q = {}" using names fresh by blast
  have edge: "ri_red k G T (RIPPar (ri_pack_outputs c t hs) Q) Y"
    by (rule ri_red.RedCong, fact pre, fact step.hyps(2), rule ri_sc.SCRef, rule ri_red_subject, fact step.hyps(2))
  from ri_pack_outputs_red_reflect[OF edge qf] obtain R where body: "ri_red k G T Q R"
    and post: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) R) Y" by (elim exE conjE)
  show ?case by (rule exI[where x=R], rule conjI, rule rtranclp.rtrancl_into_rtrancl, fact run, fact body, fact post)
qed

text \<open>After the selected lock edge, only the old packet is present.
  Reflect the remaining arbitrary suffix through that packet, and put all
  pre-lock body steps before the same supplied continuation. This is a
  projection of the same run to a legal challenge path, not a second
  execution used in place of the EWBC-selected endpoint.\<close>
theorem ri_rc_b_locked_open_repack:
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
    and af: "t ` set hs \<inter> ri_proc_names A = {}"
  shows "\<exists>Q. ri_red_star k G T (RIPPar A P) Q \<and> ri_sc G T (RIPPar (ri_pack_outputs c t hs) Q) V"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  note cert = ri_rc_b_locked_open_reflect[OF plan pw wf rows fresh inj dist sub gm bf graph path absent]
  from cert obtain P' P'' C where run: "ri_red_star k G T P P'"
    and body: "ri_red_star k G T P' P''"
    and suffix: "ri_red_star k G T (RIPPar (RIPPar ?F P'') A) C"
    and cv: "ri_sc G T C V" by blast
  have prefix: "ri_red_star k G T P P''" by (rule rtranclp_trans, fact run, fact body)
  have pnames: "ri_proc_names P'' \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact prefix)
  have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
  have qw: "ri_proc_wf G T P''" by (rule ri_red_star_subject, fact pw, fact prefix)
  note fin = ri_proc_wf_finite[OF pw]
  have rows0: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None" using rows by simp
  have fw: "ri_proc_wf G T ?F" by (rule ri_pack_outputs_wf, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact rows0)
  have start: "ri_proc_wf G T (RIPPar ?F (RIPPar A P''))" by (rule ri_colour_par_wf, fact fw, rule ri_colour_par_wf, fact aw, fact qw)
  have sc: "ri_sc G T (RIPPar ?F (RIPPar A P'')) (RIPPar (RIPPar ?F P'') A)"
    by (rule ri_sc.SCTrans, rule ri_sc_par_right, fact fw, rule ri_sc_par_comm_wf, fact aw, fact qw,
        rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact fw, fact qw, fact aw)
  from ri_rc_b_star_from_sc[OF sc suffix] obtain D where drun: "ri_red_star k G T (RIPPar ?F (RIPPar A P'')) D"
    and dc: "ri_sc G T D C" by (elim exE conjE)
  have tf: "t ` set hs \<inter> ri_proc_names (RIPPar A P'') = {}"
    unfolding ri_names_par using af fresh pnames by auto
  from ri_rc_b_inert_packet_star[OF start tf drun] obtain Q where tail: "ri_red_star k G T (RIPPar A P'') Q"
    and qd: "ri_sc G T (RIPPar ?F Q) D" by (elim exE conjE)
  have pre: "ri_red_star k G T (RIPPar A P) (RIPPar A P'')"
    by (rule ri_cpar_red_star_right, fact aw, fact prefix)
  have full: "ri_red_star k G T (RIPPar A P) Q" by (rule rtranclp_trans, fact pre, fact tail)
  have post: "ri_sc G T (RIPPar ?F Q) V" by (rule ri_sc.SCTrans, fact qd, rule ri_sc.SCTrans, fact dc, fact cv)
  show ?thesis by (rule exI[where x=Q], rule conjI, fact full, fact post)
qed

text \<open>The visible lock survives every original chart restriction.
  The auxiliary index h is not included in this list of private owners.\<close>
lemma ri_rc_b_restrict_barb:
  fixes J :: "'d::fs ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and pub: "a \<in> dom J" and hit: "ri_barb (ri_pack_open_env J H c hs) T P a"
  shows "ri_barb J T (ri_pack_restrict H c hs P) a"
  using fj dist inj dis decl pub hit
proof (induction hs arbitrary: J)
  case Nil
  show ?case using Nil.prems(7) by simp
next
  case (Cons h hs)
  obtain K where hk: "H h = Some K" using Cons.prems(5) by (cases "H h") auto
  let ?J = "J(c h := Some K)"
  have nf: "c h \<notin> dom J" using Cons.prems(4) by auto
  have dt: "distinct hs" and ht: "h \<notin> set hs" using Cons.prems(2) by simp_all
  have it: "inj_on c (set hs)" using Cons.prems(3) unfolding inj_on_def by auto
  have nf_tail: "c h \<notin> c ` set hs" using Cons.prems(3) ht unfolding inj_on_def by auto
  have dis_tail: "c ` set hs \<inter> dom ?J = {}" using Cons.prems(4) nf_tail by auto
  have decl_tail: "\<forall>j\<in>set hs. H j \<noteq> None" using Cons.prems(5) by simp
  have big: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have ap: "a \<in> dom ?J" using Cons.prems(6) unfolding ri_scope_dom_update by simp
  have in_hit: "ri_barb (ri_pack_open_env ?J H c hs) T P a" by (fact Cons.prems(7)[unfolded ri_pack_open_env.simps hk])
  have inner: "ri_barb ?J T (ri_pack_restrict H c hs P) a"
    by (rule Cons.IH, fact big, fact dt, fact it, fact dis_tail, fact decl_tail, fact ap, fact in_hit)
  have out: "ri_barb J T (RIPNew (c h) K (ri_pack_restrict H c hs P)) a"
    by (rule ri_barb_under_new, fact inner, fact Cons.prems(6), fact nf, fact Cons.prems(1), fact ft)
  have kind: "the (H h) = K" using hk by simp
  show ?case unfolding ri_pack_restrict.simps kind by (fact out)
qed

text \<open>Outer reflection keeps the actual outer EWBC endpoint. Only
  the old handles are privately closed. The public lock is excluded by
  the source endpoint's free-name invariant and EWBC's barb condition.\<close>
theorem ri_rc_b_locked_outer_repack:
  fixes J :: "'d::fs ri_nctx"
  assumes le: "L = ri_pack_open_env J H c hs"
    and fj: "finite (dom J)" and ft: "finite (dom T)"
    and dc: "distinct hs" and ic: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>j\<in>set hs. H j \<noteq> None"
    and pub: "t h \<in> dom J"
    and plan: "ri_pack_acquire_plan L T c t rs Z (RIPNIn (t h) b K Body)"
    and pw: "ri_proc_wf L T P"
    and wf: "ri_proc_wf L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)"
    and rows: "\<forall>j\<in>set (h # hs). L (t j) = Some RINameKind \<and> L (c j) \<noteq> None"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and sub: "set rs \<subseteq> set hs"
    and gm: "L (c h) = Some K" and bf: "b \<notin> dom L"
    and graph: "ri_proc_subst (L(b := Some K)) T L T (id(b := c h)) RI_X Body A"
    and pre: "ri_sc J T (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)) S"
    and path: "ri_red_star k J T S V"
    and ew: "ri_ewbc k J T U V" and uf: "t h \<notin> ri_proc_names U"
    and af: "t ` set hs \<inter> ri_proc_names A = {}"
  shows "\<exists>Q. ri_red_star k L T (RIPPar A P) Q \<and>
    ri_sc J T (ri_pack_process H c t hs Q) V \<and>
    ri_ewbc k J T U (ri_pack_process H c t hs Q)"
proof -
  from ri_pack_restrict_star_reflect_from_sc[OF fj ft dc ic dis decl pre path] obtain W where
    run0: "ri_red_star k (ri_pack_open_env J H c hs) T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) W"
    and post: "ri_sc J T (ri_pack_restrict H c hs W) V" by (elim exE conjE)
  have run: "ri_red_star k L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) W"
    unfolding le by (fact run0)
  have absent: "\<not> ri_barb J T V (t h)" by (rule ri_rc_b_ewbc_no_barb, fact ew, fact uf)
  have noW: "\<not> ri_barb L T W (t h)"
  proof
    assume hit: "ri_barb L T W (t h)"
    have closed: "ri_barb J T (ri_pack_restrict H c hs W) (t h)"
      by (rule ri_rc_b_restrict_barb, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact pub, fact hit[unfolded le])
    have bad: "ri_barb J T V (t h)" by (rule ri_barb_sc, fact post, fact closed)
    from bad absent show False by contradiction
  qed
  from ri_rc_b_locked_open_repack[OF plan pw wf rows fresh inj dist sub gm bf graph run noW af] obtain Q where
    body: "ri_red_star k L T (RIPPar A P) Q" and sc: "ri_sc L T (RIPPar (ri_pack_outputs c t hs) Q) W" by (elim exE conjE)
  have lift: "ri_sc J T (ri_pack_process H c t hs Q) (ri_pack_restrict H c hs W)" unfolding ri_pack_process_def
    by (rule ri_pack_restrict_sc, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact sc[unfolded le])
  have terminal: "ri_sc J T (ri_pack_process H c t hs Q) V" by (rule ri_sc.SCTrans, fact lift, fact post)
  have related: "ri_ewbc k J T U (ri_pack_process H c t hs Q)"
    by (rule ri_weak_equiv_trans, fact ew, rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact terminal)
  show ?thesis by (rule exI[where x=Q], rule conjI, fact body, rule conjI, fact terminal, fact related)
qed

end
