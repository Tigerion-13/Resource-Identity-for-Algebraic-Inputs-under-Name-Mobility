theory RI_RC_B_Outer_Bound
  imports RI_RC_B_Bound_Replay
begin

text \<open>One chosen sealed defender path, with the same terminal, is
  transported into the acquired bound-name reflection theorem. The projected
  event sequence is related pointwise by the protected primitive core
  relation. The final comparison uses SC at that very outer terminal.\<close>
theorem ri_rc_b_outer_bound_success:
  fixes J :: "'d::fs ri_nctx"
  assumes le: "L = ri_pack_open_env J H c hs"
    and fj: "finite (dom J)" and ft: "finite (dom T)"
    and dc: "distinct hs" and ic: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>j\<in>set hs. H j \<noteq> None"
    and pub: "t h \<in> dom J"
    and plan: "ri_pack_acquire_plan L T c t readers Z (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s))"
    and pw: "ri_proc_wf L T P" and zw: "ri_proc_wf L T Z"
    and rows: "\<forall>j\<in>set (h # hs). L (t j) = Some RINameKind \<and> L (c j) \<noteq> None"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and sub: "set readers \<subseteq> set (h # hs)"
    and af: "a \<notin> t ` set (h # hs)" and xf: "x \<notin> dom L" and bf: "b \<notin> dom L" and bx: "b \<noteq> x"
    and enum: "set names = {m. L m = Some K}"
    and trig: "L s = Some RINameKind" and sf: "s \<notin> ri_proc_names P" and jf: "j \<notin> set hs" and gm: "L (c h) = Some RINameKind"
    and pre: "ri_sc J T (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)) S"
    and path: "ri_rc_b_record_path k J T S rs V"
    and ew: "ri_ewbc k J T U V" and uf: "t h \<notin> ri_proc_names U"
  shows "\<exists>m Q R Y. m \<notin> dom L \<and> ri_red_star k L T P Q \<and> ri_lts k L T Q (RIABOut a m K) R \<and>
    ri_red_star k (L(m := Some K)) T R Y \<and>
    ri_sc J T (ri_pack_restrict H c hs (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y))) V"
proof -
  let ?Start = "RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z"
  from ri_rc_b_restrict_record_path[OF fj ft dc ic dis decl pre path subset_refl] obtain W ss where
    run0: "ri_rc_b_record_path k (ri_pack_open_env J H c hs) T ?Start ss W"
    and cores: "list_all2 (ri_rc_b_leaf_core (dom J)) (map ri_red_leaf rs) (map ri_red_leaf ss)"
    and post: "ri_sc J T (ri_pack_restrict H c hs W) V" by (elim exE conjE)
  have run: "ri_rc_b_record_path k L T ?Start ss W" unfolding le by (fact run0)
  have absent: "\<not> ri_barb J T V (t h)" by (rule ri_rc_b_ewbc_no_barb[OF ew uf])
  have noW: "\<not> ri_barb L T W (t h)"
  proof
    assume hit: "ri_barb L T W (t h)"
    have closed: "ri_barb J T (ri_pack_restrict H c hs W) (t h)"
      by (rule ri_rc_b_restrict_barb[OF fj ft dc ic dis decl pub], fact hit[unfolded le])
    have bad: "ri_barb J T V (t h)" by (rule ri_barb_sc[OF post closed])
    show False by (rule notE[OF absent bad])
  qed
  have ref: "ri_sc L T ?Start ?Start"
  proof -
    note fin = ri_proc_wf_finite[OF pw]
    have fw: "ri_proc_wf L T (ri_pack_outputs c t (h # hs))" by (rule ri_pack_outputs_wf[OF fin[THEN conjunct1] ft rows])
    show ?thesis by (rule ri_sc.SCRef, rule ri_colour_par_wf, rule ri_colour_par_wf, fact fw, fact pw, fact zw)
  qed
  from ri_rc_b_acquisition_record_release[OF plan pw rows fresh inj dist sub ref run] have released:
    "\<exists>P0 Released rest. ri_red_star k L T P P0 \<and> ri_rc_b_record_path k L T Released rest W \<and>
      ri_sc L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P0) (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s))) Released"
  proof (elim disjE)
    assume pend: "\<exists>Q rem Z'. rem \<noteq> [] \<and> set rem \<subseteq> set (h # hs) \<and> ri_red_star k L T P Q \<and>
      rtranclp (ri_pack_acquire_next L T c t) (readers,Z) (rem,Z') \<and>
      ri_pack_acquire_plan L T c t rem Z' (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s)) \<and>
      ri_sc L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) Z') W"
    from pend obtain Q rem Z' where sc: "ri_sc L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) Z') W" by (elim exE conjE)
    have hit: "ri_barb L T W (t h)" by (rule ri_rc_b_pending_lock_barb[OF sc])
    show ?thesis by (rule FalseE, rule notE[OF noW hit])
  next
    assume finished: "\<exists>Q W0 pre_records post_records. ss = pre_records @ post_records \<and>
      ri_rc_b_record_path k L T ?Start pre_records W0 \<and> ri_rc_b_record_path k L T W0 post_records W \<and>
      ri_red_star k L T P Q \<and> rtranclp (ri_pack_acquire_next L T c t) (readers,Z) ([],ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s)) \<and>
      ri_sc L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s))) W0"
    show ?thesis using finished by blast
  qed
  from released obtain P0 Released rest where body_acq: "ri_red_star k L T P P0" and remaining: "ri_rc_b_record_path k L T Released rest W"
    and sc: "ri_sc L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P0) (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s))) Released" by (elim exE conjE)
  have pf: "t ` set (h # hs) \<inter> ri_proc_names P0 = {}" using fresh ri_red_star_names_subset[OF body_acq] by blast
  have sf0: "s \<notin> ri_proc_names P0" using sf ri_red_star_names_subset[OF body_acq] by blast
  from ri_rc_b_bound_name_success[OF sc pf rows af inj dist xf bf bx enum trig sf0 jf gm remaining noW] obtain Q R m Y where
    mf: "m \<notin> dom L" and body_pre: "ri_red_star k L T P0 Q" and visible: "ri_lts k L T Q (RIABOut a m K) R"
    and body_post: "ri_red_star k (L(m := Some K)) T R Y"
    and terminal: "ri_sc L T (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y)) W" by (elim exE conjE)
  have lift: "ri_sc J T (ri_pack_restrict H c hs (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y))) (ri_pack_restrict H c hs W)"
    by (rule ri_pack_restrict_sc[OF fj ft dc ic dis decl], fact terminal[unfolded le])
  have end_at: "ri_sc J T (ri_pack_restrict H c hs (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y))) V" by (rule ri_sc.SCTrans[OF lift post])
  show ?thesis by (rule exI[where x=m], rule exI[where x=Q], rule exI[where x=R], rule exI[where x=Y], rule conjI, fact mf, rule conjI, rule rtranclp_trans[OF body_acq body_pre], rule conjI, fact visible, rule conjI, fact body_post, fact end_at)
qed

end
