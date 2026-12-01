theory RI_Receiver_Suffix_Reflection
  imports RI_Inert_Test_Suffix
begin

lemma ri_inert_test_sc:
  assumes sc: "ri_sc G T P Q" and sub: "A \<subseteq> dom G"
    and inv: "ri_inert_test A s P"
  shows "ri_inert_test A s Q"
proof -
  note data = inv[unfolded ri_inert_test_def]
  from data[THEN conjunct1] obtain M where f: "ri_test_surface A P M"
    and safe: "ri_inert_heads s M" by (elim exE conjE)
  have ff: "ri_test_surface A Q M"
    by (rule ri_test_surface_sc_iff[OF sc sub, THEN iffD1], rule f)
  have dead: "\<not> ri_live_guard Q"
  proof (rule notI)
    assume h: "ri_live_guard Q"
    have orig: "ri_live_guard P" by (rule ri_live_guard_sc_iff[OF sc, THEN iffD2], rule h)
    show False by (rule notE, rule data[THEN conjunct2], rule orig)
  qed
  show ?thesis unfolding ri_inert_test_def
    by (rule conjI, rule exI[where x=M], rule conjI, rule ff, rule safe, rule dead)
qed

lemma ri_one_shot_no_live_guard:
  "\<not> ri_live_guard (ri_one_shot subj z os e x c s :: 'd::fs ri_proc)"
proof (rule notI)
  assume h: "ri_live_guard (ri_one_shot subj z os e x c s :: 'd ri_proc)"
  let ?A = "{} :: ri_name set"
  let ?M = "mset (map (\<lambda>j. RITHVOut (ri_test_subject ?A (subj j)) (of_int (z j))) os) + {#RITHVIn#}"
  have f: "ri_test_surface ?A (ri_one_shot subj z os e x c s :: 'd ri_proc) ?M"
    by (rule ri_one_shot_surface[THEN iffD2], rule refl)
  have mem: "RITHVG \<in># ?M" by (rule ri_live_guard_surface_member[OF f h])
  have inside: "RITHVG \<in># mset (map (\<lambda>j. RITHVOut (ri_test_subject ?A (subj j)) (of_int (z j))) os)"
    using mem by simp
  have bad: "\<exists>a v. RITHVG = RITHVOut a v"
    by (rule ri_test_provider_head_member[where A="?A" and subj=subj and z=z and os=os], rule inside)
  show False using bad by simp
qed

lemma ri_integer_providers_inert:
  fixes z :: "'idx \<Rightarrow> int"
  assumes fresh: "s \<notin> subj ` set os"
  shows "ri_inert_heads s
    (mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os))"
  unfolding ri_inert_heads_def
proof (rule ballI)
  fix h assume h: "h \<in> set_mset (mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os))"
  from h obtain j where j: "j \<in> set os" and eq: "h = RITHVOut (ri_test_subject A (subj j)) (of_int (z j))"
    by auto
  have ne: "ri_test_subject A (subj j) \<noteq> Some s"
    using fresh j unfolding ri_test_subject_def by (auto split: if_splits)
  have safe: "ri_safe_head s h" unfolding ri_safe_head_def
    by (rule exI[where x="ri_test_subject A (subj j)"], rule exI[where x="of_int (z j)"], rule conjI, rule eq, rule ne)
  show "h = RITHVG \<or> ri_safe_head s h" by (rule disjI2[OF safe])
qed

lemma ri_false_equality_no_live:
  assumes neq: "ri_closed_eval v \<noteq> of_int c"
  shows "\<not> ri_live_guard (RIPVGuard (ri_veq_atom v (RI_C (of_int c))) P)"
proof (rule notI)
  assume h: "ri_live_guard (RIPVGuard (ri_veq_atom v (RI_C (of_int c))) P)"
  have t: "ri_vtruth (\<lambda>_. 0) (ri_veq_atom v (RI_C (of_int c)))"
    by (rule ri_live_guard_vg_iff[THEN iffD1], rule h)
  have eq: "ri_closed_eval v = of_int c" using t
    by (simp only: ri_vtruth_def ri_guard_eval.simps ri_vatom_truth.simps if_False ri_eval.simps ri_closed_eval_def)
  show False by (rule notE[OF neq eq])
qed

text \<open>For the actual pre-SC and actual context, replacing the selected
  V-Sync numerator by a false canonical continuation yields an inert
  whole process. No syntactic restriction is placed on the siblings.\<close>
lemma ri_false_receiver_inert:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::fs ri_nctx"
  assumes sub: "A \<subseteq> dom G" and fresh: "s \<notin> subj ` set os"
    and ctx: "ri_act_wf G T C H U"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s)
      (ri_act_plug C (RIPPar (ri_provider_list e u rs) (RIPVIn e y P)))"
    and neq: "ri_closed_eval v \<noteq> of_int c"
  shows "ri_inert_test A s (ri_act_plug C
     (RIPVGuard (ri_veq_atom v (RI_C (of_int c))) (RIPVOut s (RI_C 0))))"
proof -
  let ?M = "mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os)"
  let ?V = "mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho e r)) (ri_closed_eval (u r))) rs)"
  let ?L = "RIPPar (ri_provider_list e u rs) (RIPVIn e y P)"
  let ?K = "RIPVGuard (ri_veq_atom v (RI_C (of_int c))) (RIPVOut s (RI_C 0)) :: 'd ri_proc"
  have f: "ri_test_surface A (ri_one_shot subj z os e x c s :: 'd ri_proc) (?M+{#RITHVIn#})"
    by (rule ri_one_shot_surface[THEN iffD2], rule refl)
  have whole: "ri_test_surface A (ri_act_plug C ?L) (?M+{#RITHVIn#})"
    by (rule ri_test_surface_sc_iff[OF pre sub, THEN iffD1], rule f)
  have pl: "ri_test_surface A (ri_provider_list e u rs :: 'd ri_proc) ?V"
    by (rule ri_test_provider_surface[THEN iffD2], rule refl)
  have vin: "ri_test_surface A (RIPVIn e y P) {#RITHVIn#}" by (rule ri_test_surface.FVIn)
  have hole: "ri_test_surface A ?L (?V+{#RITHVIn#})" by (rule ri_test_surface.FPar[OF pl vin])
  have guard: "ri_test_surface A (?K :: 'd ri_proc) {#RITHVG#}" by (rule ri_test_surface.FVG)
  from ri_test_surface_plug_replace[OF ctx sub whole hole guard] obtain B where
    eq: "?M+{#RITHVIn#} = (?V+{#RITHVIn#})+B"
    and after: "ri_test_surface A (ri_act_plug C ?K) ({#RITHVG#}+B)" by (elim exE conjE)
  have eq': "?M+{#RITHVIn#} = (?V+B)+{#RITHVIn#}" using eq by (simp only: add.assoc add.commute add.left_commute)
  have rem: "?M = ?V+B" using eq' by simp
  have allsafe: "ri_inert_heads s ?M" by (rule ri_integer_providers_inert[OF fresh])
  have safe: "ri_inert_heads s B" by (rule ri_inert_heads_rest[OF allsafe rem])
  have safe': "ri_inert_heads s ({#RITHVG#}+B)"
    by (rule ri_inert_heads_add[THEN iffD2], rule conjI, rule ri_inert_heads_guard, rule safe)
  have no_initial: "\<not> ri_live_guard (ri_one_shot subj z os e x c s :: 'd ri_proc)"
    by (rule ri_one_shot_no_live_guard)
  have no_ctx: "\<not> ri_live_guard (ri_act_plug C RIPZero)"
  proof (rule notI)
    assume live: "ri_live_guard (ri_act_plug C RIPZero)"
    have live_pre: "ri_live_guard (ri_act_plug C ?L)"
      by (rule ri_live_guard_plug_iff[where C=C and P="?L", THEN iffD2], rule disjI1, rule live)
    have live_initial: "ri_live_guard (ri_one_shot subj z os e x c s :: 'd ri_proc)"
      by (rule ri_live_guard_sc_iff[OF pre, THEN iffD2], rule live_pre)
    show False by (rule notE[OF no_initial live_initial])
  qed
  have no_guard: "\<not> ri_live_guard (?K :: 'd ri_proc)" by (rule ri_false_equality_no_live[OF neq])
  have dead: "\<not> ri_live_guard (ri_act_plug C ?K)"
  proof (rule notI)
    assume live: "ri_live_guard (ri_act_plug C ?K)"
    have split: "ri_live_guard (ri_act_plug C RIPZero) \<or> ri_live_guard ?K"
      by (rule ri_live_guard_plug_iff[where C=C and P="?K", THEN iffD1], rule live)
    from split show False
    proof (rule disjE)
      assume h: "ri_live_guard (ri_act_plug C RIPZero)"
      show False by (rule notE[OF no_ctx h])
    next
      assume h: "ri_live_guard ?K"
      show False by (rule notE[OF no_guard h])
    qed
  qed
  show ?thesis unfolding ri_inert_test_def
    by (rule conjI, rule exI[where x="{#RITHVG#}+B"], rule conjI, rule after, rule safe', rule dead)
qed

text \<open>Conditional successful-suffix reflection: once the actual
  receiver has been related to the canonical guard, the full suffix is
  handled, including all possible SC, Act and original Prim derivations.
  The receiver-congruence premise is not silently discharged here.\<close>
lemma ri_receiver_suffix_reflection:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::fs ri_nctx"
  assumes sub: "A \<subseteq> dom G" and suc: "s \<in> A"
    and fresh: "s \<notin> subj ` set os" and ctx: "ri_act_wf G T C H U"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s)
       (ri_act_plug C (RIPPar (ri_provider_list e u rs) (RIPVIn e y P)))"
    and receiver: "ri_sc H U R
       (RIPVGuard (ri_veq_atom v (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
    and post: "ri_sc G T (ri_act_plug C R) Q"
    and success: "ri_weak_barb k G T Q s"
  shows "ri_closed_eval v = of_int c"
proof (rule ccontr)
  assume neq: "ri_closed_eval v \<noteq> of_int c"
  let ?K = "RIPVGuard (ri_veq_atom v (RI_C (of_int c))) (RIPVOut s (RI_C 0)) :: 'd ri_proc"
  have inv: "ri_inert_test A s (ri_act_plug C ?K)"
    by (rule ri_false_receiver_inert[OF sub fresh ctx pre neq])
  have first: "ri_sc G T (ri_act_plug C R) (ri_act_plug C ?K)"
    by (rule ri_act_plug_sc[OF ctx receiver])
  have sc: "ri_sc G T (ri_act_plug C ?K) Q"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule first, rule post)
  have after: "ri_inert_test A s Q" by (rule ri_inert_test_sc[OF sc sub inv])
  have no: "\<not> ri_weak_barb k G T Q s" by (rule ri_inert_test_no_success[OF sub suc after])
  show False by (rule notE[OF no success])
qed

text \<open>The same actual matching and receiver are used. This theorem
  reduces the missing full adequacy converse to one universal pre-SC
  continuation extraction obligation, rather than to a suffix axiom.\<close>
lemma ri_matched_suffix_reflects_model:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::fs ri_nctx"
  assumes sub: "A \<subseteq> dom G" and suc: "s \<in> A"
    and decl: "G s = Some (RIValueKind E)" and fresh: "s \<notin> subj ` set os"
    and ctx: "ri_act_wf G T C H U"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s)
       (ri_act_plug C (RIPPar (ri_provider_list e u rs) (RIPVIn e y P)))"
    and dim: "ri_input_dim H e D" and pay: "ri_payload_resources H U k e u"
    and fr: "y \<notin> dom U"
    and sc: "ri_sc H (U(y := Some D)) P
       (RIPVGuard (ri_veq_atom (RI_X y) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
    and recv: "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k e u)) P R"
    and post: "ri_sc G T (ri_act_plug C R) Q" and success: "ri_weak_barb k G T Q s"
    and inj: "inj_on i (ri_resources k e)" and img: "i ` ri_resources k e \<subseteq> set os"
    and inc: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    and agg: "ri_closed_eval (ri_aggregate k e u) = of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
  shows "ri_input_models k e (set os) subj z c"
proof -
  let ?v = "ri_aggregate k e u"
  have receiver: "ri_sc H U R
       (RIPVGuard (ri_veq_atom ?v (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
    by (rule ri_actual_receiver_sc_from_exposure[OF ctx dim pay fr decl sc recv])
  have ev: "ri_closed_eval ?v = of_int c"
    by (rule ri_receiver_suffix_reflection[OF sub suc fresh ctx pre receiver post success])
  have eq: "of_int (ri_eval (z \<circ> i) (ri_res_expr k e)) = (of_int c :: real)"
    by (rule trans[OF agg[symmetric] ev])
  have result: "ri_eval (z \<circ> i) (ri_res_expr k e) = c" using eq by simp
  show ?thesis by (rule ri_pres_modelsI[where i=i], rule inj, rule img, rule inc, rule result)
qed

end
