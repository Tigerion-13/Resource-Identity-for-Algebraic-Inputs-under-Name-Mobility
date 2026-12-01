theory RI_Receiver_Pre_SC
  imports RI_Receiver_Class
begin

lemma ri_receiver_bad_new_iff:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and a: "a \<notin> dom G"
  shows "ri_bad_input (dom G) (ri_receiver_set G T e D c s) (RIPNew a K P) \<longleftrightarrow>
    ri_bad_input (dom G) (ri_receiver_set G T e D c s) P"
proof (rule ri_bad_input_new_iff[OF a])
  fix b d L
  assume b: "b \<notin> dom G" and d: "d \<notin> dom G"
    and l: "L \<in> ri_receiver_set G T e D c s"
  show "(atom b \<rightleftharpoons> atom d) \<bullet> L = L"
    by (rule ri_receiver_set_name_swap[OF fg ft dim b d l])
qed

lemma ri_receiver_ctx_extend:
  assumes ext: "ri_ctx_extends G H" and fresh: "a \<notin> dom H"
  shows "ri_ctx_extends G (H(a := Some K))"
proof (unfold ri_ctx_extends_def, intro allI impI)
  fix b L assume d: "G b = Some L"
  have mid: "H b = Some L" by (rule ri_ctx_extends_at[OF ext d])
  show "(H(a := Some K)) b = Some L"
    by (rule ri_ctx_extends_at[OF ri_ctx_fresh_extend[OF fresh] mid])
qed

text \<open>Universal pre-SC preservation with a fixed base, even inside
  restriction scopes. The only nontrivial prefix case is SCVIn: apply
  the accepted-class step lemma to the actual body SC in its actual
  local environment. SCTrans uses the same fixed base in both premises.\<close>
lemma ri_receiver_bad_sc_iff:
  fixes G :: "'d::fs ri_nctx" and T :: "'d ri_vctx"
  assumes sc: "ri_sc H U P Q" and ext: "ri_ctx_extends G H" and same: "U = T"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and dim: "ri_input_dim G e D"
  shows "ri_bad_input (dom G) (ri_receiver_set G T e D c s) P \<longleftrightarrow>
    ri_bad_input (dom G) (ri_receiver_set G T e D c s) Q"
  using sc ext same
proof (induction rule: ri_sc.induct)
  case SCRef
  show ?case by (rule refl)
next
  case SCSym
  show ?case by (rule sym, rule SCSym.IH[OF SCSym.prems])
next
  case SCTrans
  show ?case by (rule trans, rule SCTrans.IH(1)[OF SCTrans.prems], rule SCTrans.IH(2)[OF SCTrans.prems])
next
  case SCParUnit
  show ?case by (simp add: ri_bad_input_par_iff ri_bad_input_zero_no)
next
  case SCParComm
  show ?case by (auto simp: ri_bad_input_par_iff)
next
  case SCParAssoc
  show ?case by (auto simp: ri_bad_input_par_iff)
next
  case (SCNewUnit n H U K)
  have n: "n \<notin> dom G" by (rule ri_ctx_extends_absent_small[OF SCNewUnit.prems(1) SCNewUnit.hyps(1)])
  show ?case by (simp only: ri_receiver_bad_new_iff[OF fg ft dim n])
next
  case (SCNewComm a H b U K L P)
  have a: "a \<notin> dom G" by (rule ri_ctx_extends_absent_small[OF SCNewComm.prems(1) SCNewComm.hyps(1)])
  have b: "b \<notin> dom G" by (rule ri_ctx_extends_absent_small[OF SCNewComm.prems(1) SCNewComm.hyps(2)])
  show ?case by (simp only: ri_receiver_bad_new_iff[OF fg ft dim a] ri_receiver_bad_new_iff[OF fg ft dim b])
next
  case (SCExtr a H P U K Q)
  have a: "a \<notin> dom G" by (rule ri_ctx_extends_absent_small[OF SCExtr.prems(1) SCExtr.hyps(1)])
  show ?case by (simp only: ri_receiver_bad_new_iff[OF fg ft dim a] ri_bad_input_par_iff)
next
  case SCAlgOut
  show ?case by (simp add: ri_bad_input_vout_no)
next
  case SCAlgNGuard
  show ?case by (simp add: ri_bad_input_ng_no)
next
  case SCAlgVGuard
  show ?case by (simp add: ri_bad_input_vg_no)
next
  case SCPar
  show ?case by (simp only: ri_bad_input_par_iff SCPar.IH(1)[OF SCPar.prems] SCPar.IH(2)[OF SCPar.prems])
next
  case SCRep
  show ?case by (simp add: ri_bad_input_rep_no)
next
  case (SCNew H U a K P Q)
  have a: "a \<notin> dom G" by (rule ri_ctx_extends_absent_small[OF SCNew.prems(1) SCNew.hyps(3)])
  have ex: "ri_ctx_extends G (H(a := Some K))" by (rule ri_receiver_ctx_extend[OF SCNew.prems(1) SCNew.hyps(3)])
  show ?case by (simp only: ri_receiver_bad_new_iff[OF fg ft dim a] SCNew.IH[OF ex SCNew.prems(2)])
next
  case SCNIn
  show ?case by (simp add: ri_bad_input_nin_no)
next
  case (SCVIn H U f F x P Q)
  have fr: "x \<notin> dom T" by (fact SCVIn.hyps(4)[unfolded SCVIn.prems(2)])
  have body: "ri_sc H (T(x := Some F)) P Q" by (fact SCVIn.hyps(5)[unfolded SCVIn.prems(2)])
  have eq: "RIPVIn f x P \<in> ri_receiver_set G T e D c s \<longleftrightarrow>
      RIPVIn f x Q \<in> ri_receiver_set G T e D c s"
    by (rule ri_receiver_set_step_iff[OF fg ft dim SCVIn.prems(1) SCVIn.hyps(3) fr body])
  show ?case by (simp only: ri_bad_input_vin_iff eq)
next
  case SCNGuard
  show ?case by (simp add: ri_bad_input_ng_no)
next
  case SCVGuard
  show ?case by (simp add: ri_bad_input_vg_no)
qed

lemma ri_bad_input_plug_intro:
  assumes ctx: "ri_act_wf G T C H U" and sub: "A \<subseteq> dom G"
    and bad: "ri_bad_input A B P"
  shows "ri_bad_input A B (ri_act_plug C P)"
  using ctx sub
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (fact bad)
next
  case ALeft
  show ?case unfolding ri_act_plug.simps by (rule ri_bad_input.Left, rule ALeft.IH[OF ALeft.prems])
next
  case ARight
  show ?case unfolding ri_act_plug.simps by (rule ri_bad_input.Right, rule ARight.IH[OF ARight.prems])
next
  case (ANew G T a K C H U)
  have a: "a \<notin> A" using ANew.prems ANew.hyps(3) by auto
  have sub': "A \<subseteq> dom (G(a := Some K))" using ANew.prems unfolding ri_scope_dom_update by auto
  show ?case unfolding ri_act_plug.simps
    by (rule ri_bad_input.New, rule a, rule ANew.IH[OF sub'])
qed

lemma ri_integer_list_no_bad_input:
  fixes z :: "'idx \<Rightarrow> int"
  shows "\<not> ri_bad_input A B (ri_test_list (\<lambda>j. RIPVOut (subj j) (RI_C (of_int (z j)))) os)"
  by (induction os) (simp_all add: ri_test_list.simps ri_bad_input_zero_no ri_bad_input_par_iff ri_bad_input_vout_no)

lemma ri_one_shot_no_bad_input:
  fixes G :: "'d::fs ri_nctx" and z :: "'idx \<Rightarrow> int"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "x \<notin> dom T"
    and suc: "G s = Some (RIValueKind E)"
  shows "\<not> ri_bad_input (dom G) (ri_receiver_set G T e D c s) (ri_one_shot subj z os e x c s)"
proof -
  let ?B = "ri_receiver_set G T e D c s"
  let ?K = "ri_receiver_cont x c s :: 'd ri_proc"
  have wf: "ri_proc_wf G (T(x := Some D)) ?K" by (rule ri_receiver_cont_wf[OF fg ft suc])
  have mem: "RIPVIn e x ?K \<in> ?B" by (rule ri_receiver_setI[OF fr ri_sc.SCRef[OF wf]])
  have no: "\<not> ri_bad_input (dom G) ?B (RIPVIn e x ?K)"
  proof (rule notI)
    assume bad: "ri_bad_input (dom G) ?B (RIPVIn e x ?K)"
    have non: "RIPVIn e x ?K \<notin> ?B" by (rule ri_bad_input_vin_iff[THEN iffD1], rule bad)
    show False by (rule notE[OF non mem])
  qed
  have providers: "\<not> ri_bad_input (dom G) ?B
       (ri_test_list (\<lambda>j. RIPVOut (subj j) (RI_C (of_int (z j)))) os)"
    by (rule ri_integer_list_no_bad_input)
  show ?thesis
  proof (rule notI)
    assume bad: "ri_bad_input (dom G) ?B (ri_one_shot subj z os e x c s)"
    have split: "ri_bad_input (dom G) ?B
        (ri_test_list (\<lambda>j. RIPVOut (subj j) (RI_C (of_int (z j)))) os) \<or>
        ri_bad_input (dom G) ?B (RIPVIn e x ?K)"
      by (fact bad[unfolded ri_one_shot_def ri_bad_input_par_iff ri_receiver_cont_def[symmetric]])
    from split show False
    proof (rule disjE)
      assume h: "ri_bad_input (dom G) ?B
        (ri_test_list (\<lambda>j. RIPVOut (subj j) (RI_C (of_int (z j)))) os)"
      show False by (rule notE[OF providers h])
    next
      assume h: "ri_bad_input (dom G) ?B (RIPVIn e x ?K)"
      show False by (rule notE[OF no h])
    qed
  qed
qed

text \<open>The missing actual continuation extraction. The context, input
  binder, and receiver are those of the very same primitive exposure.
  No particular order or canonical choice of source SC is imposed.\<close>
lemma ri_one_shot_receiver_extract:
  fixes G :: "'d::fs ri_nctx" and z :: "'idx \<Rightarrow> int"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and dim: "ri_input_dim G e D"
    and fr: "x \<notin> dom T" and suc: "G s = Some (RIValueKind E)"
    and ctx: "ri_act_wf G T C H U"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s)
       (ri_act_plug C (RIPPar (ri_provider_list e u rs) (RIPVIn e y P)))"
    and hy: "y \<notin> dom U" and hd: "ri_input_dim H e F"
  shows "ri_sc H (U(y := Some F)) P
       (RIPVGuard (ri_veq_atom (RI_X y) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
proof -
  let ?B = "ri_receiver_set G T e D c s"
  let ?L = "RIPPar (ri_provider_list e u rs) (RIPVIn e y P)"
  have ext0: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have eq: "ri_bad_input (dom G) ?B (ri_one_shot subj z os e x c s) \<longleftrightarrow>
      ri_bad_input (dom G) ?B (ri_act_plug C ?L)"
    by (rule ri_receiver_bad_sc_iff[OF pre ext0 refl fg ft dim])
  have no: "\<not> ri_bad_input (dom G) ?B (ri_one_shot subj z os e x c s)"
    by (rule ri_one_shot_no_bad_input[OF fg ft fr suc])
  have mem: "RIPVIn e y P \<in> ?B"
  proof (rule ccontr)
    assume outside: "RIPVIn e y P \<notin> ?B"
    have b: "ri_bad_input (dom G) ?B (RIPVIn e y P)" by (rule ri_bad_input.Here[OF outside])
    have hole: "ri_bad_input (dom G) ?B ?L" by (rule ri_bad_input.Right[OF b])
    have whole: "ri_bad_input (dom G) ?B (ri_act_plug C ?L)"
      by (rule ri_bad_input_plug_intro[OF ctx], rule subset_refl, rule hole)
    have initial: "ri_bad_input (dom G) ?B (ri_one_shot subj z os e x c s)"
      by (rule eq[THEN iffD2], rule whole)
    show False by (rule notE[OF no initial])
  qed
  have same: "T = U" by (rule ri_act_same_values[OF ctx])
  have fresh: "y \<notin> dom T" by (fact hy[unfolded same[symmetric]])
  have body: "ri_sc G (T(y := Some D)) P (ri_receiver_cont y c s)"
    by (rule ri_receiver_set_at(2)[OF fg ft fresh mem])
  have ext: "ri_ctx_extends G H" by (rule ri_act_name_extension[OF ctx])
  have dim': "ri_input_dim H e D" by (rule ri_input_dim_weaken[OF dim ext])
  have de: "F = D" by (rule ri_input_dim_unique[OF hd dim'])
  note fin = ri_act_hole_finite[OF ctx]
  have fu: "finite (dom (U(y := Some D)))" by (rule ri_ctx_update_finite[OF fin[THEN conjunct2]])
  have et: "ri_ctx_extends (T(y := Some D)) (U(y := Some D))"
    unfolding same ri_ctx_extends_def by simp
  have out: "ri_sc H (U(y := Some D)) P (ri_receiver_cont y c s)"
    by (rule ri_sc_weaken[OF body fin[THEN conjunct1] fu ext et])
  show ?thesis unfolding de ri_receiver_cont_def[symmetric] by (fact out)
qed

end
