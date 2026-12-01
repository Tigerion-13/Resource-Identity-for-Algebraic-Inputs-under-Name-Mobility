theory RI_Exact_Reduction
  imports RI_Active_Context
begin

text \<open>The paper-level Prim/Act/Red-Cong presentation, independent
  of the elementary ActLeft/ActRight/ActNew closure. Same primitive
  relation, no additional reduction axioms.\<close>
inductive ri_red_exact :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  ExactPrim: "ri_prim k G T P Q \<Longrightarrow> ri_red_exact k G T P Q"
| ExactAct: "ri_act_wf G T A H U \<Longrightarrow> ri_red_exact k H U P Q \<Longrightarrow>
    ri_red_exact k G T (ri_act_plug A P) (ri_act_plug A Q)"
| ExactCong: "ri_sc G T P P' \<Longrightarrow> ri_red_exact k G T P' Q' \<Longrightarrow> ri_sc G T Q' Q \<Longrightarrow> ri_red_exact k G T P Q"

lemma ri_exact_to_red:
  assumes r: "ri_red_exact k G T P Q"
  shows "ri_red k G T P Q"
  using r
proof (induction rule: ri_red_exact.induct)
  case ExactPrim
  show ?case by (rule ri_red.Prim, rule ExactPrim.hyps)
next
  case ExactAct
  show ?case by (rule ri_act_plug_red, rule ExactAct.hyps(1), rule ExactAct.IH)
next
  case ExactCong
  show ?case by (rule ri_red.RedCong, rule ExactCong.hyps(1), rule ExactCong.IH, rule ExactCong.hyps(3))
qed

lemma ri_exact_finite:
  assumes r: "ri_red_exact k G T P Q"
  shows "finite (dom G) \<and> finite (dom T)"
  by (rule ri_proc_wf_finite, rule ri_red_source, rule ri_exact_to_red, rule r)

lemma ri_exact_left:
  assumes r: "ri_red_exact k G T P Q" and wf: "ri_proc_wf G T R"
  shows "ri_red_exact k G T (RIPPar P R) (RIPPar Q R)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have c0: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole[OF fin[THEN conjunct1] fin[THEN conjunct2]])
  have c: "ri_act_wf G T [RIAParL R] G T" by (rule ri_act_wf.ALeft[OF c0 wf])
  have h: "ri_red_exact k G T (ri_act_plug [RIAParL R] P) (ri_act_plug [RIAParL R] Q)"
    by (rule ri_red_exact.ExactAct[OF c r])
  show ?thesis using h by (simp only: ri_act_plug.simps)
qed

lemma ri_exact_right:
  assumes wf: "ri_proc_wf G T R" and r: "ri_red_exact k G T P Q"
  shows "ri_red_exact k G T (RIPPar R P) (RIPPar R Q)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have c0: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole[OF fin[THEN conjunct1] fin[THEN conjunct2]])
  have c: "ri_act_wf G T [RIAParR R] G T" by (rule ri_act_wf.ARight[OF wf c0])
  have h: "ri_red_exact k G T (ri_act_plug [RIAParR R] P) (ri_act_plug [RIAParR R] Q)"
    by (rule ri_red_exact.ExactAct[OF c r])
  show ?thesis using h by (simp only: ri_act_plug.simps)
qed

lemma ri_exact_new:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and r: "ri_red_exact k (G(n := Some K)) T P Q"
  shows "ri_red_exact k G T (RIPNew n K P) (RIPNew n K Q)"
proof -
  note fin = ri_exact_finite[OF r]
  have c0: "ri_act_wf (G(n := Some K)) T [] (G(n := Some K)) T"
    by (rule ri_act_wf.AHole[OF fin[THEN conjunct1] fin[THEN conjunct2]])
  have c: "ri_act_wf G T [RIANew n K] (G(n := Some K)) T"
    by (rule ri_act_wf.ANew[OF fg ft fr c0])
  have h: "ri_red_exact k G T (ri_act_plug [RIANew n K] P) (ri_act_plug [RIANew n K] Q)"
    by (rule ri_red_exact.ExactAct[OF c r])
  show ?thesis using h by (simp only: ri_act_plug.simps)
qed

lemma ri_red_to_exact:
  assumes r: "ri_red k G T P Q"
  shows "ri_red_exact k G T P Q"
  using r
proof (induction rule: ri_red.induct)
  case Prim
  show ?case by (rule ri_red_exact.ExactPrim, rule Prim.hyps)
next
  case ActLeft
  show ?case by (rule ri_exact_left, rule ActLeft.IH, rule ActLeft.hyps(2))
next
  case ActRight
  show ?case by (rule ri_exact_right, rule ActRight.hyps(1), rule ActRight.IH)
next
  case ActNew
  show ?case by (rule ri_exact_new, rule ActNew.hyps(1), rule ActNew.hyps(2), rule ActNew.hyps(3), rule ActNew.IH)
next
  case RedCong
  show ?case by (rule ri_red_exact.ExactCong, rule RedCong.hyps(1), rule RedCong.IH, rule RedCong.hyps(3))
qed

lemma ri_red_exact_iff:
  "ri_red_exact k G T P Q \<longleftrightarrow> ri_red k G T P Q"
  by (rule iffI, rule ri_exact_to_red, assumption, rule ri_red_to_exact, assumption)

end
