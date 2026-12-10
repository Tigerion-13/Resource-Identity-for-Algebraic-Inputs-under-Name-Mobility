theory RI_Reduction
  imports RI_Primitive_Reduction
begin

text \<open>Full reduction, with the elementary clauses of FV157's Act
  grammar as separate inference rules. These are closure under left and
  right parallel and restriction, not under prefix, guard or replication.
  An arbitrary finite exact-hole Act context is intended to be accounted
  for by iterating these elementary rules; the separate exact-hole
  presentation and its equivalence are a subsequent certification task.\<close>
inductive ri_red :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  Prim: "ri_prim k G T P Q \<Longrightarrow> ri_red k G T P Q"
| ActLeft: "ri_red k G T P Q \<Longrightarrow> ri_proc_wf G T R \<Longrightarrow>
    ri_red k G T (RIPPar P R) (RIPPar Q R)"
| ActRight: "ri_proc_wf G T R \<Longrightarrow> ri_red k G T P Q \<Longrightarrow>
    ri_red k G T (RIPPar R P) (RIPPar R Q)"
| ActNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow>
    ri_red k (G(a := Some K)) T P Q \<Longrightarrow>
    ri_red k G T (RIPNew a K P) (RIPNew a K Q)"
| RedCong: "ri_sc G T P P' \<Longrightarrow> ri_red k G T P' Q' \<Longrightarrow> ri_sc G T Q' Q \<Longrightarrow>
    ri_red k G T P Q"

lemma ri_red_typed:
  assumes r: "ri_red k G T P Q"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
  using r
proof (induction rule: ri_red.induct)
  case Prim
  show ?case by (rule ri_prim_typed[OF Prim.hyps])
next
  case ActLeft
  note fin = ri_proc_wf_finite[OF ActLeft.hyps(2)]
  show ?case by (rule conjI,
    rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] ActLeft.IH[THEN conjunct1] ActLeft.hyps(2)],
    rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] ActLeft.IH[THEN conjunct2] ActLeft.hyps(2)])
next
  case ActRight
  note fin = ri_proc_wf_finite[OF ActRight.hyps(1)]
  show ?case by (rule conjI,
    rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] ActRight.hyps(1) ActRight.IH[THEN conjunct1]],
    rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] ActRight.hyps(1) ActRight.IH[THEN conjunct2]])
next
  case ActNew
  show ?case by (rule conjI,
    rule ri_proc_wf.WFNew[OF ActNew.hyps(1,2,3) ActNew.IH[THEN conjunct1]],
    rule ri_proc_wf.WFNew[OF ActNew.hyps(1,2,3) ActNew.IH[THEN conjunct2]])
next
  case RedCong
  show ?case by (rule conjI[OF ri_sc_source[OF RedCong.hyps(1)] ri_sc_target[OF RedCong.hyps(3)]])
qed

lemma ri_red_source: "ri_red k G T P Q \<Longrightarrow> ri_proc_wf G T P"
  by (rule ri_red_typed[THEN conjunct1], assumption)
lemma ri_red_subject: "ri_red k G T P Q \<Longrightarrow> ri_proc_wf G T Q"
  by (rule ri_red_typed[THEN conjunct2], assumption)

abbreviation ri_red_star where
  "ri_red_star k G T \<equiv> rtranclp (ri_red k G T)"

lemma ri_red_star_subject:
  assumes wf: "ri_proc_wf G T P" and r: "ri_red_star k G T P Q"
  shows "ri_proc_wf G T Q"
  using r
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule wf)
next
  case step
  show ?case by (rule ri_red_subject[OF step.hyps(2)])
qed

end
