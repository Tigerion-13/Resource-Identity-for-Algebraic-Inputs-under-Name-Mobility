theory RI_Active_Context
  imports RI_Provider_Order
begin

text \<open>FV157 Act and Appendix A.21: an explicit one-hole presentation.
  Frames are listed outside-to-inside. They are raw presentations, not
  alpha-quotiented contexts; plugging produces the existing alpha-class
  process. A restriction frame intentionally binds occurrences of its
  coordinate in the plugged term. There is no weakening at the hole.\<close>
datatype ('p, 'k) ri_act_frame =
    RIAParL 'p
  | RIAParR 'p
  | RIANew ri_name 'k

fun ri_act_plug :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc" where
  "ri_act_plug [] P = P"
| "ri_act_plug (RIAParL R # A) P = RIPPar (ri_act_plug A P) R"
| "ri_act_plug (RIAParR R # A) P = RIPPar R (ri_act_plug A P)"
| "ri_act_plug (RIANew n K # A) P = RIPNew n K (ri_act_plug A P)"

inductive ri_act_wf :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ('d ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> bool" where
  AHole: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_act_wf G T [] G T"
| ALeft: "ri_act_wf G T A H U \<Longrightarrow> ri_proc_wf G T R \<Longrightarrow> ri_act_wf G T (RIAParL R # A) H U"
| ARight: "ri_proc_wf G T R \<Longrightarrow> ri_act_wf G T A H U \<Longrightarrow> ri_act_wf G T (RIAParR R # A) H U"
| ANew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    ri_act_wf (G(n := Some K)) T A H U \<Longrightarrow> ri_act_wf G T (RIANew n K # A) H U"

lemma ri_act_outer_finite:
  assumes c: "ri_act_wf G T A H U"
  shows "finite (dom G) \<and> finite (dom T)"
  using c
  by (induction rule: ri_act_wf.induct) auto

lemma ri_act_hole_finite:
  assumes c: "ri_act_wf G T A H U"
  shows "finite (dom H) \<and> finite (dom U)"
  using c
  by (induction rule: ri_act_wf.induct) auto

lemma ri_act_hole_exact:
  assumes c: "ri_act_wf G T [] H U"
  shows "G = H \<and> T = U"
  using c by (cases rule: ri_act_wf.cases) auto

lemma ri_act_same_values:
  assumes c: "ri_act_wf G T A H U"
  shows "T = U"
  using c by (induction rule: ri_act_wf.induct) auto

lemma ri_act_name_extension:
  assumes c: "ri_act_wf G T A H U"
  shows "ri_ctx_extends G H"
  using c
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_ctx_extends_def by simp
next
  case ALeft
  show ?case by (rule ALeft.IH)
next
  case ARight
  show ?case by (rule ARight.IH)
next
  case (ANew G T n K A H U)
  have ext: "ri_ctx_extends G (G(n := Some K))"
    by (rule ri_ctx_fresh_extend, rule ANew.hyps(3))
  show ?case unfolding ri_ctx_extends_def
  proof (intro allI impI)
    fix x L
    assume d: "G x = Some L"
    have mid: "(G(n := Some K)) x = Some L"
      by (rule ri_ctx_extends_at, rule ext, rule d)
    show "H x = Some L"
      by (rule ri_ctx_extends_at, rule ANew.IH, rule mid)
  qed
qed

lemma ri_act_plug_wf:
  assumes c: "ri_act_wf G T A H U" and wf: "ri_proc_wf H U P"
  shows "ri_proc_wf G T (ri_act_plug A P)"
  using c wf
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule AHole.prems)
next
  case ALeft
  note fin = ri_proc_wf_finite[OF ALeft.hyps(2)]
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_wf.WFPar, rule fin[THEN conjunct1], rule fin[THEN conjunct2],
        rule ALeft.IH[OF ALeft.prems], rule ALeft.hyps(2))
next
  case ARight
  note fin = ri_proc_wf_finite[OF ARight.hyps(1)]
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_wf.WFPar, rule fin[THEN conjunct1], rule fin[THEN conjunct2],
        rule ARight.hyps(1), rule ARight.IH[OF ARight.prems])
next
  case ANew
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_wf.WFNew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule ANew.IH[OF ANew.prems])
qed

lemma ri_act_plug_sc:
  assumes c: "ri_act_wf G T A H U" and sc: "ri_sc H U P Q"
  shows "ri_sc G T (ri_act_plug A P) (ri_act_plug A Q)"
  using c sc
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule AHole.prems)
next
  case ALeft
  show ?case unfolding ri_act_plug.simps by (rule ri_sc_par_left, rule ALeft.IH[OF ALeft.prems], rule ALeft.hyps(2))
next
  case ARight
  show ?case unfolding ri_act_plug.simps by (rule ri_sc_par_right, rule ARight.hyps(1), rule ARight.IH[OF ARight.prems])
next
  case ANew
  show ?case unfolding ri_act_plug.simps by (rule ri_sc.SCNew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule ANew.IH[OF ANew.prems])
qed

lemma ri_act_plug_red:
  assumes c: "ri_act_wf G T A H U" and r: "ri_red k H U P Q"
  shows "ri_red k G T (ri_act_plug A P) (ri_act_plug A Q)"
  using c r
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule AHole.prems)
next
  case ALeft
  show ?case unfolding ri_act_plug.simps by (rule ri_red.ActLeft, rule ALeft.IH[OF ALeft.prems], rule ALeft.hyps(2))
next
  case ARight
  show ?case unfolding ri_act_plug.simps by (rule ri_red.ActRight, rule ARight.hyps(1), rule ARight.IH[OF ARight.prems])
next
  case ANew
  show ?case unfolding ri_act_plug.simps by (rule ri_red.ActNew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule ANew.IH[OF ANew.prems])
qed

lemma ri_act_plug_star:
  assumes c: "ri_act_wf G T A H U" and r: "ri_red_star k H U P Q"
  shows "ri_red_star k G T (ri_act_plug A P) (ri_act_plug A Q)"
  using r
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step Y Z)
  have edge: "ri_red k G T (ri_act_plug A Y) (ri_act_plug A Z)"
    by (rule ri_act_plug_red[OF c step.hyps(2)])
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, rule step.IH, rule edge)
qed

end
