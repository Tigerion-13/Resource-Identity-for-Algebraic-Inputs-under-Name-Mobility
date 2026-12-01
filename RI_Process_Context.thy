theory RI_Process_Context
  imports RI_Active_Equivariance
begin

text \<open>FV157 Ctx and C-Hole: raw outside-to-inside frames. Plugging intentionally captures the designated coordinates. The hole interface is exact.\<close>
datatype ('p, 'k) ri_ctx_frame =
    RICLeft 'p | RICRight 'p | RICRep | RICNew ri_name 'k
  | RICNIn ri_name ri_name 'k | RICVIn ri_input ri_vvar
  | RICNG ri_ncond | RICVG ri_vcond

fun ri_ctx_plug :: "('d::fs ri_proc, 'd ri_kind) ri_ctx_frame list \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc" where
  "ri_ctx_plug [] P = P"
| "ri_ctx_plug (RICLeft R # C) P = RIPPar (ri_ctx_plug C P) R"
| "ri_ctx_plug (RICRight R # C) P = RIPPar R (ri_ctx_plug C P)"
| "ri_ctx_plug (RICRep # C) P = RIPRep (ri_ctx_plug C P)"
| "ri_ctx_plug (RICNew n K # C) P = RIPNew n K (ri_ctx_plug C P)"
| "ri_ctx_plug (RICNIn a n K # C) P = RIPNIn a n K (ri_ctx_plug C P)"
| "ri_ctx_plug (RICVIn e x # C) P = RIPVIn e x (ri_ctx_plug C P)"
| "ri_ctx_plug (RICNG c # C) P = RIPNGuard c (ri_ctx_plug C P)"
| "ri_ctx_plug (RICVG c # C) P = RIPVGuard c (ri_ctx_plug C P)"

inductive ri_ctx_wf :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ('d ri_proc, 'd ri_kind) ri_ctx_frame list \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> bool" where
  CHole: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_ctx_wf G T [] G T"
| CLeft: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_ctx_wf G T C H U \<Longrightarrow> ri_proc_wf G T R \<Longrightarrow> ri_ctx_wf G T (RICLeft R # C) H U"
| CRight: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_proc_wf G T R \<Longrightarrow> ri_ctx_wf G T C H U \<Longrightarrow> ri_ctx_wf G T (RICRight R # C) H U"
| CRep: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_ctx_wf G T C H U \<Longrightarrow> ri_ctx_wf G T (RICRep # C) H U"
| CNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow> ri_ctx_wf (G(n := Some K)) T C H U \<Longrightarrow> ri_ctx_wf G T (RICNew n K # C) H U"
| CNIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some RINameKind \<Longrightarrow> n \<notin> dom G \<Longrightarrow> ri_ctx_wf (G(n := Some K)) T C H U \<Longrightarrow> ri_ctx_wf G T (RICNIn a n K # C) H U"
| CVIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> ri_ctx_wf G (T(x := Some D)) C H U \<Longrightarrow> ri_ctx_wf G T (RICVIn e x # C) H U"
| CNG: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_ncond_wf G c \<Longrightarrow> ri_ctx_wf G T C H U \<Longrightarrow> ri_ctx_wf G T (RICNG c # C) H U"
| CVG: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_vcond_wf T c \<Longrightarrow> ri_ctx_wf G T C H U \<Longrightarrow> ri_ctx_wf G T (RICVG c # C) H U"

lemma ri_ctx_hole_exact:
  assumes c: "ri_ctx_wf G T [] H U"
  shows "G = H \<and> T = U"
  using c by (cases rule: ri_ctx_wf.cases) auto

lemma ri_ctx_outer_finite:
  assumes c: "ri_ctx_wf G T C H U"
  shows "finite (dom G) \<and> finite (dom T)"
  using c by (cases rule: ri_ctx_wf.cases) auto

lemma ri_ctx_hole_finite:
  assumes c: "ri_ctx_wf G T C H U"
  shows "finite (dom H) \<and> finite (dom U)"
  using c by (induction rule: ri_ctx_wf.induct) auto

lemma ri_ctx_plug_append:
  "ri_ctx_plug (C @ E) P = ri_ctx_plug C (ri_ctx_plug E P)"
proof (induction C)
  case Nil show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all only: append.simps ri_ctx_plug.simps Cons.IH)
qed

lemma ri_ctx_compose:
  assumes c: "ri_ctx_wf G T C H U" and e: "ri_ctx_wf H U E J W"
  shows "ri_ctx_wf G T (C @ E) J W"
  using c e
proof (induction rule: ri_ctx_wf.induct)
  case CHole show ?case unfolding append.simps by (rule CHole.prems)
next
  case CLeft
  show ?case unfolding append.simps
    by (rule ri_ctx_wf.CLeft, rule CLeft.hyps(1), rule CLeft.hyps(2), rule CLeft.IH[OF CLeft.prems], rule CLeft.hyps(4))
next
  case CRight
  show ?case unfolding append.simps
    by (rule ri_ctx_wf.CRight, rule CRight.hyps(1), rule CRight.hyps(2), rule CRight.hyps(3), rule CRight.IH[OF CRight.prems])
next
  case CRep
  show ?case unfolding append.simps
    by (rule ri_ctx_wf.CRep, rule CRep.hyps(1), rule CRep.hyps(2), rule CRep.IH[OF CRep.prems])
next
  case CNew
  show ?case unfolding append.simps
    by (rule ri_ctx_wf.CNew, rule CNew.hyps(1), rule CNew.hyps(2), rule CNew.hyps(3), rule CNew.IH[OF CNew.prems])
next
  case CNIn
  show ?case unfolding append.simps
    by (rule ri_ctx_wf.CNIn, rule CNIn.hyps(1), rule CNIn.hyps(2), rule CNIn.hyps(3), rule CNIn.hyps(4), rule CNIn.IH[OF CNIn.prems])
next
  case CVIn
  show ?case unfolding append.simps
    by (rule ri_ctx_wf.CVIn, rule CVIn.hyps(1), rule CVIn.hyps(2), rule CVIn.hyps(3), rule CVIn.hyps(4), rule CVIn.IH[OF CVIn.prems])
next
  case CNG
  show ?case unfolding append.simps
    by (rule ri_ctx_wf.CNG, rule CNG.hyps(1), rule CNG.hyps(2), rule CNG.hyps(3), rule CNG.IH[OF CNG.prems])
next
  case CVG
  show ?case unfolding append.simps
    by (rule ri_ctx_wf.CVG, rule CVG.hyps(1), rule CVG.hyps(2), rule CVG.hyps(3), rule CVG.IH[OF CVG.prems])
qed

lemma ri_ctx_plug_wf:
  assumes c: "ri_ctx_wf G T C H U" and h: "ri_proc_wf H U P"
  shows "ri_proc_wf G T (ri_ctx_plug C P)"
  using c h
proof (induction rule: ri_ctx_wf.induct)
  case CHole show ?case unfolding ri_ctx_plug.simps by (rule CHole.prems)
next
  case CLeft
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_proc_wf.WFPar, rule CLeft.hyps(1), rule CLeft.hyps(2), rule CLeft.IH[OF CLeft.prems], rule CLeft.hyps(4))
next
  case CRight
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_proc_wf.WFPar, rule CRight.hyps(1), rule CRight.hyps(2), rule CRight.hyps(3), rule CRight.IH[OF CRight.prems])
next
  case CRep
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_proc_wf.WFRep, rule CRep.hyps(1), rule CRep.hyps(2), rule CRep.IH[OF CRep.prems])
next
  case CNew
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_proc_wf.WFNew, rule CNew.hyps(1), rule CNew.hyps(2), rule CNew.hyps(3), rule CNew.IH[OF CNew.prems])
next
  case CNIn
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_proc_wf.WFNIn, rule CNIn.hyps(1), rule CNIn.hyps(2), rule CNIn.hyps(3), rule CNIn.hyps(4), rule CNIn.IH[OF CNIn.prems])
next
  case CVIn
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_proc_wf.WFVIn, rule CVIn.hyps(1), rule CVIn.hyps(2), rule CVIn.hyps(3), rule CVIn.hyps(4), rule CVIn.IH[OF CVIn.prems])
next
  case CNG
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_proc_wf.WFNGuard, rule CNG.hyps(1), rule CNG.hyps(2), rule CNG.hyps(3), rule CNG.IH[OF CNG.prems])
next
  case CVG
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_proc_wf.WFVGuard, rule CVG.hyps(1), rule CVG.hyps(2), rule CVG.hyps(3), rule CVG.IH[OF CVG.prems])
qed

lemma ri_ctx_plug_sc:
  assumes c: "ri_ctx_wf G T C H U" and h: "ri_sc H U P Q"
  shows "ri_sc G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
  using c h
proof (induction rule: ri_ctx_wf.induct)
  case CHole show ?case unfolding ri_ctx_plug.simps by (rule CHole.prems)
next
  case CLeft
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_sc.SCPar, rule CLeft.IH[OF CLeft.prems], rule ri_sc.SCRef[OF CLeft.hyps(4)])
next
  case CRight
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_sc.SCPar, rule ri_sc.SCRef[OF CRight.hyps(3)], rule CRight.IH[OF CRight.prems])
next
  case CRep
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_sc.SCRep, rule CRep.IH[OF CRep.prems])
next
  case CNew
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_sc.SCNew, rule CNew.hyps(1), rule CNew.hyps(2), rule CNew.hyps(3), rule CNew.IH[OF CNew.prems])
next
  case CNIn
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_sc.SCNIn, rule CNIn.hyps(1), rule CNIn.hyps(2), rule CNIn.hyps(3), rule CNIn.hyps(4), rule CNIn.IH[OF CNIn.prems])
next
  case CVIn
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_sc.SCVIn, rule CVIn.hyps(1), rule CVIn.hyps(2), rule CVIn.hyps(3), rule CVIn.hyps(4), rule CVIn.IH[OF CVIn.prems])
next
  case CNG
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_sc.SCNGuard, rule CNG.hyps(1), rule CNG.hyps(2), rule CNG.hyps(3), rule CNG.IH[OF CNG.prems])
next
  case CVG
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_sc.SCVGuard, rule CVG.hyps(1), rule CVG.hyps(2), rule CVG.hyps(3), rule CVG.IH[OF CVG.prems])
qed

fun ri_act_as_ctx where
  "ri_act_as_ctx [] = []"
| "ri_act_as_ctx (RIAParL R # A) = RICLeft R # ri_act_as_ctx A"
| "ri_act_as_ctx (RIAParR R # A) = RICRight R # ri_act_as_ctx A"
| "ri_act_as_ctx (RIANew n K # A) = RICNew n K # ri_act_as_ctx A"

lemma ri_act_as_ctx_plug:
  "ri_ctx_plug (ri_act_as_ctx A) P = ri_act_plug A P"
proof (induction A)
  case Nil show ?case by (simp only: ri_act_as_ctx.simps ri_ctx_plug.simps ri_act_plug.simps)
next
  case (Cons f A)
  show ?case by (cases f) (simp_all only: ri_act_as_ctx.simps ri_ctx_plug.simps ri_act_plug.simps Cons.IH)
qed

lemma ri_act_as_ctx_wf:
  assumes c: "ri_act_wf G T A H U"
  shows "ri_ctx_wf G T (ri_act_as_ctx A) H U"
  using c
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_as_ctx.simps by (rule ri_ctx_wf.CHole, rule AHole.hyps(1), rule AHole.hyps(2))
next
  case ALeft
  note fin = ri_proc_wf_finite[OF ALeft.hyps(2)]
  show ?case unfolding ri_act_as_ctx.simps
    by (rule ri_ctx_wf.CLeft, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule ALeft.IH, rule ALeft.hyps(2))
next
  case ARight
  note fin = ri_proc_wf_finite[OF ARight.hyps(1)]
  show ?case unfolding ri_act_as_ctx.simps
    by (rule ri_ctx_wf.CRight, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule ARight.hyps(1), rule ARight.IH)
next
  case ANew
  show ?case unfolding ri_act_as_ctx.simps
    by (rule ri_ctx_wf.CNew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule ANew.IH)
qed

end
