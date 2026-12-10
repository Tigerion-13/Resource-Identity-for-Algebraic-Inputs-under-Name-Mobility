theory RI_Weak_Contextual_Equivalence
  imports RI_Reduction_Transport
begin

section \<open>Process Context\<close>

(* Source theory: RI_Process_Context (v1.1.0). Original body follows. *)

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

inductive ri_ctx_wf :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ('d ri_proc, 'd ri_kind) ri_ctx_frame list \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> bool" where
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


section \<open>Context Equivariance\<close>

(* Source theory: RI_Context_Equivariance (v1.1.0). Original body follows. *)

fun ri_ctx_transport :: "perm \<Rightarrow> ('d::fs ri_proc, 'd ri_kind) ri_ctx_frame list \<Rightarrow> ('d ri_proc, 'd ri_kind) ri_ctx_frame list" where
  "ri_ctx_transport p [] = []"
| "ri_ctx_transport p (RICLeft R # C) = RICLeft (p \<bullet> R) # ri_ctx_transport p C"
| "ri_ctx_transport p (RICRight R # C) = RICRight (p \<bullet> R) # ri_ctx_transport p C"
| "ri_ctx_transport p (RICRep # C) = RICRep # ri_ctx_transport p C"
| "ri_ctx_transport p (RICNew n K # C) = RICNew (p \<bullet> n) K # ri_ctx_transport p C"
| "ri_ctx_transport p (RICNIn a n K # C) = RICNIn (p \<bullet> a) (p \<bullet> n) K # ri_ctx_transport p C"
| "ri_ctx_transport p (RICVIn e x # C) = RICVIn (p \<bullet> e) (p \<bullet> x) # ri_ctx_transport p C"
| "ri_ctx_transport p (RICNG c # C) = RICNG (p \<bullet> c) # ri_ctx_transport p C"
| "ri_ctx_transport p (RICVG c # C) = RICVG (p \<bullet> c) # ri_ctx_transport p C"

lemma ri_ctx_transport_inverse:
  "ri_ctx_transport (-p) (ri_ctx_transport p C) = C"
proof (induction C)
  case Nil show ?case by (simp only: ri_ctx_transport.simps)
next
  case (Cons f C)
  show ?case by (cases f) (simp_all only: ri_ctx_transport.simps permute_minus_cancel Cons.IH)
qed

lemma ri_ctx_plug_perm:
  "ri_ctx_plug (ri_ctx_transport p C) (p \<bullet> P) = p \<bullet> ri_ctx_plug C P"
proof (induction C)
  case Nil show ?case by (simp only: ri_ctx_transport.simps ri_ctx_plug.simps)
next
  case (Cons f C)
  show ?case by (cases f) (simp_all only: ri_ctx_transport.simps ri_ctx_plug.simps ri_proc.perm_simps permute_pure Cons.IH)
qed

lemma ri_ctx_wf_perm_forward:
  assumes c: "ri_ctx_wf G T C H U"
  shows "ri_ctx_wf (p \<bullet> G) (p \<bullet> T) (ri_ctx_transport p C) (p \<bullet> H) (p \<bullet> U)"
  using c
proof (induction rule: ri_ctx_wf.induct)
  case CHole
  show ?case unfolding ri_ctx_transport.simps
    by (rule ri_ctx_wf.CHole, rule ri_ctx_perm_finite, rule CHole.hyps(1), rule ri_ctx_perm_finite, rule CHole.hyps(2))
next
  case CLeft
  show ?case unfolding ri_ctx_transport.simps
    by (rule ri_ctx_wf.CLeft, rule ri_ctx_perm_finite, rule CLeft.hyps(1), rule ri_ctx_perm_finite, rule CLeft.hyps(2), rule CLeft.IH, rule ri_proc_wf_perm_forward, rule CLeft.hyps(4))
next
  case CRight
  show ?case unfolding ri_ctx_transport.simps
    by (rule ri_ctx_wf.CRight, rule ri_ctx_perm_finite, rule CRight.hyps(1), rule ri_ctx_perm_finite, rule CRight.hyps(2), rule ri_proc_wf_perm_forward, rule CRight.hyps(3), rule CRight.IH)
next
  case CRep
  show ?case unfolding ri_ctx_transport.simps
    by (rule ri_ctx_wf.CRep, rule ri_ctx_perm_finite, rule CRep.hyps(1), rule ri_ctx_perm_finite, rule CRep.hyps(2), rule CRep.IH)
next
  case CNew
  show ?case unfolding ri_ctx_transport.simps
    by (rule ri_ctx_wf.CNew, rule ri_ctx_perm_finite, rule CNew.hyps(1), rule ri_ctx_perm_finite, rule CNew.hyps(2), rule ri_ctx_absent_perm, rule CNew.hyps(3), rule CNew.IH[unfolded ri_ctx_update_perm])
next
  case CNIn
  show ?case unfolding ri_ctx_transport.simps
    by (rule ri_ctx_wf.CNIn, rule ri_ctx_perm_finite, rule CNIn.hyps(1), rule ri_ctx_perm_finite, rule CNIn.hyps(2), rule ri_ctx_decl_perm, rule CNIn.hyps(3), rule ri_ctx_absent_perm, rule CNIn.hyps(4), rule CNIn.IH[unfolded ri_ctx_update_perm])
next
  case CVIn
  show ?case unfolding ri_ctx_transport.simps
    by (rule ri_ctx_wf.CVIn, rule ri_ctx_perm_finite, rule CVIn.hyps(1), rule ri_ctx_perm_finite, rule CVIn.hyps(2), rule ri_input_dim_perm_forward, rule CVIn.hyps(1), rule CVIn.hyps(3), rule ri_ctx_absent_perm, rule CVIn.hyps(4), rule CVIn.IH[unfolded ri_ctx_update_perm])
next
  case CNG
  show ?case unfolding ri_ctx_transport.simps
    by (rule ri_ctx_wf.CNG, rule ri_ctx_perm_finite, rule CNG.hyps(1), rule ri_ctx_perm_finite, rule CNG.hyps(2), rule ri_ncond_wf_perm_forward, rule CNG.hyps(1), rule CNG.hyps(3), rule CNG.IH)
next
  case CVG
  show ?case unfolding ri_ctx_transport.simps
    by (rule ri_ctx_wf.CVG, rule ri_ctx_perm_finite, rule CVG.hyps(1), rule ri_ctx_perm_finite, rule CVG.hyps(2), rule ri_vcond_wf_perm_forward, rule CVG.hyps(2), rule CVG.hyps(3), rule CVG.IH)
qed

lemma ri_ctx_wf_perm_iff:
  "ri_ctx_wf (p \<bullet> G) (p \<bullet> T) (ri_ctx_transport p C) (p \<bullet> H) (p \<bullet> U) \<longleftrightarrow> ri_ctx_wf G T C H U"
proof (rule iffI)
  assume c: "ri_ctx_wf (p \<bullet> G) (p \<bullet> T) (ri_ctx_transport p C) (p \<bullet> H) (p \<bullet> U)"
  have moved: "ri_ctx_wf ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T))
    (ri_ctx_transport (-p) (ri_ctx_transport p C)) ((-p) \<bullet> (p \<bullet> H)) ((-p) \<bullet> (p \<bullet> U))"
    by (rule ri_ctx_wf_perm_forward, rule c)
  show "ri_ctx_wf G T C H U" by (rule moved[unfolded permute_minus_cancel ri_ctx_transport_inverse])
next
  assume c: "ri_ctx_wf G T C H U"
  show "ri_ctx_wf (p \<bullet> G) (p \<bullet> T) (ri_ctx_transport p C) (p \<bullet> H) (p \<bullet> U)"
    by (rule ri_ctx_wf_perm_forward, rule c)
qed


section \<open>Barbs\<close>

(* Source theory: RI_Barbs (v1.1.0). Original body follows. *)

text \<open>FV157 Barb / Reachable-Barb and Appendix B.74: a public subject, a typed active presentation, and an actual output at its hole. No reduction under a prefix, guard or replication is built into immediate observation.\<close>
definition ri_output_on :: "ri_name \<Rightarrow> 'd::fs ri_proc \<Rightarrow> bool" where
  "ri_output_on a L \<longleftrightarrow> (\<exists>m. L = RIPNOut a m) \<or> (\<exists>v. L = RIPVOut a v)"

definition ri_barb :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_name \<Rightarrow> bool" where
  "ri_barb G T P a \<longleftrightarrow> a \<in> dom G \<and>
    (\<exists>A H U L. ri_act_wf G T A H U \<and> ri_proc_wf H U L \<and> ri_output_on a L \<and>
       ri_sc G T P (ri_act_plug A L) \<and> a \<in> ri_proc_names (ri_act_plug A L))"

definition ri_weak_barb where
  "ri_weak_barb k G T P a \<longleftrightarrow> (\<exists>Q. ri_red_star k G T P Q \<and> ri_barb G T Q a)"

lemma ri_barbI:
  assumes a: "a \<in> dom G" and c: "ri_act_wf G T A H U" and w: "ri_proc_wf H U L"
    and o: "ri_output_on a L" and s: "ri_sc G T P (ri_act_plug A L)"
    and f: "a \<in> ri_proc_names (ri_act_plug A L)"
  shows "ri_barb G T P a"
  unfolding ri_barb_def
  by (rule conjI, rule a, rule exI[where x=A], rule exI[where x=H], rule exI[where x=U],
      rule exI[where x=L], rule conjI, rule c, rule conjI, rule w, rule conjI, rule o,
      rule conjI, rule s, rule f)

lemma ri_barbE:
  assumes b: "ri_barb G T P a"
  obtains A H U L where "a \<in> dom G" "ri_act_wf G T A H U" "ri_proc_wf H U L"
    "ri_output_on a L" "ri_sc G T P (ri_act_plug A L)" "a \<in> ri_proc_names (ri_act_plug A L)"
  using b unfolding ri_barb_def by (elim conjE exE) (rule that; assumption)

lemma ri_output_names:
  assumes o: "ri_output_on a L"
  shows "a \<in> ri_proc_names L"
  using o unfolding ri_output_on_def by (auto simp: ri_names_nout ri_names_vout)

lemma ri_barb_output:
  assumes w: "ri_proc_wf G T L" and o: "ri_output_on a L"
  shows "ri_barb G T L a"
proof -
  note fin = ri_proc_wf_finite[OF w]
  have f: "a \<in> ri_proc_names L" by (rule ri_output_names, rule o)
  have a: "a \<in> dom G" by (rule subsetD[OF ri_proc_wf_names[OF w] f])
  have c: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have s: "ri_sc G T L (ri_act_plug [] L)" unfolding ri_act_plug.simps by (rule ri_sc.SCRef, rule w)
  have f': "a \<in> ri_proc_names (ri_act_plug [] L)" unfolding ri_act_plug.simps by (rule f)
  show ?thesis by (rule ri_barbI[where A="[]" and H=G and U=T and L=L], rule a, rule c, rule w, rule o, rule s, rule f')
qed

lemma ri_barb_source:
  assumes b: "ri_barb G T P a"
  shows "ri_proc_wf G T P"
proof -
  from b obtain A H U L where a: "a \<in> dom G" and c: "ri_act_wf G T A H U"
    and w: "ri_proc_wf H U L" and o: "ri_output_on a L"
    and s: "ri_sc G T P (ri_act_plug A L)" and f: "a \<in> ri_proc_names (ri_act_plug A L)"
    by (rule ri_barbE)
  show ?thesis by (rule ri_sc_source, rule s)
qed

lemma ri_barb_free:
  assumes b: "ri_barb G T P a"
  shows "a \<in> ri_proc_names P"
proof -
  from b obtain A H U L where a: "a \<in> dom G" and c: "ri_act_wf G T A H U"
    and w: "ri_proc_wf H U L" and o: "ri_output_on a L"
    and s: "ri_sc G T P (ri_act_plug A L)" and f: "a \<in> ri_proc_names (ri_act_plug A L)"
    by (rule ri_barbE)
  show ?thesis unfolding ri_sc_names[OF s] by (rule f)
qed

lemma ri_barb_sc:
  assumes s: "ri_sc G T P Q" and b: "ri_barb G T P a"
  shows "ri_barb G T Q a"
proof -
  from b obtain A H U L where a: "a \<in> dom G" and c: "ri_act_wf G T A H U"
    and w: "ri_proc_wf H U L" and o: "ri_output_on a L"
    and pre: "ri_sc G T P (ri_act_plug A L)" and f: "a \<in> ri_proc_names (ri_act_plug A L)"
    by (rule ri_barbE)
  have scq: "ri_sc G T Q (ri_act_plug A L)"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule s, rule pre)
  show ?thesis by (rule ri_barbI[where A=A and H=H and U=U and L=L], rule a, rule c, rule w, rule o, rule scq, rule f)
qed

lemma ri_output_perm:
  assumes o: "ri_output_on a L"
  shows "ri_output_on (p \<bullet> a) (p \<bullet> L)"
  using o unfolding ri_output_on_def by (auto simp: ri_proc.perm_simps)

lemma ri_proc_name_mem_perm:
  assumes m: "a \<in> ri_proc_names P"
  shows "p \<bullet> a \<in> ri_proc_names (p \<bullet> P)"
proof (rule ccontr)
  assume n: "\<not> p \<bullet> a \<in> ri_proc_names (p \<bullet> P)"
  have old: "(-p) \<bullet> (p \<bullet> a) \<notin> ri_proc_names ((-p) \<bullet> (p \<bullet> P))"
    by (rule ri_sc_name_fresh_perm, rule n)
  have no: "a \<notin> ri_proc_names P" by (rule old[unfolded permute_minus_cancel])
  show False by (rule notE[OF no m])
qed

lemma ri_barb_perm_forward:
  assumes b: "ri_barb G T P a"
  shows "ri_barb (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a)"
proof -
  from b obtain A H U L where a: "a \<in> dom G" and c: "ri_act_wf G T A H U"
    and w: "ri_proc_wf H U L" and o: "ri_output_on a L"
    and s: "ri_sc G T P (ri_act_plug A L)" and f: "a \<in> ri_proc_names (ri_act_plug A L)"
    by (rule ri_barbE)
  have d: "p \<bullet> a \<in> dom (p \<bullet> G)" unfolding ri_ctx_perm_dom by (rule imageI, rule a)
  have cp: "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U)"
    by (rule ri_act_wf_perm_forward, rule c)
  have wp: "ri_proc_wf (p \<bullet> H) (p \<bullet> U) (p \<bullet> L)" by (rule ri_proc_wf_perm_forward, rule w)
  have op: "ri_output_on (p \<bullet> a) (p \<bullet> L)" by (rule ri_output_perm, rule o)
  have sp: "ri_sc (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_act_plug (ri_act_transport p A) (p \<bullet> L))"
    unfolding ri_act_plug_perm by (rule ri_sc_perm_forward, rule s)
  have fp: "p \<bullet> a \<in> ri_proc_names (ri_act_plug (ri_act_transport p A) (p \<bullet> L))"
    unfolding ri_act_plug_perm by (rule ri_proc_name_mem_perm, rule f)
  show ?thesis by (rule ri_barbI, rule d, rule cp, rule wp, rule op, rule sp, rule fp)
qed

lemma ri_barb_perm_iff:
  "ri_barb (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a) \<longleftrightarrow> ri_barb G T P a"
proof (rule iffI)
  assume b: "ri_barb (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a)"
  have old: "ri_barb ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> a))"
    by (rule ri_barb_perm_forward, rule b)
  show "ri_barb G T P a" by (rule old[unfolded permute_minus_cancel])
next
  assume b: "ri_barb G T P a"
  show "ri_barb (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a)" by (rule ri_barb_perm_forward, rule b)
qed

lemma ri_weak_barbI:
  assumes r: "ri_red_star k G T P Q" and b: "ri_barb G T Q a"
  shows "ri_weak_barb k G T P a"
  unfolding ri_weak_barb_def by (rule exI[where x=Q], rule conjI, rule r, rule b)

lemma ri_weak_barbE:
  assumes b: "ri_weak_barb k G T P a"
  obtains Q where "ri_red_star k G T P Q" "ri_barb G T Q a"
  using b unfolding ri_weak_barb_def by (elim exE conjE) (rule that; assumption)

lemma ri_barb_weak:
  assumes b: "ri_barb G T P a"
  shows "ri_weak_barb k G T P a"
  by (rule ri_weak_barbI, rule rtranclp.rtrancl_refl, rule b)

lemma ri_weak_barb_prepend:
  assumes r: "ri_red_star k G T P Q" and b: "ri_weak_barb k G T Q a"
  shows "ri_weak_barb k G T P a"
proof -
  from b obtain S where tail: "ri_red_star k G T Q S" and hit: "ri_barb G T S a"
    by (rule ri_weak_barbE)
  have path: "ri_red_star k G T P S" by (rule rtranclp_trans, rule r, rule tail)
  show ?thesis by (rule ri_weak_barbI[OF path hit])
qed

lemma ri_weak_barb_perm_forward:
  assumes b: "ri_weak_barb k G T P a"
  shows "ri_weak_barb k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a)"
proof -
  from b obtain Q where r: "ri_red_star k G T P Q" and hit: "ri_barb G T Q a" by (rule ri_weak_barbE)
  show ?thesis by (rule ri_weak_barbI, rule ri_red_star_perm_forward, rule r, rule ri_barb_perm_forward, rule hit)
qed

lemma ri_weak_barb_perm_iff:
  "ri_weak_barb k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a) \<longleftrightarrow> ri_weak_barb k G T P a"
proof (rule iffI)
  assume b: "ri_weak_barb k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a)"
  have old: "ri_weak_barb k ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> a))"
    by (rule ri_weak_barb_perm_forward, rule b)
  show "ri_weak_barb k G T P a" by (rule old[unfolded permute_minus_cancel])
next
  assume b: "ri_weak_barb k G T P a"
  show "ri_weak_barb k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> a)" by (rule ri_weak_barb_perm_forward, rule b)
qed


section \<open>Weak Congruence\<close>

(* Source theory: RI_Weak_Congruence (v1.1.0). Original body follows. *)

text \<open>FV157 WBC, WBC-Ctx and Ext-Mon. The Boolean parameter ext_flag
  selects public-name extension stability; it never extends the value
  environment in Ext-Mon. All family members are typed.\<close>
type_synonym 'd ri_relation_family = "'d ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool"

definition ri_weak_family :: "ri_discipline \<Rightarrow> bool \<Rightarrow> 'd::{fs,ab_group_add} ri_relation_family \<Rightarrow> bool" where
  "ri_weak_family k ext_flag R \<longleftrightarrow>
    (\<forall>G T P Q. R G T P Q \<longrightarrow> ri_proc_wf G T P \<and> ri_proc_wf G T Q) \<and>
    (\<forall>G T P Q. R G T P Q \<longrightarrow> R G T Q P) \<and>
    (\<forall>G T P Q P'. R G T P Q \<longrightarrow> ri_red k G T P P' \<longrightarrow>
        (\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q')) \<and>
    (\<forall>G T P Q a. R G T P Q \<longrightarrow> ri_barb G T P a \<longrightarrow> ri_weak_barb k G T Q a) \<and>
    (\<forall>G T H U C P Q. R H U P Q \<longrightarrow> ri_ctx_wf G T C H U \<longrightarrow>
        R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)) \<and>
    (ext_flag \<longrightarrow> (\<forall>G T H P Q. R G T P Q \<longrightarrow> finite (dom H) \<longrightarrow> ri_ctx_extends G H \<longrightarrow> R H T P Q))"

lemma ri_weak_familyI:
  assumes ty: "\<And>G T P Q. R G T P Q \<Longrightarrow> ri_proc_wf G T P \<and> ri_proc_wf G T Q"
    and sy: "\<And>G T P Q. R G T P Q \<Longrightarrow> R G T Q P"
    and re: "\<And>G T P Q P'. R G T P Q \<Longrightarrow> ri_red k G T P P' \<Longrightarrow> \<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q'"
    and ba: "\<And>G T P Q a. R G T P Q \<Longrightarrow> ri_barb G T P a \<Longrightarrow> ri_weak_barb k G T Q a"
    and co: "\<And>G T H U C P Q. R H U P Q \<Longrightarrow> ri_ctx_wf G T C H U \<Longrightarrow> R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
    and ex: "\<And>G T H P Q. ext_flag \<Longrightarrow> R G T P Q \<Longrightarrow> finite (dom H) \<Longrightarrow> ri_ctx_extends G H \<Longrightarrow> R H T P Q"
  shows "ri_weak_family k ext_flag R"
  unfolding ri_weak_family_def
proof (intro conjI allI impI)
  fix G T P Q assume r: "R G T P Q"
  show "ri_proc_wf G T P" by (rule ty[OF r, THEN conjunct1])
next
  fix G T P Q assume r: "R G T P Q"
  show "ri_proc_wf G T Q" by (rule ty[OF r, THEN conjunct2])
next
  fix G T P Q assume r: "R G T P Q"
  show "R G T Q P" by (rule sy, rule r)
next
  fix G T P Q P' assume r: "R G T P Q" and e: "ri_red k G T P P'"
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q'" by (rule re, rule r, rule e)
next
  fix G T P Q a assume r: "R G T P Q" and b: "ri_barb G T P a"
  show "ri_weak_barb k G T Q a" by (rule ba, rule r, rule b)
next
  fix G T H U C P Q assume r: "R H U P Q" and c: "ri_ctx_wf G T C H U"
  show "R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)" by (rule co, rule r, rule c)
next
  fix G T H P Q assume flag: ext_flag and r: "R G T P Q" and fh: "finite (dom H)" and e: "ri_ctx_extends G H"
  show "R H T P Q" by (rule ex, rule flag, rule r, rule fh, rule e)
qed

text \<open>Project one clause at a time and specialize its HOL quantifiers
  explicitly. No automatic search over the entire family definition.\<close>
lemma ri_family_typed:
  assumes fam: "ri_weak_family k ext_flag R"
    and rel: "R G T P Q"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
proof -
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF rel]
  show ?thesis by (fact result)
qed

lemma ri_family_sym:
  assumes fam: "ri_weak_family k ext_flag R"
    and rel: "R G T P Q"
  shows "R G T Q P"
proof -
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF rel]
  show ?thesis by (fact result)
qed

lemma ri_family_red:
  assumes fam: "ri_weak_family k ext_flag R"
    and rel: "R G T P Q"
    and red: "ri_red k G T P P'"
  shows "\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q'"
proof -
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q], THEN spec[where x=P']]
  note result = point[THEN mp, OF rel, THEN mp, OF red]
  show ?thesis by (fact result)
qed

lemma ri_family_barb:
  assumes fam: "ri_weak_family k ext_flag R"
    and rel: "R G T P Q"
    and b: "ri_barb G T P a"
  shows "ri_weak_barb k G T Q a"
proof -
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q], THEN spec[where x=a]]
  note result = point[THEN mp, OF rel, THEN mp, OF b]
  show ?thesis by (fact result)
qed

lemma ri_family_ctx:
  assumes fam: "ri_weak_family k ext_flag R"
    and rel: "R H U P Q"
    and c: "ri_ctx_wf G T C H U"
  shows "R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
proof -
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=H], THEN spec[where x=U], THEN spec[where x=C], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF rel, THEN mp, OF c]
  show ?thesis by (fact result)
qed

lemma ri_family_ext:
  assumes fam: "ri_weak_family k ext_flag R"
    and flag: "ext_flag"
    and rel: "R G T P Q"
    and fh: "finite (dom H)"
    and ext: "ri_ctx_extends G H"
  shows "R H T P Q"
proof -
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note enabled = clause[THEN mp, OF flag]
  note point = enabled[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=H], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF rel, THEN mp, OF fh, THEN mp, OF ext]
  show ?thesis by (fact result)
qed

text \<open>Weak matching of a given finite path, without inserting structural
  congruence as a silent transition.\<close>
lemma ri_family_star:
  assumes fam: "ri_weak_family k ext_flag R" and r: "ri_red_star k G T P P'" and rel: "R G T P Q"
  shows "\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q'"
  using r
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x=Q], rule conjI, rule rtranclp.rtrancl_refl, rule rel)
next
  case (step X Y)
  from step.IH obtain Z where path: "ri_red_star k G T Q Z" and mid: "R G T X Z" by (elim exE conjE)
  have exists: "\<exists>W. ri_red_star k G T Z W \<and> R G T Y W"
    by (rule ri_family_red, rule fam, rule mid, rule step.hyps(2))
  from exists obtain W where tail: "ri_red_star k G T Z W" and endrel: "R G T Y W" by (elim exE conjE)
  have allpath: "ri_red_star k G T Q W" by (rule rtranclp_trans, rule path, rule tail)
  show ?case by (rule exI[where x=W], rule conjI, rule allpath, rule endrel)
qed

lemma ri_family_weak_barb:
  assumes fam: "ri_weak_family k ext_flag R" and rel: "R G T P Q" and b: "ri_weak_barb k G T P a"
  shows "ri_weak_barb k G T Q a"
proof -
  from b obtain X where p: "ri_red_star k G T P X" and hit: "ri_barb G T X a" by (rule ri_weak_barbE)
  have ex: "\<exists>Y. ri_red_star k G T Q Y \<and> R G T X Y"
    by (rule ri_family_star, rule fam, rule p, rule rel)
  from ex obtain Y where q: "ri_red_star k G T Q Y" and xy: "R G T X Y" by (elim exE conjE)
  have b': "ri_weak_barb k G T Y a" by (rule ri_family_barb, rule fam, rule xy, rule hit)
  show ?thesis by (rule ri_weak_barb_prepend[OF q b'])
qed

text \<open>The pointwise union over all admissible families is itself a
  family. The witness is a single family over ALL interfaces, not a
  separate relation chosen at each world.\<close>
definition ri_weak_equiv :: "ri_discipline \<Rightarrow> bool \<Rightarrow> 'd::{fs,ab_group_add} ri_relation_family" where
  "ri_weak_equiv k ext_flag G T P Q \<longleftrightarrow> (\<exists>R. ri_weak_family k ext_flag R \<and> R G T P Q)"

abbreviation ri_wbc where "ri_wbc k \<equiv> ri_weak_equiv k False"
abbreviation ri_ewbc where "ri_ewbc k \<equiv> ri_weak_equiv k True"

lemma ri_weak_equivI:
  assumes fam: "ri_weak_family k ext_flag R" and rel: "R G T P Q"
  shows "ri_weak_equiv k ext_flag G T P Q"
  unfolding ri_weak_equiv_def by (rule exI[where x=R], rule conjI, rule fam, rule rel)
lemma ri_weak_equivE:
  assumes r: "ri_weak_equiv k ext_flag G T P Q"
  obtains R where "ri_weak_family k ext_flag R" "R G T P Q"
  using r unfolding ri_weak_equiv_def by (elim exE conjE) (rule that; assumption)

lemma ri_weak_equiv_family:
  "ri_weak_family k ext_flag (ri_weak_equiv k ext_flag)"
proof (rule ri_weak_familyI)
  fix G T P Q assume r: "ri_weak_equiv k ext_flag G T P Q"
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R G T P Q" by (rule ri_weak_equivE)
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q" by (rule ri_family_typed, rule f, rule e)
next
  fix G T P Q assume r: "ri_weak_equiv k ext_flag G T P Q"
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R G T P Q" by (rule ri_weak_equivE)
  show "ri_weak_equiv k ext_flag G T Q P"
    by (rule ri_weak_equivI[where R=R], rule f, rule ri_family_sym, rule f, rule e)
next
  fix G T P Q P' assume r: "ri_weak_equiv k ext_flag G T P Q" and red: "ri_red k G T P P'"
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R G T P Q" by (rule ri_weak_equivE)
  have ex: "\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q'" by (rule ri_family_red, rule f, rule e, rule red)
  from ex obtain Q' where path: "ri_red_star k G T Q Q'" and rel: "R G T P' Q'" by (elim exE conjE)
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_weak_equiv k ext_flag G T P' Q'"
    by (rule exI[where x=Q'], rule conjI, rule path, rule ri_weak_equivI[where R=R], rule f, rule rel)
next
  fix G T P Q a assume r: "ri_weak_equiv k ext_flag G T P Q" and b: "ri_barb G T P a"
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R G T P Q" by (rule ri_weak_equivE)
  show "ri_weak_barb k G T Q a" by (rule ri_family_barb, rule f, rule e, rule b)
next
  fix G T H U C P Q assume r: "ri_weak_equiv k ext_flag H U P Q" and c: "ri_ctx_wf G T C H U"
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R H U P Q" by (rule ri_weak_equivE)
  show "ri_weak_equiv k ext_flag G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
    by (rule ri_weak_equivI[where R=R], rule f, rule ri_family_ctx, rule f, rule e, rule c)
next
  fix G T H P Q assume flag: ext_flag and r: "ri_weak_equiv k ext_flag G T P Q"
    and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R G T P Q" by (rule ri_weak_equivE)
  show "ri_weak_equiv k ext_flag H T P Q"
    by (rule ri_weak_equivI[where R=R], rule f, rule ri_family_ext, rule f, rule flag, rule e, rule fh, rule ext)
qed

lemma ri_sc_weak_family:
  "ri_weak_family k ext_flag ri_sc"
proof (rule ri_weak_familyI)
  fix G T P Q assume r: "ri_sc G T P Q"
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q" by (rule ri_sc_typed, rule r)
next
  fix G T P Q assume r: "ri_sc G T P Q"
  show "ri_sc G T Q P" by (rule ri_sc.SCSym, rule r)
next
  fix G T P Q P' assume r: "ri_sc G T P Q" and red: "ri_red k G T P P'"
  have wf: "ri_proc_wf G T P'" by (rule ri_red_subject, rule red)
  have ref: "ri_sc G T P' P'" by (rule ri_sc.SCRef, rule wf)
  have edge: "ri_red k G T Q P'" by (rule ri_red.RedCong, rule ri_sc.SCSym, rule r, rule red, rule ref)
  have path: "ri_red_star k G T Q P'" by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, rule edge)
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_sc G T P' Q'"
    by (rule exI[where x=P'], rule conjI, rule path, rule ref)
next
  fix G T P Q a assume r: "ri_sc G T P Q" and b: "ri_barb G T P a"
  show "ri_weak_barb k G T Q a" by (rule ri_barb_weak, rule ri_barb_sc, rule r, rule b)
next
  fix G T H U C P Q assume r: "ri_sc H U P Q" and c: "ri_ctx_wf G T C H U"
  show "ri_sc G T (ri_ctx_plug C P) (ri_ctx_plug C Q)" by (rule ri_ctx_plug_sc, rule c, rule r)
next
  fix G T H P Q assume flag: ext_flag and r: "ri_sc G T P Q" and fh: "finite (dom H)" and e: "ri_ctx_extends G H"
  have ft: "finite (dom T)" by (rule ri_sc_finite[THEN conjunct2], rule r)
  have et: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show "ri_sc H T P Q" by (rule ri_sc_weaken, rule r, rule fh, rule ft, rule e, rule et)
qed

lemma ri_sc_weak_equiv:
  assumes s: "ri_sc G T P Q"
  shows "ri_weak_equiv k ext_flag G T P Q"
  by (rule ri_weak_equivI[where R=ri_sc], rule ri_sc_weak_family, rule s)

lemma ri_weak_equiv_refl:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_weak_equiv k ext_flag G T P P"
  by (rule ri_sc_weak_equiv, rule ri_sc.SCRef, rule wf)

lemma ri_weak_equiv_sym:
  assumes r: "ri_weak_equiv k ext_flag G T P Q"
  shows "ri_weak_equiv k ext_flag G T Q P"
proof -
  note fam = ri_weak_equiv_family[where k=k and ext_flag=ext_flag]
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF r]
  show ?thesis by (fact result)
qed

lemma ri_ewbc_wbc:
  assumes r: "ri_ewbc k G T P Q"
  shows "ri_wbc k G T P Q"
proof -
  from r obtain R where f: "ri_weak_family k True R" and e: "R G T P Q" by (rule ri_weak_equivE)
  note clauses = f[unfolded ri_weak_family_def]
  note ty = clauses[THEN conjunct1]
  note sy = clauses[THEN conjunct2, THEN conjunct1]
  note re = clauses[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note ba = clauses[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note co = clauses[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  have f': "ri_weak_family k False R"
    unfolding ri_weak_family_def
  proof (intro conjI)
    show "\<forall>G T P Q. R G T P Q \<longrightarrow> ri_proc_wf G T P \<and> ri_proc_wf G T Q"
      by (fact ty)
    show "\<forall>G T P Q. R G T P Q \<longrightarrow> R G T Q P"
      by (fact sy)
    show "\<forall>G T P Q P'. R G T P Q \<longrightarrow> ri_red k G T P P' \<longrightarrow>
        (\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q')"
      by (fact re)
    show "\<forall>G T P Q a. R G T P Q \<longrightarrow> ri_barb G T P a \<longrightarrow> ri_weak_barb k G T Q a"
      by (fact ba)
    show "\<forall>G T H U C P Q. R H U P Q \<longrightarrow> ri_ctx_wf G T C H U \<longrightarrow>
        R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
      by (fact co)
    show "False \<longrightarrow> (\<forall>G T H P Q. R G T P Q \<longrightarrow> finite (dom H) \<longrightarrow>
        ri_ctx_extends G H \<longrightarrow> R H T P Q)"
    proof (rule impI)
      assume impossible: False
      from impossible show "\<forall>G T H P Q. R G T P Q \<longrightarrow> finite (dom H) \<longrightarrow>
          ri_ctx_extends G H \<longrightarrow> R H T P Q"
        by (rule FalseE)
    qed
  qed
  show ?thesis unfolding ri_weak_equiv_def
    by (rule exI[where x=R], rule conjI, rule f', rule e)
qed


section \<open>Weak Equivalence Laws\<close>

(* Source theory: RI_Weak_Equivalence_Laws (v1.1.0). Original body follows. *)

text \<open>Self-composition of a symmetric family is symmetric, and the
  weak-path and reachable-barb transport lemmas close its two matching
  obligations. No transitivity of the greatest relation is assumed.\<close>
definition ri_family_square :: "'d::fs ri_relation_family \<Rightarrow> 'd ri_relation_family" where
  "ri_family_square R G T P Q \<longleftrightarrow> (\<exists>M. R G T P M \<and> R G T M Q)"

lemma ri_family_squareI:
  assumes l: "R G T P M" and r: "R G T M Q"
  shows "ri_family_square R G T P Q"
  unfolding ri_family_square_def by (rule exI[where x=M], rule conjI, rule l, rule r)
lemma ri_family_squareE:
  assumes r: "ri_family_square R G T P Q"
  obtains M where "R G T P M" "R G T M Q"
  using r unfolding ri_family_square_def by (elim exE conjE) (rule that; assumption)

lemma ri_family_square_closed:
  assumes fam: "ri_weak_family k ext_flag R"
  shows "ri_weak_family k ext_flag (ri_family_square R)"
proof (rule ri_weak_familyI)
  fix G T P Q assume r: "ri_family_square R G T P Q"
  from r obtain M where l: "R G T P M" and h: "R G T M Q" by (rule ri_family_squareE)
  have p: "ri_proc_wf G T P \<and> ri_proc_wf G T M" by (rule ri_family_typed, rule fam, rule l)
  have q: "ri_proc_wf G T M \<and> ri_proc_wf G T Q" by (rule ri_family_typed, rule fam, rule h)
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q" by (rule conjI, rule p[THEN conjunct1], rule q[THEN conjunct2])
next
  fix G T P Q assume r: "ri_family_square R G T P Q"
  from r obtain M where l: "R G T P M" and h: "R G T M Q" by (rule ri_family_squareE)
  have l': "R G T Q M" by (rule ri_family_sym, rule fam, rule h)
  have h': "R G T M P" by (rule ri_family_sym, rule fam, rule l)
  show "ri_family_square R G T Q P" by (rule ri_family_squareI, rule l', rule h')
next
  fix G T P Q P' assume r: "ri_family_square R G T P Q" and red: "ri_red k G T P P'"
  from r obtain M where l: "R G T P M" and h: "R G T M Q" by (rule ri_family_squareE)
  have ex1: "\<exists>M'. ri_red_star k G T M M' \<and> R G T P' M'" by (rule ri_family_red, rule fam, rule l, rule red)
  from ex1 obtain M' where pm: "ri_red_star k G T M M'" and lm: "R G T P' M'" by (elim exE conjE)
  have ex2: "\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T M' Q'" by (rule ri_family_star, rule fam, rule pm, rule h)
  from ex2 obtain Q' where pq: "ri_red_star k G T Q Q'" and hm: "R G T M' Q'" by (elim exE conjE)
  have fin: "ri_family_square R G T P' Q'" by (rule ri_family_squareI, rule lm, rule hm)
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_family_square R G T P' Q'"
    by (rule exI[where x=Q'], rule conjI, rule pq, rule fin)
next
  fix G T P Q a assume r: "ri_family_square R G T P Q" and b: "ri_barb G T P a"
  from r obtain M where l: "R G T P M" and h: "R G T M Q" by (rule ri_family_squareE)
  have mid: "ri_weak_barb k G T M a" by (rule ri_family_barb, rule fam, rule l, rule b)
  show "ri_weak_barb k G T Q a" by (rule ri_family_weak_barb, rule fam, rule h, rule mid)
next
  fix G T H U C P Q assume r: "ri_family_square R H U P Q" and c: "ri_ctx_wf G T C H U"
  from r obtain M where l: "R H U P M" and h: "R H U M Q" by (rule ri_family_squareE)
  have l': "R G T (ri_ctx_plug C P) (ri_ctx_plug C M)" by (rule ri_family_ctx, rule fam, rule l, rule c)
  have h': "R G T (ri_ctx_plug C M) (ri_ctx_plug C Q)" by (rule ri_family_ctx, rule fam, rule h, rule c)
  show "ri_family_square R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)" by (rule ri_family_squareI, rule l', rule h')
next
  fix G T H P Q assume flag: ext_flag and r: "ri_family_square R G T P Q"
    and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
  from r obtain M where l: "R G T P M" and h: "R G T M Q" by (rule ri_family_squareE)
  have l': "R H T P M" by (rule ri_family_ext, rule fam, rule flag, rule l, rule fh, rule ext)
  have h': "R H T M Q" by (rule ri_family_ext, rule fam, rule flag, rule h, rule fh, rule ext)
  show "ri_family_square R H T P Q" by (rule ri_family_squareI, rule l', rule h')
qed

lemma ri_weak_equiv_trans:
  assumes l: "ri_weak_equiv k ext_flag G T P M" and r: "ri_weak_equiv k ext_flag G T M Q"
  shows "ri_weak_equiv k ext_flag G T P Q"
proof -
  have sq: "ri_family_square (ri_weak_equiv k ext_flag) G T P Q" by (rule ri_family_squareI, rule l, rule r)
  have fam: "ri_weak_family k ext_flag (ri_family_square (ri_weak_equiv k ext_flag))"
    by (rule ri_family_square_closed, rule ri_weak_equiv_family)
  show ?thesis by (rule ri_weak_equivI, rule fam, rule sq)
qed

text \<open>Use the object-logic clauses of the greatest-family theorem.
  All universal arguments are specialized before implication elimination;
  no existential family witness or higher-order rule application is needed
  for these wrappers.\<close>
lemma ri_ewbc_public_extension:
  assumes r: "ri_ewbc k G T P Q"
    and fh: "finite (dom H)"
    and ext: "ri_ctx_extends G H"
  shows "ri_ewbc k H T P Q"
proof -
  note fam = ri_weak_equiv_family[where k=k and ext_flag=True]
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note enabled = clause[THEN mp, OF TrueI]
  note point = enabled[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=H], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF r, THEN mp, OF fh, THEN mp, OF ext]
  show ?thesis by (fact result)
qed

lemma ri_weak_equiv_ctx:
  assumes r: "ri_weak_equiv k ext_flag H U P Q"
    and c: "ri_ctx_wf G T C H U"
  shows "ri_weak_equiv k ext_flag G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
proof -
  note fam = ri_weak_equiv_family[where k=k and ext_flag=ext_flag]
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=H], THEN spec[where x=U], THEN spec[where x=C], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF r, THEN mp, OF c]
  show ?thesis by (fact result)
qed

lemma ri_weak_equiv_red_step:
  assumes r: "ri_weak_equiv k ext_flag G T P Q"
    and red: "ri_red k G T P P'"
  shows "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_weak_equiv k ext_flag G T P' Q'"
proof -
  note fam = ri_weak_equiv_family[where k=k and ext_flag=ext_flag]
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q], THEN spec[where x=P']]
  note result = point[THEN mp, OF r, THEN mp, OF red]
  show ?thesis by (fact result)
qed

lemma ri_weak_equiv_barb_step:
  assumes r: "ri_weak_equiv k ext_flag G T P Q"
    and b: "ri_barb G T P a"
  shows "ri_weak_barb k G T Q a"
proof -
  note fam = ri_weak_equiv_family[where k=k and ext_flag=ext_flag]
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q], THEN spec[where x=a]]
  note result = point[THEN mp, OF r, THEN mp, OF b]
  show ?thesis by (fact result)
qed

lemma ri_weak_equiv_star:
  assumes r: "ri_weak_equiv k ext_flag G T P Q" and path: "ri_red_star k G T P P'"
  shows "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_weak_equiv k ext_flag G T P' Q'"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x=Q], rule conjI, rule rtranclp.rtrancl_refl, fact r)
next
  case (step X Y)
  from step.IH obtain Z where run: "ri_red_star k G T Q Z"
    and mid: "ri_weak_equiv k ext_flag G T X Z" by (elim exE conjE)
  have ex: "\<exists>W. ri_red_star k G T Z W \<and> ri_weak_equiv k ext_flag G T Y W"
    by (rule ri_weak_equiv_red_step, fact mid, fact step.hyps(2))
  from ex obtain W where tail: "ri_red_star k G T Z W"
    and fin: "ri_weak_equiv k ext_flag G T Y W" by (elim exE conjE)
  have allpath: "ri_red_star k G T Q W" by (rule rtranclp_trans, fact run, fact tail)
  show ?case by (rule exI[where x=W], rule conjI, fact allpath, fact fin)
qed

lemma ri_weak_equiv_weak_barb_forward:
  assumes r: "ri_weak_equiv k ext_flag G T P Q" and b: "ri_weak_barb k G T P a"
  shows "ri_weak_barb k G T Q a"
proof -
  from b obtain X where path: "ri_red_star k G T P X" and hit: "ri_barb G T X a"
    by (rule ri_weak_barbE)
  have ex: "\<exists>Y. ri_red_star k G T Q Y \<and> ri_weak_equiv k ext_flag G T X Y"
    by (rule ri_weak_equiv_star, fact r, fact path)
  from ex obtain Y where run: "ri_red_star k G T Q Y"
    and rel: "ri_weak_equiv k ext_flag G T X Y" by (elim exE conjE)
  have obs: "ri_weak_barb k G T Y a" by (rule ri_weak_equiv_barb_step, fact rel, fact hit)
  show ?thesis by (rule ri_weak_barb_prepend, fact run, fact obs)
qed

lemma ri_weak_equiv_weak_barb_iff:
  assumes r: "ri_weak_equiv k ext_flag G T P Q"
  shows "ri_weak_barb k G T P a \<longleftrightarrow> ri_weak_barb k G T Q a"
proof (rule iffI)
  assume b: "ri_weak_barb k G T P a"
  show "ri_weak_barb k G T Q a" by (rule ri_weak_equiv_weak_barb_forward, fact r, fact b)
next
  assume b: "ri_weak_barb k G T Q a"
  have rev: "ri_weak_equiv k ext_flag G T Q P" by (rule ri_weak_equiv_sym, fact r)
  show "ri_weak_barb k G T P a" by (rule ri_weak_equiv_weak_barb_forward, fact rev, fact b)
qed


section \<open>Weak Equivariance\<close>

(* Source theory: RI_Weak_Equivariance (v1.1.0). Original body follows. *)

text \<open>Transport an entire admissible family (all interfaces), not a
  single relation at one fixed interface. The inverse transport of a
  context moves its hole and binder coordinates as well as its exterior.\<close>
definition ri_family_move :: "perm \<Rightarrow> 'd::fs ri_relation_family \<Rightarrow> 'd ri_relation_family" where
  "ri_family_move p R G T P Q = R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> Q)"

lemma ri_family_move_closed:
  assumes fam: "ri_weak_family k ext_flag R"
  shows "ri_weak_family k ext_flag (ri_family_move p R)"
proof (rule ri_weak_familyI)
  fix G T P Q assume r: "ri_family_move p R G T P Q"
  have old: "R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> Q)" by (rule r[unfolded ri_family_move_def])
  have ty: "ri_proc_wf ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) \<and> ri_proc_wf ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> Q)"
    by (rule ri_family_typed, rule fam, rule old)
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
    by (rule conjI, rule ri_proc_wf_perm_iff[where p="-p", THEN iffD1], rule ty[THEN conjunct1],
        rule ri_proc_wf_perm_iff[where p="-p", THEN iffD1], rule ty[THEN conjunct2])
next
  fix G T P Q assume r: "ri_family_move p R G T P Q"
  show "ri_family_move p R G T Q P" unfolding ri_family_move_def
    by (rule ri_family_sym, rule fam, rule r[unfolded ri_family_move_def])
next
  fix G T P Q P' assume r: "ri_family_move p R G T P Q" and red: "ri_red k G T P P'"
  have old: "R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> Q)" by (rule r[unfolded ri_family_move_def])
  have step: "ri_red k ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> P')" by (rule ri_red_perm_forward, rule red)
  have ex: "\<exists>Y. ri_red_star k ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> Q) Y \<and> R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P') Y"
    by (rule ri_family_red, rule fam, rule old, rule step)
  from ex obtain Y where path: "ri_red_star k ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> Q) Y"
    and rel: "R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P') Y" by (elim exE conjE)
  have back_path: "ri_red_star k (p \<bullet> ((-p) \<bullet> G)) (p \<bullet> ((-p) \<bullet> T)) (p \<bullet> ((-p) \<bullet> Q)) (p \<bullet> Y)"
    by (rule ri_red_star_perm_forward, rule path)
  have fin: "ri_red_star k G T Q (p \<bullet> Y)" using back_path by simp
  have moved: "ri_family_move p R G T P' (p \<bullet> Y)" unfolding ri_family_move_def permute_minus_cancel by (rule rel)
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_family_move p R G T P' Q'"
    by (rule exI[where x="p \<bullet> Y"], rule conjI, rule fin, rule moved)
next
  fix G T P Q a assume r: "ri_family_move p R G T P Q" and b: "ri_barb G T P a"
  have old: "R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> Q)" by (rule r[unfolded ri_family_move_def])
  have hit: "ri_barb ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> a)" by (rule ri_barb_perm_forward, rule b)
  have obs: "ri_weak_barb k ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> Q) ((-p) \<bullet> a)"
    by (rule ri_family_barb, rule fam, rule old, rule hit)
  show "ri_weak_barb k G T Q a" by (rule ri_weak_barb_perm_iff[where p="-p", THEN iffD1], rule obs)
next
  fix G T H U C P Q assume r: "ri_family_move p R H U P Q" and c: "ri_ctx_wf G T C H U"
  have cp: "ri_ctx_wf ((-p) \<bullet> G) ((-p) \<bullet> T) (ri_ctx_transport (-p) C) ((-p) \<bullet> H) ((-p) \<bullet> U)"
    by (rule ri_ctx_wf_perm_forward, rule c)
  have old: "R ((-p) \<bullet> H) ((-p) \<bullet> U) ((-p) \<bullet> P) ((-p) \<bullet> Q)" by (rule r[unfolded ri_family_move_def])
  have out: "R ((-p) \<bullet> G) ((-p) \<bullet> T) (ri_ctx_plug (ri_ctx_transport (-p) C) ((-p) \<bullet> P))
      (ri_ctx_plug (ri_ctx_transport (-p) C) ((-p) \<bullet> Q))"
    by (rule ri_family_ctx, rule fam, rule old, rule cp)
  show "ri_family_move p R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
    unfolding ri_family_move_def by (rule out[unfolded ri_ctx_plug_perm])
next
  fix G T H P Q assume flag: ext_flag and r: "ri_family_move p R G T P Q"
    and fh: "finite (dom H)" and e: "ri_ctx_extends G H"
  have old: "R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> Q)" by (rule r[unfolded ri_family_move_def])
  have fin: "finite (dom ((-p) \<bullet> H))" by (rule ri_ctx_perm_finite, rule fh)
  have ep: "ri_ctx_extends ((-p) \<bullet> G) ((-p) \<bullet> H)" by (rule ri_ctx_extends_perm, rule e)
  show "ri_family_move p R H T P Q" unfolding ri_family_move_def
    by (rule ri_family_ext, rule fam, rule flag, rule old, rule fin, rule ep)
qed

lemma ri_weak_equiv_perm_forward:
  assumes r: "ri_weak_equiv k ext_flag G T P Q"
  shows "ri_weak_equiv k ext_flag (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
proof -
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R G T P Q" by (rule ri_weak_equivE)
  have moved: "ri_weak_family k ext_flag (ri_family_move p R)" by (rule ri_family_move_closed, rule f)
  have rel: "ri_family_move p R (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
    unfolding ri_family_move_def permute_minus_cancel by (rule e)
  show ?thesis by (rule ri_weak_equivI, rule moved, rule rel)
qed

lemma ri_weak_equiv_perm_iff:
  "ri_weak_equiv k ext_flag (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q) \<longleftrightarrow> ri_weak_equiv k ext_flag G T P Q"
proof (rule iffI)
  assume r: "ri_weak_equiv k ext_flag (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  have old: "ri_weak_equiv k ext_flag ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> Q))"
    by (rule ri_weak_equiv_perm_forward, rule r)
  show "ri_weak_equiv k ext_flag G T P Q" by (rule old[unfolded permute_minus_cancel])
next
  assume r: "ri_weak_equiv k ext_flag G T P Q"
  show "ri_weak_equiv k ext_flag (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)" by (rule ri_weak_equiv_perm_forward, rule r)
qed

end
