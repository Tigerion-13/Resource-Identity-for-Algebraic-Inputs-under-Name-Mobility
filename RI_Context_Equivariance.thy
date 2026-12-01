theory RI_Context_Equivariance
  imports RI_Process_Context
begin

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

end
