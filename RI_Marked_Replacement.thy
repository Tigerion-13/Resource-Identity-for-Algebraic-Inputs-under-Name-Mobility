theory RI_Marked_Replacement
  imports RI_Sync_Derivative_Congruence RI_Public_Input_Surface RI_Process_Context
begin

text \<open>Typed paired replacement trees. MBase leaves an entire typed
subtree unchanged. MVIn permits a presentation-isomorphic input pair of
one common dimension, and may also relate their continuations. The
relation is a proof-level comparison of original alpha classes, NOT
an extension of ri_sc or ri_red. The derivation witnesses structural
positions; it is not yet the original-SC occurrence residual bijection.\<close>

inductive ri_marked :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool"
  for k where
  MBase: "ri_proc_wf G T P \<Longrightarrow> ri_marked k G T P P"
| MPar: "ri_marked k G T P P' \<Longrightarrow> ri_marked k G T Q Q' \<Longrightarrow>
    ri_marked k G T (RIPPar P Q) (RIPPar P' Q')"
| MRep: "ri_marked k G T P Q \<Longrightarrow> ri_marked k G T (RIPRep P) (RIPRep Q)"
| MNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow>
    ri_marked k (G(a := Some K)) T P Q \<Longrightarrow> ri_marked k G T (RIPNew a K P) (RIPNew a K Q)"
| MNIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some RINameKind \<Longrightarrow>
    n \<notin> dom G \<Longrightarrow> ri_marked k (G(n := Some K)) T P Q \<Longrightarrow>
    ri_marked k G T (RIPNIn a n K P) (RIPNIn a n K Q)"
| MVIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_input_dim G e D \<Longrightarrow>
    ri_input_dim G f D \<Longrightarrow> x \<notin> dom T \<Longrightarrow> ri_input_iso k e k f \<Longrightarrow>
    ri_marked k G (T(x := Some D)) P Q \<Longrightarrow> ri_marked k G T (RIPVIn e x P) (RIPVIn f x Q)"
| MNG: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_ncond_wf G c \<Longrightarrow>
    ri_marked k G T P Q \<Longrightarrow> ri_marked k G T (RIPNGuard c P) (RIPNGuard c Q)"
| MVG: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_vcond_wf T c \<Longrightarrow>
    ri_marked k G T P Q \<Longrightarrow> ri_marked k G T (RIPVGuard c P) (RIPVGuard c Q)"

lemma ri_input_iso_names:
  assumes iso: "ri_input_iso k e k f"
  shows "ri_input_names e = ri_input_names f"
proof -
  from iso obtain h where b: "bij_betw h (ri_resources k e) (ri_resources k f)"
    and inc: "\<forall>r\<in>ri_resources k e. ri_rho f (h r) = ri_rho e r"
    unfolding ri_pres_iso_def by (elim exE conjE)
  have img: "h ` ri_resources k e = ri_resources k f"
    using b unfolding bij_betw_def by (rule conjunct2)
  have eq: "ri_rho e ` ri_resources k e = ri_rho f ` ri_resources k f"
  proof (rule equalityI)
    show "ri_rho e ` ri_resources k e \<subseteq> ri_rho f ` ri_resources k f"
    proof (rule subsetI)
      fix a assume "a \<in> ri_rho e ` ri_resources k e"
      then obtain r where r: "r \<in> ri_resources k e" and a: "a = ri_rho e r" by (elim imageE) simp
      have hr: "h r \<in> h ` ri_resources k e" by (rule imageI, rule r)
      have hr': "h r \<in> ri_resources k f" by (fact hr[unfolded img])
      have at: "ri_rho f (h r) = ri_rho e r" by (rule bspec[OF inc r])
      have mem: "ri_rho f (h r) \<in> ri_rho f ` ri_resources k f" by (rule imageI, rule hr')
      show "a \<in> ri_rho f ` ri_resources k f" unfolding a by (fact mem[unfolded at])
    qed
    show "ri_rho f ` ri_resources k f \<subseteq> ri_rho e ` ri_resources k e"
    proof (rule subsetI)
      fix a assume "a \<in> ri_rho f ` ri_resources k f"
      then obtain t where t: "t \<in> ri_resources k f" and a: "a = ri_rho f t" by (elim imageE) simp
      have t': "t \<in> h ` ri_resources k e" by (fact t[unfolded img[symmetric]])
      then obtain r where r: "r \<in> ri_resources k e" and tr: "t = h r" by (elim imageE) simp
      have at: "ri_rho f (h r) = ri_rho e r" by (rule bspec[OF inc r])
      show "a \<in> ri_rho e ` ri_resources k e" unfolding a tr at by (rule imageI, rule r)
    qed
  qed
  show ?thesis by (fact eq[unfolded ri_rho_image])
qed

lemma ri_input_names_support:
  "atom -` supp e = ri_input_names e" for e :: ri_input
  by (nominal_induct e rule: ri_input.strong_induct)
     (auto simp: ri_input.supp supp_at_base ri_public_input_names_simps)

lemma ri_marked_typed:
  assumes m: "ri_marked k G T P Q"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
  using m
proof (induction rule: ri_marked.induct)
  case MBase
  show ?case by (rule conjI, rule MBase.hyps, rule MBase.hyps)
next
  case MPar
  note fin = ri_proc_wf_finite[OF MPar.IH(1)[THEN conjunct1]]
  show ?case by (rule conjI,
    rule ri_proc_wf.WFPar, rule fin[THEN conjunct1], rule fin[THEN conjunct2],
    rule MPar.IH(1)[THEN conjunct1], rule MPar.IH(2)[THEN conjunct1],
    rule ri_proc_wf.WFPar, rule fin[THEN conjunct1], rule fin[THEN conjunct2],
    rule MPar.IH(1)[THEN conjunct2], rule MPar.IH(2)[THEN conjunct2])
next
  case MRep
  note fin = ri_proc_wf_finite[OF MRep.IH[THEN conjunct1]]
  show ?case by (rule conjI,
    rule ri_proc_wf.WFRep, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule MRep.IH[THEN conjunct1],
    rule ri_proc_wf.WFRep, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule MRep.IH[THEN conjunct2])
next
  case MNew
  show ?case by (rule conjI,
    rule ri_proc_wf.WFNew, rule MNew.hyps(1), rule MNew.hyps(2), rule MNew.hyps(3), rule MNew.IH[THEN conjunct1],
    rule ri_proc_wf.WFNew, rule MNew.hyps(1), rule MNew.hyps(2), rule MNew.hyps(3), rule MNew.IH[THEN conjunct2])
next
  case MNIn
  show ?case by (rule conjI,
    rule ri_proc_wf.WFNIn, rule MNIn.hyps(1), rule MNIn.hyps(2), rule MNIn.hyps(3), rule MNIn.hyps(4), rule MNIn.IH[THEN conjunct1],
    rule ri_proc_wf.WFNIn, rule MNIn.hyps(1), rule MNIn.hyps(2), rule MNIn.hyps(3), rule MNIn.hyps(4), rule MNIn.IH[THEN conjunct2])
next
  case MVIn
  show ?case by (rule conjI,
    rule ri_proc_wf.WFVIn, rule MVIn.hyps(1), rule MVIn.hyps(2), rule MVIn.hyps(3), rule MVIn.hyps(5), rule MVIn.IH[THEN conjunct1],
    rule ri_proc_wf.WFVIn, rule MVIn.hyps(1), rule MVIn.hyps(2), rule MVIn.hyps(4), rule MVIn.hyps(5), rule MVIn.IH[THEN conjunct2])
next
  case MNG
  show ?case by (rule conjI,
    rule ri_proc_wf.WFNGuard, rule MNG.hyps(1), rule MNG.hyps(2), rule MNG.hyps(3), rule MNG.IH[THEN conjunct1],
    rule ri_proc_wf.WFNGuard, rule MNG.hyps(1), rule MNG.hyps(2), rule MNG.hyps(3), rule MNG.IH[THEN conjunct2])
next
  case MVG
  show ?case by (rule conjI,
    rule ri_proc_wf.WFVGuard, rule MVG.hyps(1), rule MVG.hyps(2), rule MVG.hyps(3), rule MVG.IH[THEN conjunct1],
    rule ri_proc_wf.WFVGuard, rule MVG.hyps(1), rule MVG.hyps(2), rule MVG.hyps(3), rule MVG.IH[THEN conjunct2])
qed

lemma ri_marked_source: "ri_marked k G T P Q \<Longrightarrow> ri_proc_wf G T P"
  by (rule ri_marked_typed[THEN conjunct1], assumption)
lemma ri_marked_target: "ri_marked k G T P Q \<Longrightarrow> ri_proc_wf G T Q"
  by (rule ri_marked_typed[THEN conjunct2], assumption)

lemma ri_marked_names:
  assumes m: "ri_marked k G T P Q"
  shows "ri_proc_names P = ri_proc_names Q"
  using m
proof (induction rule: ri_marked.induct)
  case MBase show ?case by (rule refl)
next
  case MPar show ?case by (simp only: ri_names_par MPar.IH)
next
  case MRep show ?case by (simp only: ri_names_rep MRep.IH)
next
  case MNew show ?case by (simp only: ri_names_new MNew.IH)
next
  case MNIn show ?case by (simp only: ri_names_nin MNIn.IH)
next
  case MVIn
  note ns = ri_input_iso_names[OF MVIn.hyps(6)]
  show ?case by (simp only: ri_names_vin ri_input_names_support ns MVIn.IH)
next
  case MNG show ?case by (simp only: ri_names_ng MNG.IH)
next
  case MVG show ?case by (simp only: ri_names_vg MVG.IH)
qed

lemma ri_input_iso_sym:
  assumes iso: "ri_input_iso k e k f"
  shows "ri_input_iso k f k e"
proof (rule ri_pres_iso_sym, rule iso)
  show "ri_expr_vars (ri_res_expr k e) \<subseteq> ri_resources k e"
    unfolding ri_res_vars by (rule subset_refl)
qed

lemma ri_marked_sym:
  assumes m: "ri_marked k G T P Q"
  shows "ri_marked k G T Q P"
  using m
proof (induction rule: ri_marked.induct)
  case MBase show ?case by (rule ri_marked.MBase, rule MBase.hyps)
next
  case MPar show ?case by (rule ri_marked.MPar, rule MPar.IH(1), rule MPar.IH(2))
next
  case MRep show ?case by (rule ri_marked.MRep, rule MRep.IH)
next
  case MNew show ?case by (rule ri_marked.MNew, rule MNew.hyps(1), rule MNew.hyps(2), rule MNew.hyps(3), rule MNew.IH)
next
  case MNIn show ?case by (rule ri_marked.MNIn, rule MNIn.hyps(1), rule MNIn.hyps(2), rule MNIn.hyps(3), rule MNIn.hyps(4), rule MNIn.IH)
next
  case MVIn show ?case by (rule ri_marked.MVIn, rule MVIn.hyps(1), rule MVIn.hyps(2), rule MVIn.hyps(4), rule MVIn.hyps(3), rule MVIn.hyps(5), rule ri_input_iso_sym, rule MVIn.hyps(6), rule MVIn.IH)
next
  case MNG show ?case by (rule ri_marked.MNG, rule MNG.hyps(1), rule MNG.hyps(2), rule MNG.hyps(3), rule MNG.IH)
next
  case MVG show ?case by (rule ri_marked.MVG, rule MVG.hyps(1), rule MVG.hyps(2), rule MVG.hyps(3), rule MVG.IH)
qed

lemma ri_marked_ctx:
  assumes c: "ri_ctx_wf G T C H U" and m: "ri_marked k H U P Q"
  shows "ri_marked k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
  using c m
proof (induction rule: ri_ctx_wf.induct)
  case CHole show ?case unfolding ri_ctx_plug.simps by (rule CHole.prems)
next
  case CLeft show ?case unfolding ri_ctx_plug.simps by (rule ri_marked.MPar, rule CLeft.IH, rule CLeft.prems, rule ri_marked.MBase, rule CLeft.hyps(4))
next
  case CRight show ?case unfolding ri_ctx_plug.simps by (rule ri_marked.MPar, rule ri_marked.MBase, rule CRight.hyps(3), rule CRight.IH, rule CRight.prems)
next
  case CRep show ?case unfolding ri_ctx_plug.simps by (rule ri_marked.MRep, rule CRep.IH, rule CRep.prems)
next
  case CNew show ?case unfolding ri_ctx_plug.simps by (rule ri_marked.MNew, rule CNew.hyps(1), rule CNew.hyps(2), rule CNew.hyps(3), rule CNew.IH, rule CNew.prems)
next
  case CNIn show ?case unfolding ri_ctx_plug.simps by (rule ri_marked.MNIn, rule CNIn.hyps(1), rule CNIn.hyps(2), rule CNIn.hyps(3), rule CNIn.hyps(4), rule CNIn.IH, rule CNIn.prems)
next
  case CVIn show ?case unfolding ri_ctx_plug.simps by (rule ri_marked.MVIn, rule CVIn.hyps(1), rule CVIn.hyps(2), rule CVIn.hyps(3), rule CVIn.hyps(3), rule CVIn.hyps(4), rule ri_pres_iso_refl, rule CVIn.IH, rule CVIn.prems)
next
  case CNG show ?case unfolding ri_ctx_plug.simps by (rule ri_marked.MNG, rule CNG.hyps(1), rule CNG.hyps(2), rule CNG.hyps(3), rule CNG.IH, rule CNG.prems)
next
  case CVG show ?case unfolding ri_ctx_plug.simps by (rule ri_marked.MVG, rule CVG.hyps(1), rule CVG.hyps(2), rule CVG.hyps(3), rule CVG.IH, rule CVG.prems)
qed

text \<open>The exact one-hole generator in FV157 A.36 is included.\<close>
lemma ri_marked_one_input:
  assumes c: "ri_ctx_wf G T C H U"
    and de: "ri_input_dim H e D" and df: "ri_input_dim H f D"
    and fr: "x \<notin> dom U" and wf: "ri_proc_wf H (U(x := Some D)) P"
    and iso: "ri_input_iso k e k f"
  shows "ri_marked k G T (ri_ctx_plug C (RIPVIn e x P)) (ri_ctx_plug C (RIPVIn f x P))"
proof -
  note fin = ri_ctx_hole_finite[OF c]
  have m: "ri_marked k H U (RIPVIn e x P) (RIPVIn f x P)"
    by (rule ri_marked.MVIn, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule de, rule df,
        rule fr, rule iso, rule ri_marked.MBase, rule wf)
  show ?thesis by (rule ri_marked_ctx[where C=C and H=H and U=U], rule c, rule m)
qed

end
