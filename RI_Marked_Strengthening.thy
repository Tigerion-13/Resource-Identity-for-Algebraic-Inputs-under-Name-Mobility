theory RI_Marked_Strengthening
  imports RI_Marked_SC_Local RI_Reduction_Weakening
begin

text \<open>Name-environment strengthening of the paired replacement relation.
The smaller environment retains all free names of the source. Incidence
preservation ensures the same restriction is valid for the target.
No change to the original SC or substitution rules is made.\<close>
lemma ri_marked_input_dim_restrict:
  assumes d: "ri_input_dim G e D" and ext: "ri_ctx_extends H G"
    and ns: "ri_input_names e \<subseteq> dom H"
  shows "ri_input_dim H e D"
proof -
  have sub: "supp e \<inter> range (atom :: ri_name \<Rightarrow> atom) \<subseteq> atom ` dom H"
  proof (rule subsetI)
    fix A assume mem: "A \<in> supp e \<inter> range (atom :: ri_name \<Rightarrow> atom)"
    then obtain a :: ri_name where a: "A = atom a" by auto
    have n: "a \<in> atom -` supp e" using mem unfolding a by simp
    have ne: "a \<in> ri_input_names e" by (fact n[unfolded ri_input_names_support])
    have h: "a \<in> dom H" by (rule subsetD, rule ns, rule ne)
    show "A \<in> atom ` dom H" unfolding a by (rule imageI, rule h)
  qed
  have on: "ri_ctx_on G H (supp e)" by (rule ri_ctx_on_restrict, rule ext, rule sub)
  show ?thesis by (rule ri_input_dim_local, rule d, rule on)
qed

lemma ri_marked_strengthen_names:
  assumes m: "ri_marked k G T P Q" and ext: "ri_ctx_extends H G"
    and ns: "ri_proc_names P \<subseteq> dom H"
  shows "ri_marked k H T P Q"
  using m ext ns
proof (induction arbitrary: H rule: ri_marked.induct)
  case (MBase G T P)
  have te: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show ?case by (rule ri_marked.MBase, rule ri_proc_wf_strengthen,
      rule MBase.hyps, rule MBase.prems(1), rule te, rule MBase.prems(2),
      rule ri_proc_wf_vars, rule MBase.hyps)
next
  case (MPar G T P P' Q Q')
  have p: "ri_proc_names P \<subseteq> dom H" and q: "ri_proc_names Q \<subseteq> dom H"
    using MPar.prems(2) unfolding ri_names_par by auto
  show ?case by (rule ri_marked.MPar, rule MPar.IH(1), rule MPar.prems(1), rule p,
      rule MPar.IH(2), rule MPar.prems(1), rule q)
next
  case MRep
  show ?case by (rule ri_marked.MRep, rule MRep.IH, rule MRep.prems(1), rule MRep.prems(2)[unfolded ri_names_rep])
next
  case (MNew G T a K P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small, rule MNew.prems(1), rule MNew.hyps(1))
  have fr: "a \<notin> dom H" by (rule ri_ctx_extends_absent_small, rule MNew.prems(1), rule MNew.hyps(3))
  have eh: "ri_ctx_extends (H(a := Some K)) (G(a := Some K))"
    by (rule ri_ctx_extends_update_same, rule MNew.prems(1))
  have sub: "ri_proc_names P \<subseteq> dom (H(a := Some K))"
    using MNew.prems(2) unfolding ri_names_new ri_scope_dom_update by auto
  show ?case by (rule ri_marked.MNew, rule fh, rule MNew.hyps(2), rule fr, rule MNew.IH, rule eh, rule sub)
next
  case (MNIn G T a n K P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small, rule MNIn.prems(1), rule MNIn.hyps(1))
  have fr: "n \<notin> dom H" by (rule ri_ctx_extends_absent_small, rule MNIn.prems(1), rule MNIn.hyps(4))
  have am: "a \<in> dom H" using MNIn.prems(2) unfolding ri_names_nin by auto
  obtain L where decl: "H a = Some L" using am by (auto simp: dom_def)
  have old: "G a = Some L" by (rule ri_ctx_extends_at, rule MNIn.prems(1), rule decl)
  have ch: "H a = Some RINameKind" using decl old MNIn.hyps(3) by simp
  have eh: "ri_ctx_extends (H(n := Some K)) (G(n := Some K))"
    by (rule ri_ctx_extends_update_same, rule MNIn.prems(1))
  have sub: "ri_proc_names P \<subseteq> dom (H(n := Some K))"
    using MNIn.prems(2) unfolding ri_names_nin ri_scope_dom_update by auto
  show ?case by (rule ri_marked.MNIn, rule fh, rule MNIn.hyps(2), rule ch, rule fr,
      rule MNIn.IH, rule eh, rule sub)
next
  case (MVIn G T e D f x P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small, rule MVIn.prems(1), rule MVIn.hyps(1))
  have en: "ri_input_names e \<subseteq> dom H" and pn: "ri_proc_names P \<subseteq> dom H"
    using MVIn.prems(2) unfolding ri_names_vin ri_input_names_support by auto
  have ns: "ri_input_names e = ri_input_names f" by (rule ri_input_iso_names, rule MVIn.hyps(6))
  have fn: "ri_input_names f \<subseteq> dom H" by (fact en[unfolded ns])
  have de: "ri_input_dim H e D" by (rule ri_marked_input_dim_restrict, rule MVIn.hyps(3), rule MVIn.prems(1), rule en)
  have df: "ri_input_dim H f D" by (rule ri_marked_input_dim_restrict, rule MVIn.hyps(4), rule MVIn.prems(1), rule fn)
  show ?case by (rule ri_marked.MVIn, rule fh, rule MVIn.hyps(2), rule de, rule df,
      rule MVIn.hyps(5), rule MVIn.hyps(6), rule MVIn.IH, rule MVIn.prems(1), rule pn)
next
  case (MNG G T c P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small, rule MNG.prems(1), rule MNG.hyps(1))
  have cn: "ri_ncond_names c \<subseteq> dom H" and pn: "ri_proc_names P \<subseteq> dom H"
    using MNG.prems(2) unfolding ri_names_ng by auto
  have sub: "supp c \<inter> range (atom :: ri_name \<Rightarrow> atom) \<subseteq> atom ` dom H"
    unfolding ri_ncond_support using cn by auto
  have on: "ri_ctx_on G H (supp c)" by (rule ri_ctx_on_restrict, rule MNG.prems(1), rule sub)
  have cw: "ri_ncond_wf H c" by (rule ri_ncond_wf_local, rule MNG.hyps(3), rule on)
  show ?case by (rule ri_marked.MNG, rule fh, rule MNG.hyps(2), rule cw, rule MNG.IH, rule MNG.prems(1), rule pn)
next
  case (MVG G T c P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small, rule MVG.prems(1), rule MVG.hyps(1))
  show ?case by (rule ri_marked.MVG, rule fh, rule MVG.hyps(2), rule MVG.hyps(3),
      rule MVG.IH, rule MVG.prems(1), rule MVG.prems(2)[unfolded ri_names_vg])
qed

lemma ri_marked_drop_name:
  assumes m: "ri_marked k (G(a := Some K)) T P Q"
    and fr: "a \<notin> dom G" and unused: "a \<notin> ri_proc_names P"
  shows "ri_marked k G T P Q"
proof -
  have ext: "ri_ctx_extends G (G(a := Some K))" by (rule ri_ctx_fresh_extend, rule fr)
  have sub: "ri_proc_names P \<subseteq> dom (G(a := Some K))"
    by (rule ri_proc_wf_names, rule ri_marked_source, rule m)
  have small: "ri_proc_names P \<subseteq> dom G"
    using sub unused unfolding ri_scope_dom_update by auto
  show ?thesis by (rule ri_marked_strengthen_names, rule m, rule ext, rule small)
qed

lemma ri_marked_extrusion_square_from_body:
  assumes fr: "a \<notin> dom G" and unused: "a \<notin> ri_proc_names P"
    and left: "ri_marked k (G(a := Some K)) T P P'"
    and right: "ri_marked k (G(a := Some K)) T Q Q'"
  shows "ri_sc G T (RIPNew a K (RIPPar P' Q')) (RIPPar P' (RIPNew a K Q'))"
    and "ri_marked k G T (RIPPar P (RIPNew a K Q)) (RIPPar P' (RIPNew a K Q'))"
proof -
  have small: "ri_marked k G T P P'" by (rule ri_marked_drop_name, rule left, rule fr, rule unused)
  show "ri_sc G T (RIPNew a K (RIPPar P' Q')) (RIPPar P' (RIPNew a K Q'))"
    by (rule ri_marked_extrusion_square(3), rule fr, rule small, rule right)
  show "ri_marked k G T (RIPPar P (RIPNew a K Q)) (RIPPar P' (RIPNew a K Q'))"
    by (rule ri_marked_extrusion_square(4), rule fr, rule small, rule right)
qed

end
