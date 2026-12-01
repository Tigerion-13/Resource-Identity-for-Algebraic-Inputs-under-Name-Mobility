theory RI_Marked_Act_Alignment
  imports RI_Marked_Primitive_Matching RI_Active_Context
begin

text \<open>Two active presentations with the same hole environment and
corresponding spectators. Their restriction coordinates are shared. A
pair of holes may be replaced simultaneously by any marked pair at that
world. This record is an alpha-class witness, not a physical ID map.\<close>

inductive ri_paired_act :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ('d ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow>
  ('d ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> bool"
  for k where
  PAHole: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_paired_act k G T [] [] G T"
| PALeft: "ri_paired_act k G T C C' H U \<Longrightarrow> ri_marked k G T R S \<Longrightarrow>
    ri_paired_act k G T (RIAParL R # C) (RIAParL S # C') H U"
| PARight: "ri_marked k G T R S \<Longrightarrow> ri_paired_act k G T C C' H U \<Longrightarrow>
    ri_paired_act k G T (RIAParR R # C) (RIAParR S # C') H U"
| PANew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow>
    ri_paired_act k (G(a := Some K)) T C C' H U \<Longrightarrow>
    ri_paired_act k G T (RIANew a K # C) (RIANew a K # C') H U"

lemma ri_paired_act_typed:
  assumes c: "ri_paired_act k G T C C' H U"
  shows "ri_act_wf G T C H U \<and> ri_act_wf G T C' H U"
  using c
proof (induction rule: ri_paired_act.induct)
  case PAHole
  show ?case by (rule conjI, rule ri_act_wf.AHole, rule PAHole.hyps(1), rule PAHole.hyps(2),
      rule ri_act_wf.AHole, rule PAHole.hyps(1), rule PAHole.hyps(2))
next
  case PALeft
  show ?case by (rule conjI, rule ri_act_wf.ALeft, rule PALeft.IH[THEN conjunct1], rule ri_marked_source, rule PALeft.hyps(2),
      rule ri_act_wf.ALeft, rule PALeft.IH[THEN conjunct2], rule ri_marked_target, rule PALeft.hyps(2))
next
  case PARight
  show ?case by (rule conjI, rule ri_act_wf.ARight, rule ri_marked_source, rule PARight.hyps(1), rule PARight.IH[THEN conjunct1],
      rule ri_act_wf.ARight, rule ri_marked_target, rule PARight.hyps(1), rule PARight.IH[THEN conjunct2])
next
  case PANew
  show ?case by (rule conjI, rule ri_act_wf.ANew, rule PANew.hyps(1), rule PANew.hyps(2), rule PANew.hyps(3), rule PANew.IH[THEN conjunct1],
      rule ri_act_wf.ANew, rule PANew.hyps(1), rule PANew.hyps(2), rule PANew.hyps(3), rule PANew.IH[THEN conjunct2])
qed

lemma ri_paired_act_plug:
  assumes c: "ri_paired_act k G T C C' H U" and m: "ri_marked k H U P Q"
  shows "ri_marked k G T (ri_act_plug C P) (ri_act_plug C' Q)"
  using c m
proof (induction rule: ri_paired_act.induct)
  case PAHole
  show ?case unfolding ri_act_plug.simps by (rule PAHole.prems)
next
  case PALeft
  show ?case unfolding ri_act_plug.simps
    by (rule ri_marked.MPar, rule PALeft.IH, rule PALeft.prems, rule PALeft.hyps(2))
next
  case PARight
  show ?case unfolding ri_act_plug.simps
    by (rule ri_marked.MPar, rule PARight.hyps(1), rule PARight.IH, rule PARight.prems)
next
  case PANew
  show ?case unfolding ri_act_plug.simps
    by (rule ri_marked.MNew, rule PANew.hyps(1), rule PANew.hyps(2), rule PANew.hyps(3), rule PANew.IH, rule PANew.prems)
qed

lemma ri_marked_act_align:
  assumes c: "ri_act_wf G T C H U" and m: "ri_marked k G T (ri_act_plug C P) X"
  shows "\<exists>C' Y. ri_paired_act k G T C C' H U \<and> X = ri_act_plug C' Y \<and> ri_marked k H U P Y"
  using c m
proof (induction arbitrary: X rule: ri_act_wf.induct)
  case (AHole G0 T0)
  have p: "ri_marked k G0 T0 P X"
    by (fact AHole.prems[unfolded ri_act_plug.simps])
  have c: "ri_paired_act k G0 T0 [] [] G0 T0"
    by (rule ri_paired_act.PAHole, rule AHole.hyps(1), rule AHole.hyps(2))
  have eq: "X = ri_act_plug [] X" unfolding ri_act_plug.simps by (rule refl)
  show ?case
    by (rule exI[where x="[]"], rule exI[where x=X], rule conjI, rule c,
        rule conjI, rule eq, rule p)
next
  case (ALeft G T C H U R)
  have m: "ri_marked k G T (RIPPar (ri_act_plug C P) R) X" by (fact ALeft.prems[unfolded ri_act_plug.simps])
  obtain L S where eq: "X = RIPPar L S" and l: "ri_marked k G T (ri_act_plug C P) L" and r: "ri_marked k G T R S"
    by (rule ri_marked_par_inv, rule m)
  have ex: "\<exists>C' Y. ri_paired_act k G T C C' H U \<and> L = ri_act_plug C' Y \<and> ri_marked k H U P Y"
    by (rule ALeft.IH, rule l)
  from ex obtain C' Y where c: "ri_paired_act k G T C C' H U"
    and e: "L = ri_act_plug C' Y" and y: "ri_marked k H U P Y" by (elim exE conjE)
  have d: "ri_paired_act k G T (RIAParL R # C) (RIAParL S # C') H U"
    by (rule ri_paired_act.PALeft, rule c, rule r)
  have xx: "X = ri_act_plug (RIAParL S # C') Y" unfolding eq e ri_act_plug.simps by (rule refl)
  show ?case by (rule exI[where x="RIAParL S # C'"], rule exI[where x=Y], rule conjI, rule d, rule conjI, rule xx, rule y)
next
  case (ARight G T R C H U)
  have m: "ri_marked k G T (RIPPar R (ri_act_plug C P)) X" by (fact ARight.prems[unfolded ri_act_plug.simps])
  obtain S L where eq: "X = RIPPar S L" and r: "ri_marked k G T R S" and l: "ri_marked k G T (ri_act_plug C P) L"
    by (rule ri_marked_par_inv, rule m)
  have ex: "\<exists>C' Y. ri_paired_act k G T C C' H U \<and> L = ri_act_plug C' Y \<and> ri_marked k H U P Y"
    by (rule ARight.IH, rule l)
  from ex obtain C' Y where c: "ri_paired_act k G T C C' H U"
    and e: "L = ri_act_plug C' Y" and y: "ri_marked k H U P Y" by (elim exE conjE)
  have d: "ri_paired_act k G T (RIAParR R # C) (RIAParR S # C') H U"
    by (rule ri_paired_act.PARight, rule r, rule c)
  have xx: "X = ri_act_plug (RIAParR S # C') Y" unfolding eq e ri_act_plug.simps by (rule refl)
  show ?case by (rule exI[where x="RIAParR S # C'"], rule exI[where x=Y], rule conjI, rule d, rule conjI, rule xx, rule y)
next
  case (ANew G T a K C H U)
  have m: "ri_marked k G T (RIPNew a K (ri_act_plug C P)) X" by (fact ANew.prems[unfolded ri_act_plug.simps])
  obtain L where eq: "X = RIPNew a K L" and l: "ri_marked k (G(a := Some K)) T (ri_act_plug C P) L"
    by (rule ri_marked_new_at, rule m, rule ANew.hyps(3))
  have ex: "\<exists>C' Y. ri_paired_act k (G(a := Some K)) T C C' H U \<and> L = ri_act_plug C' Y \<and> ri_marked k H U P Y"
    by (rule ANew.IH, rule l)
  from ex obtain C' Y where c: "ri_paired_act k (G(a := Some K)) T C C' H U"
    and e: "L = ri_act_plug C' Y" and y: "ri_marked k H U P Y" by (elim exE conjE)
  have d: "ri_paired_act k G T (RIANew a K # C) (RIANew a K # C') H U"
    by (rule ri_paired_act.PANew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule c)
  have xx: "X = ri_act_plug (RIANew a K # C') Y" unfolding eq e ri_act_plug.simps by (rule refl)
  show ?case by (rule exI[where x="RIANew a K # C'"], rule exI[where x=Y], rule conjI, rule d, rule conjI, rule xx, rule y)
qed

end
