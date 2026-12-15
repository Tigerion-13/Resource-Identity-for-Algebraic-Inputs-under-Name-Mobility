theory RI_RW6_D6_S2_Discharge
  imports "RI_RW6_D6_S2_Fresh.RI_RW6_D6_S2_Fresh"
begin

text \<open>Finite discharge with the final target context fixed pointwise.
No injectivity is assumed. The induction measure is the finite set of
declared source names outside the target, not a count of syntactic
occurrences. Every intermediate graph is the existing ri_proc_subst.\<close>
lemma d6s2_discharge_pair:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fin: "finite S"
    and diff: "dom G - dom H = S"
    and incl: "ri_ctx_extends H G"
    and tm: "ri_typed_map G H g"
    and fixed: "\<forall>a\<in>dom H. g a = a"
    and rel: "ri_root_nwss k G T P Q"
  shows "\<exists>A B. ri_proc_subst G T H T g RI_X P A \<and>
      ri_proc_subst G T H T g RI_X Q B \<and> ri_root_nwss k H T A B"
  using fin diff incl tm rel
proof (induction S arbitrary: G P Q rule: finite_induct)
  case empty
  have equal: "G = H"
  proof (rule ext)
    fix x
    show "G x = H x"
    proof (cases "H x")
      case None
      have outH: "x \<notin> dom H" using None by (simp add: dom_def)
      have outG: "x \<notin> dom G" using empty.prems(1) outH by auto
      have "G x = None" using outG by (simp add: dom_def)
      then show ?thesis using None by simp
    next
      case (Some K)
      have "G x = Some K" by (rule ri_ctx_extends_at, fact empty.prems(2), fact Some)
      then show ?thesis using Some by simp
    qed
  qed
  have rr: "ri_root_nwss k H T P Q" by (fact empty.prems(4)[unfolded equal])
  have wfP: "ri_proc_wf H T P" by (rule ri_root_nwss_typed(1), fact rr)
  have wfQ: "ri_proc_wf H T Q" by (rule ri_root_nwss_typed(2), fact rr)
  have pp: "ri_proc_subst H T H T id RI_X P P" by (rule ri_proc_subst_identity[OF wfP])
  have qq: "ri_proc_subst H T H T id RI_X Q Q" by (rule ri_proc_subst_identity[OF wfQ])
  have ag: "ri_maps_agree H T id RI_X g RI_X"
    using fixed unfolding ri_maps_agree_def by auto
  have pg: "ri_proc_subst G T H T g RI_X P P"
    unfolding equal by (rule ri_proc_subst_agree, fact pp, fact ag)
  have qg: "ri_proc_subst G T H T g RI_X Q Q"
    unfolding equal by (rule ri_proc_subst_agree, fact qq, fact ag)
  show ?case by (rule exI[where x=P], rule exI[where x=Q],
      rule conjI, fact pg, rule conjI, fact qg, fact rr)
next
  case (insert a S)
  let ?J = "G(a := None)"
  have aG: "a \<in> dom G" and aH: "a \<notin> dom H"
    using insert.prems(1) by auto
  obtain K where decl: "G a = Some K" using aG unfolding dom_def by auto
  have original: "?J(a := Some K) = G"
  proof (rule ext)
    fix x
    show "(?J(a := Some K)) x = G x" using decl by (cases "x = a") simp_all
  qed
  have nf: "a \<notin> dom ?J" by (simp add: dom_def)
  have dest: "H (g a) = Some K"
    by (rule ri_typed_map_kind, fact insert.prems(3), fact decl)
  have bH: "g a \<in> dom H" using dest unfolding dom_def by auto
  have ba: "g a \<noteq> a" using bH aH by auto
  have inclJ: "ri_ctx_extends H ?J"
    using insert.prems(2) aH unfolding ri_ctx_extends_def dom_def by auto
  have destJ: "?J (g a) = Some K" by (rule ri_ctx_extends_at, fact inclJ, fact dest)
  have domJ: "dom ?J = dom G - {a}" by (auto simp: dom_def)
  have diffJ: "dom ?J - dom H = S"
    using insert.prems(1) insert.hyps(2) by (auto simp: domJ)
  have fg: "finite (dom G)" and fh: "finite (dom H)"
    using insert.prems(3) unfolding ri_typed_map_def by auto
  have fj: "finite (dom ?J)" using fg by (simp add: domJ)
  have tmJ: "ri_typed_map ?J H g"
    using insert.prems(3) fj fh unfolding ri_typed_map_def by (auto split: if_splits)
  have step_map: "ri_typed_map G ?J (id(a := g a))"
    unfolding ri_typed_map_def
  proof (intro conjI allI impI)
    show "finite (dom G)" by (fact fg)
    show "finite (dom ?J)" by (fact fj)
    fix x L assume row: "G x = Some L"
    show "?J ((id(a := g a)) x) = Some L"
    proof (cases "x = a")
      case True
      have "K = L" using row decl True by simp
      then show ?thesis using True destJ by simp
    next
      case False
      show ?thesis using row False by simp
    qed
  qed
  have wfP: "ri_proc_wf G T P" by (rule ri_root_nwss_typed(1), fact insert.prems(4))
  have wfQ: "ri_proc_wf G T Q" by (rule ri_root_nwss_typed(2), fact insert.prems(4))
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[OF wfP, THEN conjunct2])
  have pair: "ri_subst_pair G T ?J T (id(a := g a)) RI_X"
    by (rule d6s2_name_pair, fact step_map, fact ft)
  obtain P1 where p1: "ri_proc_subst G T ?J T (id(a := g a)) RI_X P P1"
    using ri_proc_subst_total[OF wfP pair] by (elim exE)
  obtain Q1 where q1: "ri_proc_subst G T ?J T (id(a := g a)) RI_X Q Q1"
    using ri_proc_subst_total[OF wfQ pair] by (elim exE)
  have rel1: "ri_root_nwss k ?J T P1 Q1"
  proof (rule ri_root_nwss_name_discharge[where n=a and K=K and b="g a"])
    show "ri_root_nwss k (?J(a := Some K)) T P Q"
      unfolding original by (fact insert.prems(4))
    show "a \<notin> dom ?J" by (fact nf)
    show "?J (g a) = Some K" by (fact destJ)
    show "ri_proc_subst (?J(a := Some K)) T ?J T (id(a := g a)) RI_X P P1"
      unfolding original by (fact p1)
    show "ri_proc_subst (?J(a := Some K)) T ?J T (id(a := g a)) RI_X Q Q1"
      unfolding original by (fact q1)
  qed
  have tail: "\<exists>A B. ri_proc_subst ?J T H T g RI_X P1 A \<and>
      ri_proc_subst ?J T H T g RI_X Q1 B \<and> ri_root_nwss k H T A B"
    by (rule insert.IH, fact diffJ, fact inclJ, fact tmJ, fact rel1)
  obtain A B where pa: "ri_proc_subst ?J T H T g RI_X P1 A"
    and qb: "ri_proc_subst ?J T H T g RI_X Q1 B"
    and rel2: "ri_root_nwss k H T A B" using tail by (elim exE conjE)
  have ag: "ri_maps_agree G T (g \<circ> id(a := g a)) RI_X g RI_X"
    using fixed bH unfolding ri_maps_agree_def by auto
  have pg0: "ri_proc_subst G T H T (g \<circ> id(a := g a)) RI_X P A"
    by (rule d6s2_name_comp, fact p1, fact pa)
  have qg0: "ri_proc_subst G T H T (g \<circ> id(a := g a)) RI_X Q B"
    by (rule d6s2_name_comp, fact q1, fact qb)
  have pg: "ri_proc_subst G T H T g RI_X P A"
    by (rule ri_proc_subst_agree, fact pg0, fact ag)
  have qg: "ri_proc_subst G T H T g RI_X Q B"
    by (rule ri_proc_subst_agree, fact qg0, fact ag)
  show ?case by (rule exI[where x=A], rule exI[where x=B],
      rule conjI, fact pg, rule conjI, fact qg, fact rel2)
qed

end
