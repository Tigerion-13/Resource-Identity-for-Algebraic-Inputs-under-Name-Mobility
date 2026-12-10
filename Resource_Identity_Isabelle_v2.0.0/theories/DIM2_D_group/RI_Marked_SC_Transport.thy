theory RI_Marked_SC_Transport
  imports RI_Marked_Substitution
begin

section \<open>Marked SC Local\<close>

(* Source theory: RI_Marked_SC_Local (v1.1.0). Original body follows. *)

text \<open>One exact structural square, not an induction over arbitrary
original SC. The crossed branch is related at the smaller interface.
Lift that branch before extrusion, preserving the absence of the crossed
name. Both horizontal legs are original typed structural congruences.
This isolates the extra strengthening obligation for a general SC proof.\<close>
lemma ri_marked_extrusion_square:
  assumes fr: "a \<notin> dom G"
    and left: "ri_marked k G T P P'"
    and right: "ri_marked k (G(a := Some K)) T Q Q'"
  shows "ri_marked k G T (RIPNew a K (RIPPar P Q)) (RIPNew a K (RIPPar P' Q'))"
    and "ri_sc G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))"
    and "ri_sc G T (RIPNew a K (RIPPar P' Q')) (RIPPar P' (RIPNew a K Q'))"
    and "ri_marked k G T (RIPPar P (RIPNew a K Q)) (RIPPar P' (RIPNew a K Q'))"
proof -
  have wp: "ri_proc_wf G T P" by (rule ri_marked_source, rule left)
  note fin = ri_proc_wf_finite[OF wp]
  have fg: "finite (dom G)" by (rule fin[THEN conjunct1])
  have ft: "finite (dom T)" by (rule fin[THEN conjunct2])
  have fh: "finite (dom (G(a := Some K)))" by (rule ri_ctx_update_finite, rule fg)
  have eg: "ri_ctx_extends G (G(a := Some K))" by (rule ri_ctx_fresh_extend, rule fr)
  have et: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have big: "ri_marked k (G(a := Some K)) T P P'"
    by (rule ri_marked_weaken[where G=G and T=T and H="G(a := Some K)" and U=T and P=P and Q=P'], rule left, rule fh, rule ft, rule eg, rule et)
  have ns: "ri_proc_names P \<subseteq> dom G" by (rule ri_proc_wf_names, rule wp)
  have absent: "a \<notin> ri_proc_names P" using ns fr by auto
  have names: "ri_proc_names P = ri_proc_names P'" by (rule ri_marked_names, rule left)
  have absent': "a \<notin> ri_proc_names P'" by (fact absent[unfolded names])
  show "ri_marked k G T (RIPNew a K (RIPPar P Q)) (RIPNew a K (RIPPar P' Q'))"
    by (rule ri_marked.MNew, rule fg, rule ft, rule fr, rule ri_marked.MPar, rule big, rule right)
  show "ri_sc G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))"
    by (rule ri_sc_extrusion, rule fr, rule absent, rule ri_marked_source, rule big, rule ri_marked_source, rule right)
  show "ri_sc G T (RIPNew a K (RIPPar P' Q')) (RIPPar P' (RIPNew a K Q'))"
    by (rule ri_sc_extrusion, rule fr, rule absent', rule ri_marked_target, rule big, rule ri_marked_target, rule right)
  show "ri_marked k G T (RIPPar P (RIPNew a K Q)) (RIPPar P' (RIPNew a K Q'))"
    by (rule ri_marked.MPar, rule left, rule ri_marked.MNew, rule fg, rule ft, rule fr, rule right)
qed


section \<open>Marked Strengthening\<close>

(* Source theory: RI_Marked_Strengthening (v1.1.0). Original body follows. *)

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


section \<open>Marked Inversion\<close>

(* Source theory: RI_Marked_Inversion (v1.1.0). Original body follows. *)

text \<open>Inversion at the actual selected constructor representative.
MBase is not a shallow constructor rule: expose its typed identity
substitution before decomposing the unchanged process. For binders,
refresh the paired bodies together, not the outer subject.\<close>

lemma ri_marked_par_shape:
  assumes m: "ri_marked k G T S R" and shape: "S = RIPPar P Q"
  shows "\<exists>X Y. R = RIPPar X Y \<and> ri_marked k G T P X \<and> ri_marked k G T Q Y"
  using m shape
proof (induction arbitrary: P Q rule: ri_marked.induct)
  case (MBase G T A)
  have wf: "ri_proc_wf G T (RIPPar P Q)" by (fact MBase.hyps[unfolded MBase.prems])
  have ident: "ri_proc_subst G T G T id RI_X (RIPPar P Q) (RIPPar P Q)"
    by (rule ri_proc_subst_identity, rule wf)
  obtain X Y where eq: "RIPPar P Q = RIPPar X Y"
    and g0: "ri_proc_subst G T G T id RI_X P X"
    and g1: "ri_proc_subst G T G T id RI_X Q Y"
    using ident by (elim ri_subst_par_inv)
  show ?case unfolding MBase.prems
    by (rule exI[where x=P], rule exI[where x=Q], rule conjI, rule refl, rule conjI, rule ri_marked.MBase, rule ri_proc_subst_source, rule g0, rule ri_marked.MBase, rule ri_proc_subst_source, rule g1)
next
  case (MPar G T A A' B B')
  have pa: "A = P" and qb: "B = Q" using MPar.prems by (simp_all add: ri_proc.eq_iff)
  show ?case by (rule exI[where x="A'"], rule exI[where x="B'"], rule conjI, rule refl,
      rule conjI, rule MPar.hyps(1)[unfolded pa], rule MPar.hyps(2)[unfolded qb])
next
  case MRep show ?case using MRep.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNew show ?case using MNew.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNIn show ?case using MNIn.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MVIn show ?case using MVIn.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNG show ?case using MNG.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MVG show ?case using MVG.prems(1) by (simp add: ri_proc.eq_iff)
qed

lemma ri_marked_par_inv:
  assumes m: "ri_marked k G T (RIPPar P Q) R"
  obtains X Y where "R = RIPPar X Y"
    "ri_marked k G T P X" "ri_marked k G T Q Y"
proof -
  have ex: "\<exists>X Y. R = RIPPar X Y \<and> ri_marked k G T P X \<and> ri_marked k G T Q Y"
    by (rule ri_marked_par_shape, rule m, rule refl)
  from ex show thesis by (elim exE conjE) (rule that; assumption)
qed

lemma ri_marked_rep_shape:
  assumes m: "ri_marked k G T S R" and shape: "S = RIPRep P"
  shows "\<exists>X. R = RIPRep X \<and> ri_marked k G T P X"
  using m shape
proof (induction arbitrary: P rule: ri_marked.induct)
  case (MBase G T A)
  have wf: "ri_proc_wf G T (RIPRep P)" by (fact MBase.hyps[unfolded MBase.prems])
  have ident: "ri_proc_subst G T G T id RI_X (RIPRep P) (RIPRep P)"
    by (rule ri_proc_subst_identity, rule wf)
  obtain X where eq: "RIPRep P = RIPRep X"
    and g0: "ri_proc_subst G T G T id RI_X P X"
    using ident by (elim ri_subst_rep_inv)
  show ?case unfolding MBase.prems
    by (rule exI[where x=P], rule conjI, rule refl, rule ri_marked.MBase, rule ri_proc_subst_source, rule g0)
next
  case MPar show ?case using MPar.prems(1) by (simp add: ri_proc.eq_iff)
next
  case (MRep G T A A')
  have pa: "A = P" using MRep.prems by (simp add: ri_proc.eq_iff)
  show ?case by (rule exI[where x="A'"], rule conjI, rule refl, rule MRep.hyps[unfolded pa])
next
  case MNew show ?case using MNew.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNIn show ?case using MNIn.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MVIn show ?case using MVIn.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNG show ?case using MNG.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MVG show ?case using MVG.prems(1) by (simp add: ri_proc.eq_iff)
qed

lemma ri_marked_rep_inv:
  assumes m: "ri_marked k G T (RIPRep P) R"
  obtains X where "R = RIPRep X"
    "ri_marked k G T P X"
proof -
  have ex: "\<exists>X. R = RIPRep X \<and> ri_marked k G T P X"
    by (rule ri_marked_rep_shape, rule m, rule refl)
  from ex show thesis by (elim exE conjE) (rule that; assumption)
qed

lemma ri_marked_ng_shape:
  assumes m: "ri_marked k G T S R" and shape: "S = RIPNGuard c P"
  shows "\<exists>X. R = RIPNGuard c X \<and> ri_marked k G T P X"
  using m shape
proof (induction arbitrary: c P rule: ri_marked.induct)
  case (MBase G T A)
  have wf: "ri_proc_wf G T (RIPNGuard c P)" by (fact MBase.hyps[unfolded MBase.prems])
  have ident: "ri_proc_subst G T G T id RI_X (RIPNGuard c P) (RIPNGuard c P)"
    by (rule ri_proc_subst_identity, rule wf)
  obtain X where eq: "RIPNGuard c P = RIPNGuard (ri_ncond_rename id c) X"
    and g0: "ri_proc_subst G T G T id RI_X P X"
    using ident by (elim ri_subst_ng_inv)
  show ?case unfolding MBase.prems
    by (rule exI[where x=P], rule conjI, rule refl, rule ri_marked.MBase, rule ri_proc_subst_source, rule g0)
next
  case MPar show ?case using MPar.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MRep show ?case using MRep.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNew show ?case using MNew.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNIn show ?case using MNIn.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MVIn show ?case using MVIn.prems(1) by (simp add: ri_proc.eq_iff)
next
  case (MNG G T d A A')
  have pa: "A = P" using MNG.prems by (simp add: ri_proc.eq_iff)
  have dc: "d = c" using MNG.prems by (simp add: ri_proc.eq_iff)
  show ?case unfolding dc by (rule exI[where x="A'"], rule conjI, rule refl, rule MNG.hyps(4)[unfolded pa])
next
  case MVG show ?case using MVG.prems(1) by (simp add: ri_proc.eq_iff)
qed

lemma ri_marked_ng_inv:
  assumes m: "ri_marked k G T (RIPNGuard c P) R"
  obtains X where "R = RIPNGuard c X"
    "ri_marked k G T P X"
proof -
  have ex: "\<exists>X. R = RIPNGuard c X \<and> ri_marked k G T P X"
    by (rule ri_marked_ng_shape, rule m, rule refl)
  from ex show thesis by (elim exE conjE) (rule that; assumption)
qed

lemma ri_marked_vg_shape:
  assumes m: "ri_marked k G T S R" and shape: "S = RIPVGuard c P"
  shows "\<exists>X. R = RIPVGuard c X \<and> ri_marked k G T P X"
  using m shape
proof (induction arbitrary: c P rule: ri_marked.induct)
  case (MBase G T A)
  have wf: "ri_proc_wf G T (RIPVGuard c P)" by (fact MBase.hyps[unfolded MBase.prems])
  have ident: "ri_proc_subst G T G T id RI_X (RIPVGuard c P) (RIPVGuard c P)"
    by (rule ri_proc_subst_identity, rule wf)
  obtain X where eq: "RIPVGuard c P = RIPVGuard (ri_vcond_subst RI_X c) X"
    and g0: "ri_proc_subst G T G T id RI_X P X"
    using ident by (elim ri_subst_vg_inv)
  show ?case unfolding MBase.prems
    by (rule exI[where x=P], rule conjI, rule refl, rule ri_marked.MBase, rule ri_proc_subst_source, rule g0)
next
  case MPar show ?case using MPar.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MRep show ?case using MRep.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNew show ?case using MNew.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNIn show ?case using MNIn.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MVIn show ?case using MVIn.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNG show ?case using MNG.prems(1) by (simp add: ri_proc.eq_iff)
next
  case (MVG G T d A A')
  have pa: "A = P" using MVG.prems by (simp add: ri_proc.eq_iff)
  have dc: "d = c" using MVG.prems by (simp add: ri_proc.eq_iff)
  show ?case unfolding dc by (rule exI[where x="A'"], rule conjI, rule refl, rule MVG.hyps(4)[unfolded pa])
qed

lemma ri_marked_vg_inv:
  assumes m: "ri_marked k G T (RIPVGuard c P) R"
  obtains X where "R = RIPVGuard c X"
    "ri_marked k G T P X"
proof -
  have ex: "\<exists>X. R = RIPVGuard c X \<and> ri_marked k G T P X"
    by (rule ri_marked_vg_shape, rule m, rule refl)
  from ex show thesis by (elim exE conjE) (rule that; assumption)
qed

lemma ri_marked_zero_inv:
  assumes m: "ri_marked k G T (RIPZero) R"
  shows "R = RIPZero"
  using m by (cases rule: ri_marked.cases; simp add: ri_proc.eq_iff)

lemma ri_marked_nout_inv:
  assumes m: "ri_marked k G T (RIPNOut a b) R"
  shows "R = RIPNOut a b"
  using m by (cases rule: ri_marked.cases; simp add: ri_proc.eq_iff)

lemma ri_marked_vout_inv:
  assumes m: "ri_marked k G T (RIPVOut a v) R"
  shows "R = RIPVOut a v"
  using m by (cases rule: ri_marked.cases; simp add: ri_proc.eq_iff)

lemma ri_marked_new_shape_at:
  assumes m: "ri_marked k G T S R" and shape: "S = RIPNew a K P"
    and fresh: "a \<notin> dom G"
  shows "\<exists>X. R = RIPNew a K X \<and> ri_marked k (G(a := Some K)) T P X"
  using m shape fresh
proof (induction arbitrary: a K P rule: ri_marked.induct)
  case (MBase G T C)
  have wf: "ri_proc_wf G T (RIPNew a K P)" by (fact MBase.hyps[unfolded MBase.prems(1)])
  have ident: "ri_proc_subst G T G T id RI_X (RIPNew a K P) (RIPNew a K P)"
    by (rule ri_proc_subst_identity, rule wf)
  obtain Y where eq: "RIPNew a K P = RIPNew a K Y"
    and g: "ri_proc_subst (G(a := Some K)) T (G(a := Some K)) T (id(a := a)) RI_X P Y"
    by (rule ri_subst_new_at[where G=G and T=T and H=G and U=T and g=id and s=RI_X
        and R="RIPNew a K P" and P=P and K=K and a=a and b=a],
        rule ident, rule MBase.prems(2), rule MBase.prems(2))
  show ?case unfolding MBase.prems(1)
    by (rule exI[where x=P], rule conjI, rule refl, rule ri_marked.MBase, rule ri_proc_subst_source, rule g)
next
  case MPar show ?case using MPar.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MRep show ?case using MRep.prems(1) by (simp add: ri_proc.eq_iff)
next
  case (MNew G T b L A B)
  let ?p = "(atom b \<rightleftharpoons> atom a)"
  have wa: "ri_proc_wf (G(b := Some L)) T A" by (rule ri_marked_source, rule MNew.hyps(4))
  have wb: "ri_proc_wf (G(b := Some L)) T B" by (rule ri_marked_target, rule MNew.hyps(4))
  have kind: "L = K" using MNew.prems(1) by (simp add: ri_proc.eq_iff)
  have al: "RIPNew b L A = RIPNew a L (?p \<bullet> A)"
    by (rule ri_new_typed_alpha, rule wa, rule MNew.prems(2))
  have ar: "RIPNew b L B = RIPNew a L (?p \<bullet> B)"
    by (rule ri_new_typed_alpha, rule wb, rule MNew.prems(2))
  have same0: "RIPNew a L (?p \<bullet> A) = RIPNew a K P"
    by (rule trans, rule al[symmetric], rule MNew.prems(1))
  have same: "RIPNew a K (?p \<bullet> A) = RIPNew a K P"
    by (fact same0[unfolded kind])
  have body: "?p \<bullet> A = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
  note fixed = ri_name_swap_outer[OF MNew.hyps(1,2) MNew.hyps(3) MNew.prems(2)]
  have pb: "?p \<bullet> b = a" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env: "?p \<bullet> (G(b := Some L)) = G(a := Some L)"
    by (simp only: ri_ctx_update_perm fixed pb)
  have moved: "ri_marked k (?p \<bullet> (G(b := Some L))) (?p \<bullet> T) (?p \<bullet> A) (?p \<bullet> B)"
    by (rule ri_marked_perm, rule MNew.hyps(4))
  have moved_env: "ri_marked k (G(a := Some L)) (?p \<bullet> T) (?p \<bullet> A) (?p \<bullet> B)"
    by (fact moved[unfolded env])
  have moved_outer: "ri_marked k (G(a := Some L)) T (?p \<bullet> A) (?p \<bullet> B)"
    by (fact moved_env[unfolded fixed(2)])
  have moved_body: "ri_marked k (G(a := Some L)) T P (?p \<bullet> B)"
    by (fact moved_outer[unfolded body])
  have rel: "ri_marked k (G(a := Some K)) T P (?p \<bullet> B)"
    by (fact moved_body[unfolded kind])
  have ar_aligned: "RIPNew b L B = RIPNew a K (?p \<bullet> B)"
  proof (rule trans, rule ar)
    show "RIPNew a L (?p \<bullet> B) = RIPNew a K (?p \<bullet> B)"
      by (subst kind, rule refl)
  qed
  show ?case by (rule exI[where x="?p \<bullet> B"], rule conjI, rule ar_aligned, rule rel)
next
  case MNIn show ?case using MNIn.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MVIn show ?case using MVIn.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNG show ?case using MNG.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MVG show ?case using MVG.prems(1) by (simp add: ri_proc.eq_iff)
qed

lemma ri_marked_new_at:
  assumes m: "ri_marked k G T (RIPNew a K P) R" and fresh: "a \<notin> dom G"
  obtains X where "R = RIPNew a K X"
    "ri_marked k (G(a := Some K)) T P X"
proof -
  have ex: "\<exists>X. R = RIPNew a K X \<and> ri_marked k (G(a := Some K)) T P X"
    by (rule ri_marked_new_shape_at, rule m, rule refl, rule fresh)
  from ex show thesis by (elim exE conjE) (rule that; assumption)
qed

lemma ri_marked_nin_shape_at:
  assumes m: "ri_marked k G T S R" and shape: "S = RIPNIn a n K P"
    and fresh: "n \<notin> dom G"
  shows "\<exists>X. R = RIPNIn a n K X \<and> ri_marked k (G(n := Some K)) T P X"
  using m shape fresh
proof (induction arbitrary: a n K P rule: ri_marked.induct)
  case (MBase G T C)
  have wf: "ri_proc_wf G T (RIPNIn a n K P)" by (fact MBase.hyps[unfolded MBase.prems(1)])
  have ident: "ri_proc_subst G T G T id RI_X (RIPNIn a n K P) (RIPNIn a n K P)"
    by (rule ri_proc_subst_identity, rule wf)
  obtain Y where eq: "RIPNIn a n K P = RIPNIn (id a) n K Y"
    and g: "ri_proc_subst (G(n := Some K)) T (G(n := Some K)) T (id(n := n)) RI_X P Y"
    by (rule ri_subst_nin_at[where G=G and T=T and H=G and U=T and g=id and s=RI_X
        and R="RIPNIn a n K P" and P=P and K=K and a=a and n=n and m=n],
        rule ident, rule MBase.prems(2), rule MBase.prems(2))
  show ?case unfolding MBase.prems(1)
    by (rule exI[where x=P], rule conjI, rule refl, rule ri_marked.MBase, rule ri_proc_subst_source, rule g)
next
  case MPar show ?case using MPar.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MRep show ?case using MRep.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNew show ?case using MNew.prems(1) by (simp add: ri_proc.eq_iff)
next
  case (MNIn G T b m L A B)
  let ?p = "(atom m \<rightleftharpoons> atom n)"
  have wa: "ri_proc_wf (G(m := Some L)) T A" by (rule ri_marked_source, rule MNIn.hyps(5))
  have wb: "ri_proc_wf (G(m := Some L)) T B" by (rule ri_marked_target, rule MNIn.hyps(5))
  have kind: "L = K" using MNIn.prems(1) by (simp add: ri_proc.eq_iff)
  have subject: "b = a" using MNIn.prems(1) by (simp add: ri_proc.eq_iff)
  have al: "RIPNIn b m L A = RIPNIn b n L (?p \<bullet> A)"
    by (rule ri_nin_typed_alpha, rule wa, rule MNIn.prems(2))
  have ar: "RIPNIn b m L B = RIPNIn b n L (?p \<bullet> B)"
    by (rule ri_nin_typed_alpha, rule wb, rule MNIn.prems(2))
  have same0: "RIPNIn b n L (?p \<bullet> A) = RIPNIn a n K P"
    by (rule trans, rule al[symmetric], rule MNIn.prems(1))
  have same: "RIPNIn a n K (?p \<bullet> A) = RIPNIn a n K P"
    by (fact same0[unfolded kind subject])
  have body: "?p \<bullet> A = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
  note fixed = ri_name_swap_outer[OF MNIn.hyps(1,2) MNIn.hyps(4) MNIn.prems(2)]
  have pb: "?p \<bullet> m = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env: "?p \<bullet> (G(m := Some L)) = G(n := Some L)"
    by (simp only: ri_ctx_update_perm fixed pb)
  have moved: "ri_marked k (?p \<bullet> (G(m := Some L))) (?p \<bullet> T) (?p \<bullet> A) (?p \<bullet> B)"
    by (rule ri_marked_perm, rule MNIn.hyps(5))
  have moved_env: "ri_marked k (G(n := Some L)) (?p \<bullet> T) (?p \<bullet> A) (?p \<bullet> B)"
    by (fact moved[unfolded env])
  have moved_outer: "ri_marked k (G(n := Some L)) T (?p \<bullet> A) (?p \<bullet> B)"
    by (fact moved_env[unfolded fixed(2)])
  have moved_body: "ri_marked k (G(n := Some L)) T P (?p \<bullet> B)"
    by (fact moved_outer[unfolded body])
  have rel: "ri_marked k (G(n := Some K)) T P (?p \<bullet> B)"
    by (fact moved_body[unfolded kind])
  have ar_aligned: "RIPNIn b m L B = RIPNIn a n K (?p \<bullet> B)"
  proof (rule trans, rule ar)
    show "RIPNIn b n L (?p \<bullet> B) = RIPNIn a n K (?p \<bullet> B)"
      by (subst kind, subst subject, rule refl)
  qed
  show ?case by (rule exI[where x="?p \<bullet> B"], rule conjI, rule ar_aligned, rule rel)
next
  case MVIn show ?case using MVIn.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNG show ?case using MNG.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MVG show ?case using MVG.prems(1) by (simp add: ri_proc.eq_iff)
qed

lemma ri_marked_nin_at:
  assumes m: "ri_marked k G T (RIPNIn a n K P) R" and fresh: "n \<notin> dom G"
  obtains X where "R = RIPNIn a n K X"
    "ri_marked k (G(n := Some K)) T P X"
proof -
  have ex: "\<exists>X. R = RIPNIn a n K X \<and> ri_marked k (G(n := Some K)) T P X"
    by (rule ri_marked_nin_shape_at, rule m, rule refl, rule fresh)
  from ex show thesis by (elim exE conjE) (rule that; assumption)
qed

lemma ri_marked_vin_shape_at:
  assumes m: "ri_marked k G T S R" and shape: "S = RIPVIn e x P"
    and fresh: "x \<notin> dom T" and dim: "ri_input_dim G e D"
  shows "\<exists>f X. R = RIPVIn f x X \<and> ri_input_dim G f D \<and> ri_input_iso k e k f \<and> ri_marked k G (T(x := Some D)) P X"
  using m shape fresh dim
proof (induction arbitrary: e x P D rule: ri_marked.induct)
  case (MBase G T C)
  have wf: "ri_proc_wf G T (RIPVIn e x P)" by (fact MBase.hyps[unfolded MBase.prems(1)])
  have ident: "ri_proc_subst G T G T id RI_X (RIPVIn e x P) (RIPVIn e x P)"
    by (rule ri_proc_subst_identity, rule wf)
  obtain Y where eq: "RIPVIn e x P = RIPVIn (ri_rename id e) x Y"
    and g: "ri_proc_subst G (T(x := Some D)) G (T(x := Some D)) id (RI_X(x := RI_X x)) P Y"
    by (rule ri_subst_vin_at[where G=G and T=T and H=G and U=T and g=id and s=RI_X
        and R="RIPVIn e x P" and e=e and D=D and x=x and y=x and P=P],
        rule ident, rule MBase.prems(3), rule MBase.prems(2), rule MBase.prems(2))
  show ?case unfolding MBase.prems(1)
    by (rule exI[where x=e], rule exI[where x=P], rule conjI, rule refl,
        rule conjI, rule MBase.prems(3), rule conjI, rule ri_pres_iso_refl,
        rule ri_marked.MBase, rule ri_proc_subst_source, rule g)
next
  case MPar show ?case using MPar.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MRep show ?case using MRep.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNew show ?case using MNew.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MNIn show ?case using MNIn.prems(1) by (simp add: ri_proc.eq_iff)
next
  case (MVIn G T e0 E f0 y A B)
  let ?p = "(atom y \<rightleftharpoons> atom x)"
  have wa: "ri_proc_wf G (T(y := Some E)) A" by (rule ri_marked_source, rule MVIn.hyps(7))
  have wb: "ri_proc_wf G (T(y := Some E)) B" by (rule ri_marked_target, rule MVIn.hyps(7))
  have subject: "e0 = e" using MVIn.prems(1) by (simp add: ri_proc.eq_iff)
  have de0: "ri_input_dim G e E" by (fact MVIn.hyps(3)[unfolded subject])
  have kind: "E = D" by (rule ri_input_dim_unique, rule de0, rule MVIn.prems(3))
  have al: "RIPVIn e0 y A = RIPVIn e0 x (?p \<bullet> A)"
    by (rule ri_vin_typed_alpha, rule wa, rule MVIn.prems(2))
  have ar: "RIPVIn f0 y B = RIPVIn f0 x (?p \<bullet> B)"
    by (rule ri_vin_typed_alpha, rule wb, rule MVIn.prems(2))
  have same0: "RIPVIn e0 x (?p \<bullet> A) = RIPVIn e x P"
    by (rule trans, rule al[symmetric], rule MVIn.prems(1))
  have same: "RIPVIn e x (?p \<bullet> A) = RIPVIn e x P"
    by (fact same0[unfolded subject])
  have body: "?p \<bullet> A = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
  note fixed = ri_value_swap_outer[OF MVIn.hyps(1,2) MVIn.hyps(5) MVIn.prems(2)]
  have pb: "?p \<bullet> y = x" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env: "?p \<bullet> (T(y := Some E)) = T(x := Some E)"
    by (simp only: ri_ctx_update_perm fixed pb)
  have moved: "ri_marked k (?p \<bullet> G) (?p \<bullet> (T(y := Some E))) (?p \<bullet> A) (?p \<bullet> B)"
    by (rule ri_marked_perm, rule MVIn.hyps(7))
  have moved_env: "ri_marked k (?p \<bullet> G) (T(x := Some E)) (?p \<bullet> A) (?p \<bullet> B)"
    by (fact moved[unfolded env])
  have moved_outer: "ri_marked k G (T(x := Some E)) (?p \<bullet> A) (?p \<bullet> B)"
    by (fact moved_env[unfolded fixed(1)])
  have moved_body: "ri_marked k G (T(x := Some E)) P (?p \<bullet> B)"
    by (fact moved_outer[unfolded body])
  have rel: "ri_marked k G (T(x := Some D)) P (?p \<bullet> B)"
    by (fact moved_body[unfolded kind])
  have df: "ri_input_dim G f0 D" by (fact MVIn.hyps(4)[unfolded kind])
  have iso: "ri_input_iso k e k f0" by (fact MVIn.hyps(6)[unfolded subject])
  show ?case by (rule exI[where x=f0], rule exI[where x="?p \<bullet> B"], rule conjI, rule ar,
      rule conjI, rule df, rule conjI, rule iso, rule rel)
next
  case MNG show ?case using MNG.prems(1) by (simp add: ri_proc.eq_iff)
next
  case MVG show ?case using MVG.prems(1) by (simp add: ri_proc.eq_iff)
qed

lemma ri_marked_vin_at:
  assumes m: "ri_marked k G T (RIPVIn e x P) R" and fresh: "x \<notin> dom T" and dim: "ri_input_dim G e D"
  obtains f X where "R = RIPVIn f x X"
    "ri_input_dim G f D" "ri_input_iso k e k f" "ri_marked k G (T(x := Some D)) P X"
proof -
  have ex: "\<exists>f X. R = RIPVIn f x X \<and> ri_input_dim G f D \<and> ri_input_iso k e k f \<and> ri_marked k G (T(x := Some D)) P X"
    by (rule ri_marked_vin_shape_at, rule m, rule refl, rule fresh, rule dim)
  from ex show thesis by (elim exE conjE) (rule that; assumption)
qed


section \<open>Marked SC Transport\<close>

(* Source theory: RI_Marked_SC_Transport (v1.1.0). Original body follows. *)

text \<open>Existential commuting square for the paired replacement relation.
The horizontal edges are original typed SC, not replacement steps.
The square is proved simultaneously in both directions, as SC-Sym
requires the reverse direction of the actual premise. This is an
alpha-class comparison theorem, not a physical occurrence-ID bijection.\<close>

definition ri_marked_sc_transfer where
  "ri_marked_sc_transfer k G T P Q \<longleftrightarrow>
    (\<forall>A. ri_marked k G T P A \<longrightarrow>
      (\<exists>B. ri_sc G T A B \<and> ri_marked k G T Q B))"

lemma ri_marked_sc_transferI:
  assumes step: "\<And>A. ri_marked k G T P A \<Longrightarrow>
    \<exists>B. ri_sc G T A B \<and> ri_marked k G T Q B"
  shows "ri_marked_sc_transfer k G T P Q"
  unfolding ri_marked_sc_transfer_def by (intro allI impI, rule step, assumption)

lemma ri_marked_sc_transferE:
  assumes tr: "ri_marked_sc_transfer k G T P Q" and m: "ri_marked k G T P A"
  obtains B where "ri_sc G T A B" "ri_marked k G T Q B"
proof -
  note point = tr[unfolded ri_marked_sc_transfer_def, THEN spec[where x=A]]
  have ex: "\<exists>B. ri_sc G T A B \<and> ri_marked k G T Q B"
    by (rule mp, rule point, rule m)
  from ex show thesis by (elim exE conjE) (rule that; assumption)
qed

lemma ri_marked_sc_transfer_refl:
  "ri_marked_sc_transfer k G T P P"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T P A"
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T P B"
    by (rule exI[where x=A], rule conjI, rule ri_sc.SCRef, rule ri_marked_target, rule m, rule m)
qed

lemma ri_marked_sc_transfer_trans:
  assumes l: "ri_marked_sc_transfer k G T P Q" and r: "ri_marked_sc_transfer k G T Q R"
  shows "ri_marked_sc_transfer k G T P R"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T P A"
  obtain B where ab: "ri_sc G T A B" and mb: "ri_marked k G T Q B"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule l, rule m)
  obtain C where bc: "ri_sc G T B C" and mc: "ri_marked k G T R C"
    by (rule ri_marked_sc_transferE[where P=Q and Q=R], rule r, rule mb)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T R B"
    by (rule exI[where x=C], rule conjI, rule ri_sc.SCTrans, rule ab, rule bc, rule mc)
qed

text \<open>Each clause below is a directional square. Keeping them
separate avoids repeated expansion of the higher-order transfer predicate.\<close>

lemma ri_marked_transfer_par_unit:
  shows "ri_marked_sc_transfer k G T (RIPPar P RIPZero) (P)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPPar P RIPZero) A"
  obtain X Y where eq: "A = RIPPar X Y"
    and xm: "ri_marked k G T (P) X" and ym: "ri_marked k G T (RIPZero) Y"
    by (rule ri_marked_par_inv[where P="P" and Q="RIPZero" and R=A], rule m)
  have yz: "Y = RIPZero" by (rule ri_marked_zero_inv, rule ym)
  have sc: "ri_sc G T A X" unfolding eq yz
    by (rule ri_sc_par_unit, rule ri_marked_target, rule xm)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (P) B"
    by (rule exI[where x="X"], rule conjI, rule sc, rule xm)
qed

lemma ri_marked_transfer_par_unit_back:
  shows "ri_marked_sc_transfer k G T (P) (RIPPar P RIPZero)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (P) A"
  note fin = ri_proc_wf_finite[OF ri_marked_source[OF m]]
  have z: "ri_marked k G T RIPZero RIPZero"
    by (rule ri_marked.MBase, rule ri_proc_wf.WFZero, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have rel: "ri_marked k G T (RIPPar P RIPZero) (RIPPar A RIPZero)"
    by (rule ri_marked.MPar, rule m, rule z)
  have sc: "ri_sc G T A (RIPPar A RIPZero)"
    by (rule ri_sc.SCSym, rule ri_sc_par_unit, rule ri_marked_target, rule m)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPPar P RIPZero) B"
    by (rule exI[where x="RIPPar A RIPZero"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_par_comm:
  shows "ri_marked_sc_transfer k G T (RIPPar P Q) (RIPPar Q P)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPPar P Q) A"
  obtain X Y where eq: "A = RIPPar X Y"
    and xm: "ri_marked k G T (P) X" and ym: "ri_marked k G T (Q) Y"
    by (rule ri_marked_par_inv[where P="P" and Q="Q" and R=A], rule m)
  have rel: "ri_marked k G T (RIPPar Q P) (RIPPar Y X)"
    by (rule ri_marked.MPar, rule ym, rule xm)
  have sc: "ri_sc G T A (RIPPar Y X)" unfolding eq
    by (rule ri_sc.SCParComm, rule ri_marked_target, rule m[unfolded eq], rule ri_marked_target, rule rel)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPPar Q P) B"
    by (rule exI[where x="RIPPar Y X"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_par_assoc:
  shows "ri_marked_sc_transfer k G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPPar (RIPPar P Q) R) A"
  obtain XY Z where eq: "A = RIPPar XY Z"
    and xym: "ri_marked k G T (RIPPar P Q) XY" and zm: "ri_marked k G T (R) Z"
    by (rule ri_marked_par_inv[where P="RIPPar P Q" and Q="R" and R=A], rule m)
  obtain X Y where eq2: "XY = RIPPar X Y"
    and xm: "ri_marked k G T (P) X" and ym: "ri_marked k G T (Q) Y"
    by (rule ri_marked_par_inv[where P="P" and Q="Q" and R=XY], rule xym)
  have rel: "ri_marked k G T (RIPPar P (RIPPar Q R)) (RIPPar X (RIPPar Y Z))"
    by (rule ri_marked.MPar, rule xm, rule ri_marked.MPar, rule ym, rule zm)
  have sc: "ri_sc G T A (RIPPar X (RIPPar Y Z))" unfolding eq eq2
    by (rule ri_sc.SCParAssoc, rule ri_marked_target, rule m[unfolded eq eq2], rule ri_marked_target, rule rel)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPPar P (RIPPar Q R)) B"
    by (rule exI[where x="RIPPar X (RIPPar Y Z)"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_par_assoc_back:
  shows "ri_marked_sc_transfer k G T (RIPPar P (RIPPar Q R)) (RIPPar (RIPPar P Q) R)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPPar P (RIPPar Q R)) A"
  obtain X YZ where eq: "A = RIPPar X YZ"
    and xm: "ri_marked k G T (P) X" and yzm: "ri_marked k G T (RIPPar Q R) YZ"
    by (rule ri_marked_par_inv[where P="P" and Q="RIPPar Q R" and R=A], rule m)
  obtain Y Z where eq2: "YZ = RIPPar Y Z"
    and ym: "ri_marked k G T (Q) Y" and zm: "ri_marked k G T (R) Z"
    by (rule ri_marked_par_inv[where P="Q" and Q="R" and R=YZ], rule yzm)
  have rel: "ri_marked k G T (RIPPar (RIPPar P Q) R) (RIPPar (RIPPar X Y) Z)"
    by (rule ri_marked.MPar, rule ri_marked.MPar, rule xm, rule ym, rule zm)
  have sc: "ri_sc G T A (RIPPar (RIPPar X Y) Z)" unfolding eq eq2
    by (rule ri_sc.SCSym, rule ri_sc.SCParAssoc, rule ri_marked_target, rule rel, rule ri_marked_target, rule m[unfolded eq eq2])
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPPar (RIPPar P Q) R) B"
    by (rule exI[where x="RIPPar (RIPPar X Y) Z"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_new_unit:
  assumes fr: "a \<notin> dom G"
  shows "ri_marked_sc_transfer k G T (RIPNew a K RIPZero) (RIPZero)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNew a K RIPZero) A"
  obtain X where eq: "A = RIPNew a K X" and xm: "ri_marked k (G(a := Some K)) T RIPZero X"
    by (rule ri_marked_new_at[where a=a and K=K and P=RIPZero and R=A], rule m, rule fr)
  have xz: "X = RIPZero" by (rule ri_marked_zero_inv, rule xm)
  note fin = ri_proc_wf_finite[OF ri_marked_source[OF m]]
  have rel: "ri_marked k G T RIPZero RIPZero"
    by (rule ri_marked.MBase, rule ri_proc_wf.WFZero, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have sc: "ri_sc G T A RIPZero" unfolding eq xz
    by (rule ri_sc_new_unit, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule fr)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPZero) B"
    by (rule exI[where x="RIPZero"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_new_unit_back:
  assumes fr: "a \<notin> dom G"
  shows "ri_marked_sc_transfer k G T (RIPZero) (RIPNew a K RIPZero)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPZero) A"
  have eq: "A = RIPZero" by (rule ri_marked_zero_inv, rule m)
  note fin = ri_proc_wf_finite[OF ri_marked_source[OF m]]
  have orig: "ri_sc G T (RIPNew a K RIPZero) RIPZero"
    by (rule ri_sc_new_unit, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule fr)
  have rel: "ri_marked k G T (RIPNew a K RIPZero) (RIPNew a K RIPZero)"
    by (rule ri_marked.MBase, rule ri_sc_source, rule orig)
  have sc: "ri_sc G T A (RIPNew a K RIPZero)" unfolding eq by (rule ri_sc.SCSym, rule orig)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNew a K RIPZero) B"
    by (rule exI[where x="RIPNew a K RIPZero"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_new_comm:
  assumes a: "a \<notin> dom G" and b: "b \<notin> dom G" and ab: "a \<noteq> b"
  shows "ri_marked_sc_transfer k G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNew a K (RIPNew b L P)) A"
  note fin = ri_proc_wf_finite[OF ri_marked_source[OF m]]
  obtain X where eq: "A = RIPNew a K X" and xm: "ri_marked k (G(a := Some K)) T (RIPNew b L P) X"
    by (rule ri_marked_new_at[where a=a and K=K and P="RIPNew b L P" and R=A], rule m, rule a)
  have ba: "b \<notin> dom (G(a := Some K))" using b ab unfolding ri_scope_dom_update by auto
  have aa: "a \<notin> dom (G(b := Some L))" using a ab unfolding ri_scope_dom_update by auto
  obtain Y where eq2: "X = RIPNew b L Y" and ym: "ri_marked k ((G(a := Some K))(b := Some L)) T P Y"
    by (rule ri_marked_new_at[where a=b and K=L and P=P and R=X], rule xm, rule ba)
  have comm: "(G(a := Some K))(b := Some L) = (G(b := Some L))(a := Some K)"
    by (rule ri_sc_update_comm, rule ab)
  have fb: "finite (dom (G(b := Some L)))" by (rule ri_ctx_update_finite, rule fin[THEN conjunct1])
  have rel: "ri_marked k G T (RIPNew b L (RIPNew a K P)) (RIPNew b L (RIPNew a K Y))"
    by (rule ri_marked.MNew, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule b,
        rule ri_marked.MNew, rule fb, rule fin[THEN conjunct2], rule aa, rule ym[unfolded comm])
  have sc: "ri_sc G T A (RIPNew b L (RIPNew a K Y))" unfolding eq eq2
    by (rule ri_sc.SCNewComm, rule a, rule b, rule ab, rule ri_marked_target, rule m[unfolded eq eq2], rule ri_marked_target, rule rel)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNew b L (RIPNew a K P)) B"
    by (rule exI[where x="RIPNew b L (RIPNew a K Y)"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_extr:
  assumes fr: "a \<notin> dom G" and unused: "a \<notin> ri_proc_names P"
  shows "ri_marked_sc_transfer k G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNew a K (RIPPar P Q)) A"
  obtain Z where eq: "A = RIPNew a K Z" and zm: "ri_marked k (G(a := Some K)) T (RIPPar P Q) Z"
    by (rule ri_marked_new_at[where a=a and K=K and P="RIPPar P Q" and R=A], rule m, rule fr)
  obtain X Y where eq2: "Z = RIPPar X Y"
    and xm: "ri_marked k (G(a := Some K)) T (P) X" and ym: "ri_marked k (G(a := Some K)) T (Q) Y"
    by (rule ri_marked_par_inv[where P="P" and Q="Q" and R=Z], rule zm)
  have sc: "ri_sc G T A (RIPPar X (RIPNew a K Y))" unfolding eq eq2
    by (rule ri_marked_extrusion_square_from_body(1), rule fr, rule unused, rule xm, rule ym)
  have rel: "ri_marked k G T (RIPPar P (RIPNew a K Q)) (RIPPar X (RIPNew a K Y))"
    by (rule ri_marked_extrusion_square_from_body(2), rule fr, rule unused, rule xm, rule ym)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPPar P (RIPNew a K Q)) B"
    by (rule exI[where x="RIPPar X (RIPNew a K Y)"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_extr_back:
  assumes fr: "a \<notin> dom G"
  shows "ri_marked_sc_transfer k G T (RIPPar P (RIPNew a K Q)) (RIPNew a K (RIPPar P Q))"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPPar P (RIPNew a K Q)) A"
  obtain X Z where eq: "A = RIPPar X Z"
    and xm: "ri_marked k G T (P) X" and zm: "ri_marked k G T (RIPNew a K Q) Z"
    by (rule ri_marked_par_inv[where P="P" and Q="RIPNew a K Q" and R=A], rule m)
  obtain Y where eq2: "Z = RIPNew a K Y" and ym: "ri_marked k (G(a := Some K)) T Q Y"
    by (rule ri_marked_new_at[where a=a and K=K and P=Q and R=Z], rule zm, rule fr)
  have rel: "ri_marked k G T (RIPNew a K (RIPPar P Q)) (RIPNew a K (RIPPar X Y))"
    by (rule ri_marked_extrusion_square(1), rule fr, rule xm, rule ym)
  have sc: "ri_sc G T A (RIPNew a K (RIPPar X Y))" unfolding eq eq2
    by (rule ri_sc.SCSym, rule ri_marked_extrusion_square(3), rule fr, rule xm, rule ym)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNew a K (RIPPar P Q)) B"
    by (rule exI[where x="RIPNew a K (RIPPar X Y)"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_alg_out:
  assumes orig: "ri_sc G T (RIPVOut a v) (RIPVOut a w)"
  shows "ri_marked_sc_transfer k G T (RIPVOut a v) (RIPVOut a w)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPVOut a v) A"
  have eq: "A = RIPVOut a v" by (rule ri_marked_vout_inv, rule m)
  have sc: "ri_sc G T A (RIPVOut a w)" unfolding eq by (fact orig)
  have rel: "ri_marked k G T (RIPVOut a w) (RIPVOut a w)"
    by (rule ri_marked.MBase, rule ri_sc_target, rule orig)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPVOut a w) B"
    by (rule exI[where x="RIPVOut a w"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_alg_ng:
  assumes equiv: "ri_ncond_eq G c d"
  shows "ri_marked_sc_transfer k G T (RIPNGuard c P) (RIPNGuard d P)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNGuard c P) A"
  obtain X where eq: "A = RIPNGuard c X" and xm: "ri_marked k G T P X"
    by (rule ri_marked_ng_inv[where c=c and P=P and R=A], rule m)
  note fin = ri_proc_wf_finite[OF ri_marked_source[OF m]]
  have dw: "ri_ncond_wf G d" using equiv unfolding ri_ncond_eq_def by (rule conjunct2[THEN conjunct1])
  have rel: "ri_marked k G T (RIPNGuard d P) (RIPNGuard d X)"
    by (rule ri_marked.MNG, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule dw, rule xm)
  have sc: "ri_sc G T A (RIPNGuard d X)" unfolding eq
    by (rule ri_sc.SCAlgNGuard, rule equiv, rule ri_marked_target, rule m[unfolded eq], rule ri_marked_target, rule rel)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNGuard d P) B"
    by (rule exI[where x="RIPNGuard d X"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_alg_vg:
  assumes equiv: "ri_vcond_eq T c d"
  shows "ri_marked_sc_transfer k G T (RIPVGuard c P) (RIPVGuard d P)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPVGuard c P) A"
  obtain X where eq: "A = RIPVGuard c X" and xm: "ri_marked k G T P X"
    by (rule ri_marked_vg_inv[where c=c and P=P and R=A], rule m)
  note fin = ri_proc_wf_finite[OF ri_marked_source[OF m]]
  have dw: "ri_vcond_wf T d" using equiv unfolding ri_vcond_eq_def by (rule conjunct2[THEN conjunct1])
  have rel: "ri_marked k G T (RIPVGuard d P) (RIPVGuard d X)"
    by (rule ri_marked.MVG, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule dw, rule xm)
  have sc: "ri_sc G T A (RIPVGuard d X)" unfolding eq
    by (rule ri_sc.SCAlgVGuard, rule equiv, rule ri_marked_target, rule m[unfolded eq], rule ri_marked_target, rule rel)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPVGuard d P) B"
    by (rule exI[where x="RIPVGuard d X"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_par:
  assumes left: "ri_marked_sc_transfer k G T P P'" and right: "ri_marked_sc_transfer k G T Q Q'"
  shows "ri_marked_sc_transfer k G T (RIPPar P Q) (RIPPar P' Q')"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPPar P Q) A"
  obtain X Y where eq: "A = RIPPar X Y"
    and xm: "ri_marked k G T (P) X" and ym: "ri_marked k G T (Q) Y"
    by (rule ri_marked_par_inv[where P="P" and Q="Q" and R=A], rule m)
  obtain X' where xx: "ri_sc G T X X'" and xr: "ri_marked k G T P' X'"
    by (rule ri_marked_sc_transferE[where P=P and Q="P'"], rule left, rule xm)
  obtain Y' where yy: "ri_sc G T Y Y'" and yr: "ri_marked k G T Q' Y'"
    by (rule ri_marked_sc_transferE[where P=Q and Q="Q'"], rule right, rule ym)
  have rel: "ri_marked k G T (RIPPar P' Q') (RIPPar X' Y')" by (rule ri_marked.MPar, rule xr, rule yr)
  have sc: "ri_sc G T A (RIPPar X' Y')" unfolding eq by (rule ri_sc.SCPar, rule xx, rule yy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPPar P' Q') B"
    by (rule exI[where x="RIPPar X' Y'"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_rep:
  assumes tr: "ri_marked_sc_transfer k G T P Q"
  shows "ri_marked_sc_transfer k G T (RIPRep P) (RIPRep Q)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPRep P) A"
  obtain X where eq: "A = RIPRep X" and xm: "ri_marked k G T P X"
    by (rule ri_marked_rep_inv[where P=P and R=A], rule m)
  obtain Y where xy: "ri_sc G T X Y" and ym: "ri_marked k G T Q Y"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule xm)
  have rel: "ri_marked k G T (RIPRep Q) (RIPRep Y)" by (rule ri_marked.MRep, rule ym)
  have sc: "ri_sc G T A (RIPRep Y)" unfolding eq by (rule ri_sc.SCRep, rule xy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPRep Q) B"
    by (rule exI[where x="RIPRep Y"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_new:
  assumes tr: "ri_marked_sc_transfer k (G(a := Some K)) T P Q"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "a \<notin> dom G"
  shows "ri_marked_sc_transfer k G T (RIPNew a K P) (RIPNew a K Q)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNew a K P) A"
  obtain X where eq: "A = RIPNew a K X" and xm: "ri_marked k (G(a := Some K)) T P X"
    by (rule ri_marked_new_at[where a=a and K=K and P=P and R=A], rule m, rule fr)
  obtain Y where xy: "ri_sc (G(a := Some K)) T X Y" and ym: "ri_marked k (G(a := Some K)) T Q Y"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule xm)
  have rel: "ri_marked k G T (RIPNew a K Q) (RIPNew a K Y)" by (rule ri_marked.MNew, rule fg, rule ft, rule fr, rule ym)
  have sc: "ri_sc G T A (RIPNew a K Y)" unfolding eq by (rule ri_sc.SCNew, rule fg, rule ft, rule fr, rule xy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNew a K Q) B"
    by (rule exI[where x="RIPNew a K Y"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_nin:
  assumes tr: "ri_marked_sc_transfer k (G(n := Some K)) T P Q"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and ch: "G a = Some RINameKind" and fr: "n \<notin> dom G"
  shows "ri_marked_sc_transfer k G T (RIPNIn a n K P) (RIPNIn a n K Q)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNIn a n K P) A"
  obtain X where eq: "A = RIPNIn a n K X" and xm: "ri_marked k (G(n := Some K)) T P X"
    by (rule ri_marked_nin_at[where a=a and n=n and K=K and P=P and R=A], rule m, rule fr)
  obtain Y where xy: "ri_sc (G(n := Some K)) T X Y" and ym: "ri_marked k (G(n := Some K)) T Q Y"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule xm)
  have rel: "ri_marked k G T (RIPNIn a n K Q) (RIPNIn a n K Y)" by (rule ri_marked.MNIn, rule fg, rule ft, rule ch, rule fr, rule ym)
  have sc: "ri_sc G T A (RIPNIn a n K Y)" unfolding eq by (rule ri_sc.SCNIn, rule fg, rule ft, rule ch, rule fr, rule xy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNIn a n K Q) B"
    by (rule exI[where x="RIPNIn a n K Y"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_ng:
  assumes tr: "ri_marked_sc_transfer k G T P Q"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and cw: "ri_ncond_wf G c"
  shows "ri_marked_sc_transfer k G T (RIPNGuard c P) (RIPNGuard c Q)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNGuard c P) A"
  obtain X where eq: "A = RIPNGuard c X" and xm: "ri_marked k G T P X"
    by (rule ri_marked_ng_inv[where c=c and P=P and R=A], rule m)
  obtain Y where xy: "ri_sc G T X Y" and ym: "ri_marked k G T Q Y"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule xm)
  have rel: "ri_marked k G T (RIPNGuard c Q) (RIPNGuard c Y)" by (rule ri_marked.MNG, rule fg, rule ft, rule cw, rule ym)
  have sc: "ri_sc G T A (RIPNGuard c Y)" unfolding eq by (rule ri_sc.SCNGuard, rule fg, rule ft, rule cw, rule xy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNGuard c Q) B"
    by (rule exI[where x="RIPNGuard c Y"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_vg:
  assumes tr: "ri_marked_sc_transfer k G T P Q"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and cw: "ri_vcond_wf T c"
  shows "ri_marked_sc_transfer k G T (RIPVGuard c P) (RIPVGuard c Q)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPVGuard c P) A"
  obtain X where eq: "A = RIPVGuard c X" and xm: "ri_marked k G T P X"
    by (rule ri_marked_vg_inv[where c=c and P=P and R=A], rule m)
  obtain Y where xy: "ri_sc G T X Y" and ym: "ri_marked k G T Q Y"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule xm)
  have rel: "ri_marked k G T (RIPVGuard c Q) (RIPVGuard c Y)" by (rule ri_marked.MVG, rule fg, rule ft, rule cw, rule ym)
  have sc: "ri_sc G T A (RIPVGuard c Y)" unfolding eq by (rule ri_sc.SCVGuard, rule fg, rule ft, rule cw, rule xy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPVGuard c Q) B"
    by (rule exI[where x="RIPVGuard c Y"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_vin:
  assumes tr: "ri_marked_sc_transfer k G (T(x := Some D)) P Q"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
  shows "ri_marked_sc_transfer k G T (RIPVIn e x P) (RIPVIn e x Q)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPVIn e x P) A"
  obtain f X where eq: "A = RIPVIn f x X" and df: "ri_input_dim G f D" and iso: "ri_input_iso k e k f"
    and xm: "ri_marked k G (T(x := Some D)) P X"
    by (rule ri_marked_vin_at[where e=e and x=x and D=D and P=P and R=A], rule m, rule fr, rule dim)
  obtain Y where xy: "ri_sc G (T(x := Some D)) X Y" and ym: "ri_marked k G (T(x := Some D)) Q Y"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule xm)
  have rel: "ri_marked k G T (RIPVIn e x Q) (RIPVIn f x Y)"
    by (rule ri_marked.MVIn, rule fg, rule ft, rule dim, rule df, rule fr, rule iso, rule ym)
  have sc: "ri_sc G T A (RIPVIn f x Y)" unfolding eq by (rule ri_sc.SCVIn, rule fg, rule ft, rule df, rule fr, rule xy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPVIn e x Q) B"
    by (rule exI[where x="RIPVIn f x Y"], rule conjI, rule sc, rule rel)
qed

text \<open>Full original-SC relational transport, both orientations.
SCTrans explicitly composes the two squares at the intermediate alpha class.\<close>
lemma ri_marked_sc_transfer_both:
  assumes sc: "ri_sc G T P Q"
  shows "ri_marked_sc_transfer k G T P Q \<and> ri_marked_sc_transfer k G T Q P"
  using sc
proof (induction rule: ri_sc.induct)
  case SCRef
  show ?case by (rule conjI, rule ri_marked_sc_transfer_refl, rule ri_marked_sc_transfer_refl)
next
  case SCSym
  show ?case by (rule conjI, rule SCSym.IH[THEN conjunct2], rule SCSym.IH[THEN conjunct1])
next
  case SCTrans
  show ?case by (rule conjI,
      rule ri_marked_sc_transfer_trans, rule SCTrans.IH(1)[THEN conjunct1], rule SCTrans.IH(2)[THEN conjunct1],
      rule ri_marked_sc_transfer_trans, rule SCTrans.IH(2)[THEN conjunct2], rule SCTrans.IH(1)[THEN conjunct2])
next
  case SCParUnit
  show ?case by (rule conjI,
      rule ri_marked_transfer_par_unit,
      rule ri_marked_transfer_par_unit_back)
next
  case SCParComm
  show ?case by (rule conjI,
      rule ri_marked_transfer_par_comm,
      rule ri_marked_transfer_par_comm)
next
  case SCParAssoc
  show ?case by (rule conjI,
      rule ri_marked_transfer_par_assoc,
      rule ri_marked_transfer_par_assoc_back)
next
  case SCNewUnit
  show ?case by (rule conjI,
      rule ri_marked_transfer_new_unit, rule SCNewUnit.hyps(1),
      rule ri_marked_transfer_new_unit_back, rule SCNewUnit.hyps(1))
next
  case SCNewComm
  show ?case by (rule conjI,
      rule ri_marked_transfer_new_comm, rule SCNewComm.hyps(1), rule SCNewComm.hyps(2), rule SCNewComm.hyps(3),
      rule ri_marked_transfer_new_comm, rule SCNewComm.hyps(2), rule SCNewComm.hyps(1), rule not_sym, rule SCNewComm.hyps(3))
next
  case SCExtr
  show ?case by (rule conjI,
      rule ri_marked_transfer_extr, rule SCExtr.hyps(1), rule SCExtr.hyps(2),
      rule ri_marked_transfer_extr_back, rule SCExtr.hyps(1))
next
  case SCAlgOut
  show ?case by (rule conjI,
      rule ri_marked_transfer_alg_out, rule ri_sc.SCAlgOut, rule SCAlgOut.hyps(1), rule SCAlgOut.hyps(2), rule SCAlgOut.hyps(3), rule SCAlgOut.hyps(4),
      rule ri_marked_transfer_alg_out, rule ri_sc.SCSym, rule ri_sc.SCAlgOut, rule SCAlgOut.hyps(1), rule SCAlgOut.hyps(2), rule SCAlgOut.hyps(3), rule SCAlgOut.hyps(4))
next
  case SCAlgNGuard
  show ?case by (rule conjI,
      rule ri_marked_transfer_alg_ng, rule SCAlgNGuard.hyps(1),
      rule ri_marked_transfer_alg_ng, rule ri_ncond_eq_sym, rule SCAlgNGuard.hyps(1))
next
  case SCAlgVGuard
  show ?case by (rule conjI,
      rule ri_marked_transfer_alg_vg, rule SCAlgVGuard.hyps(1),
      rule ri_marked_transfer_alg_vg, rule ri_vcond_eq_sym, rule SCAlgVGuard.hyps(1))
next
  case SCPar
  show ?case by (rule conjI,
      rule ri_marked_transfer_par, rule SCPar.IH(1)[THEN conjunct1], rule SCPar.IH(2)[THEN conjunct1],
      rule ri_marked_transfer_par, rule SCPar.IH(1)[THEN conjunct2], rule SCPar.IH(2)[THEN conjunct2])
next
  case SCRep
  show ?case by (rule conjI,
      rule ri_marked_transfer_rep, rule SCRep.IH[THEN conjunct1],
      rule ri_marked_transfer_rep, rule SCRep.IH[THEN conjunct2])
next
  case SCNew
  show ?case by (rule conjI,
      rule ri_marked_transfer_new, rule SCNew.IH[THEN conjunct1], rule SCNew.hyps(1), rule SCNew.hyps(2), rule SCNew.hyps(3),
      rule ri_marked_transfer_new, rule SCNew.IH[THEN conjunct2], rule SCNew.hyps(1), rule SCNew.hyps(2), rule SCNew.hyps(3))
next
  case SCNIn
  show ?case by (rule conjI,
      rule ri_marked_transfer_nin, rule SCNIn.IH[THEN conjunct1], rule SCNIn.hyps(1), rule SCNIn.hyps(2), rule SCNIn.hyps(3), rule SCNIn.hyps(4),
      rule ri_marked_transfer_nin, rule SCNIn.IH[THEN conjunct2], rule SCNIn.hyps(1), rule SCNIn.hyps(2), rule SCNIn.hyps(3), rule SCNIn.hyps(4))
next
  case SCVIn
  show ?case by (rule conjI,
      rule ri_marked_transfer_vin, rule SCVIn.IH[THEN conjunct1], rule SCVIn.hyps(1), rule SCVIn.hyps(2), rule SCVIn.hyps(3), rule SCVIn.hyps(4),
      rule ri_marked_transfer_vin, rule SCVIn.IH[THEN conjunct2], rule SCVIn.hyps(1), rule SCVIn.hyps(2), rule SCVIn.hyps(3), rule SCVIn.hyps(4))
next
  case SCNGuard
  show ?case by (rule conjI,
      rule ri_marked_transfer_ng, rule SCNGuard.IH[THEN conjunct1], rule SCNGuard.hyps(1), rule SCNGuard.hyps(2), rule SCNGuard.hyps(3),
      rule ri_marked_transfer_ng, rule SCNGuard.IH[THEN conjunct2], rule SCNGuard.hyps(1), rule SCNGuard.hyps(2), rule SCNGuard.hyps(3))
next
  case SCVGuard
  show ?case by (rule conjI,
      rule ri_marked_transfer_vg, rule SCVGuard.IH[THEN conjunct1], rule SCVGuard.hyps(1), rule SCVGuard.hyps(2), rule SCVGuard.hyps(3),
      rule ri_marked_transfer_vg, rule SCVGuard.IH[THEN conjunct2], rule SCVGuard.hyps(1), rule SCVGuard.hyps(2), rule SCVGuard.hyps(3))
qed

lemma ri_marked_sc_square:
  assumes sc: "ri_sc G T P Q" and m: "ri_marked k G T P A"
  obtains B where "ri_sc G T A B" "ri_marked k G T Q B"
proof -
  have tr: "ri_marked_sc_transfer k G T P Q"
    by (rule ri_marked_sc_transfer_both[THEN conjunct1], rule sc)
  obtain B where ab: "ri_sc G T A B" and mb: "ri_marked k G T Q B"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule m)
  show thesis by (rule that, rule ab, rule mb)
qed

end
