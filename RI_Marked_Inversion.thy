theory RI_Marked_Inversion
  imports RI_Marked_Strengthening
begin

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

end
