theory RI_Substitution_Functionality
  imports RI_Substitution_Inversion
begin

text \<open>Functionality is proved by induction on the first actual graph
  derivation. In binder cases the second derivation is inverted, its two
  binders independently refreshed to the first derivation's binders, and
  the resulting recursive judgement used as the induction-hypothesis
  challenge. No structural congruence or polynomial quotient is used in
  the conclusion: it is HOL equality of nominal process classes.\<close>

lemma ri_proc_subst_unique:
  assumes first: "ri_proc_subst G T H U g s P Q"
      and second: "ri_proc_subst G T H U g s P R"
  shows "Q = R"
  using first second
proof (induction arbitrary: R rule: ri_proc_subst.induct)
  case PSZero
  have "R = RIPZero" by (rule ri_subst_zero_inv[OF PSZero.prems])
  then show ?case by (rule sym)
next
  case (PSPar G T H U g s P P' Q Q')
  obtain A B where shape: "R = RIPPar A B"
    and a: "ri_proc_subst G T H U g s P A" and b: "ri_proc_subst G T H U g s Q B"
    using PSPar.prems by (elim ri_subst_par_inv)
  have ea: "P' = A" by (rule PSPar.IH(1)[OF a])
  have eb: "Q' = B" by (rule PSPar.IH(2)[OF b])
  show ?case by (simp only: shape ea eb)
next
  case (PSRep G T H U g s P P')
  obtain A where shape: "R = RIPRep A" and a: "ri_proc_subst G T H U g s P A"
    using PSRep.prems by (elim ri_subst_rep_inv)
  have ea: "P' = A" by (rule PSRep.IH[OF a])
  show ?case by (simp only: shape ea)
next
  case (PSNew G T H U g s a b K P P')
  obtain a2 b2 K2 A B where same: "RIPNew a K P = RIPNew a2 K2 A"
    and shape: "R = RIPNew b2 K2 B" and src: "a2 \<notin> dom G" and dst: "b2 \<notin> dom H"
    and r2: "ri_proc_subst (G(a2 := Some K2)) T (H(b2 := Some K2)) U (g(a2 := b2)) s A B"
    using PSNew.prems by (elim ri_subst_new_raw)
  let ?B = "(atom b2 \<rightleftharpoons> atom b) \<bullet> B"
  have aligned: "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P ?B"
    by (rule ri_subst_new_align(1)[OF PSNew.hyps(1,2) src PSNew.hyps(3) dst same r2])
  have eq: "RIPNew b2 K2 B = RIPNew b K ?B"
    by (rule ri_subst_new_align(2)[OF PSNew.hyps(1,2) src PSNew.hyps(3) dst same r2])
  have rec: "P' = ?B" by (rule PSNew.IH[OF aligned])
  show ?case by (simp only: shape eq rec)
next
  case (PSNIn G T H U g s a n m K P P')
  obtain a2 n2 m2 K2 A B where same: "RIPNIn a n K P = RIPNIn a2 n2 K2 A"
    and shape: "R = RIPNIn (g a2) m2 K2 B" and src: "n2 \<notin> dom G" and dst: "m2 \<notin> dom H"
    and r2: "ri_proc_subst (G(n2 := Some K2)) T (H(m2 := Some K2)) U (g(n2 := m2)) s A B"
    using PSNIn.prems by (elim ri_subst_nin_raw)
  let ?B = "(atom m2 \<rightleftharpoons> atom m) \<bullet> B"
  have aligned: "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P ?B"
    by (rule ri_subst_nin_align(1)[OF PSNIn.hyps(1,3) src PSNIn.hyps(4) dst same r2])
  have eq: "RIPNIn (g a2) m2 K2 B = RIPNIn (g a) m K ?B"
    by (rule ri_subst_nin_align(2)[OF PSNIn.hyps(1,3) src PSNIn.hyps(4) dst same r2])
  have rec: "P' = ?B" by (rule PSNIn.IH[OF aligned])
  show ?case by (simp only: shape eq rec)
next
  case PSNOut
  show ?case by (rule sym, rule ri_subst_nout_inv[OF PSNOut.prems])
next
  case (PSVIn G T H U g s e D x y P P')
  obtain e2 x2 y2 D2 A B where same: "RIPVIn e x P = RIPVIn e2 x2 A"
    and shape: "R = RIPVIn (ri_rename g e2) y2 B" and dim: "ri_input_dim G e2 D2"
    and src: "x2 \<notin> dom T" and dst: "y2 \<notin> dom U"
    and r2: "ri_proc_subst G (T(x2 := Some D2)) H (U(y2 := Some D2)) g (s(x2 := RI_X y2)) A B"
    using PSVIn.prems by (elim ri_subst_vin_raw)
  let ?B = "(atom y2 \<rightleftharpoons> atom y) \<bullet> B"
  have aligned: "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P ?B"
    by (rule ri_subst_vin_align(1)[OF PSVIn.hyps(1,3) src PSVIn.hyps(4) dst PSVIn.hyps(2) dim same r2])
  have eq: "RIPVIn (ri_rename g e2) y2 B = RIPVIn (ri_rename g e) y ?B"
    by (rule ri_subst_vin_align(2)[OF PSVIn.hyps(1,3) src PSVIn.hyps(4) dst PSVIn.hyps(2) dim same r2])
  have rec: "P' = ?B" by (rule PSVIn.IH[OF aligned])
  show ?case by (simp only: shape eq rec)
next
  case PSVOut
  show ?case by (rule sym, rule ri_subst_vout_inv[OF PSVOut.prems])
next
  case (PSNGuard G T H U g s c P P')
  obtain A where shape: "R = RIPNGuard (ri_ncond_rename g c) A" and r2: "ri_proc_subst G T H U g s P A"
    using PSNGuard.prems by (elim ri_subst_ng_inv)
  have eq: "P' = A" by (rule PSNGuard.IH[OF r2])
  show ?case by (simp only: shape eq)
next
  case (PSVGuard G T H U g s c P P')
  obtain A where shape: "R = RIPVGuard (ri_vcond_subst s c) A" and r2: "ri_proc_subst G T H U g s P A"
    using PSVGuard.prems by (elim ri_subst_vg_inv)
  have eq: "P' = A" by (rule PSVGuard.IH[OF r2])
  show ?case by (simp only: shape eq)
qed

lemma ri_proc_subst_ex1:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "\<exists>!Q. ri_proc_subst G T H U g s P Q"
proof -
  obtain Q where r: "ri_proc_subst G T H U g s P Q"
    using ri_proc_subst_total[OF wf pair] by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Q])
    show "ri_proc_subst G T H U g s P Q" by (rule r)
  next
    fix R assume r': "ri_proc_subst G T H U g s P R"
    show "R = Q" by (rule ri_proc_subst_unique[OF r' r])
  qed
qed

text \<open>Comparison with different total-map representatives is now
  a consequence of agreement plus functionality. This does not yet assert
  independence under extending the *contexts*, or a composition law.\<close>
lemma ri_proc_subst_unique_agree:
  assumes first: "ri_proc_subst G T H U g s P Q"
    and second: "ri_proc_subst G T H U h t P R"
    and ag: "ri_maps_agree G T g s h t"
  shows "Q = R"
proof -
  have first': "ri_proc_subst G T H U h t P Q" by (rule ri_proc_subst_agree[OF first ag])
  show ?thesis by (rule ri_proc_subst_unique[OF first' second])
qed

end
