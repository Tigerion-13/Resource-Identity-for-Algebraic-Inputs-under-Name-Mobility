theory RI_Substitution_Composition
  imports RI_Substitution_Composition_Maps
begin

text \<open>Composition on actual derivations. In each binder case the
second derivation is inverted and aligned to the first derivation's
intermediate binder; its final binder is retained. The recursive
composition is then transported by declared-domain agreement.\<close>

lemma ri_proc_subst_comp:
  assumes r: "ri_proc_subst G T H U g s P Q"
      and r': "ri_proc_subst H U J W h t Q R"
  shows "ri_proc_subst G T J W (h \<circ> g) (ri_vmap_comp t s) P R"
  using r r'
proof (induction arbitrary: J W h t R rule: ri_proc_subst.induct)
  case PSZero
  have shape: "R = RIPZero" by (rule ri_subst_zero_inv[OF PSZero.prems])
  show ?case unfolding shape
    by (rule ri_proc_subst.PSZero, rule ri_subst_pair_comp,
        rule PSZero.hyps, rule ri_proc_subst_pair[OF PSZero.prems])
next
  case (PSPar G T H U g s P P' Q Q')
  obtain A B where shape: "R = RIPPar A B"
    and a: "ri_proc_subst H U J W h t P' A"
    and b: "ri_proc_subst H U J W h t Q' B"
    using PSPar.prems by (elim ri_subst_par_inv)
  show ?case unfolding shape
    by (rule ri_proc_subst.PSPar, rule ri_subst_pair_comp,
        rule PSPar.hyps(1), rule ri_proc_subst_pair[OF PSPar.prems],
        rule PSPar.IH(1), rule a, rule PSPar.IH(2), rule b)
next
  case (PSRep G T H U g s P P')
  obtain A where shape: "R = RIPRep A" and a: "ri_proc_subst H U J W h t P' A"
    using PSRep.prems by (elim ri_subst_rep_inv)
  show ?case unfolding shape
    by (rule ri_proc_subst.PSRep, rule ri_subst_pair_comp,
        rule PSRep.hyps(1), rule ri_proc_subst_pair[OF PSRep.prems], rule PSRep.IH, rule a)
next
  case (PSNew G T H U g s a b K P P')
  have pair2: "ri_subst_pair H U J W h t" by (rule ri_proc_subst_pair[OF PSNew.prems])
  obtain b2 c K2 A B where same: "RIPNew b K P' = RIPNew b2 K2 A"
    and shape: "R = RIPNew c K2 B" and src: "b2 \<notin> dom H" and dst: "c \<notin> dom J"
    and body: "ri_proc_subst (H(b2 := Some K2)) U (J(c := Some K2)) W (h(b2 := c)) t A B"
    using PSNew.prems by (elim ri_subst_new_raw)
  have aligned0: "ri_proc_subst (H(b := Some K)) U (J(c := Some K)) W (h(b := c)) t P'
      ((atom c \<rightleftharpoons> atom c) \<bullet> B)"
    by (rule ri_subst_new_align(1)[OF pair2 PSNew.hyps(3) src dst dst same body])
  have aligned: "ri_proc_subst (H(b := Some K)) U (J(c := Some K)) W (h(b := c)) t P' B"
    by (rule aligned0[unfolded swap_self permute_zero])
  have shape0: "RIPNew c K2 B = RIPNew c K ((atom c \<rightleftharpoons> atom c) \<bullet> B)"
    by (rule ri_subst_new_align(2)[OF pair2 PSNew.hyps(3) src dst dst same body])
  have shape0': "RIPNew c K2 B = RIPNew c K B"
    by (rule shape0[unfolded swap_self permute_zero])
  have shape1: "R = RIPNew c K B" by (rule trans[OF shape shape0'])
  have rec: "ri_proc_subst (G(a := Some K)) T (J(c := Some K)) W
      ((h(b := c)) \<circ> (g(a := b))) (ri_vmap_comp t s) P B"
    by (rule PSNew.IH, rule aligned)
  have ag: "ri_maps_agree (G(a := Some K)) T
      ((h(b := c)) \<circ> (g(a := b))) (ri_vmap_comp t s)
      ((h \<circ> g)(a := c)) (ri_vmap_comp t s)"
    by (rule ri_name_comp_lift_agree[OF PSNew.hyps(1,3)])
  have rec': "ri_proc_subst (G(a := Some K)) T (J(c := Some K)) W
      ((h \<circ> g)(a := c)) (ri_vmap_comp t s) P B"
    by (rule ri_proc_subst_agree[OF rec ag])
  show ?case unfolding shape1
    by (rule ri_proc_subst.PSNew, rule ri_subst_pair_comp[OF PSNew.hyps(1) pair2],
        rule PSNew.hyps(2), rule dst, rule rec')
next
  case (PSNIn G T H U g s a n m K P P')
  have pair2: "ri_subst_pair H U J W h t" by (rule ri_proc_subst_pair[OF PSNIn.prems])
  obtain a2 m2 c K2 A B where same: "RIPNIn (g a) m K P' = RIPNIn a2 m2 K2 A"
    and shape: "R = RIPNIn (h a2) c K2 B" and src: "m2 \<notin> dom H" and dst: "c \<notin> dom J"
    and body: "ri_proc_subst (H(m2 := Some K2)) U (J(c := Some K2)) W (h(m2 := c)) t A B"
    using PSNIn.prems by (elim ri_subst_nin_raw)
  have aligned0: "ri_proc_subst (H(m := Some K)) U (J(c := Some K)) W (h(m := c)) t P'
      ((atom c \<rightleftharpoons> atom c) \<bullet> B)"
    by (rule ri_subst_nin_align(1)[OF pair2 PSNIn.hyps(4) src dst dst same body])
  have aligned: "ri_proc_subst (H(m := Some K)) U (J(c := Some K)) W (h(m := c)) t P' B"
    by (rule aligned0[unfolded swap_self permute_zero])
  have shape0: "RIPNIn (h a2) c K2 B = RIPNIn (h (g a)) c K ((atom c \<rightleftharpoons> atom c) \<bullet> B)"
    by (rule ri_subst_nin_align(2)[OF pair2 PSNIn.hyps(4) src dst dst same body])
  have shape0': "RIPNIn (h a2) c K2 B = RIPNIn (h (g a)) c K B"
    by (rule shape0[unfolded swap_self permute_zero])
  have shape1: "R = RIPNIn ((h \<circ> g) a) c K B" unfolding comp_apply
    by (rule trans[OF shape shape0'])
  have rec: "ri_proc_subst (G(n := Some K)) T (J(c := Some K)) W
      ((h(m := c)) \<circ> (g(n := m))) (ri_vmap_comp t s) P B"
    by (rule PSNIn.IH, rule aligned)
  have ag: "ri_maps_agree (G(n := Some K)) T
      ((h(m := c)) \<circ> (g(n := m))) (ri_vmap_comp t s)
      ((h \<circ> g)(n := c)) (ri_vmap_comp t s)"
    by (rule ri_name_comp_lift_agree[OF PSNIn.hyps(1,4)])
  have rec': "ri_proc_subst (G(n := Some K)) T (J(c := Some K)) W
      ((h \<circ> g)(n := c)) (ri_vmap_comp t s) P B"
    by (rule ri_proc_subst_agree[OF rec ag])
  show ?case unfolding shape1
    by (rule ri_proc_subst.PSNIn, rule ri_subst_pair_comp[OF PSNIn.hyps(1) pair2],
        rule PSNIn.hyps(2), rule PSNIn.hyps(3), rule dst, rule rec')
next
  case (PSNOut G T H U g s a n K)
  have shape: "R = RIPNOut (h (g a)) (h (g n))" by (rule ri_subst_nout_inv[OF PSNOut.prems])
  have r0: "ri_proc_subst G T J W (h \<circ> g) (ri_vmap_comp t s) (RIPNOut a n)
      (RIPNOut ((h \<circ> g) a) ((h \<circ> g) n))"
    by (rule ri_proc_subst.PSNOut, rule ri_subst_pair_comp,
        rule PSNOut.hyps(1), rule ri_proc_subst_pair[OF PSNOut.prems],
        rule PSNOut.hyps(2), rule PSNOut.hyps(3))
  have shape1: "R = RIPNOut ((h \<circ> g) a) ((h \<circ> g) n)"
    by (simp only: shape comp_apply)
  show ?case using r0 by (simp only: shape1)
next
  case (PSVIn G T H U g s e D x y P P')
  have pair2: "ri_subst_pair H U J W h t" by (rule ri_proc_subst_pair[OF PSVIn.prems])
  have dim: "ri_input_dim H (ri_rename g e) D"
    by (rule ri_input_dim_rename, rule PSVIn.hyps(2), rule ri_subst_pair_name[OF PSVIn.hyps(1)])
  obtain e2 y2 z D2 A B where same: "RIPVIn (ri_rename g e) y P' = RIPVIn e2 y2 A"
    and shape: "R = RIPVIn (ri_rename h e2) z B" and dim2: "ri_input_dim H e2 D2"
    and src: "y2 \<notin> dom U" and dst: "z \<notin> dom W"
    and body: "ri_proc_subst H (U(y2 := Some D2)) J (W(z := Some D2)) h (t(y2 := RI_X z)) A B"
    using PSVIn.prems by (elim ri_subst_vin_raw)
  have aligned0: "ri_proc_subst H (U(y := Some D)) J (W(z := Some D)) h (t(y := RI_X z)) P'
      ((atom z \<rightleftharpoons> atom z) \<bullet> B)"
    by (rule ri_subst_vin_align(1)[OF pair2 PSVIn.hyps(4) src dst dst dim dim2 same body])
  have aligned: "ri_proc_subst H (U(y := Some D)) J (W(z := Some D)) h (t(y := RI_X z)) P' B"
    by (rule aligned0[unfolded swap_self permute_zero])
  have shape0: "RIPVIn (ri_rename h e2) z B = RIPVIn (ri_rename h (ri_rename g e)) z
      ((atom z \<rightleftharpoons> atom z) \<bullet> B)"
    by (rule ri_subst_vin_align(2)[OF pair2 PSVIn.hyps(4) src dst dst dim dim2 same body])
  have shape1: "R = RIPVIn (ri_rename (h \<circ> g) e) z B"
  proof -
    have shape0': "RIPVIn (ri_rename h e2) z B = RIPVIn (ri_rename h (ri_rename g e)) z B"
      by (rule shape0[unfolded swap_self permute_zero])
    have eq: "R = RIPVIn (ri_rename h (ri_rename g e)) z B" by (rule trans[OF shape shape0'])
    show ?thesis unfolding ri_rename_comp by (rule eq)
  qed
  have rec: "ri_proc_subst G (T(x := Some D)) J (W(z := Some D)) (h \<circ> g)
      (ri_vmap_comp (t(y := RI_X z)) (s(x := RI_X y))) P B"
    by (rule PSVIn.IH, rule aligned)
  have ag: "ri_maps_agree G (T(x := Some D)) (h \<circ> g)
      (ri_vmap_comp (t(y := RI_X z)) (s(x := RI_X y)))
      (h \<circ> g) ((ri_vmap_comp t s)(x := RI_X z))"
    by (rule ri_value_comp_lift_agree[OF PSVIn.hyps(1,4)])
  have rec': "ri_proc_subst G (T(x := Some D)) J (W(z := Some D)) (h \<circ> g)
      ((ri_vmap_comp t s)(x := RI_X z)) P B"
    by (rule ri_proc_subst_agree[OF rec ag])
  show ?case unfolding shape1
    by (rule ri_proc_subst.PSVIn, rule ri_subst_pair_comp[OF PSVIn.hyps(1) pair2],
        rule PSVIn.hyps(2), rule PSVIn.hyps(3), rule dst, rule rec')
next
  case (PSVOut G T H U g s a D v)
  have shape: "R = RIPVOut (h (g a)) (ri_subst_expr t id (ri_subst_expr s id v))"
    by (rule ri_subst_vout_inv[OF PSVOut.prems])
  have r0: "ri_proc_subst G T J W (h \<circ> g) (ri_vmap_comp t s) (RIPVOut a v)
      (RIPVOut ((h \<circ> g) a) (ri_subst_expr (ri_vmap_comp t s) id v))"
    by (rule ri_proc_subst.PSVOut, rule ri_subst_pair_comp,
        rule PSVOut.hyps(1), rule ri_proc_subst_pair[OF PSVOut.prems],
        rule PSVOut.hyps(2), rule PSVOut.hyps(3))
  have shape1: "R = RIPVOut ((h \<circ> g) a) (ri_subst_expr (ri_vmap_comp t s) id v)"
    by (simp only: shape comp_apply ri_subst_expr_comp_value)
  show ?case using r0 by (simp only: shape1)
next
  case (PSNGuard G T H U g s c P P')
  obtain A where shape: "R = RIPNGuard (ri_ncond_rename h (ri_ncond_rename g c)) A"
    and body: "ri_proc_subst H U J W h t P' A" using PSNGuard.prems by (elim ri_subst_ng_inv)
  show ?case unfolding shape ri_ncond_rename_comp
    by (rule ri_proc_subst.PSNGuard, rule ri_subst_pair_comp,
        rule PSNGuard.hyps(1), rule ri_proc_subst_pair[OF PSNGuard.prems],
        rule PSNGuard.hyps(2), rule PSNGuard.IH, rule body)
next
  case (PSVGuard G T H U g s c P P')
  obtain A where shape: "R = RIPVGuard (ri_vcond_subst t (ri_vcond_subst s c)) A"
    and body: "ri_proc_subst H U J W h t P' A" using PSVGuard.prems by (elim ri_subst_vg_inv)
  show ?case unfolding shape ri_vcond_subst_comp
    by (rule ri_proc_subst.PSVGuard, rule ri_subst_pair_comp,
        rule PSVGuard.hyps(1), rule ri_proc_subst_pair[OF PSVGuard.prems],
        rule PSVGuard.hyps(2), rule PSVGuard.IH, rule body)
qed

end
