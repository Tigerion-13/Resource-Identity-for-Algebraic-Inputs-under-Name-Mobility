theory RI_Substitution_Inversion
  imports RI_Substitution_Alignment
begin

text \<open>Invert an actual substitution derivation. For the three binder
  forms preserve the original alpha equality, rather than silently
  identifying the source binders. The subsequent alignment lemmas are
  responsible for turning it into a recursive judgement at chosen binders.\<close>

lemma ri_subst_zero_inv:
  "ri_proc_subst G T H U g s RIPZero R \<Longrightarrow> R = RIPZero"
  by (erule ri_proc_subst.cases) simp_all

lemma ri_subst_par_inv:
  assumes r: "ri_proc_subst G T H U g s (RIPPar P Q) R"
  obtains A B where "R = RIPPar A B"
    "ri_proc_subst G T H U g s P A" "ri_proc_subst G T H U g s Q B"
  using r by (cases rule: ri_proc_subst.cases) (auto intro: that)

lemma ri_subst_rep_inv:
  assumes r: "ri_proc_subst G T H U g s (RIPRep P) R"
  obtains A where "R = RIPRep A" "ri_proc_subst G T H U g s P A"
  using r by (cases rule: ri_proc_subst.cases) (auto intro: that)

lemma ri_subst_new_witness:
  assumes r: "ri_proc_subst G T H U g s S R"
  shows "(\<exists>a K P. S = RIPNew a K P) \<longrightarrow>
    (\<exists>a b K A B. S = RIPNew a K A \<and>
      R = RIPNew b K B \<and>
      a \<notin> dom G \<and>
      b \<notin> dom H \<and>
      ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s A B)"
  using r
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case by simp
next
  case PSPar
  show ?case by simp
next
  case PSRep
  show ?case by simp
next
  case (PSNew G T H U g s a b K P P')
  show ?case
    by (rule impI,
        rule exI[where x = a],
        rule exI[where x = b],
        rule exI[where x = K],
        rule exI[where x = P],
        rule exI[where x = P'],
        rule conjI,
        rule refl,
        rule conjI,
        rule refl,
        rule conjI,
        rule PSNew.hyps(2),
        rule conjI,
        rule PSNew.hyps(3),
        rule PSNew.hyps(4))
next
  case PSNIn
  show ?case by simp
next
  case PSNOut
  show ?case by simp
next
  case PSVIn
  show ?case by simp
next
  case PSVOut
  show ?case by simp
next
  case PSNGuard
  show ?case by simp
next
  case PSVGuard
  show ?case by simp
qed

lemma ri_subst_new_raw:
  assumes r: "ri_proc_subst G T H U g s (RIPNew a K P) R"
  obtains a' b' K' A B where "RIPNew a K P = RIPNew a' K' A"
    "R = RIPNew b' K' B" "a' \<notin> dom G" "b' \<notin> dom H"
    "ri_proc_subst (G(a' := Some K')) T (H(b' := Some K')) U (g(a' := b')) s A B"
proof -
  have shape: "\<exists>a0 K0 P0. RIPNew a K P = RIPNew a0 K0 P0"
    by (rule exI[where x = a], rule exI[where x = K], rule exI[where x = P], rule refl)
  have witnesses: "\<exists>a2 b2 K2 A2 B2. RIPNew a K P = RIPNew a2 K2 A2 \<and>
      R = RIPNew b2 K2 B2 \<and>
      a2 \<notin> dom G \<and>
      b2 \<notin> dom H \<and>
      ri_proc_subst (G(a2 := Some K2)) T (H(b2 := Some K2)) U (g(a2 := b2)) s A2 B2"
    by (rule mp, rule ri_subst_new_witness, rule r, rule shape)
  from witnesses show thesis
    by (elim exE conjE) (rule that; assumption)
qed

lemma ri_subst_nin_witness:
  assumes r: "ri_proc_subst G T H U g s S R"
  shows "(\<exists>a n K P. S = RIPNIn a n K P) \<longrightarrow>
    (\<exists>a n m K A B. S = RIPNIn a n K A \<and>
      R = RIPNIn (g a) m K B \<and>
      n \<notin> dom G \<and>
      m \<notin> dom H \<and>
      ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s A B)"
  using r
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case by simp
next
  case PSPar
  show ?case by simp
next
  case PSRep
  show ?case by simp
next
  case PSNew
  show ?case by simp
next
  case (PSNIn G T H U g s a n m K P P')
  show ?case
    by (rule impI,
        rule exI[where x = a],
        rule exI[where x = n],
        rule exI[where x = m],
        rule exI[where x = K],
        rule exI[where x = P],
        rule exI[where x = P'],
        rule conjI,
        rule refl,
        rule conjI,
        rule refl,
        rule conjI,
        rule PSNIn.hyps(3),
        rule conjI,
        rule PSNIn.hyps(4),
        rule PSNIn.hyps(5))
next
  case PSNOut
  show ?case by simp
next
  case PSVIn
  show ?case by simp
next
  case PSVOut
  show ?case by simp
next
  case PSNGuard
  show ?case by simp
next
  case PSVGuard
  show ?case by simp
qed

lemma ri_subst_nin_raw:
  assumes r: "ri_proc_subst G T H U g s (RIPNIn a n K P) R"
  obtains a' n' m' K' A B where "RIPNIn a n K P = RIPNIn a' n' K' A"
    "R = RIPNIn (g a') m' K' B" "n' \<notin> dom G" "m' \<notin> dom H"
    "ri_proc_subst (G(n' := Some K')) T (H(m' := Some K')) U (g(n' := m')) s A B"
proof -
  have shape: "\<exists>a0 n0 K0 P0. RIPNIn a n K P = RIPNIn a0 n0 K0 P0"
    by (rule exI[where x = a], rule exI[where x = n], rule exI[where x = K], rule exI[where x = P], rule refl)
  have witnesses: "\<exists>a2 n2 m2 K2 A2 B2. RIPNIn a n K P = RIPNIn a2 n2 K2 A2 \<and>
      R = RIPNIn (g a2) m2 K2 B2 \<and>
      n2 \<notin> dom G \<and>
      m2 \<notin> dom H \<and>
      ri_proc_subst (G(n2 := Some K2)) T (H(m2 := Some K2)) U (g(n2 := m2)) s A2 B2"
    by (rule mp, rule ri_subst_nin_witness, rule r, rule shape)
  from witnesses show thesis
    by (elim exE conjE) (rule that; assumption)
qed

lemma ri_subst_nout_inv:
  "ri_proc_subst G T H U g s (RIPNOut a n) R \<Longrightarrow> R = RIPNOut (g a) (g n)"
  by (erule ri_proc_subst.cases) simp_all

lemma ri_subst_vin_witness:
  assumes r: "ri_proc_subst G T H U g s S R"
  shows "(\<exists>e x P. S = RIPVIn e x P) \<longrightarrow>
    (\<exists>e x y D A B. S = RIPVIn e x A \<and>
      R = RIPVIn (ri_rename g e) y B \<and>
      ri_input_dim G e D \<and>
      x \<notin> dom T \<and>
      y \<notin> dom U \<and>
      ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) A B)"
  using r
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case by simp
next
  case PSPar
  show ?case by simp
next
  case PSRep
  show ?case by simp
next
  case PSNew
  show ?case by simp
next
  case PSNIn
  show ?case by simp
next
  case PSNOut
  show ?case by simp
next
  case (PSVIn G T H U g s e D x y P P')
  show ?case
    by (rule impI,
        rule exI[where x = e],
        rule exI[where x = x],
        rule exI[where x = y],
        rule exI[where x = D],
        rule exI[where x = P],
        rule exI[where x = P'],
        rule conjI,
        rule refl,
        rule conjI,
        rule refl,
        rule conjI,
        rule PSVIn.hyps(2),
        rule conjI,
        rule PSVIn.hyps(3),
        rule conjI,
        rule PSVIn.hyps(4),
        rule PSVIn.hyps(5))
next
  case PSVOut
  show ?case by simp
next
  case PSNGuard
  show ?case by simp
next
  case PSVGuard
  show ?case by simp
qed

lemma ri_subst_vin_raw:
  assumes r: "ri_proc_subst G T H U g s (RIPVIn e x P) R"
  obtains e' x' y' D' A B where "RIPVIn e x P = RIPVIn e' x' A"
    "R = RIPVIn (ri_rename g e') y' B" "ri_input_dim G e' D'"
    "x' \<notin> dom T" "y' \<notin> dom U"
    "ri_proc_subst G (T(x' := Some D')) H (U(y' := Some D')) g (s(x' := RI_X y')) A B"
proof -
  have shape: "\<exists>e0 x0 P0. RIPVIn e x P = RIPVIn e0 x0 P0"
    by (rule exI[where x = e], rule exI[where x = x], rule exI[where x = P], rule refl)
  have witnesses: "\<exists>e2 x2 y2 D2 A2 B2. RIPVIn e x P = RIPVIn e2 x2 A2 \<and>
      R = RIPVIn (ri_rename g e2) y2 B2 \<and>
      ri_input_dim G e2 D2 \<and>
      x2 \<notin> dom T \<and>
      y2 \<notin> dom U \<and>
      ri_proc_subst G (T(x2 := Some D2)) H (U(y2 := Some D2)) g (s(x2 := RI_X y2)) A2 B2"
    by (rule mp, rule ri_subst_vin_witness, rule r, rule shape)
  from witnesses show thesis
    by (elim exE conjE) (rule that; assumption)
qed

lemma ri_subst_vout_inv:
  "ri_proc_subst G T H U g s (RIPVOut a v) R \<Longrightarrow> R = RIPVOut (g a) (ri_subst_expr s id v)"
  by (erule ri_proc_subst.cases) simp_all

lemma ri_subst_ng_inv:
  assumes r: "ri_proc_subst G T H U g s (RIPNGuard c P) R"
  obtains A where "R = RIPNGuard (ri_ncond_rename g c) A" "ri_proc_subst G T H U g s P A"
  using r by (cases rule: ri_proc_subst.cases) (auto intro: that)

lemma ri_subst_vg_inv:
  assumes r: "ri_proc_subst G T H U g s (RIPVGuard c P) R"
  obtains A where "R = RIPVGuard (ri_vcond_subst s c) A" "ri_proc_subst G T H U g s P A"
  using r by (cases rule: ri_proc_subst.cases) (auto intro: that)

end
