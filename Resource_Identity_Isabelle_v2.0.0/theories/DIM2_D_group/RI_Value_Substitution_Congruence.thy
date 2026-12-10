theory RI_Value_Substitution_Congruence
  imports RI_Value_Map_Equivalence
    RI_SC_Substitution
begin

text \<open>Compare two actual capture-avoiding substitution derivations.
The name map is the same, and the value maps are equivalent at every
source declaration. Use the original SC rules; align the second graph
at the first graph's fresh binders. No identification of value syntax,
no extra process equality axiom, and no restriction to closed payloads.\<close>

lemma ri_proc_subst_value_cong:
  assumes first: "ri_proc_subst G T H U g s P Q"
    and second: "ri_proc_subst G T H U g t P R"
    and ag: "ri_vmaps_equiv T U s t"
  shows "ri_sc H U Q R"
  using first second ag
proof (induction arbitrary: t R rule: ri_proc_subst.induct)
  case (PSZero G T H U g s)
  have shape: "R = RIPZero" by (rule ri_subst_zero_inv, rule PSZero.prems(1))
  have wf: "ri_proc_wf H U R" by (rule ri_proc_subst_target, rule PSZero.prems(1))
  show ?case unfolding shape by (rule ri_sc.SCRef, rule wf[unfolded shape])
next
  case (PSPar G T H U g s P P' Q Q')
  obtain A B where shape: "R = RIPPar A B"
    and a: "ri_proc_subst G T H U g t P A" and b: "ri_proc_subst G T H U g t Q B"
    by (rule ri_subst_par_inv[where G=G and T=T and H=H and U=U and g=g and s=t and R=R and P=P and Q=Q, OF PSPar.prems(1)])
  have ca: "ri_sc H U P' A" by (rule PSPar.IH(1), rule a, rule PSPar.prems(2))
  have cb: "ri_sc H U Q' B" by (rule PSPar.IH(2), rule b, rule PSPar.prems(2))
  show ?case unfolding shape by (rule ri_sc.SCPar, rule ca, rule cb)
next
  case (PSRep G T H U g s P P')
  obtain A where shape: "R = RIPRep A" and a: "ri_proc_subst G T H U g t P A"
    by (rule ri_subst_rep_inv[where G=G and T=T and H=H and U=U and g=g and s=t and R=R and P=P, OF PSRep.prems(1)])
  have ca: "ri_sc H U P' A" by (rule PSRep.IH, rule a, rule PSRep.prems(2))
  show ?case unfolding shape by (rule ri_sc.SCRep, rule ca)
next
  case (PSNew G T H U g s a b K P P')
  obtain A where shape: "R = RIPNew b K A"
    and ar: "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) t P A"
    by (rule ri_subst_new_at[where G=G and T=T and H=H and U=U and g=g and s=t and R=R and a=a and b=b and K=K and P=P, OF PSNew.prems(1) PSNew.hyps(2,3)])
  have c: "ri_sc (H(b := Some K)) U P' A"
    by (rule PSNew.IH, rule ar, rule PSNew.prems(2))
  note fin = ri_subst_pair_finite[OF PSNew.hyps(1)]
  show ?case unfolding shape
    by (rule ri_sc.SCNew, rule fin(3), rule fin(4), rule PSNew.hyps(3), rule c)
next
  case (PSNIn G T H U g s a n m K P P')
  obtain A where shape: "R = RIPNIn (g a) m K A"
    and ar: "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) t P A"
    by (rule ri_subst_nin_at[where G=G and T=T and H=H and U=U and g=g and s=t and R=R and a=a and n=n and m=m and K=K and P=P, OF PSNIn.prems(1) PSNIn.hyps(3,4)])
  have c: "ri_sc (H(m := Some K)) U P' A"
    by (rule PSNIn.IH, rule ar, rule PSNIn.prems(2))
  note fin = ri_subst_pair_finite[OF PSNIn.hyps(1)]
  have dec: "H (g a) = Some RINameKind"
    by (rule ri_typed_map_kind, rule ri_subst_pair_name, rule PSNIn.hyps(1), rule PSNIn.hyps(2))
  show ?case unfolding shape
    by (rule ri_sc.SCNIn, rule fin(3), rule fin(4), rule dec, rule PSNIn.hyps(4), rule c)
next
  case (PSNOut G T H U g s a n K)
  note shape = ri_subst_nout_inv[OF PSNOut.prems(1)]
  have wf: "ri_proc_wf H U R" by (rule ri_proc_subst_target, rule PSNOut.prems(1))
  show ?case unfolding shape by (rule ri_sc.SCRef, rule wf[unfolded shape])
next
  case (PSVIn G T H U g s e D x y P P')
  obtain A where shape: "R = RIPVIn (ri_rename g e) y A"
    and ar: "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (t(x := RI_X y)) P A"
    by (rule ri_subst_vin_at[where G=G and T=T and H=H and U=U and g=g and s=t and R=R and e=e and D=D and x=x and y=y and P=P, OF PSVIn.prems(1) PSVIn.hyps(2,3,4)])
  note fin = ri_subst_pair_finite[OF PSVIn.hyps(1)]
  have lift: "ri_vmaps_equiv (T(x := Some D)) (U(y := Some D))
                  (s(x := RI_X y)) (t(x := RI_X y))"
    by (rule ri_vmaps_equiv_lift, rule PSVIn.prems(2), rule fin(4), rule PSVIn.hyps(4))
  have c: "ri_sc H (U(y := Some D)) P' A"
    by (rule PSVIn.IH, rule ar, rule lift)
  have dim: "ri_input_dim H (ri_rename g e) D"
    by (rule ri_input_dim_rename, rule PSVIn.hyps(2), rule ri_subst_pair_name, rule PSVIn.hyps(1))
  show ?case unfolding shape
    by (rule ri_sc.SCVIn, rule fin(3), rule fin(4), rule dim, rule PSVIn.hyps(4), rule c)
next
  case (PSVOut G T H U g s a D v)
  have shape: "R = RIPVOut (g a) (ri_subst_expr t id v)"
    by (rule ri_subst_vout_inv, rule PSVOut.prems(1))
  note fin = ri_subst_pair_finite[OF PSVOut.hyps(1)]
  have sm: "ri_typed_vsubst T U s" by (rule ri_subst_pair_value, rule PSVOut.hyps(1))
  have tm: "ri_typed_vsubst T U t"
    by (rule ri_subst_pair_value, rule ri_proc_subst_pair, rule PSVOut.prems(1))
  have ev: "ri_value_eq U D (ri_subst_expr s id v) (ri_subst_expr t id v)"
    by (rule ri_vmaps_expr_equiv, rule PSVOut.prems(2), rule PSVOut.hyps(3), rule sm, rule tm)
  have dec: "H (g a) = Some (RIValueKind D)"
    by (rule ri_typed_map_kind, rule ri_subst_pair_name, rule PSVOut.hyps(1), rule PSVOut.hyps(2))
  have av: "ri_value_adm U (ri_subst_expr s id v) D"
    using ev unfolding ri_value_eq_def by (rule conjunct1)
  have wf: "ri_proc_wf H U (RIPVOut (g a) (ri_subst_expr s id v))"
    by (rule ri_proc_wf.WFVOut, rule fin(3), rule fin(4), rule dec, rule av)
  have rwf: "ri_proc_wf H U R" by (rule ri_proc_subst_target, rule PSVOut.prems(1))
  show ?case unfolding shape
    by (rule ri_sc.SCAlgOut, rule dec, rule ev, rule wf, rule rwf[unfolded shape])
next
  case (PSNGuard G T H U g s c P P')
  obtain A where shape: "R = RIPNGuard (ri_ncond_rename g c) A"
    and ar: "ri_proc_subst G T H U g t P A"
    by (rule ri_subst_ng_inv[where G=G and T=T and H=H and U=U and g=g and s=t and R=R and c=c and P=P, OF PSNGuard.prems(1)])
  note fin = ri_subst_pair_finite[OF PSNGuard.hyps(1)]
  have cond: "ri_ncond_wf H (ri_ncond_rename g c)"
    by (rule ri_ncond_wf_rename, rule PSNGuard.hyps(2), rule ri_subst_pair_name, rule PSNGuard.hyps(1))
  have body: "ri_sc H U P' A" by (rule PSNGuard.IH, rule ar, rule PSNGuard.prems(2))
  show ?case unfolding shape
    by (rule ri_sc.SCNGuard, rule fin(3), rule fin(4), rule cond, rule body)
next
  case (PSVGuard G T H U g s c P P')
  obtain A where shape: "R = RIPVGuard (ri_vcond_subst t c) A"
    and ar: "ri_proc_subst G T H U g t P A"
    by (rule ri_subst_vg_inv[where G=G and T=T and H=H and U=U and g=g and s=t and R=R and c=c and P=P, OF PSVGuard.prems(1)])
  note fin = ri_subst_pair_finite[OF PSVGuard.hyps(1)]
  have sm: "ri_typed_vsubst T U s" by (rule ri_subst_pair_value, rule PSVGuard.hyps(1))
  have tm: "ri_typed_vsubst T U t"
    by (rule ri_subst_pair_value, rule ri_proc_subst_pair, rule PSVGuard.prems(1))
  have eq: "ri_vcond_eq U (ri_vcond_subst s c) (ri_vcond_subst t c)"
    by (rule ri_vmaps_guard_equiv, rule PSVGuard.prems(2), rule PSVGuard.hyps(2), rule sm, rule tm)
  have cs: "ri_vcond_wf U (ri_vcond_subst s c)"
    using eq unfolding ri_vcond_eq_def by (rule conjunct1)
  have ct: "ri_vcond_wf U (ri_vcond_subst t c)"
    using eq unfolding ri_vcond_eq_def by (rule conjunct2[THEN conjunct1])
  have body: "ri_sc H U P' A" by (rule PSVGuard.IH, rule ar, rule PSVGuard.prems(2))
  have pwf: "ri_proc_wf H U P'" by (rule ri_sc_source, rule body)
  have left: "ri_proc_wf H U (RIPVGuard (ri_vcond_subst s c) P')"
    by (rule ri_proc_wf.WFVGuard, rule fin(3), rule fin(4), rule cs, rule pwf)
  have mid: "ri_proc_wf H U (RIPVGuard (ri_vcond_subst t c) P')"
    by (rule ri_proc_wf.WFVGuard, rule fin(3), rule fin(4), rule ct, rule pwf)
  have alg: "ri_sc H U (RIPVGuard (ri_vcond_subst s c) P') (RIPVGuard (ri_vcond_subst t c) P')"
    by (rule ri_sc.SCAlgVGuard, rule eq, rule left, rule mid)
  have cont: "ri_sc H U (RIPVGuard (ri_vcond_subst t c) P') (RIPVGuard (ri_vcond_subst t c) A)"
    by (rule ri_sc.SCVGuard, rule fin(3), rule fin(4), rule ct, rule body)
  show ?case unfolding shape by (rule ri_sc.SCTrans, rule alg, rule cont)
qed

lemma ri_value_receive_cong:
  assumes first: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P Q"
    and second: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) P R"
    and eq: "ri_value_eq T D v w"
  shows "ri_sc G T Q R"
proof -
  have ag: "ri_vmaps_equiv (T(x := Some D)) T (RI_X(x := v)) (RI_X(x := w))"
    by (rule ri_vmaps_equiv_receive, rule eq)
  show ?thesis by (rule ri_proc_subst_value_cong[where s="RI_X(x := v)" and t="RI_X(x := w)"
        and G=G and T="T(x := Some D)" and H=G and U=T and g=id and P=P],
        rule first, rule second, rule ag)
qed

lemma ri_psubst_value_receive_cong:
  assumes wf: "ri_proc_wf G (T(x := Some D)) P" and ft: "finite (dom T)"
    and fresh: "x \<notin> dom T" and eq: "ri_value_eq T D v w"
  shows "ri_sc G T (ri_psubst G (T(x := Some D)) G T id (RI_X(x := v)) P)
                  (ri_psubst G (T(x := Some D)) G T id (RI_X(x := w)) P)"
proof -
  have av: "ri_value_adm T v D" using eq unfolding ri_value_eq_def by (rule conjunct1)
  have aw: "ri_value_adm T w D" using eq unfolding ri_value_eq_def by (rule conjunct2[THEN conjunct1])
  from ri_proc_value_receive[where G=G and T=T and x=x and D=D and P=P and v=v, OF wf ft fresh av]
  obtain Q where q: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P Q" by (elim exE conjE)
  from ri_proc_value_receive[where G=G and T=T and x=x and D=D and P=P and v=w, OF wf ft fresh aw]
  obtain R where r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) P R" by (elim exE conjE)
  have qe: "ri_psubst G (T(x := Some D)) G T id (RI_X(x := v)) P = Q"
    by (rule ri_psubst_eq, rule q)
  have re: "ri_psubst G (T(x := Some D)) G T id (RI_X(x := w)) P = R"
    by (rule ri_psubst_eq, rule r)
  show ?thesis unfolding qe re by (rule ri_value_receive_cong, rule q, rule r, rule eq)
qed

text \<open>Combine value-map congruence with already certified substitution
naturality of original SC. The intermediate is a real graph result, not a
choice of syntactically canonical representative.\<close>
lemma ri_sc_subst_value_cong:
  assumes sc: "ri_sc G T P P'"
    and first: "ri_proc_subst G T H U g s P Q"
    and second: "ri_proc_subst G T H U g t P' R"
    and ag: "ri_vmaps_equiv T U s t"
  shows "ri_sc H U Q R"
proof -
  have wf: "ri_proc_wf G T P'" by (rule ri_sc_target, rule sc)
  have pair: "ri_subst_pair G T H U g s" by (rule ri_proc_subst_pair, rule first)
  have ex: "\<exists>M. ri_proc_subst G T H U g s P' M"
    by (rule ri_proc_subst_total, rule wf, rule pair)
  from ex obtain M where m: "ri_proc_subst G T H U g s P' M" by (elim exE)
  have a: "ri_sc H U Q M"
    by (rule ri_sc_subst[where G=G and T=T and H=H and U=U and g=g and s=s and P=P and Q=P'],
        rule sc, rule first, rule m)
  have b: "ri_sc H U M R"
    by (rule ri_proc_subst_value_cong[where G=G and T=T and H=H and U=U and g=g and s=s and t=t and P=P'],
        rule m, rule second, rule ag)
  show ?thesis by (rule ri_sc.SCTrans, rule a, rule b)
qed

end
