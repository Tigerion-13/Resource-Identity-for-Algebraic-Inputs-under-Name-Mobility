theory RI_Test_Surface_SC
  imports RI_Test_Surface
begin

text \<open>Surface invariance is proved over the actual nineteen SC
  generators, including arbitrary intermediate terms and restrictions.
  The observation set stays fixed when the typing context grows.\<close>
lemma ri_test_surface_sc_iff:
  assumes sc: "ri_sc G T P Q" and sub: "A \<subseteq> dom G"
  shows "ri_test_surface A P M \<longleftrightarrow> ri_test_surface A Q M"
  using sc sub
proof (induction arbitrary: M rule: ri_sc.induct)
  case SCRef
  show ?case by (rule refl)
next
  case SCSym
  show ?case by (simp only: SCSym.IH[OF SCSym.prems])
next
  case SCTrans
  show ?case by (rule trans, rule SCTrans.IH(1)[OF SCTrans.prems], rule SCTrans.IH(2)[OF SCTrans.prems])
next
  case SCParUnit
  show ?case by (auto simp: ri_test_surface_par_iff ri_test_surface_zero_iff)
next
  case (SCParComm G T P Q)
  show ?case
  proof (rule iffI)
    assume h: "ri_test_surface A (RIPPar P Q) M"
    from h[unfolded ri_test_surface_par_iff] obtain L R where l: "ri_test_surface A P L" and r: "ri_test_surface A Q R" and m: "M = L+R" by (elim exE conjE)
    have e: "M = R+L" using m by (simp only: add.commute)
    show "ri_test_surface A (RIPPar Q P) M" unfolding e by (rule ri_test_surface.FPar[OF r l])
  next
    assume h: "ri_test_surface A (RIPPar Q P) M"
    from h[unfolded ri_test_surface_par_iff] obtain R L where r: "ri_test_surface A Q R" and l: "ri_test_surface A P L" and m: "M = R+L" by (elim exE conjE)
    have e: "M = L+R" using m by (simp only: add.commute)
    show "ri_test_surface A (RIPPar P Q) M" unfolding e by (rule ri_test_surface.FPar[OF l r])
  qed
next
  case (SCParAssoc G T P Q R)
  show ?case
  proof (rule iffI)
    assume h: "ri_test_surface A (RIPPar (RIPPar P Q) R) M"
    have outer: "\<exists>L Z. ri_test_surface A (RIPPar P Q) L \<and> ri_test_surface A R Z \<and> M = L+Z"
      by (rule ri_test_surface_par_iff[THEN iffD1], rule h)
    from outer obtain L Z where l: "ri_test_surface A (RIPPar P Q) L" and r: "ri_test_surface A R Z" and m: "M = L+Z" by (elim exE conjE)
    from l[unfolded ri_test_surface_par_iff] obtain X Y where p: "ri_test_surface A P X" and q: "ri_test_surface A Q Y" and m': "L = X+Y" by (elim exE conjE)
    have e: "M = X+(Y+Z)" using m by (simp only: m' add.assoc)
    show "ri_test_surface A (RIPPar P (RIPPar Q R)) M" unfolding e
      by (rule ri_test_surface.FPar, rule p, rule ri_test_surface.FPar[OF q r])
  next
    assume h: "ri_test_surface A (RIPPar P (RIPPar Q R)) M"
    have outer: "\<exists>X L. ri_test_surface A P X \<and> ri_test_surface A (RIPPar Q R) L \<and> M = X+L"
      by (rule ri_test_surface_par_iff[THEN iffD1], rule h)
    from outer obtain X L where p: "ri_test_surface A P X" and l: "ri_test_surface A (RIPPar Q R) L" and m: "M = X+L" by (elim exE conjE)
    from l[unfolded ri_test_surface_par_iff] obtain Y Z where q: "ri_test_surface A Q Y" and r: "ri_test_surface A R Z" and m': "L = Y+Z" by (elim exE conjE)
    have e: "M = (X+Y)+Z" using m by (simp only: m' add.assoc)
    show "ri_test_surface A (RIPPar (RIPPar P Q) R) M" unfolding e
      by (rule ri_test_surface.FPar, rule ri_test_surface.FPar[OF p q], rule r)
  qed
next
  case (SCNewUnit n G T K)
  have a: "n \<notin> A" using SCNewUnit.prems SCNewUnit.hyps(1) by auto
  show ?case by (simp only: ri_test_surface_new_iff[OF a])
next
  case (SCNewComm a G b T K L P)
  have a: "a \<notin> A" and b: "b \<notin> A" using SCNewComm.prems SCNewComm.hyps(1,2) by auto
  show ?case by (simp only: ri_test_surface_new_iff[OF a] ri_test_surface_new_iff[OF b])
next
  case (SCExtr a G P T K Q)
  have a: "a \<notin> A" using SCExtr.prems SCExtr.hyps(1) by auto
  show ?case by (simp only: ri_test_surface_new_iff[OF a] ri_test_surface_par_iff)
next
  case (SCAlgOut G a D T v w)
  have pe: "ri_poly_eq v w" using SCAlgOut.hyps(2) unfolding ri_value_eq_def by (elim conjE)
  have eq: "ri_closed_eval v = ri_closed_eval w" unfolding ri_closed_eval_def
    by (rule ri_poly_eq_eval, rule pe)
  show ?case by (simp only: ri_test_surface_vout_iff eq)
next
  case SCAlgNGuard
  show ?case by (simp only: ri_test_surface_ng_iff)
next
  case SCAlgVGuard
  show ?case by (simp only: ri_test_surface_vg_iff)
next
  case SCPar
  show ?case by (simp only: ri_test_surface_par_iff SCPar.IH(1)[OF SCPar.prems] SCPar.IH(2)[OF SCPar.prems])
next
  case SCRep
  show ?case by (simp only: ri_test_surface_rep_iff)
next
  case (SCNew G T a K P Q)
  have a: "a \<notin> A" using SCNew.prems SCNew.hyps(3) by auto
  have sub: "A \<subseteq> dom (G(a := Some K))" using SCNew.prems unfolding ri_scope_dom_update by auto
  show ?case by (simp only: ri_test_surface_new_iff[OF a] SCNew.IH[OF sub])
next
  case SCNIn
  show ?case by (simp only: ri_test_surface_nin_iff)
next
  case SCVIn
  show ?case by (simp only: ri_test_surface_vin_iff)
next
  case SCNGuard
  show ?case by (simp only: ri_test_surface_ng_iff)
next
  case SCVGuard
  show ?case by (simp only: ri_test_surface_vg_iff)
qed

lemma ri_test_surface_plug_split:
  assumes c: "ri_act_wf G T C H U" and sub: "A \<subseteq> dom G"
    and f: "ri_test_surface A (ri_act_plug C P) M"
  shows "\<exists>N B. ri_test_surface A P N \<and> M = N + B"
  using c sub f
proof (induction arbitrary: M rule: ri_act_wf.induct)
  case AHole
  have p: "ri_test_surface A P M" using AHole.prems(2) by (simp only: ri_act_plug.simps)
  show ?case by (rule exI[where x=M], rule exI[where x="{#}"], rule conjI, rule p, simp)
next
  case (ALeft G T C H U R)
  have h: "ri_test_surface A (RIPPar (ri_act_plug C P) R) M"
    using ALeft.prems(2) by (simp only: ri_act_plug.simps)
  from h[unfolded ri_test_surface_par_iff] obtain L S where l: "ri_test_surface A (ri_act_plug C P) L"
    and m: "M = L + S" by (elim exE conjE)
  from ALeft.IH[OF ALeft.prems(1) l] obtain N B where n: "ri_test_surface A P N" and e: "L = N + B" by (elim exE conjE)
  have eq: "M = N + (B + S)" using m e by (simp add: add.assoc)
  show ?case by (rule exI[where x=N], rule exI[where x="B+S"], rule conjI, rule n, rule eq)
next
  case (ARight G T R C H U)
  have h: "ri_test_surface A (RIPPar R (ri_act_plug C P)) M"
    using ARight.prems(2) by (simp only: ri_act_plug.simps)
  from h[unfolded ri_test_surface_par_iff] obtain S L where l: "ri_test_surface A (ri_act_plug C P) L"
    and m: "M = S + L" by (elim exE conjE)
  from ARight.IH[OF ARight.prems(1) l] obtain N B where n: "ri_test_surface A P N" and e: "L = N + B" by (elim exE conjE)
  have eq: "M = N + (B + S)" using m e by (simp add: ac_simps)
  show ?case by (rule exI[where x=N], rule exI[where x="B+S"], rule conjI, rule n, rule eq)
next
  case (ANew G T a K C H U)
  have a: "a \<notin> A" using ANew.prems(1) ANew.hyps(3) by auto
  have sub: "A \<subseteq> dom (G(a := Some K))" using ANew.prems(1) unfolding ri_scope_dom_update by auto
  have h: "ri_test_surface A (ri_act_plug C P) M"
    using ANew.prems(2) by (simp only: ri_act_plug.simps ri_test_surface_new_iff[OF a])
  show ?case by (rule ANew.IH[OF sub h])
qed

lemma ri_test_surface_red_exposure:
  assumes r: "ri_red k G T P Q" and sub: "A \<subseteq> dom G" and f: "ri_test_surface A P M"
  obtains C H U L R N B where "ri_act_wf G T C H U" "ri_prim k H U L R"
    "ri_sc G T P (ri_act_plug C L)" "ri_sc G T (ri_act_plug C R) Q"
    "ri_test_surface A L N" "M = N + B"
proof -
  from r obtain C H U L R where c: "ri_act_wf G T C H U" and p: "ri_prim k H U L R"
    and l: "ri_sc G T P (ri_act_plug C L)" and s: "ri_sc G T (ri_act_plug C R) Q"
    by (rule ri_red_single_primitive)
  have h: "ri_test_surface A (ri_act_plug C L) M"
    by (rule ri_test_surface_sc_iff[OF l sub, THEN iffD1], rule f)
  from ri_test_surface_plug_split[OF c sub h] obtain N B where n: "ri_test_surface A L N" and e: "M = N+B"
    by (elim exE conjE)
  show thesis by (rule that, rule c, rule p, rule l, rule s, rule n, rule e)
qed

end
