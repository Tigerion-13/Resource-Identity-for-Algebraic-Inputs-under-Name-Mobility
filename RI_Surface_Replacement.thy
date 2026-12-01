theory RI_Surface_Replacement
  imports RI_Actual_Test_Aggregate
begin

text \<open>For a typed exact active context, replacement preserves the very
  same multiset of sibling heads. This is stronger than splitting two
  unrelated surfaces. The inherited observation remains unchanged.\<close>
lemma ri_test_surface_unique:
  assumes f: "ri_test_surface A P M" and g: "ri_test_surface A P N"
  shows "M = N"
  using f g
proof (induction arbitrary: N rule: ri_test_surface.induct)
  case FZero
  show ?case by (rule sym, rule ri_test_surface_zero_iff[THEN iffD1], rule FZero.prems)
next
  case (FPar A P M Q L)
  from FPar.prems[unfolded ri_test_surface_par_iff] obtain X Y where
    x: "ri_test_surface A P X" and y: "ri_test_surface A Q Y" and n: "N = X+Y"
    by (elim exE conjE)
  have mx: "M = X" by (rule FPar.IH(1)[OF x])
  have ly: "L = Y" by (rule FPar.IH(2)[OF y])
  show ?case by (simp only: mx ly n)
next
  case (FNew a A P M K)
  have q: "ri_test_surface A P N" by (rule ri_test_surface_new_at[OF FNew.prems FNew.hyps(1)])
  show ?case by (rule FNew.IH[OF q])
next
  case FRep
  show ?case by (rule sym, rule ri_test_surface_rep_iff[THEN iffD1], rule FRep.prems)
next
  case FNIn
  show ?case by (rule sym, rule ri_test_surface_nin_iff[THEN iffD1], rule FNIn.prems)
next
  case FNOut
  show ?case by (rule sym, rule ri_test_surface_nout_iff[THEN iffD1], rule FNOut.prems)
next
  case FVIn
  show ?case by (rule sym, rule ri_test_surface_vin_iff[THEN iffD1], rule FVIn.prems)
next
  case FVOut
  show ?case by (rule sym, rule ri_test_surface_vout_iff[THEN iffD1], rule FVOut.prems)
next
  case FNG
  show ?case by (rule sym, rule ri_test_surface_ng_iff[THEN iffD1], rule FNG.prems)
next
  case FVG
  show ?case by (rule sym, rule ri_test_surface_vg_iff[THEN iffD1], rule FVG.prems)
qed

lemma ri_test_surface_plug_replace:
  assumes c: "ri_act_wf G T C H U" and sub: "A \<subseteq> dom G"
    and whole: "ri_test_surface A (ri_act_plug C P) M"
    and p: "ri_test_surface A P N" and q: "ri_test_surface A Q L"
  shows "\<exists>B. M = N+B \<and> ri_test_surface A (ri_act_plug C Q) (L+B)"
  using c sub whole
proof (induction arbitrary: M rule: ri_act_wf.induct)
  case AHole
  have pm: "ri_test_surface A P M" using AHole.prems(2) by (simp only: ri_act_plug.simps)
  have eq: "M = N" by (rule ri_test_surface_unique[OF pm p])
  have e: "M = N+{#}" using eq by simp
  have out: "ri_test_surface A (ri_act_plug [] Q) (L+{#})"
    using q by simp
  show ?case by (rule exI[where x="{#}"], rule conjI, rule e, rule out)
next
  case (ALeft G T C H U R)
  have f: "ri_test_surface A (RIPPar (ri_act_plug C P) R) M"
    using ALeft.prems(2) by (simp only: ri_act_plug.simps)
  from f[unfolded ri_test_surface_par_iff] obtain X Y where
    x: "ri_test_surface A (ri_act_plug C P) X" and y: "ri_test_surface A R Y" and eq: "M = X+Y"
    by (elim exE conjE)
  from ALeft.IH[OF ALeft.prems(1) x] obtain B where
    b: "X = N+B" and t: "ri_test_surface A (ri_act_plug C Q) (L+B)" by (elim exE conjE)
  have m: "M = N+(B+Y)" using eq by (simp only: b add.assoc)
  have out: "ri_test_surface A (RIPPar (ri_act_plug C Q) R) ((L+B)+Y)"
    by (rule ri_test_surface.FPar[OF t y])
  have out': "ri_test_surface A (ri_act_plug (RIAParL R # C) Q) (L+(B+Y))"
    by (simp only: ri_act_plug.simps add.assoc[symmetric], fact out)
  show ?case by (rule exI[where x="B+Y"], rule conjI, rule m, rule out')
next
  case (ARight G T R C H U)
  have f: "ri_test_surface A (RIPPar R (ri_act_plug C P)) M"
    using ARight.prems(2) by (simp only: ri_act_plug.simps)
  from f[unfolded ri_test_surface_par_iff] obtain Y X where
    x: "ri_test_surface A (ri_act_plug C P) X" and y: "ri_test_surface A R Y" and eq: "M = Y+X"
    by (elim exE conjE)
  from ARight.IH[OF ARight.prems(1) x] obtain B where
    b: "X = N+B" and t: "ri_test_surface A (ri_act_plug C Q) (L+B)" by (elim exE conjE)
  have m: "M = N+(B+Y)" using eq unfolding b by (simp only: add.assoc add.commute add.left_commute)
  have out: "ri_test_surface A (RIPPar R (ri_act_plug C Q)) (Y+(L+B))"
    by (rule ri_test_surface.FPar[OF y t])
  have out': "ri_test_surface A (ri_act_plug (RIAParR R # C) Q) (L+(B+Y))"
    using out by (simp only: ri_act_plug.simps add.assoc add.commute add.left_commute)
  show ?case by (rule exI[where x="B+Y"], rule conjI, rule m, rule out')
next
  case (ANew G T a K C H U)
  have a: "a \<notin> A" using ANew.prems(1) ANew.hyps(3) by auto
  have sub': "A \<subseteq> dom (G(a := Some K))" using ANew.prems(1) unfolding ri_scope_dom_update by auto
  have f: "ri_test_surface A (ri_act_plug C P) M"
    using ANew.prems(2) by (simp only: ri_act_plug.simps ri_test_surface_new_iff[OF a])
  from ANew.IH[OF sub' f] obtain B where b: "M = N+B"
    and t: "ri_test_surface A (ri_act_plug C Q) (L+B)" by (elim exE conjE)
  have out: "ri_test_surface A (ri_act_plug (RIANew a K # C) Q) (L+B)"
    unfolding ri_act_plug.simps by (rule ri_test_surface.FNew[OF a t])
  show ?case by (rule exI[where x=B], rule conjI, rule b, rule out)
qed

end
