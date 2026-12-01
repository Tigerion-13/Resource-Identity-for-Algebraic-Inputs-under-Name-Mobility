theory RI_Reduction_Exposure
  imports RI_Exact_Reduction
begin

lemma ri_act_plug_append:
  "ri_act_plug (A @ B) P = ri_act_plug A (ri_act_plug B P)"
proof (induction A)
  case Nil
  show ?case by simp
next
  case (Cons f A)
  show ?case by (cases f) (simp_all only: append_Cons ri_act_plug.simps Cons.IH)
qed

lemma ri_act_append:
  assumes outer: "ri_act_wf G T A H U" and inner: "ri_act_wf H U B J W"
  shows "ri_act_wf G T (A @ B) J W"
  using outer inner
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding append_Nil by (rule AHole.prems)
next
  case ALeft
  show ?case unfolding append_Cons by (rule ri_act_wf.ALeft, rule ALeft.IH[OF ALeft.prems], rule ALeft.hyps(2))
next
  case ARight
  show ?case unfolding append_Cons by (rule ri_act_wf.ARight, rule ARight.hyps(1), rule ARight.IH[OF ARight.prems])
next
  case ANew
  show ?case unfolding append_Cons by (rule ri_act_wf.ANew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule ANew.IH[OF ANew.prems])
qed

text \<open>One primitive, with its actual local environments and one
  active path. The two structural-congruence witnesses are directed.
  This is an existential factorization, not a unique derivation record.\<close>
definition ri_red_exposure where
  "ri_red_exposure k G T P Q \<longleftrightarrow>
    (\<exists>A H U L R. ri_act_wf G T A H U \<and>
      ri_prim k H U L R \<and>
      ri_sc G T P (ri_act_plug A L) \<and>
      ri_sc G T (ri_act_plug A R) Q)"

lemma ri_red_exposureI:
  assumes c: "ri_act_wf G T A H U" and p: "ri_prim k H U L R"
    and l: "ri_sc G T P (ri_act_plug A L)" and r: "ri_sc G T (ri_act_plug A R) Q"
  shows "ri_red_exposure k G T P Q"
  unfolding ri_red_exposure_def
  by (rule exI[where x=A], rule exI[where x=H], rule exI[where x=U],
      rule exI[where x=L], rule exI[where x=R], rule conjI, rule c,
      rule conjI, rule p, rule conjI, rule l, rule r)

lemma ri_red_exposureE:
  assumes w: "ri_red_exposure k G T P Q"
  obtains A H U L R where "ri_act_wf G T A H U" "ri_prim k H U L R"
    "ri_sc G T P (ri_act_plug A L)" "ri_sc G T (ri_act_plug A R) Q"
  using w unfolding ri_red_exposure_def
  by (elim exE conjE) (rule that; assumption)

lemma ri_exposure_prim:
  assumes p: "ri_prim k G T P Q"
  shows "ri_red_exposure k G T P Q"
proof -
  note wf = ri_prim_typed[OF p]
  note fin = ri_proc_wf_finite[OF wf[THEN conjunct1]]
  have c: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole[OF fin[THEN conjunct1] fin[THEN conjunct2]])
  have l: "ri_sc G T P (ri_act_plug [] P)" unfolding ri_act_plug.simps by (rule ri_sc.SCRef[OF wf[THEN conjunct1]])
  have r: "ri_sc G T (ri_act_plug [] Q) Q" unfolding ri_act_plug.simps by (rule ri_sc.SCRef[OF wf[THEN conjunct2]])
  show ?thesis by (rule ri_red_exposureI[OF c p l r])
qed

lemma ri_exposure_act:
  assumes c: "ri_act_wf G T A H U" and w: "ri_red_exposure k H U P Q"
  shows "ri_red_exposure k G T (ri_act_plug A P) (ri_act_plug A Q)"
proof -
  obtain B J W L R where b: "ri_act_wf H U B J W" and p: "ri_prim k J W L R"
    and l: "ri_sc H U P (ri_act_plug B L)" and r: "ri_sc H U (ri_act_plug B R) Q"
    by (rule ri_red_exposureE[OF w])
  have ab: "ri_act_wf G T (A @ B) J W" by (rule ri_act_append[OF c b])
  have l': "ri_sc G T (ri_act_plug A P) (ri_act_plug (A @ B) L)"
    unfolding ri_act_plug_append by (rule ri_act_plug_sc[OF c l])
  have r': "ri_sc G T (ri_act_plug (A @ B) R) (ri_act_plug A Q)"
    unfolding ri_act_plug_append by (rule ri_act_plug_sc[OF c r])
  show ?thesis by (rule ri_red_exposureI[OF ab p l' r'])
qed

lemma ri_exposure_cong:
  assumes l: "ri_sc G T P P'" and w: "ri_red_exposure k G T P' Q'" and r: "ri_sc G T Q' Q"
  shows "ri_red_exposure k G T P Q"
proof -
  obtain A H U L R where c: "ri_act_wf G T A H U" and p: "ri_prim k H U L R"
    and l': "ri_sc G T P' (ri_act_plug A L)" and r': "ri_sc G T (ri_act_plug A R) Q'"
    by (rule ri_red_exposureE[OF w])
  show ?thesis by (rule ri_red_exposureI[OF c p ri_sc.SCTrans[OF l l'] ri_sc.SCTrans[OF r' r]])
qed

lemma ri_exact_exposure:
  assumes r: "ri_red_exact k G T P Q"
  shows "ri_red_exposure k G T P Q"
  using r
proof (induction rule: ri_red_exact.induct)
  case ExactPrim
  show ?case by (rule ri_exposure_prim, rule ExactPrim.hyps)
next
  case ExactAct
  show ?case by (rule ri_exposure_act, rule ExactAct.hyps(1), rule ExactAct.IH)
next
  case ExactCong
  show ?case by (rule ri_exposure_cong, rule ExactCong.hyps(1), rule ExactCong.IH, rule ExactCong.hyps(3))
qed

lemma ri_exposure_red:
  assumes w: "ri_red_exposure k G T P Q"
  shows "ri_red k G T P Q"
proof -
  obtain A H U L R where c: "ri_act_wf G T A H U" and p: "ri_prim k H U L R"
    and l: "ri_sc G T P (ri_act_plug A L)" and r: "ri_sc G T (ri_act_plug A R) Q"
    by (rule ri_red_exposureE[OF w])
  have edge: "ri_red k H U L R" by (rule ri_red.Prim[OF p])
  have lift: "ri_red k G T (ri_act_plug A L) (ri_act_plug A R)"
    by (rule ri_act_plug_red[OF c edge])
  show ?thesis by (rule ri_red.RedCong[OF l lift r])
qed

lemma ri_red_exposure_iff:
  "ri_red k G T P Q \<longleftrightarrow> ri_red_exposure k G T P Q"
proof (rule iffI)
  assume r: "ri_red k G T P Q"
  show "ri_red_exposure k G T P Q" by (rule ri_exact_exposure, rule ri_red_to_exact, rule r)
next
  assume w: "ri_red_exposure k G T P Q"
  show "ri_red k G T P Q" by (rule ri_exposure_red, rule w)
qed

lemma ri_red_single_primitive:
  assumes r: "ri_red k G T P Q"
  obtains A H U L R where "ri_act_wf G T A H U" "ri_prim k H U L R"
    "ri_sc G T P (ri_act_plug A L)" "ri_sc G T (ri_act_plug A R) Q"
proof -
  have w: "ri_red_exposure k G T P Q" by (rule ri_red_exposure_iff[THEN iffD1], rule r)
  obtain A H U L R where c: "ri_act_wf G T A H U" and p: "ri_prim k H U L R"
    and l: "ri_sc G T P (ri_act_plug A L)" and s: "ri_sc G T (ri_act_plug A R) Q"
    by (rule ri_red_exposureE[OF w])
  show thesis by (rule that, rule c, rule p, rule l, rule s)
qed

end
