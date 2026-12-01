theory RI_Provider_Order
  imports RI_Reduction
begin

text \<open>Typed parallel monoid consequences used to permute resource
  indices, without identifying repeated outputs. No reduction is used in
  the proof of these structural equivalences.\<close>

lemma ri_sc_par_comm_wf:
  assumes p: "ri_proc_wf G T P" and q: "ri_proc_wf G T Q"
  shows "ri_sc G T (RIPPar P Q) (RIPPar Q P)"
proof -
  note fin = ri_proc_wf_finite[OF p]
  show ?thesis
    by (rule ri_sc.SCParComm,
        rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] p q],
        rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] q p])
qed

lemma ri_sc_par_assoc_wf:
  assumes p: "ri_proc_wf G T P" and q: "ri_proc_wf G T Q" and r: "ri_proc_wf G T R"
  shows "ri_sc G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))"
proof -
  note fin = ri_proc_wf_finite[OF p]
  note par = ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2]]
  show ?thesis
    by (rule ri_sc.SCParAssoc,
        rule par[OF par[OF p q] r],
        rule par[OF p par[OF q r]])
qed

lemma ri_sc_par_swap_heads:
  assumes p: "ri_proc_wf G T P" and q: "ri_proc_wf G T Q" and r: "ri_proc_wf G T R"
  shows "ri_sc G T (RIPPar P (RIPPar Q R)) (RIPPar Q (RIPPar P R))"
proof -
  have l: "ri_sc G T (RIPPar P (RIPPar Q R)) (RIPPar (RIPPar P Q) R)"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf[OF p q r])
  have m: "ri_sc G T (RIPPar (RIPPar P Q) R) (RIPPar (RIPPar Q P) R)"
    by (rule ri_sc_par_left, rule ri_sc_par_comm_wf[OF p q], rule r)
  have n: "ri_sc G T (RIPPar (RIPPar Q P) R) (RIPPar Q (RIPPar P R))"
    by (rule ri_sc_par_assoc_wf[OF q p r])
  show ?thesis by (rule ri_sc.SCTrans[OF l ri_sc.SCTrans[OF m n]])
qed

lemma ri_provider_pull:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_payload_resources G T k e u"
    and sub: "set (xs @ r # ys) \<subseteq> ri_resources k e"
  shows "ri_sc G T (ri_provider_list e u (xs @ r # ys))
    (RIPPar (RIPVOut (ri_rho e r) (u r)) (ri_provider_list e u (xs @ ys)))"
  using sub
proof (induction xs)
  case Nil
  have sub0: "set (r # ys) \<subseteq> ri_resources k e" using Nil.prems by simp
  have wf: "ri_proc_wf G T (ri_provider_list e u (r # ys))"
    by (rule ri_provider_list_wf[OF fg ft pay sub0])
  show ?case using ri_sc.SCRef[OF wf] by (simp only: append_Nil ri_provider_list.simps)
next
  case (Cons a xs)
  have ar: "a \<in> ri_resources k e" using Cons.prems by simp
  have rr: "r \<in> ri_resources k e" using Cons.prems by simp
  have tail: "set (xs @ r # ys) \<subseteq> ri_resources k e" using Cons.prems by simp
  have rest: "set (xs @ ys) \<subseteq> ri_resources k e" using Cons.prems by auto
  let ?A = "RIPVOut (ri_rho e a) (u a)"
  let ?R = "RIPVOut (ri_rho e r) (u r)"
  let ?S = "ri_provider_list e u (xs @ ys)"
  have a: "ri_proc_wf G T ?A" by (rule ri_provider_output_wf[OF fg ft pay ar])
  have r: "ri_proc_wf G T ?R" by (rule ri_provider_output_wf[OF fg ft pay rr])
  have s: "ri_proc_wf G T ?S" by (rule ri_provider_list_wf[OF fg ft pay rest])
  have inner: "ri_sc G T (ri_provider_list e u (xs @ r # ys)) (RIPPar ?R ?S)"
    by (rule Cons.IH[OF tail])
  have l: "ri_sc G T (RIPPar ?A (ri_provider_list e u (xs @ r # ys))) (RIPPar ?A (RIPPar ?R ?S))"
    by (rule ri_sc_par_right[OF a inner])
  have m: "ri_sc G T (RIPPar ?A (RIPPar ?R ?S)) (RIPPar ?R (RIPPar ?A ?S))"
    by (rule ri_sc_par_swap_heads[OF a r s])
  have out: "ri_sc G T (RIPPar ?A (ri_provider_list e u (xs @ r # ys))) (RIPPar ?R (RIPPar ?A ?S))"
    by (rule ri_sc.SCTrans[OF l m])
  show ?case using out by (simp only: append_Cons ri_provider_list.simps)
qed

text \<open>Induct on the first list, retaining arbitrary second list.
  Distinctness is essential for removing exactly one selected index.\<close>
lemma ri_provider_list_order:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_payload_resources G T k e u"
    and d: "distinct rs" and d': "distinct ss"
    and eq: "set rs = set ss" and sub: "set rs \<subseteq> ri_resources k e"
  shows "ri_sc G T (ri_provider_list e u rs) (ri_provider_list e u ss)"
  using d d' eq sub
proof (induction rs arbitrary: ss)
  case Nil
  have eq0: "ss = []" using Nil.prems(3) by simp
  have z: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero[OF fg ft])
  show ?case unfolding eq0 ri_provider_list.simps by (rule ri_sc.SCRef[OF z])
next
  case (Cons r rs)
  have mem0: "r \<in> set (r # rs)" by simp
  have mem: "r \<in> set ss" by (rule mem0[unfolded Cons.prems(3)])
  obtain xs ys where shape: "ss = xs @ r # ys" using split_list[OF mem] by (elim exE)
  have nr: "r \<notin> set rs" and dr: "distinct rs" using Cons.prems(1) by simp_all
  have ds: "distinct (xs @ ys)" and ns: "r \<notin> set (xs @ ys)"
    using Cons.prems(2) unfolding shape by (auto simp: distinct_append)
  have sets: "set rs = set (xs @ ys)"
    using Cons.prems(3) nr ns unfolding shape by auto
  have subr: "set rs \<subseteq> ri_resources k e" using Cons.prems(4) by simp
  have rr: "r \<in> ri_resources k e" using Cons.prems(4) by simp
  have subs0: "set ss \<subseteq> ri_resources k e"
    by (rule Cons.prems(4)[unfolded Cons.prems(3)])
  have subs: "set (xs @ r # ys) \<subseteq> ri_resources k e"
    by (rule subs0[unfolded shape])
  have rec: "ri_sc G T (ri_provider_list e u rs) (ri_provider_list e u (xs @ ys))"
    by (rule Cons.IH[OF dr ds sets subr])
  let ?R = "RIPVOut (ri_rho e r) (u r)"
  have r: "ri_proc_wf G T ?R" by (rule ri_provider_output_wf[OF fg ft pay rr])
  have l: "ri_sc G T (RIPPar ?R (ri_provider_list e u rs)) (RIPPar ?R (ri_provider_list e u (xs @ ys)))"
    by (rule ri_sc_par_right[OF r rec])
  have pull: "ri_sc G T (ri_provider_list e u (xs @ r # ys)) (RIPPar ?R (ri_provider_list e u (xs @ ys)))"
    by (rule ri_provider_pull[OF fg ft pay subs])
  have out: "ri_sc G T (RIPPar ?R (ri_provider_list e u rs)) (ri_provider_list e u (xs @ r # ys))"
    by (rule ri_sc.SCTrans[OF l ri_sc.SCSym[OF pull]])
  show ?case unfolding shape ri_provider_list.simps by (rule out)
qed

lemma ri_provider_enum_order:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_payload_resources G T k e u"
    and l: "ri_provider_enum k e rs" and r: "ri_provider_enum k e ss"
  shows "ri_sc G T (ri_provider_list e u rs) (ri_provider_list e u ss)"
proof -
  have d: "distinct rs" and s: "set rs = ri_resources k e" using l unfolding ri_provider_enum_def by auto
  have d': "distinct ss" and s': "set ss = ri_resources k e" using r unfolding ri_provider_enum_def by auto
  have eq: "set rs = set ss" by (rule trans[OF s s'[symmetric]])
  have sub: "set rs \<subseteq> ri_resources k e" unfolding s by (rule subset_refl)
  show ?thesis by (rule ri_provider_list_order[OF fg ft pay d d' eq sub])
qed

text \<open>The same actual V-Sync continuation is valid for every
  enumeration, not merely an existentially chosen continuation.\<close>
lemma ri_vsync_reorder:
  assumes en: "ri_provider_enum k e rs" and en': "ri_provider_enum k e ss"
    and pay: "ri_payload_resources G T k e u"
    and dim: "ri_input_dim G e D" and fresh: "x \<notin> dom T"
    and sub: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q"
  shows "ri_sc G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P))
                   (RIPPar (ri_provider_list e u ss) (RIPVIn e x P))"
    and "ri_red k G T (RIPPar (ri_provider_list e u ss) (RIPVIn e x P)) Q"
proof -
  have wf: "ri_proc_wf G T Q" by (rule ri_proc_subst_target[OF sub])
  note fin = ri_proc_wf_finite[OF wf]
  have inp: "ri_proc_wf G T (RIPVIn e x P)"
    by (rule ri_proc_wf.WFVIn[OF fin[THEN conjunct1] fin[THEN conjunct2] dim fresh ri_proc_subst_source[OF sub]])
  have sc: "ri_sc G T (ri_provider_list e u rs) (ri_provider_list e u ss)"
    by (rule ri_provider_enum_order[OF fin[THEN conjunct1] fin[THEN conjunct2] pay en en'])
  show "ri_sc G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P))
                   (RIPPar (ri_provider_list e u ss) (RIPVIn e x P))"
    by (rule ri_sc_par_left[OF sc inp])
  show "ri_red k G T (RIPPar (ri_provider_list e u ss) (RIPVIn e x P)) Q"
    by (rule ri_red.Prim, rule ri_prim.VSync[OF en' pay dim fresh sub])
qed

end
