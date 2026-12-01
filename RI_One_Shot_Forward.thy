theory RI_One_Shot_Forward
  imports RI_Test_Success_Guard
begin

text \<open>FV157 Sec. Presentation Isomorphism and One-Shot Tests:
  integer provider list, a single algebraic input, equality guard and
  fresh success output. The chosen enumeration is a representation of
  the finite identifier set, not a restriction on available matchings.\<close>
definition ri_one_shot :: "('idx \<Rightarrow> ri_name) \<Rightarrow> ('idx \<Rightarrow> int) \<Rightarrow> 'idx list \<Rightarrow>
    ri_input \<Rightarrow> ri_vvar \<Rightarrow> int \<Rightarrow> ri_name \<Rightarrow> 'd::fs ri_proc" where
  "ri_one_shot subj z os e x c s =
    RIPPar (ri_test_list (\<lambda>idx. RIPVOut (subj idx) (RI_C (of_int (z idx)))) os)
      (RIPVIn e x (RIPVGuard (ri_veq_atom (RI_X x) (RI_C (of_int c))) (RIPVOut s (RI_C 0))))"

lemma ri_test_integer_outputs_wf:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dec: "\<forall>idx\<in>Os. \<exists>E. G (subj idx) = Some (RIValueKind E)"
  shows "\<forall>idx\<in>Os. ri_proc_wf G T (RIPVOut (subj idx) (RI_C (of_int (z idx))))"
proof (rule ballI)
  fix idx assume mem: "idx \<in> Os"
  from bspec[OF dec mem] obtain E where d: "G (subj idx) = Some (RIValueKind E)"
    by (elim exE)
  show "ri_proc_wf G T (RIPVOut (subj idx) (RI_C (of_int (z idx))))"
    by (rule ri_proc_wf.WFVOut[where D=E], rule fg, rule ft, rule d, rule ri_value_adm.Lit)
qed

lemma ri_test_parallel_success_barb:
  assumes w: "ri_proc_wf G T L" and idx: "ri_output_on s L"
    and r: "ri_proc_wf G T R"
  shows "ri_barb G T (RIPPar R L) s"
proof -
  note fin = ri_proc_wf_finite[OF w]
  have f: "s \<in> ri_proc_names L" by (rule ri_output_names[OF idx])
  have mem: "s \<in> dom G" by (rule subsetD[OF ri_proc_wf_names[OF w] f])
  have hole: "ri_act_wf G T [] G T"
    by (rule ri_act_wf.AHole[OF fin[THEN conjunct1] fin[THEN conjunct2]])
  have ctx: "ri_act_wf G T [RIAParR R] G T" by (rule ri_act_wf.ARight[OF r hole])
  have pw: "ri_proc_wf G T (RIPPar R L)"
    by (rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] r w])
  have sc: "ri_sc G T (RIPPar R L) (ri_act_plug [RIAParR R] L)"
    unfolding ri_act_plug.simps by (rule ri_sc.SCRef[OF pw])
  have fn: "s \<in> ri_proc_names (ri_act_plug [RIAParR R] L)"
    unfolding ri_act_plug.simps ri_names_par using f by simp
  show ?thesis
    by (rule ri_barbI[where A="[RIAParR R]" and H=G and U=T and L=L],
        rule mem, rule ctx, rule w, rule idx, rule sc, rule fn)
qed

text \<open>Actual two-step successful path for an arbitrary matching and
  arbitrary enumeration of the providers. The final state includes all
  and only unused provider identifiers, and the success output.\<close>
lemma ri_one_shot_selected_path:
  fixes G :: "'d::fs ri_nctx" and T :: "'d ri_vctx" and z :: "'idx \<Rightarrow> int"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
    and suc: "G s = Some (RIValueKind E)"
    and dec: "\<forall>idx\<in>Os. \<exists>F. G (subj idx) = Some (RIValueKind F)"
    and en: "distinct os" "set os = Os"
    and inj: "inj_on i (ri_resources k e)"
    and img: "i ` ri_resources k e \<subseteq> Os"
    and inc: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    and ev: "ri_eval (z \<circ> i) (ri_res_expr k e) = c"
    and rem0: "ys = filter (\<lambda>idx. idx \<notin> i ` ri_resources k e) os"
  shows "\<exists>M. ri_red k G T (ri_one_shot subj z os e x c s) M \<and>
    ri_red k G T M (RIPPar (ri_test_list (\<lambda>idx. RIPVOut (subj idx) (RI_C (of_int (z idx)))) ys)
       (RIPVOut s (RI_C 0)))"
proof -
  let ?F = "\<lambda>idx. RIPVOut (subj idx) (RI_C (of_int (z idx))) :: 'd ri_proc"
  let ?u = "\<lambda>r. RI_C (of_int (z (i r))) :: ri_value_expression"
  let ?v = "ri_aggregate k e ?u"
  let ?L = "RIPVOut s (RI_C 0) :: 'd ri_proc"
  let ?P = "RIPVGuard (ri_veq_atom (RI_X x) (RI_C (of_int c))) ?L"
  let ?Q = "RIPVGuard (ri_veq_atom ?v (RI_C (of_int c))) ?L"
  let ?I = "RIPVIn e x ?P"
  let ?B = "ri_test_list ?F ys"
  obtain rs where re: "ri_provider_enum k e rs"
    using ri_provider_enum_exists[of k e] by (elim exE)
  have dr: "distinct rs" and sr: "set rs = ri_resources k e"
    using re unfolding ri_provider_enum_def by auto
  let ?xs = "map i rs"
  have dx: "distinct ?xs" using dr inj unfolding sr[symmetric]
    by (simp add: distinct_map)
  have sx: "set ?xs = i ` ri_resources k e" by (simp only: set_map sr)
  have sub: "set ?xs \<subseteq> Os" unfolding sx by (fact img)
  have rem: "ys = filter (\<lambda>idx. idx \<notin> set ?xs) os" unfolding rem0 sx by (rule refl)
  have typed: "\<forall>idx\<in>Os. ri_proc_wf G T (?F idx)"
    by (rule ri_test_integer_outputs_wf[where z=z and subj=subj], rule fg, rule ft, rule dec)
  have split: "ri_sc G T (ri_test_list ?F os) (RIPPar (ri_test_list ?F ?xs) ?B)"
    by (rule ri_test_partition(1)[where F="?F" and B=Os and xs="?xs" and ys=ys],
        rule fg, rule ft, rule typed, rule en(1), rule en(2), rule dx, rule sub, rule rem)
  have inc': "\<forall>r\<in>set rs. subj (i r) = ri_rho e r" unfolding sr by (fact inc)
  have selected: "ri_test_list ?F ?xs = ri_provider_list e ?u rs"
    by (rule ri_selected_provider_list[where i=i and subj=subj and z=z and e=e], rule inc')
  let ?A = "ri_provider_list e ?u rs"
  have part: "ri_sc G T (ri_test_list ?F os) (RIPPar ?A ?B)" by (fact split[unfolded selected])
  have pay0: "ri_payload_resources G T k e (\<lambda>r. RI_C (of_int ((z \<circ> i) r)))"
    by (rule ri_integer_resource_payload, rule dim)
  have pay: "ri_payload_resources G T k e ?u" by (fact pay0[unfolded comp_apply])
  have adm: "ri_value_adm T ?v D" by (rule ri_aggregate_adm[OF dim pay])
  have substep: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ?v)) ?P ?Q"
    by (rule ri_test_guard_subst, rule fg, rule ft, rule fr, rule adm, rule suc)
  have prim: "ri_prim k G T (RIPPar ?A ?I) ?Q"
    by (rule ri_prim.VSync, rule re, rule pay, rule dim, rule fr, rule substep)
  have wa: "ri_proc_wf G T ?A" by (rule ri_provider_wf[OF fg ft pay re])
  have wbsub: "set ys \<subseteq> Os" unfolding rem0 en(2)[symmetric] by simp
  have wb: "ri_proc_wf G T ?B"
    by (rule ri_test_list_wf[where F="?F" and B=Os], rule fg, rule ft, rule typed, rule wbsub)
  have wi: "ri_proc_wf G T ?I"
    by (rule ri_proc_wf.WFVIn, rule fg, rule ft, rule dim, rule fr,
        rule ri_proc_subst_source[OF substep])
  have l: "ri_sc G T (ri_one_shot subj z os e x c s) (RIPPar (RIPPar ?A ?B) ?I)"
    unfolding ri_one_shot_def by (rule ri_sc_par_left[OF part wi])
  have m: "ri_sc G T (RIPPar (RIPPar ?A ?B) ?I) (RIPPar ?A (RIPPar ?B ?I))"
    by (rule ri_sc_par_assoc_wf[OF wa wb wi])
  have n: "ri_sc G T (RIPPar ?A (RIPPar ?B ?I)) (RIPPar ?B (RIPPar ?A ?I))"
    by (rule ri_sc_par_swap_heads[OF wa wb wi])
  have pre: "ri_sc G T (ri_one_shot subj z os e x c s) (RIPPar ?B (RIPPar ?A ?I))"
    by (rule ri_sc.SCTrans[OF l ri_sc.SCTrans[OF m n]])
  have one: "ri_red k G T (RIPPar ?B (RIPPar ?A ?I)) (RIPPar ?B ?Q)"
    by (rule ri_red.ActRight, rule wb, rule ri_red.Prim, rule prim)
  have first: "ri_red k G T (ri_one_shot subj z os e x c s) (RIPPar ?B ?Q)"
    by (rule ri_red.RedCong, rule pre, rule one, rule ri_sc.SCRef, rule ri_red_subject[OF one])
  have v0: "ri_closed_eval (ri_aggregate k e (\<lambda>r. RI_C (of_int ((z \<circ> i) r)))) =
      of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
    by (rule ri_integer_aggregate_eval[where z="z \<circ> i" and k=k and e=e])
  have v: "ri_closed_eval ?v = of_int c"
    using v0 by (simp only: comp_apply ev)
  have cl0: "ri_expr_vars (ri_aggregate k e (\<lambda>r. RI_C (of_int ((z \<circ> i) r)))) = {}"
    by (rule ri_integer_aggregate_closed)
  have cl: "ri_expr_vars ?v = {}" by (fact cl0[unfolded comp_apply])
  have tr: "ri_vverdict T (ri_veq_atom ?v (RI_C (of_int c))) = RITrue"
    by (rule ri_test_closed_guard_true[OF cl v])
  have gw: "ri_vcond_wf T (ri_veq_atom ?v (RI_C (of_int c)))"
    by (rule ri_test_eq_guard_wf[OF adm])
  have lw: "ri_proc_wf G T ?L"
    by (rule ri_proc_wf.WFVOut[where D=E], rule fg, rule ft, rule suc, rule ri_value_adm.Lit)
  have second: "ri_red k G T (RIPPar ?B ?Q) (RIPPar ?B ?L)"
    by (rule ri_red.ActRight, rule wb, rule ri_red.Prim,
        rule ri_prim.VGTrue, rule gw, rule lw, rule tr)
  show ?thesis by (rule exI[where x="RIPPar ?B ?Q"], rule conjI[OF first second])
qed

text \<open>Operational adequacy, forward direction. We state it over a
  well-typed public environment (possibly with irrelevant declarations).
  The explicit freshness premises recover the original FV157 test setup.\<close>
lemma ri_one_shot_adequacy_forward:
  fixes G :: "'d::fs ri_nctx" and T :: "'d ri_vctx" and z :: "'idx \<Rightarrow> int"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
    and suc: "G s = Some (RIValueKind E)"
    and fresh_input: "s \<notin> ri_input_names e"
    and fresh_providers: "s \<notin> subj ` Os"
    and dec: "\<forall>idx\<in>Os. \<exists>F. G (subj idx) = Some (RIValueKind F)"
    and en: "distinct os" "set os = Os"
    and model: "ri_input_models k e Os subj z c"
  shows "ri_weak_barb k G T (ri_one_shot subj z os e x c s) s"
proof -
  from model obtain i where inj: "inj_on i (ri_resources k e)"
    and img: "i ` ri_resources k e \<subseteq> Os"
    and inc: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    and ev: "ri_eval (z \<circ> i) (ri_res_expr k e) = c"
    unfolding ri_pres_models_def by (elim exE conjE)
  let ?ys = "filter (\<lambda>idx. idx \<notin> i ` ri_resources k e) os"
  let ?F = "\<lambda>idx. RIPVOut (subj idx) (RI_C (of_int (z idx))) :: 'd ri_proc"
  let ?L = "RIPVOut s (RI_C 0) :: 'd ri_proc"
  let ?B = "ri_test_list ?F ?ys"
  let ?P = "ri_one_shot subj z os e x c s :: 'd ri_proc"
  have path0: "\<exists>M. ri_red k G T ?P M \<and> ri_red k G T M (RIPPar ?B ?L)"
    by (rule ri_one_shot_selected_path[where i=i and D=D and E=E and Os=Os and ys="?ys"],
        rule fg, rule ft, rule dim, rule fr, rule suc, rule dec, rule en(1), rule en(2),
        rule inj, rule img, rule inc, rule ev, rule refl)
  from path0 obtain M where first: "ri_red k G T ?P M" and second: "ri_red k G T M (RIPPar ?B ?L)"
    by (elim exE conjE)
  have path1: "ri_red_star k G T ?P M"
    by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, rule first)
  have path: "ri_red_star k G T ?P (RIPPar ?B ?L)"
    by (rule rtranclp.rtrancl_into_rtrancl[OF path1 second])
  have typed: "\<forall>idx\<in>Os. ri_proc_wf G T (?F idx)"
    by (rule ri_test_integer_outputs_wf[where z=z and subj=subj], rule fg, rule ft, rule dec)
  have sub: "set ?ys \<subseteq> Os" unfolding en(2)[symmetric] by simp
  have wb: "ri_proc_wf G T ?B"
    by (rule ri_test_list_wf[where F="?F" and B=Os], rule fg, rule ft, rule typed, rule sub)
  have wl: "ri_proc_wf G T ?L"
    by (rule ri_proc_wf.WFVOut[where D=E], rule fg, rule ft, rule suc, rule ri_value_adm.Lit)
  have out: "ri_output_on s ?L" unfolding ri_output_on_def
    by (rule disjI2, rule exI[where x="RI_C 0"], rule refl)
  have barb: "ri_barb G T (RIPPar ?B ?L) s" by (rule ri_test_parallel_success_barb[OF wl out wb])
  show ?thesis by (rule ri_weak_barbI[OF path barb])
qed

end
