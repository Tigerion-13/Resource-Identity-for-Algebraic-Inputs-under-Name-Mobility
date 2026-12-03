theory RI_Causal_Private_Context_Drop
  imports RI_Causal_Private_Projection_Route
begin

lemma ri_causal_remove_name_wf:
  assumes w: "ri_proc_wf G T P" and d: "G m = Some K" and unused: "m \<notin> ri_proc_names P"
  shows "ri_proc_wf (G(m := None)) T P"
proof -
  have eq: "(G(m := None))(m := Some K) = G" by (rule ext, simp add: fun_upd_apply d)
  have nf: "m \<notin> dom (G(m := None))" by simp
  have big: "ri_proc_wf ((G(m := None))(m := Some K)) T P" unfolding eq by (fact w)
  show ?thesis by (rule ri_proc_wf_drop_name, fact big, fact nf, fact unused)
qed

text \<open>A private coordinate is absent from the ENTIRE surviving
receiver projection before communication. Remove it from the typing
of that very context, not from a newly chosen presentation.\<close>
lemma ri_causal_ctx_drop_name:
  assumes ctx: "ri_act_wf G T C J U" and decl: "G m = Some K"
    and unused: "m \<notin> ri_proc_names (ri_act_plug C B)"
  shows "ri_act_wf (G(m := None)) T C (J(m := None)) U"
  using ctx decl unused
proof (induction rule: ri_act_wf.induct)
  case (AHole G T)
  have fin: "finite (dom (G(m := None)))" using AHole.hyps(1) by simp
  show ?case by (rule ri_act_wf.AHole, fact fin, fact AHole.hyps(2))
next
  case (ALeft G T C J U Q)
  have no: "m \<notin> ri_proc_names (ri_act_plug C B)" and nq: "m \<notin> ri_proc_names Q"
    using ALeft.prems(2) by (simp_all add: ri_names_par)
  have w: "ri_proc_wf (G(m := None)) T Q"
    by (rule ri_causal_remove_name_wf, fact ALeft.hyps(2), fact ALeft.prems(1), fact nq)
  show ?case by (rule ri_act_wf.ALeft, rule ALeft.IH, fact ALeft.prems(1), fact no, fact w)
next
  case (ARight G T Q C J U)
  have no: "m \<notin> ri_proc_names (ri_act_plug C B)" and nq: "m \<notin> ri_proc_names Q"
    using ARight.prems(2) by (simp_all add: ri_names_par)
  have w: "ri_proc_wf (G(m := None)) T Q"
    by (rule ri_causal_remove_name_wf, fact ARight.hyps(1), fact ARight.prems(1), fact nq)
  show ?case by (rule ri_act_wf.ARight, fact w, rule ARight.IH, fact ARight.prems(1), fact no)
next
  case (ANew G T n L C J U)
  have nm: "n \<noteq> m" using ANew.prems(1) ANew.hyps(3) by auto
  have dm: "(G(n := Some L)) m = Some K" using nm ANew.prems(1) by simp
  have no: "m \<notin> ri_proc_names (ri_act_plug C B)" using ANew.prems(2) nm by (simp add: ri_names_new)
  have inner: "ri_act_wf ((G(n := Some L))(m := None)) T C (J(m := None)) U"
    by (rule ANew.IH, fact dm, fact no)
  have env: "(G(n := Some L))(m := None) = (G(m := None))(n := Some L)" by (rule ri_sc_update_comm, fact nm)
  have fin: "finite (dom (G(m := None)))" using ANew.hyps(1) by simp
  have nf: "n \<notin> dom (G(m := None))" using ANew.hyps(3) nm by simp
  show ?case by (rule ri_act_wf.ANew, fact fin, fact ANew.hyps(2), fact nf, fact inner[unfolded env])
qed

lemma ri_causal_fresh_graph_restrict:
  assumes nf: "n \<notin> dom G" and mf: "m \<notin> dom G" and ne: "n \<noteq> m"
    and graph: "ri_proc_subst ((G(m := Some K))(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y"
    and src: "ri_proc_wf (G(n := Some K)) T X"
  shows "ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y"
proof -
  note fin = ri_proc_wf_finite[OF src]
  have fg: "finite (dom G)" using fin[THEN conjunct1] unfolding ri_scope_dom_update by simp
  have pair_at: "ri_subst_pair (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X"
    by (rule ri_subst_pair_name_lift, rule ri_subst_pair_id, fact fg, fact fin[THEN conjunct2], fact nf, fact mf)
  have fresh: "m \<notin> dom (G(n := Some K))" using mf ne unfolding ri_scope_dom_update by auto
  have eq: "(G(n := Some K))(m := Some K) = (G(m := Some K))(n := Some K)"
    by (rule ri_sc_update_comm, fact ne)
  have ext_at: "ri_ctx_extends (G(n := Some K)) ((G(m := Some K))(n := Some K))"
    unfolding eq[symmetric] by (rule ri_ctx_fresh_extend, fact fresh)
  show ?thesis by (rule ri_proc_subst_context_restriction, fact graph, fact src, fact pair_at, fact ext_at,
      simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_maps_agree_def)
qed

end
