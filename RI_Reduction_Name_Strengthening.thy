theory RI_Reduction_Name_Strengthening
  imports RI_Pack_Order
begin

text \<open>Reduction does not manufacture new free names. More strongly,
  it can be restricted to a smaller declared name world that contains
  the actual source support. The original graph and terminal are kept;
  this is essential when erasing the public Pack trigger declarations.\<close>
lemma ri_red_names_subset:
  assumes r: "ri_red k G T P Q"
  shows "ri_proc_names Q \<subseteq> ri_proc_names P"
  using r
proof (induction rule: ri_red.induct)
  case Prim show ?case by (rule ri_causal_prim_names_subset, fact Prim.hyps)
next
  case ActLeft show ?case using ActLeft.IH unfolding ri_names_par by blast
next
  case ActRight show ?case using ActRight.IH unfolding ri_names_par by blast
next
  case ActNew show ?case using ActNew.IH unfolding ri_names_new by blast
next
  case RedCong show ?case using RedCong.IH ri_sc_names[OF RedCong.hyps(1)] ri_sc_names[OF RedCong.hyps(3)] by metis
qed

lemma ri_red_star_names_subset:
  assumes r: "ri_red_star k G T P Q"
  shows "ri_proc_names Q \<subseteq> ri_proc_names P"
  using r
proof (induction rule: rtranclp_induct)
  case base show ?case by (rule subset_refl)
next
  case step show ?case by (rule subset_trans, rule ri_red_names_subset, fact step.hyps(2), fact step.IH)
qed

lemma ri_name_receive_restrict_actual:
  assumes graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q"
    and ext: "ri_ctx_extends J G" and fresh: "n \<notin> dom J" and decl: "J m = Some K"
    and sub: "ri_proc_names P \<subseteq> dom (J(n := Some K))"
  shows "ri_proc_subst (J(n := Some K)) T J T (id(n := m)) RI_X P Q"
proof -
  have source: "ri_proc_wf (G(n := Some K)) T P" by (rule ri_proc_subst_source, fact graph)
  have up: "ri_ctx_extends (J(n := Some K)) (G(n := Some K))" by (rule ri_ctx_extends_update_same, fact ext)
  have wf: "ri_proc_wf (J(n := Some K)) T P" by (rule ri_proc_wf_restrict_names, fact source, fact up, fact sub)
  note fin = ri_proc_wf_finite[OF ri_proc_subst_target[OF graph]]
  have fj: "finite (dom J)" by (rule ri_ctx_extends_finite_small, fact ext, fact fin[THEN conjunct1])
  have et: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have pair_at: "ri_subst_pair (J(n := Some K)) T J T (id(n := m)) RI_X" unfolding ri_subst_pair_def
    by (rule conjI, rule ri_name_receive_map, fact fj, fact fresh, fact decl, rule ri_typed_vsubst_id, fact fin[THEN conjunct2])
  have ag: "ri_maps_agree (J(n := Some K)) T (id(n := m)) RI_X (id(n := m)) RI_X" unfolding ri_maps_agree_def by simp
  show ?thesis by (rule ri_proc_subst_context_restriction, fact graph, fact wf, fact pair_at, fact up, fact et, fact ext, fact et, fact ag)
qed

lemma ri_value_receive_restrict_names:
  assumes graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P Q"
    and ext: "ri_ctx_extends J G" and fresh: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and sub: "ri_proc_names P \<subseteq> dom J"
  shows "ri_proc_subst J (T(x := Some D)) J T id (RI_X(x := v)) P Q"
proof -
  have source: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_proc_subst_source, fact graph)
  have wf: "ri_proc_wf J (T(x := Some D)) P" by (rule ri_proc_wf_restrict_names, fact source, fact ext, fact sub)
  note fin = ri_proc_wf_finite[OF ri_proc_subst_target[OF graph]]
  have fj: "finite (dom J)" by (rule ri_ctx_extends_finite_small, fact ext, fact fin[THEN conjunct1])
  have et: "ri_ctx_extends T T" and eu: "ri_ctx_extends (T(x := Some D)) (T(x := Some D))" unfolding ri_ctx_extends_def by simp_all
  have pair_at: "ri_subst_pair J (T(x := Some D)) J T id (RI_X(x := v))" unfolding ri_subst_pair_def
    by (rule conjI, rule ri_typed_map_id, fact fj, rule ri_value_receive_map, fact fin[THEN conjunct2], fact fresh, fact adm)
  have ag: "ri_maps_agree J (T(x := Some D)) id (RI_X(x := v)) id (RI_X(x := v))" unfolding ri_maps_agree_def by simp
  show ?thesis by (rule ri_proc_subst_context_restriction, fact graph, fact wf, fact pair_at, fact ext, fact eu, fact ext, fact et, fact ag)
qed

lemma ri_payload_restrict_names:
  assumes pay: "ri_payload_resources G T k e u" and ext: "ri_ctx_extends J G"
    and sub: "ri_input_names e \<subseteq> dom J"
  shows "ri_payload_resources J T k e u"
proof (unfold ri_payload_resources_def, rule ballI)
  fix r assume rm: "r \<in> ri_resources k e"
  obtain D where dec: "G (ri_rho e r) = Some (RIValueKind D)" and adm: "ri_value_adm T (u r) D"
    using pay rm unfolding ri_payload_resources_def by blast
  have im: "ri_rho e r \<in> ri_rho e ` ri_resources k e" by (rule imageI, fact rm)
  have at: "ri_rho e r \<in> dom J" by (rule subsetD, fact sub, fact im[unfolded ri_rho_image])
  have decl: "J (ri_rho e r) = Some (RIValueKind D)" by (rule ri_ctx_restrict_decl, fact ext, fact at, fact dec)
  show "\<exists>E. J (ri_rho e r) = Some (RIValueKind E) \<and> ri_value_adm T (u r) E"
    by (rule exI[where x=D], rule conjI, fact decl, fact adm)
qed

lemma ri_prim_strengthen_names:
  assumes r: "ri_prim k G T P Q" and ext: "ri_ctx_extends J G" and sub: "ri_proc_names P \<subseteq> dom J"
  shows "ri_prim k J T P Q"
  using r ext sub
proof (induction arbitrary: J rule: ri_prim.induct)
  case (NCom G a m K n T P Q k)
  have names: "{a,m} \<union> ({a} \<union> (ri_proc_names P - {n})) \<subseteq> dom J"
    by (fact NCom.prems(2)[unfolded ri_names_par ri_names_nout ri_names_nin])
  have am: "a \<in> dom J" and mm: "m \<in> dom J" using names by blast+
  have a: "J a = Some RINameKind" by (rule ri_ctx_restrict_decl, fact NCom.prems(1), fact am, fact NCom.hyps(1))
  have m: "J m = Some K" by (rule ri_ctx_restrict_decl, fact NCom.prems(1), fact mm, fact NCom.hyps(2))
  have nf: "n \<notin> dom J" by (rule ri_ctx_extends_absent_small, fact NCom.prems(1), fact NCom.hyps(3))
  have ps: "ri_proc_names P \<subseteq> dom (J(n := Some K))" using names unfolding ri_scope_dom_update by blast
  have graph: "ri_proc_subst (J(n := Some K)) T J T (id(n := m)) RI_X P Q"
    by (rule ri_name_receive_restrict_actual, fact NCom.hyps(4), fact NCom.prems(1), fact nf, fact m, fact ps)
  show ?case by (rule ri_prim.NCom, fact a, fact m, fact nf, fact graph)
next
  case (Spawn G T P k)
  have sub: "ri_proc_names P \<subseteq> dom J" by (fact Spawn.prems(2)[unfolded ri_names_rep])
  show ?case by (rule ri_prim.Spawn, rule ri_proc_wf_restrict_names, fact Spawn.hyps, fact Spawn.prems(1), fact sub)
next
  case (NGTrue G c T P k)
  have ns: "ri_ncond_names c \<subseteq> dom J" and ps: "ri_proc_names P \<subseteq> dom J" using NGTrue.prems(2) unfolding ri_names_ng by blast+
  have guard: "ri_ncond_wf J c" by (rule ri_ncond_restrict, fact NGTrue.prems(1), fact ns, fact NGTrue.hyps(1))
  have wf: "ri_proc_wf J T P" by (rule ri_proc_wf_restrict_names, fact NGTrue.hyps(2), fact NGTrue.prems(1), fact ps)
  have verdict: "ri_nverdict J c = RITrue" unfolding ri_nverdict_def by (fact NGTrue.hyps(3)[unfolded ri_nverdict_def])
  show ?case by (rule ri_prim.NGTrue, fact guard, fact wf, fact verdict)
next
  case (NGFalse G c T P k)
  have ns: "ri_ncond_names c \<subseteq> dom J" and ps: "ri_proc_names P \<subseteq> dom J" using NGFalse.prems(2) unfolding ri_names_ng by blast+
  have guard: "ri_ncond_wf J c" by (rule ri_ncond_restrict, fact NGFalse.prems(1), fact ns, fact NGFalse.hyps(1))
  have wf: "ri_proc_wf J T P" by (rule ri_proc_wf_restrict_names, fact NGFalse.hyps(2), fact NGFalse.prems(1), fact ps)
  have verdict: "ri_nverdict J c = RIFalse" unfolding ri_nverdict_def by (fact NGFalse.hyps(3)[unfolded ri_nverdict_def])
  show ?case by (rule ri_prim.NGFalse, fact guard, fact wf, fact verdict)
next
  case (VGTrue T c G P k)
  have ps: "ri_proc_names P \<subseteq> dom J" by (fact VGTrue.prems(2)[unfolded ri_names_vg])
  show ?case by (rule ri_prim.VGTrue, fact VGTrue.hyps(1), rule ri_proc_wf_restrict_names, fact VGTrue.hyps(2), fact VGTrue.prems(1), fact ps, fact VGTrue.hyps(3))
next
  case (VGFalse T c G P k)
  have ps: "ri_proc_names P \<subseteq> dom J" by (fact VGFalse.prems(2)[unfolded ri_names_vg])
  show ?case by (rule ri_prim.VGFalse, fact VGFalse.hyps(1), rule ri_proc_wf_restrict_names, fact VGFalse.hyps(2), fact VGFalse.prems(1), fact ps, fact VGFalse.hyps(3))
next
  case (VSync k e rs G T u D x P Q)
  have ns: "(atom -` supp e) \<subseteq> dom J" and ps: "ri_proc_names P \<subseteq> dom J"
    using VSync.prems(2) unfolding ri_names_par ri_names_vin by blast+
  have es: "ri_input_names e \<subseteq> dom J" by (fact ns[unfolded ri_input_names_support])
  have ag: "ri_ctx_on G J (supp e)" by (rule ri_ctx_restrict_on_names, fact VSync.prems(1), fact ns)
  have dim: "ri_input_dim J e D" by (rule ri_input_dim_local, fact VSync.hyps(3), fact ag)
  have pay: "ri_payload_resources J T k e u" by (rule ri_payload_restrict_names, fact VSync.hyps(2), fact VSync.prems(1), fact es)
  have adm: "ri_value_adm T (ri_aggregate k e u) D" by (rule ri_aggregate_adm, fact dim, fact pay)
  have graph: "ri_proc_subst J (T(x := Some D)) J T id (RI_X(x := ri_aggregate k e u)) P Q"
    by (rule ri_value_receive_restrict_names, fact VSync.hyps(5), fact VSync.prems(1), fact VSync.hyps(4), fact adm, fact ps)
  show ?case by (rule ri_prim.VSync, fact VSync.hyps(1), fact pay, fact dim, fact VSync.hyps(4), fact graph)
qed

lemma ri_red_strengthen_names:
  assumes r: "ri_red k G T P Q" and ext: "ri_ctx_extends J G" and sub: "ri_proc_names P \<subseteq> dom J"
  shows "ri_red k J T P Q"
  using r ext sub
proof (induction arbitrary: J rule: ri_red.induct)
  case Prim show ?case by (rule ri_red.Prim, rule ri_prim_strengthen_names, fact Prim.hyps, fact Prim.prems(1), fact Prim.prems(2))
next
  case (ActLeft k G T P Q R)
  have ps: "ri_proc_names P \<subseteq> dom J" and rs: "ri_proc_names R \<subseteq> dom J" using ActLeft.prems(2) unfolding ri_names_par by blast+
  show ?case by (rule ri_red.ActLeft, rule ActLeft.IH, fact ActLeft.prems(1), fact ps,
      rule ri_proc_wf_restrict_names, fact ActLeft.hyps(2), fact ActLeft.prems(1), fact rs)
next
  case (ActRight G T R k P Q)
  have ps: "ri_proc_names P \<subseteq> dom J" and rs: "ri_proc_names R \<subseteq> dom J" using ActRight.prems(2) unfolding ri_names_par by blast+
  show ?case by (rule ri_red.ActRight, rule ri_proc_wf_restrict_names, fact ActRight.hyps(1), fact ActRight.prems(1), fact rs,
      rule ActRight.IH, fact ActRight.prems(1), fact ps)
next
  case (ActNew G T a k K P Q)
  have ps: "ri_proc_names P \<subseteq> dom (J(a := Some K))" using ActNew.prems(2) unfolding ri_names_new ri_scope_dom_update by blast
  have ext: "ri_ctx_extends (J(a := Some K)) (G(a := Some K))" by (rule ri_ctx_extends_update_same, fact ActNew.prems(1))
  have fj: "finite (dom J)" by (rule ri_ctx_extends_finite_small, fact ActNew.prems(1), fact ActNew.hyps(1))
  have af: "a \<notin> dom J" by (rule ri_ctx_extends_absent_small, fact ActNew.prems(1), fact ActNew.hyps(3))
  show ?case by (rule ri_red.ActNew, fact fj, fact ActNew.hyps(2), fact af, rule ActNew.IH, fact ext, fact ps)
next
  case (RedCong G T P P' k Q' Q)
  have pre: "ri_sc J T P P'" by (rule ri_sc_strengthen_names, fact RedCong.hyps(1), fact RedCong.prems(1), fact RedCong.prems(2))
  have ps: "ri_proc_names P' \<subseteq> dom J" using RedCong.prems(2) ri_sc_names[OF RedCong.hyps(1)] by metis
  have qs: "ri_proc_names Q' \<subseteq> dom J" by (rule subset_trans, rule ri_red_names_subset, fact RedCong.hyps(2), fact ps)
  have post: "ri_sc J T Q' Q" by (rule ri_sc_strengthen_names, fact RedCong.hyps(3), fact RedCong.prems(1), fact qs)
  show ?case by (rule ri_red.RedCong, fact pre, rule RedCong.IH, fact RedCong.prems(1), fact ps, fact post)
qed

lemma ri_red_star_strengthen_names:
  assumes r: "ri_red_star k G T P Q" and ext: "ri_ctx_extends J G" and sub: "ri_proc_names P \<subseteq> dom J"
  shows "ri_red_star k J T P Q"
  using r
proof (induction rule: rtranclp_induct)
  case base show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step A B)
  have names: "ri_proc_names A \<subseteq> dom J" by (rule subset_trans, rule ri_red_star_names_subset, fact step.hyps(1), fact sub)
  have edge: "ri_red k J T A B" by (rule ri_red_strengthen_names, fact step.hyps(2), fact ext, fact names)
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, fact step.IH, fact edge)
qed

end
