theory RI_Pack_Actual_Discharge
  imports RI_Pack_Fresh_Public_Inputs
begin

text \<open>Actual substitution square for the entire Pack. This is a graph
  theorem, not a claim that EWBC already preserves the substitution.\<close>
lemma ri_pack_restrict_act_wf:
  fixes J :: "'d::fs ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
  shows "ri_act_wf J T (map (\<lambda>h. RIANew (c h) (the (H h))) hs) (ri_pack_open_env J H c hs) T"
  using fj dist inj dis decl
proof (induction hs arbitrary: J)
  case Nil show ?case by (simp only: list.map ri_pack_open_env.simps, rule ri_act_wf.AHole, fact Nil.prems(1), fact ft)
next
  case (Cons h hs)
  obtain K where hk: "H h = Some K" using Cons.prems(5) by (cases "H h") auto
  let ?J = "J(c h := Some K)"
  have nf: "c h \<notin> dom J" using Cons.prems(4) by auto
  have dt: "distinct hs" and ht: "h \<notin> set hs" using Cons.prems(2) by simp_all
  have it: "inj_on c (set hs)" using Cons.prems(3) unfolding inj_on_def by auto
  have notin_at: "c h \<notin> c ` set hs" using Cons.prems(3) ht unfolding inj_on_def by auto
  have dis_tail: "c ` set hs \<inter> dom ?J = {}" using Cons.prems(4) notin_at by auto
  have decl_tail: "\<forall>j\<in>set hs. H j \<noteq> None" using Cons.prems(5) by simp
  have big: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have inner: "ri_act_wf ?J T (map (\<lambda>h. RIANew (c h) (the (H h))) hs) (ri_pack_open_env ?J H c hs) T"
    by (rule Cons.IH, fact big, fact dt, fact it, fact dis_tail, fact decl_tail)
  have outer_at: "ri_act_wf J T (RIANew (c h) K # map (\<lambda>h. RIANew (c h) (the (H h))) hs) (ri_pack_open_env ?J H c hs) T"
    by (rule ri_act_wf.ANew, fact Cons.prems(1), fact ft, fact nf, fact inner)
  show ?case using outer_at by (simp only: list.map ri_pack_open_env.simps hk option.sel)
qed

lemma ri_pack_restrict_act_plug:
  "ri_act_plug (map (\<lambda>h. RIANew (c h) (the (H h))) hs) W = ri_pack_restrict H c hs W"
  by (induction hs) (simp_all only: list.map ri_act_plug.simps ri_pack_restrict.simps)

lemma ri_pack_process_act_plug:
  "ri_act_plug (map (\<lambda>h. RIANew (c h) (the (H h))) hs @ [RIAParR (ri_pack_outputs c t hs)]) P = ri_pack_process H c t hs P"
  unfolding ri_act_plug_append ri_act_plug.simps ri_pack_restrict_act_plug ri_pack_process_def by (rule refl)

lemma ri_pack_process_act_wf:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
  shows "ri_act_wf (ri_pack_env G H t) T
    (map (\<lambda>h. RIANew (c h) (the (H h))) hs @ [RIAParR (ri_pack_outputs c t hs)])
    (ri_pack_open_env (ri_pack_env G H t) H c hs) T"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  note lay = ri_pack_open_layout[OF cp tok dist sets]
  have outer_at: "ri_act_wf ?J T (map (\<lambda>h. RIANew (c h) (the (H h))) hs) ?L T"
    by (rule ri_pack_restrict_act_wf, fact lay(1), fact lay(2), fact dist, fact lay(3), fact lay(4), fact lay(5))
  have fw: "ri_proc_wf ?L T (ri_pack_outputs c t hs :: 'd ri_proc)"
    by (rule ri_pack_outputs_wf, fact lay(6), fact lay(2), fact lay(8))
  have inner: "ri_act_wf ?L T [RIAParR (ri_pack_outputs c t hs)] ?L T"
    by (rule ri_act_wf.ARight, fact fw, rule ri_act_wf.AHole, fact lay(6), fact lay(2))
  show ?thesis by (rule ri_act_append[where H="?L" and U=T
      and A="map (\<lambda>h. RIANew (c h) (the (H h))) hs" and B="[RIAParR (ri_pack_outputs c t hs)]"], fact outer_at, fact inner)
qed

lemma ri_pack_value_pair:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
  shows "ri_subst_pair G (T(x := Some D)) G T id (RI_X(x := v))"
  unfolding ri_subst_pair_def
  by (rule conjI, rule ri_typed_map_id, fact fg, rule ri_value_receive_map, fact ft, fact xf, fact adm)

lemma ri_pack_value_passive:
  assumes wf: "ri_proc_wf G T P" and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
  shows "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P P"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have pair_at: "ri_subst_pair G (T(x := Some D)) G T id (RI_X(x := v))"
    by (rule ri_pack_value_pair, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact xf, fact adm)
  have ext_at: "ri_ctx_extends T (T(x := Some D))" by (rule ri_ctx_fresh_extend, fact xf)
  have agree_at: "ri_maps_agree G T id RI_X id (RI_X(x := v))" using xf unfolding ri_maps_agree_def by (auto simp: fun_upd_apply)
  show ?thesis
    by (rule ri_proc_subst_context_extension, rule ri_proc_subst_identity, fact wf, fact pair_at,
      simp add: ri_ctx_extends_def, fact ext_at, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, fact agree_at)
qed

lemma ri_pack_value_receive_context:
  assumes ctx: "ri_act_wf G T C J U" and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and graph: "ri_proc_subst J (U(x := Some D)) J U id (RI_X(x := v)) A B"
  shows "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) (ri_act_plug C A) (ri_act_plug C B)"
  using ctx xf adm graph
proof (induction rule: ri_act_wf.induct)
  case AHole show ?case unfolding ri_act_plug.simps by (fact AHole.prems(3))
next
  case (ALeft G T C J U P)
  have inner: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) (ri_act_plug C A) (ri_act_plug C B)"
    by (rule ALeft.IH, fact ALeft.prems(1), fact ALeft.prems(2), fact ALeft.prems(3))
  have pg: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P P"
    by (rule ri_pack_value_passive, fact ALeft.hyps(2), fact ALeft.prems(1), fact ALeft.prems(2))
  show ?case unfolding ri_act_plug.simps by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, fact inner, fact inner, fact pg)
next
  case (ARight G T P C J U)
  have inner: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) (ri_act_plug C A) (ri_act_plug C B)"
    by (rule ARight.IH, fact ARight.prems(1), fact ARight.prems(2), fact ARight.prems(3))
  have pg: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P P"
    by (rule ri_pack_value_passive, fact ARight.hyps(1), fact ARight.prems(1), fact ARight.prems(2))
  show ?case unfolding ri_act_plug.simps by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, fact inner, fact pg, fact inner)
next
  case (ANew G T r L C J U)
  have inner: "ri_proc_subst (G(r := Some L)) (T(x := Some D)) (G(r := Some L)) T id (RI_X(x := v)) (ri_act_plug C A) (ri_act_plug C B)"
    by (rule ANew.IH, fact ANew.prems(1), fact ANew.prems(2), fact ANew.prems(3))
  have map_eq: "(id(r := r)) = id" by (rule ext, simp add: fun_upd_apply)
  have pair_at: "ri_subst_pair G (T(x := Some D)) G T id (RI_X(x := v))"
    by (rule ri_pack_value_pair, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.prems(1), fact ANew.prems(2))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_subst.PSNew, fact pair_at, fact ANew.hyps(3), fact ANew.hyps(3), unfold map_eq, fact inner)
qed

text \<open>Public discharge commutes with the fixed Pack at every finite
  handle world, retaining the actual noninjective graph and the prescribed
  result. The trigger chart is fresh in the source, not only the target.\<close>
theorem ri_pack_actual_public_discharge:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep (G(n := Some K)) H T c P"
    and nf: "n \<notin> dom G" and dec: "G b = Some K"
    and tc: "ri_chart_ok (ri_chart_env (G(n := Some K)) H c) H t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and graph: "ri_public_discharge_raw G H T n K b c P A"
  shows "ri_proc_subst (ri_pack_env (G(n := Some K)) H t) T (ri_pack_env G H t) T
    (id(n := b)) RI_X (ri_pack_process H c t hs P) (ri_pack_process H c t hs A)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?E = "ri_chart_env G H c"
  let ?L = "ri_pack_open_env ?J H c hs"
  let ?C = "map (\<lambda>h. RIANew (c h) (the (H h))) hs @ [RIAParR (ri_pack_outputs c t hs :: 'd ri_proc)]"
  have ca: "ri_config_rep G H T c A" by (rule ri_public_discharge_raw_endpoint, fact nf, fact cp, fact graph)
  have chart: "ri_chart_ok (G(n := Some K)) H c" by (rule ri_config_rep_chart, fact cp)
  have ext: "ri_ctx_extends ?E (ri_chart_env (G(n := Some K)) H c)"
    by (rule ri_chart_public_env_extends, rule ri_ctx_fresh_extend, fact nf, fact chart)
  have tc_small: "ri_chart_ok ?E H t" by (rule ri_chart_public_shrink, fact ext, fact tc)
  have tok: "ri_pack_trigger_ok G H c A A t" by (rule ri_pack_trigger_chart[OF ca ca, THEN iffD2], fact tc_small)
  note lay = ri_pack_open_layout[OF ca tok dist sets]
  have nmem: "n \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
  have nt: "n \<notin> t ` dom H" using tc nmem unfolding ri_chart_ok_def ri_chart_env_dom by blast
  have nc: "n \<notin> c ` set hs" using chart nmem unfolding ri_chart_ok_def sets by blast
  have nj: "n \<notin> dom ?J" using nf nt unfolding ri_pack_env_dom by blast
  have le: "?L n = ?J n" by (rule ri_pack_open_outside, fact nc)
  have jnone: "?J n = None" using nj unfolding dom_def by simp
  have lnone: "?L n = None" by (rule trans, fact le, fact jnone)
  have nl: "n \<notin> dom ?L" using lnone unfolding dom_def by simp
  have bm: "b \<in> dom G" by (rule domI, fact dec)
  have tb: "b \<notin> t ` dom H" using tc_small bm unfolding ri_chart_ok_def ri_chart_env_dom by blast
  have bj: "?J b = Some K" unfolding ri_pack_env_def using tb dec by simp
  have be: "?E b = Some K" by (rule trans, rule ri_chart_public_at, fact bm, fact dec)
  have bl: "?L b = Some K" by (rule ri_ctx_extends_at, fact lay(7), fact be)
  have big: "ri_proc_subst (?L(n := Some K)) T ?L T (id(n := b)) RI_X P A"
    by (rule ri_name_receive_weaken, fact graph[unfolded ri_public_discharge_raw_def], fact lay(6), fact lay(2), fact lay(7),
      simp add: ri_ctx_extends_def, fact nl, fact bl)
  have ctx: "ri_act_wf ?J T ?C ?L T" by (rule ri_pack_process_act_wf, fact ca, fact tok, fact dist, fact sets)
  have full: "ri_proc_subst (?J(n := Some K)) T ?J T (id(n := b)) RI_X (ri_act_plug ?C P) (ri_act_plug ?C A)"
    by (rule ri_causal_receive_context[where J="?L" and U=T], fact ctx, fact nl, fact bj, fact big)
  have env: "ri_pack_env (G(n := Some K)) H t = ?J(n := Some K)" by (rule ri_pack_env_update_outside, fact nt)
  show ?thesis unfolding env by (fact full[unfolded ri_pack_process_act_plug])
qed

theorem ri_pack_actual_value_discharge:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H (T(x := Some D)) c P"
    and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and tc: "ri_chart_ok (ri_chart_env G H c) H t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and graph: "ri_value_discharge_raw G H T x D v c P A"
  shows "ri_proc_subst (ri_pack_env G H t) (T(x := Some D)) (ri_pack_env G H t) T
    id (RI_X(x := v)) (ri_pack_process H c t hs P) (ri_pack_process H c t hs A)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  let ?C = "map (\<lambda>h. RIANew (c h) (the (H h))) hs @ [RIAParR (ri_pack_outputs c t hs :: 'd ri_proc)]"
  have ca: "ri_config_rep G H T c A" by (rule ri_value_discharge_raw_endpoint, fact xf, fact cp, fact graph)
  have tok: "ri_pack_trigger_ok G H c A A t" by (rule ri_pack_trigger_chart[OF ca ca, THEN iffD2], fact tc)
  note lay = ri_pack_open_layout[OF ca tok dist sets]
  have big: "ri_proc_subst ?L (T(x := Some D)) ?L T id (RI_X(x := v)) P A"
    by (rule ri_value_receive_weaken, fact graph[unfolded ri_value_discharge_raw_def], fact lay(6), fact lay(2), fact lay(7),
      simp add: ri_ctx_extends_def, fact xf, fact adm)
  have ctx: "ri_act_wf ?J T ?C ?L T" by (rule ri_pack_process_act_wf, fact ca, fact tok, fact dist, fact sets)
  have full: "ri_proc_subst ?J (T(x := Some D)) ?J T id (RI_X(x := v)) (ri_act_plug ?C P) (ri_act_plug ?C A)"
    by (rule ri_pack_value_receive_context[where J="?L" and U=T], fact ctx, fact xf, fact adm, fact big)
  show ?thesis by (fact full[unfolded ri_pack_process_act_plug])
qed

end
