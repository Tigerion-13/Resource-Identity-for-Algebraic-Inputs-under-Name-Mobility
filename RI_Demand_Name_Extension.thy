theory RI_Demand_Name_Extension
  imports RI_Seal_Fill_Provider_Factor
begin

text \<open>Extending the name environment keeps the indexed demand, both
value contexts, and the actual value-substitution graph unchanged. No
condition is imposed on a partial fill's intermediate demand beyond its
original formation in the current environment.\<close>
lemma ri_demand_subjects_declared:
  assumes ok: "ri_demand_ok G T d"
  shows "ri_demand_subjects d \<subseteq> dom G"
proof (rule subsetI)
  fix a assume mem: "a \<in> ri_demand_subjects d"
  from mem obtain z where row: "d z = Some a" unfolding ri_demand_subjects_def by (elim CollectE exE)
  from ok row obtain D where dec: "G a = Some (RIValueKind D)" unfolding ri_demand_ok_def by blast
  show "a \<in> dom G" by (rule domI, fact dec)
qed

lemma ri_demand_fresh_subject:
  assumes ok: "ri_demand_ok G T d" and nf: "n \<notin> dom G"
  shows "n \<notin> ri_demand_subjects d"
proof
  assume mem: "n \<in> ri_demand_subjects d"
  have hit: "n \<in> dom G" by (rule subsetD[OF ri_demand_subjects_declared[OF ok] mem])
  show False by (fact notE[OF nf hit])
qed

lemma ri_demand_ok_name_extend:
  assumes ok: "ri_demand_ok G T d" and nf: "n \<notin> dom G"
  shows "ri_demand_ok (G(n := Some K)) T d"
proof -
  note old = ok[unfolded ri_demand_ok_def]
  have rows: "\<forall>z a. d z = Some a \<longrightarrow> (\<exists>D. (G(n := Some K)) a = Some (RIValueKind D))"
  proof (intro allI impI)
    fix z a assume row: "d z = Some a"
    from old row obtain D where dec: "G a = Some (RIValueKind D)" by blast
    have dec_big: "(G(n := Some K)) a = Some (RIValueKind D)"
      by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, fact nf, fact dec)
    show "\<exists>D. (G(n := Some K)) a = Some (RIValueKind D)" by (rule exI[where x=D], fact dec_big)
  qed
  show ?thesis unfolding ri_demand_ok_def
    by (rule conjI, fact old[THEN conjunct1], rule conjI, fact old[THEN conjunct2, THEN conjunct1], fact rows)
qed

lemma ri_demand_target_extend_name:
  assumes ok: "ri_demand_ok G T d" and nf: "n \<notin> dom G"
  shows "ri_demand_target (G(n := Some K)) T d = ri_demand_target G T d"
  by (rule ri_demand_target_name_update_avoids, rule ri_demand_fresh_subject, fact ok, fact nf)

lemma ri_value_graph_extend_name:
  assumes graph: "ri_proc_subst G T G U id s P Q" and nf: "n \<notin> dom G"
  shows "ri_proc_subst (G(n := Some K)) T (G(n := Some K)) U id s P Q"
proof -
  note pair_at = ri_proc_subst_pair[OF graph]
  note fin_at = ri_subst_pair_finite[OF pair_at]
  have pair_big: "ri_subst_pair (G(n := Some K)) T (G(n := Some K)) U id s"
    unfolding ri_subst_pair_def
    by (rule conjI, rule ri_typed_map_id, rule ri_ctx_update_finite, fact fin_at(1), fact ri_subst_pair_value[OF pair_at])
  have ext_at: "ri_ctx_extends G (G(n := Some K))" by (rule ri_ctx_fresh_extend, fact nf)
  show ?thesis by (rule ri_proc_subst_context_extension, fact graph, fact pair_big, fact ext_at,
      simp add: ri_ctx_extends_def, fact ext_at, simp add: ri_ctx_extends_def, simp add: ri_maps_agree_def)
qed

lemma ri_demand_sc_extend_name:
  assumes sc_at: "ri_sc G T P Q" and nf: "n \<notin> dom G"
  shows "ri_sc (G(n := Some K)) T P Q"
proof -
  note fin_at = ri_sc_finite[OF sc_at]
  show ?thesis by (rule ri_sc_weaken, fact sc_at, rule ri_ctx_update_finite,
      fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
qed

lemma ri_demand_formationI:
  fixes G :: "'d::fs ri_nctx"
  assumes pw: "ri_proc_wf G T P" and ok: "ri_demand_ok G T d" and ne: "dom d \<noteq> {}"
    and qw: "ri_proc_wf G (ri_demand_target G T d) Q"
  shows "ri_lts_ok G T P (RIADemand d) Q"
  unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
  by (rule conjI, fact pw, rule conjI, rule conjI, fact ok, fact ne, fact qw)

lemma ri_demand_formation_extend_name:
  fixes G :: "'d::fs ri_nctx"
  assumes form: "ri_lts_ok G T P (RIADemand d) Q" and nf: "n \<notin> dom G"
  shows "ri_lts_ok (G(n := Some K)) T P (RIADemand d) Q"
proof -
  note label_at = ri_lts_ok_label[OF form, unfolded ri_action_wf.simps]
  note ok = label_at[THEN conjunct1]
  have tgt_eq: "ri_demand_target (G(n := Some K)) T d = ri_demand_target G T d"
    by (rule ri_demand_target_extend_name, fact ok, fact nf)
  note qw = ri_lts_ok_target[OF form, unfolded ri_action_nctx.simps ri_action_vctx.simps]
  show ?thesis by (rule ri_demand_formationI, rule ri_owner_weaken_one, fact ri_lts_ok_source[OF form], fact nf,
      rule ri_demand_ok_name_extend, fact ok, fact nf, fact label_at[THEN conjunct2],
      unfold tgt_eq, rule ri_owner_weaken_one, fact qw, fact nf)
qed

lemma ri_demand_extend_vin:
  fixes G :: "'d::fs ri_nctx"
  assumes dim: "ri_input_dim G e D" and xf: "x \<notin> dom T" and inj: "inj_on z (ri_resources k e)"
    and fresh: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and graph: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
    and form: "ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q"
    and nf: "n \<notin> dom G"
  shows "ri_lts k (G(n := Some K)) T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q"
proof -
  let ?d = "ri_canonical_demand k e z"
  have tgt_eq: "ri_demand_target (G(n := Some K)) T ?d = ri_demand_target G T ?d"
    by (rule ri_demand_target_extend_name, rule ri_lts_ok_demand_ok, fact form, fact nf)
  have graph_big: "ri_proc_subst (G(n := Some K)) (T(x := Some D)) (G(n := Some K))
      (ri_demand_target (G(n := Some K)) T ?d) id (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
    unfolding tgt_eq by (rule ri_value_graph_extend_name, fact graph, fact nf)
  show ?thesis by (rule ri_lts.LVIn, rule ri_input_dim_weaken, fact dim, rule ri_ctx_fresh_extend, fact nf,
      fact xf, fact inj, fact fresh, fact graph_big, rule ri_demand_formation_extend_name, fact form, fact nf)
qed

lemma ri_demand_extend_fill:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_lts k G T P (RIADemand d) A"
    and child: "ri_lts k (G(n := Some K)) T P (RIADemand d) A"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc_at: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) A R"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
    and nf: "n \<notin> dom G"
  shows "ri_lts k (G(n := Some K)) T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
proof -
  let ?r = "ri_demand_restrict d (dom d - set js)"
  note ok = ri_lts_demand_ok[OF st]
  have eq_d: "ri_demand_target (G(n := Some K)) T d = ri_demand_target G T d"
    by (rule ri_demand_target_extend_name, fact ok, fact nf)
  have eq_r: "ri_demand_target (G(n := Some K)) T ?r = ri_demand_target G T ?r"
    by (rule ri_demand_target_extend_name, rule ri_demand_ok_restrict, fact ok, fact nf)
  have graph_big: "ri_proc_subst (G(n := Some K)) (ri_demand_target (G(n := Some K)) T d) (G(n := Some K))
      (ri_demand_target (G(n := Some K)) T ?r) id (ri_demand_subst (set js) u) A R"
    unfolding eq_d eq_r by (rule ri_value_graph_extend_name, fact graph, fact nf)
  show ?thesis by (rule ri_lts.LVFill, fact child, fact dist, fact ne, fact proper,
      rule ri_demand_assignment_name_extend, fact pay, fact nf, rule ri_demand_sc_extend_name, fact sc_at, fact nf,
      fact graph_big, rule ri_demand_formation_extend_name, fact form, fact nf)
qed

end
