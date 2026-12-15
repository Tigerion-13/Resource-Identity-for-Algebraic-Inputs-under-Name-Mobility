theory RI_R6_Uniform_Completion
  imports "RI_EXT6_Boundary.RI_EXT6_Operational"
begin

text \<open>The receive graph for V-In is chosen before any payload. The
partial fill then depends only on the fixed internal assignment. Reuse
that very graph for every full extension, not merely an equivalent
residual selected after seeing an external assignment.\<close>

lemma r6_canonical_step_graph:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dim: "ri_input_dim G e D" and ft: "finite (dom T)"
    and fresh: "x \<notin> dom T" and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and wf: "ri_proc_wf G (T(x := Some D)) P"
    and de: "d = ri_canonical_demand k e z"
  shows "\<exists>A. ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T d) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P A \<and>
    ri_lts k G T (RIPVIn e x P) (RIADemand d) A"
proof -
  have fg: "finite (dom G)" by (rule ri_proc_wf_finite[THEN conjunct1], fact wf)
  have fr0: "z ` ri_resources k e \<inter> dom T = {}" using fr by auto
  have ok: "ri_demand_ok G T d" unfolding de by (rule ri_canonical_demand_ok, fact dim, fact inj, fact fr0)
  have ex: "\<exists>A. ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T d) id
    (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P A"
    unfolding de by (rule ri_canonical_receive_exists, fact dim, fact ft, fact inj, fact fr, fact wf)
  from ex obtain A where first: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T d) id
    (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P A" by (elim exE)
  have wa: "ri_proc_wf G (ri_demand_target G T d) A" by (rule ri_proc_subst_target, fact first)
  have wi: "ri_proc_wf G T (RIPVIn e x P)" by (rule ri_proc_wf.WFVIn, fact fg, fact ft, fact dim, fact fresh, fact wf)
  have ne: "dom d \<noteq> {}" unfolding de by (rule ri_canonical_demand_nonempty)
  have form: "ri_lts_ok G T (RIPVIn e x P) (RIADemand d) A"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact wi, rule conjI, rule conjI, fact ok, fact ne, fact wa)
  have step: "ri_lts k G T (RIPVIn e x P) (RIADemand d) A"
    unfolding de by (rule ri_lts.LVIn, fact dim, fact fresh, fact inj, fact fr,
      fact first[unfolded de], fact form[unfolded de])
  show ?thesis by (rule exI[where x=A], rule conjI, fact first, fact step)
qed

lemma r6_fixed_partial_graph:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes step: "ri_lts k G T P (RIADemand d) A"
    and ds: "distinct js" and proper: "set js \<subset> dom d"
    and pa: "ri_demand_assignment G T (ri_demand_restrict d (set js)) a"
    and sc: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) a js) Q')"
    and be: "b = ri_demand_restrict d (dom d - set js)"
  shows "\<exists>C. ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T b) id
      (ri_demand_subst (set js) a) A C \<and>
    ri_lts k G T (RIPPar P Q) (RIADemand b) (RIPPar C Q')"
proof (cases "js = []")
  case True
  have empty: "set js = {}" using True by simp
  have rem: "dom d - set js = dom d" using empty by simp
  have bd: "b = d" unfolding be rem by (rule ri_demand_restrict_all)
  have ww0: "ri_proc_wf (ri_action_nctx G (RIADemand d)) (ri_action_vctx G T (RIADemand d)) A"
    by (rule ri_lts_subject, fact step)
  have ww: "ri_proc_wf G (ri_demand_target G T d) A"
    by (fact ww0[unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have first: "ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T b) id
      (ri_demand_subst (set js) a) A A"
    unfolding bd empty ri_demand_subst_empty by (rule ri_proc_subst_identity, fact ww)
  have sc0: "ri_sc G T Q (RIPPar RIPZero Q')"
    by (fact sc[unfolded True ri_demand_providers_def ri_test_list.simps])
  have wf0: "ri_proc_wf G T (RIPPar RIPZero Q')" by (rule ri_sc_target, fact sc0)
  have z0: "ri_proc_wf G T RIPZero" by (rule ri_completion_wf_par_components[THEN conjunct1], fact wf0)
  have q0: "ri_proc_wf G T Q'" by (rule ri_completion_wf_par_components[THEN conjunct2], fact wf0)
  have comm: "ri_sc G T (RIPPar RIPZero Q') (RIPPar Q' RIPZero)" by (rule ri_sc_par_comm_wf, fact z0, fact q0)
  have un: "ri_sc G T (RIPPar Q' RIPZero) Q'" by (rule ri_sc_par_unit, fact q0)
  have sc1: "ri_sc G T Q Q'" by (rule ri_sc.SCTrans, fact sc0, rule ri_sc.SCTrans, fact comm, fact un)
  have wp: "ri_proc_wf G T P" by (rule ri_lts_source, fact step)
  have pre: "ri_sc G T (RIPPar P Q) (RIPPar P Q')" by (rule ri_sc_par_right, fact wp, fact sc1)
  have par: "ri_lts k G T (RIPPar P Q') (RIADemand d) (RIPPar A Q')"
    by (rule ri_lts_par_intro, fact step, fact q0)
  have par_wf: "ri_proc_wf (ri_action_nctx G (RIADemand d)) (ri_action_vctx G T (RIADemand d)) (RIPPar A Q')"
    by (rule ri_lts_subject, fact par)
  have post: "ri_sc G (ri_demand_target G T d) (RIPPar A Q') (RIPPar A Q')"
    by (rule ri_sc.SCRef, fact par_wf[unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have out: "ri_lts k G T (RIPPar P Q) (RIADemand b) (RIPPar A Q')"
    unfolding bd by (rule ri_boundary_lts_cong, fact par, fact pre,
      unfold ri_action_nctx.simps ri_action_vctx.simps, fact post)
  show ?thesis by (rule exI[where x=A], rule conjI, fact first, fact out)
next
  case False
  have ne: "set js \<noteq> {}" using False by simp
  show ?thesis unfolding be by (rule ri_lts_vfill_exists, fact step, fact ds, fact ne, fact proper, fact pa, fact sc)
qed

lemma r6_canonical_complete_graph:
  assumes ok: "ri_demand_ok G T d" and ft: "finite (dom T)"
    and de: "d = ri_canonical_demand k e z"
    and first: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T d) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P A"
    and pay: "ri_demand_assignment G T d w"
  shows "\<exists>R. ri_proc_subst G (T(x := Some D)) G T id
      (RI_X(x := ri_aggregate k e (w \<circ> z))) P R \<and>
    ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) w) A R"
proof -
  have wa: "ri_proc_wf G (ri_demand_target G T d) A" by (rule ri_proc_subst_target, fact first)
  have ex: "\<exists>R. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) w) A R"
    by (rule ri_demand_full_total, fact ok, fact pay, fact wa, fact ft)
  from ex obtain R where full: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) w) A R"
    by (elim exE)
  have recv: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e (w \<circ> z))) P R"
    by (rule ri_canonical_full_receive[where z=z], fact ok[unfolded de], fact first[unfolded de], fact full[unfolded de])
  show ?thesis by (rule exI[where x=R], rule conjI, fact recv, fact full)
qed

text \<open>The existential residual is outside the universal quantifier.
The internal assignment is fixed only on the selected binder indices.
No complete extension is needed for the existence of this residual.\<close>
theorem ri_r6_boundary_uniform:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dim: "ri_input_dim G e D" and ft: "finite (dom T)"
    and fresh: "x \<notin> dom T" and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and wf: "ri_proc_wf G (T(x := Some D)) P"
    and de: "d = ri_canonical_demand k e z"
    and be: "b = ri_demand_restrict d (dom d - set js)"
    and ds: "distinct js" and proper: "set js \<subset> dom d"
    and pa: "ri_demand_assignment G T (ri_demand_restrict d (set js)) a"
    and sc: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) a js) Q')"
  shows "\<exists>B. ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) B \<and>
    (\<forall>w. ri_demand_assignment G T d w \<longrightarrow> (\<forall>y\<in>set js. w y = a y) \<longrightarrow>
      (\<exists>R. ri_proc_subst G (T(x := Some D)) G T id
          (RI_X(x := ri_aggregate k e (w \<circ> z))) P R \<and>
        ri_proc_subst G (ri_demand_target G T b) G T id
          (ri_demand_subst (dom b) w) B (RIPPar R Q')))"
proof -
  have fr0: "z ` ri_resources k e \<inter> dom T = {}" using fr by auto
  have ok: "ri_demand_ok G T d" unfolding de by (rule ri_canonical_demand_ok, fact dim, fact inj, fact fr0)
  have bok: "ri_demand_ok G T b" unfolding be by (rule ri_demand_ok_restrict, fact ok)
  have sub: "set js \<subseteq> dom d" by (rule ri_completion_proper_subset, fact proper)
  have wp: "ri_proc_wf G T (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) a js) Q')"
    by (rule ri_sc_target, fact sc)
  have wq: "ri_proc_wf G T Q'" by (rule ri_completion_wf_par_components[THEN conjunct2], fact wp)
  have ex: "\<exists>A. ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T d) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P A \<and>
    ri_lts k G T (RIPVIn e x P) (RIADemand d) A"
    by (rule r6_canonical_step_graph, fact dim, fact ft, fact fresh, fact inj, fact fr, fact wf, fact de)
  from ex obtain A where first: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T d) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P A"
    and step: "ri_lts k G T (RIPVIn e x P) (RIADemand d) A" by (elim exE conjE)
  have part_ex: "\<exists>C. ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T b) id
      (ri_demand_subst (set js) a) A C \<and>
    ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) (RIPPar C Q')"
    by (rule r6_fixed_partial_graph, fact step, fact ds, fact proper, fact pa, fact sc, fact be)
  from part_ex obtain C where part: "ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T b) id
      (ri_demand_subst (set js) a) A C"
    and out: "ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) (RIPPar C Q')" by (elim exE conjE)
  show ?thesis
  proof (rule exI[where x="RIPPar C Q'"], rule conjI, fact out, intro allI impI)
    fix w assume pay: "ri_demand_assignment G T d w" and ag: "\<forall>y\<in>set js. w y = a y"
    have eq: "ri_demand_subst (set js) a = ri_demand_subst (set js) w"
    proof (rule ri_demand_subst_on_agree)
      fix y assume y: "y \<in> set js"
      have e: "w y = a y" by (rule ag[THEN bspec[where x=y]], fact y)
      show "a y = w y" by (rule sym, fact e)
    qed
    have part': "ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T b) id
      (ri_demand_subst (set js) w) A C" by (fact part[unfolded eq])
    have all_ex: "\<exists>R. ri_proc_subst G (T(x := Some D)) G T id
        (RI_X(x := ri_aggregate k e (w \<circ> z))) P R \<and>
      ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) w) A R"
      by (rule r6_canonical_complete_graph, fact ok, fact ft, fact de, fact first, fact pay)
    from all_ex obtain R where recv: "ri_proc_subst G (T(x := Some D)) G T id
        (RI_X(x := ri_aggregate k e (w \<circ> z))) P R"
      and full: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) w) A R"
      by (elim exE conjE)
    have rest: "ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) w) C R"
      unfolding be by (rule ri_boundary_partial_full_graph, fact ok, fact sub, fact pay, fact part'[unfolded be], fact full)
    have bp: "ri_demand_assignment G T b w" unfolding be by (rule ri_demand_assignment_restrict, fact pay)
    have graph: "ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) w) (RIPPar C Q') (RIPPar R Q')"
      by (rule ri_demand_full_par, fact rest, fact bok, fact bp, fact wq)
    show "\<exists>R. ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e (w \<circ> z))) P R \<and>
      ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) w) (RIPPar C Q') (RIPPar R Q')"
      by (rule exI[where x=R], rule conjI, fact recv, fact graph)
  qed
qed

text \<open>In particular every admissible assignment to the actual residual
can be used. The merged full assignment fixes the internal slots.\<close>
theorem ri_r6_boundary_uniform_external:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dim: "ri_input_dim G e D" and ft: "finite (dom T)"
    and fresh: "x \<notin> dom T" and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and wf: "ri_proc_wf G (T(x := Some D)) P"
    and de: "d = ri_canonical_demand k e z"
    and be: "b = ri_demand_restrict d (dom d - set js)"
    and ds: "distinct js" and proper: "set js \<subset> dom d"
    and pa: "ri_demand_assignment G T (ri_demand_restrict d (set js)) a"
    and sc: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) a js) Q')"
  shows "\<exists>B. ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) B \<and>
    (\<forall>v. ri_demand_assignment G T b v \<longrightarrow>
      (\<exists>R. ri_proc_subst G (T(x := Some D)) G T id
          (RI_X(x := ri_aggregate k e ((\<lambda>y. if y \<in> set js then a y else v y) \<circ> z))) P R \<and>
        ri_proc_subst G (ri_demand_target G T b) G T id
          (ri_demand_subst (dom b) v) B (RIPPar R Q') \<and>
        (\<forall>zs. distinct zs \<longrightarrow> set zs = dom b \<longrightarrow>
          ri_red k G T (RIPPar (ri_demand_providers b v zs) (RIPPar (RIPVIn e x P) Q)) (RIPPar R Q'))))"
proof -
  have ex: "\<exists>B. ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) B \<and>
    (\<forall>w. ri_demand_assignment G T d w \<longrightarrow> (\<forall>y\<in>set js. w y = a y) \<longrightarrow>
      (\<exists>R. ri_proc_subst G (T(x := Some D)) G T id
          (RI_X(x := ri_aggregate k e (w \<circ> z))) P R \<and>
        ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) w) B (RIPPar R Q')))"
    by (rule ri_r6_boundary_uniform, fact dim, fact ft, fact fresh, fact inj, fact fr, fact wf, fact de, fact be, fact ds, fact proper, fact pa, fact sc)
  from ex obtain B where out: "ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) B"
    and uni: "\<forall>w. ri_demand_assignment G T d w \<longrightarrow> (\<forall>y\<in>set js. w y = a y) \<longrightarrow>
      (\<exists>R. ri_proc_subst G (T(x := Some D)) G T id
          (RI_X(x := ri_aggregate k e (w \<circ> z))) P R \<and>
        ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) w) B (RIPPar R Q'))"
    by (elim exE conjE)
  have sub: "set js \<subseteq> dom d" by (rule ri_completion_proper_subset, fact proper)
  show ?thesis
  proof (rule exI[where x=B], rule conjI, fact out, intro allI impI)
    fix v assume pv: "ri_demand_assignment G T b v"
    let ?w = "\<lambda>y. if y \<in> set js then a y else v y"
    have full: "ri_demand_assignment G T d ?w"
      by (rule ri_demand_full_restrict_merge, fact sub, fact pa, fact pv[unfolded be])
    have ag: "\<forall>y\<in>set js. ?w y = a y" by simp
    have rex: "\<exists>R. ri_proc_subst G (T(x := Some D)) G T id
          (RI_X(x := ri_aggregate k e (?w \<circ> z))) P R \<and>
        ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) ?w) B (RIPPar R Q')"
      by (rule mp[where P="\<forall>y\<in>set js. ?w y = a y"],
          rule mp[where P="ri_demand_assignment G T d ?w"],
          rule uni[THEN spec[where x="?w"]], fact full, fact ag)
    from rex obtain R where recv: "ri_proc_subst G (T(x := Some D)) G T id
          (RI_X(x := ri_aggregate k e (?w \<circ> z))) P R"
      and graph: "ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) ?w) B (RIPPar R Q')"
      by (elim exE conjE)
    have dom_b: "dom b = dom d - set js" unfolding be by (rule ri_demand_full_remainder)
    have eq: "ri_demand_subst (dom b) ?w = ri_demand_subst (dom b) v"
    proof (rule ri_demand_subst_on_agree)
      fix y assume y: "y \<in> dom b"
      have no: "y \<notin> set js" using y unfolding dom_b by auto
      show "?w y = v y" by (simp only: no if_False)
    qed
    have graph': "ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) v) B (RIPPar R Q')"
      by (fact graph[unfolded eq])
    have red: "\<forall>zs. distinct zs \<longrightarrow> set zs = dom b \<longrightarrow>
          ri_red k G T (RIPPar (ri_demand_providers b v zs) (RIPPar (RIPVIn e x P) Q)) (RIPPar R Q')"
    proof (intro allI impI)
      fix zs assume dz: "distinct zs" and sz: "set zs = dom b"
      show "ri_red k G T (RIPPar (ri_demand_providers b v zs) (RIPPar (RIPVIn e x P) Q)) (RIPPar R Q')"
        by (rule ri_lts_demand_full_red, fact out, fact pv, fact dz, fact sz, fact graph')
    qed
    show "\<exists>R. ri_proc_subst G (T(x := Some D)) G T id
          (RI_X(x := ri_aggregate k e (?w \<circ> z))) P R \<and>
        ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) v) B (RIPPar R Q') \<and>
        (\<forall>zs. distinct zs \<longrightarrow> set zs = dom b \<longrightarrow>
          ri_red k G T (RIPPar (ri_demand_providers b v zs) (RIPPar (RIPVIn e x P) Q)) (RIPPar R Q'))"
      by (rule exI[where x=R], rule conjI, fact recv, rule conjI, fact graph', fact red)
  qed
qed

end
