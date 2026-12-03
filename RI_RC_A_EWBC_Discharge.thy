theory RI_RC_A_EWBC_Discharge
  imports RI_RC_A_Beta_Candidate
begin

text \<open>The two remaining beta contracts are explicit propositions, not
assumed facts of HOL. The following consumer theorems are conditional on those contracts.
They use the already proved unconditional Root Soundness, exact context
closure, symmetry and transitivity; no converse to Soundness is used.\<close>

definition ri_rc_a_nbeta_contract :: "ri_discipline \<Rightarrow> 'd::fs itself \<Rightarrow> bool" where
  "ri_rc_a_nbeta_contract k _ \<longleftrightarrow>
    (\<forall>(G::'d ri_nctx) T d b n K P A.
      n \<notin> dom G \<longrightarrow> d \<notin> dom G \<longrightarrow> d \<noteq> n \<longrightarrow>
      G b = Some K \<longrightarrow>
      ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A \<longrightarrow>
      ri_root_nwss k G T (ri_rc_a_nbeta d b n K P) A)"

definition ri_rc_a_vbeta_contract :: "ri_discipline \<Rightarrow> 'd::fs itself \<Rightarrow> bool" where
  "ri_rc_a_vbeta_contract k _ \<longleftrightarrow>
    (\<forall>(G::'d ri_nctx) T d D v x P A.
      x \<notin> dom T \<longrightarrow> d \<notin> dom G \<longrightarrow>
      ri_value_adm T v D \<longrightarrow>
      ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A \<longrightarrow>
      ri_root_nwss k G T (ri_rc_a_vbeta d D v x P) A)"

lemma ri_rc_a_nbeta_contract_from_candidate:
  fixes k :: ri_discipline
  assumes nw: "ri_nwss k (ri_rc_a_delay_family (ri_rc_a_beta_pair :: 'd::fs ri_nwss_family))"
  shows "ri_rc_a_nbeta_contract k TYPE('d)"
proof (unfold ri_rc_a_nbeta_contract_def, intro allI impI)
  fix G :: "'d ri_nctx" and T d b n K P A
  assume nf: "n \<notin> dom G" and df: "d \<notin> dom G" and dn: "d \<noteq> n"
    and dec: "G b = Some K"
    and graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
  let ?U = "ri_rc_a_nbeta d b n K P"
  have red: "ri_red k G T ?U A" by (rule ri_rc_a_nbeta_red[OF nf df dn dec graph])
  have u: "ri_config_rep G Map.empty T ri_root_chart ?U" by (simp only: ri_root_rep_iff, rule ri_red_source, fact red)
  have a: "ri_config_rep G Map.empty T ri_root_chart A" by (simp only: ri_root_rep_iff, rule ri_red_subject, fact red)
  have w: "ri_rc_a_name_witness G T ?U A" unfolding ri_rc_a_name_witness_def using nf df dn dec graph by blast
  have pair: "ri_rc_a_beta_pair G Map.empty T (ri_root_class G T ?U) (ri_root_class G T A)"
    unfolding ri_rc_a_beta_pair_def ri_root_class_def ri_root_env using u a w by blast
  show "ri_root_nwss k G T ?U A" unfolding ri_root_nwss_def
    by (rule ri_nwss_equiv_greatest[OF nw], unfold ri_rc_a_delay_family_def, rule disjI2, rule disjI1, fact pair)
qed

lemma ri_rc_a_vbeta_contract_from_candidate:
  fixes k :: ri_discipline
  assumes nw: "ri_nwss k (ri_rc_a_delay_family (ri_rc_a_beta_pair :: 'd::fs ri_nwss_family))"
  shows "ri_rc_a_vbeta_contract k TYPE('d)"
proof (unfold ri_rc_a_vbeta_contract_def, intro allI impI)
  fix G :: "'d ri_nctx" and T d D v x P A
  assume xf: "x \<notin> dom T" and df: "d \<notin> dom G" and adm: "ri_value_adm T v D"
    and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
  let ?U = "ri_rc_a_vbeta d D v x P"
  have red: "ri_red k G T ?U A" by (rule ri_rc_a_vbeta_red[OF xf df adm graph])
  have u: "ri_config_rep G Map.empty T ri_root_chart ?U" by (simp only: ri_root_rep_iff, rule ri_red_source, fact red)
  have a: "ri_config_rep G Map.empty T ri_root_chart A" by (simp only: ri_root_rep_iff, rule ri_red_subject, fact red)
  have w: "ri_rc_a_value_witness G T ?U A" unfolding ri_rc_a_value_witness_def using xf df adm graph by blast
  have pair: "ri_rc_a_beta_pair G Map.empty T (ri_root_class G T ?U) (ri_root_class G T A)"
    unfolding ri_rc_a_beta_pair_def ri_root_class_def ri_root_env using u a w by blast
  show "ri_root_nwss k G T ?U A" unfolding ri_root_nwss_def
    by (rule ri_nwss_equiv_greatest[OF nw], unfold ri_rc_a_delay_family_def, rule disjI2, rule disjI1, fact pair)
qed

lemma ri_rc_a_nbeta_ewbc_if:
  fixes G :: "'d::fs ri_nctx"
  assumes beta: "ri_rc_a_nbeta_contract k TYPE('d)"
    and nf: "n \<notin> dom G" and df: "d \<notin> dom G" and dn: "d \<noteq> n"
    and dec: "G b = Some K"
    and graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
  shows "ri_ewbc k G T (ri_rc_a_nbeta d b n K P) A"
proof (rule ri_root_soundness_complete)
  show "ri_root_nwss k G T (ri_rc_a_nbeta d b n K P) A"
    using beta nf df dn dec graph unfolding ri_rc_a_nbeta_contract_def by blast
qed

lemma ri_rc_a_vbeta_ewbc_if:
  fixes G :: "'d::fs ri_nctx"
  assumes beta: "ri_rc_a_vbeta_contract k TYPE('d)"
    and xf: "x \<notin> dom T" and df: "d \<notin> dom G" and adm: "ri_value_adm T v D"
    and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
  shows "ri_ewbc k G T (ri_rc_a_vbeta d D v x P) A"
proof (rule ri_root_soundness_complete)
  show "ri_root_nwss k G T (ri_rc_a_vbeta d D v x P) A"
    using beta xf df adm graph unfolding ri_rc_a_vbeta_contract_def by blast
qed

lemma ri_rc_a_nbeta_context:
  fixes G :: "'d::fs ri_nctx"
  assumes ew: "ri_ewbc k (G(n := Some K)) T P Q"
    and nf: "n \<notin> dom G" and df: "d \<notin> dom G" and dn: "d \<noteq> n"
    and dec: "G b = Some K" and fg: "finite (dom G)" and ft: "finite (dom T)"
  shows "ri_ewbc k G T (ri_rc_a_nbeta d b n K P) (ri_rc_a_nbeta d b n K Q)"
proof -
  let ?J = "G(d := Some RINameKind)"
  let ?L = "?J(n := Some K)"
  let ?C = "[RICNew d RINameKind, RICRight (RIPNOut d b), RICNIn d n K]"
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact fg)
  have fl: "finite (dom ?L)" by (rule ri_ctx_update_finite, fact fj)
  have nj: "n \<notin> dom ?J" using nf dn by simp
  have ext: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact df)
  have ext_l: "ri_ctx_extends (G(n := Some K)) ?L" by (rule ri_ctx_extends_update_same, fact ext)
  have ew_l: "ri_ewbc k ?L T P Q" by (rule ri_ewbc_public_extension, fact ew, fact fl, fact ext_l)
  have ch: "?J d = Some RINameKind" by simp
  have bj: "?J b = Some K" by (rule ri_ctx_extends_at, fact ext, fact dec)
  have ow: "ri_proc_wf ?J T (RIPNOut d b)" by (rule ri_proc_wf.WFNOut, fact fj, fact ft, fact ch, fact bj)
  have ctx: "ri_ctx_wf G T ?C ?L T"
    by (rule ri_ctx_wf.CNew, fact fg, fact ft, fact df,
        rule ri_ctx_wf.CRight, fact fj, fact ft, fact ow,
        rule ri_ctx_wf.CNIn, fact fj, fact ft, fact ch, fact nj,
        rule ri_ctx_wf.CHole, fact fl, fact ft)
  have r: "ri_ewbc k G T (ri_ctx_plug ?C P) (ri_ctx_plug ?C Q)"
    by (rule ri_weak_equiv_ctx, fact ew_l, fact ctx)
  show ?thesis unfolding ri_rc_a_nbeta_def
    by (fact r[unfolded ri_ctx_plug.simps])
qed

lemma ri_rc_a_vbeta_context:
  fixes G :: "'d::fs ri_nctx"
  assumes ew: "ri_ewbc k G (T(x := Some D)) P Q"
    and xf: "x \<notin> dom T" and df: "d \<notin> dom G"
    and adm: "ri_value_adm T v D" and fg: "finite (dom G)" and ft: "finite (dom T)"
  shows "ri_ewbc k G T (ri_rc_a_vbeta d D v x P) (ri_rc_a_vbeta d D v x Q)"
proof -
  let ?J = "G(d := Some (RIValueKind D))"
  let ?U = "T(x := Some D)"
  let ?C = "[RICNew d (RIValueKind D), RICRight (RIPVOut d v), RICVIn (RILeaf d) x]"
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact fg)
  have fu: "finite (dom ?U)" by (rule ri_ctx_update_finite, fact ft)
  have ext: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact df)
  have ew_l: "ri_ewbc k ?J ?U P Q" by (rule ri_ewbc_public_extension, fact ew, fact fj, fact ext)
  have ch: "?J d = Some (RIValueKind D)" by simp
  have dim: "ri_input_dim ?J (RILeaf d) D" by (rule ri_input_dim.Leaf, fact ch)
  have ow: "ri_proc_wf ?J T (RIPVOut d v)" by (rule ri_proc_wf.WFVOut, fact fj, fact ft, fact ch, fact adm)
  have ctx: "ri_ctx_wf G T ?C ?J ?U"
    by (rule ri_ctx_wf.CNew, fact fg, fact ft, fact df,
        rule ri_ctx_wf.CRight, fact fj, fact ft, fact ow,
        rule ri_ctx_wf.CVIn, fact fj, fact ft, fact dim, fact xf,
        rule ri_ctx_wf.CHole, fact fj, fact fu)
  have r: "ri_ewbc k G T (ri_ctx_plug ?C P) (ri_ctx_plug ?C Q)"
    by (rule ri_weak_equiv_ctx, fact ew_l, fact ctx)
  show ?thesis unfolding ri_rc_a_vbeta_def
    by (fact r[unfolded ri_ctx_plug.simps])
qed

theorem ri_rc_a_ewbc_pdis_if_beta:
  fixes G :: "'d::fs ri_nctx"
  assumes beta: "ri_rc_a_nbeta_contract k TYPE('d)"
    and ew: "ri_ewbc k (G(n := Some K)) T P Q"
    and nf: "n \<notin> dom G" and dec: "G b = Some K"
    and gp: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
    and gq: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B"
  shows "ri_ewbc k G T A B"
proof -
  note fin = ri_proc_wf_finite[OF ri_proc_subst_target[OF gp]]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have f: "finite (dom (G(n := Some K)))" by (rule ri_ctx_update_finite, fact fg)
  from ri_subst_fresh_decl[OF f] obtain d where d: "d \<notin> dom (G(n := Some K))" by (elim exE)
  have df: "d \<notin> dom G" and dn: "d \<noteq> n" using d by simp_all
  have left: "ri_ewbc k G T (ri_rc_a_nbeta d b n K P) A"
    by (rule ri_rc_a_nbeta_ewbc_if, fact beta, fact nf, fact df, fact dn, fact dec, fact gp)
  have right: "ri_ewbc k G T (ri_rc_a_nbeta d b n K Q) B"
    by (rule ri_rc_a_nbeta_ewbc_if, fact beta, fact nf, fact df, fact dn, fact dec, fact gq)
  have middle: "ri_ewbc k G T (ri_rc_a_nbeta d b n K P) (ri_rc_a_nbeta d b n K Q)"
    by (rule ri_rc_a_nbeta_context, fact ew, fact nf, fact df, fact dn, fact dec, fact fg, fact ft)
  have first: "ri_ewbc k G T A (ri_rc_a_nbeta d b n K Q)"
    by (rule ri_weak_equiv_trans, rule ri_weak_equiv_sym, fact left, fact middle)
  show ?thesis by (rule ri_weak_equiv_trans, fact first, fact right)
qed

theorem ri_rc_a_ewbc_vdis_if_beta:
  fixes G :: "'d::fs ri_nctx"
  assumes beta: "ri_rc_a_vbeta_contract k TYPE('d)"
    and ew: "ri_ewbc k G (T(x := Some D)) P Q"
    and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and gp: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
    and gq: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) Q B"
  shows "ri_ewbc k G T A B"
proof -
  note fin = ri_proc_wf_finite[OF ri_proc_subst_target[OF gp]]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  from ri_subst_fresh_decl[OF fg] obtain d where df: "d \<notin> dom G" by (elim exE)
  have left: "ri_ewbc k G T (ri_rc_a_vbeta d D v x P) A"
    by (rule ri_rc_a_vbeta_ewbc_if, fact beta, fact xf, fact df, fact adm, fact gp)
  have right: "ri_ewbc k G T (ri_rc_a_vbeta d D v x Q) B"
    by (rule ri_rc_a_vbeta_ewbc_if, fact beta, fact xf, fact df, fact adm, fact gq)
  have middle: "ri_ewbc k G T (ri_rc_a_vbeta d D v x P) (ri_rc_a_vbeta d D v x Q)"
    by (rule ri_rc_a_vbeta_context, fact ew, fact xf, fact df, fact adm, fact fg, fact ft)
  have first: "ri_ewbc k G T A (ri_rc_a_vbeta d D v x Q)"
    by (rule ri_weak_equiv_trans, rule ri_weak_equiv_sym, fact left, fact middle)
  show ?thesis by (rule ri_weak_equiv_trans, fact first, fact right)
qed

end
