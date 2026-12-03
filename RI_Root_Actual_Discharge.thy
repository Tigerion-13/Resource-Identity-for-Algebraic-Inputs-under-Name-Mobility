theory RI_Root_Actual_Discharge
  imports RI_Root_FA_Bridge
begin

text \<open>Root continuation obligations: retain the actual source receive
  graph, rather than replacing a noninjective receive by a permutation.
  These lemmas do not assume prefix compatibility or Root Soundness.\<close>
lemma ri_root_nwss_name_discharge:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_root_nwss k (G(n := Some K)) T P Q"
    and nf: "n \<notin> dom G" and decl: "G b = Some K"
    and gp: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
    and gq: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B"
  shows "ri_root_nwss k G T A B"
proof -
  let ?c = ri_root_chart
  let ?J = "G(n := Some K)"
  have cp: "ri_config_rep ?J Map.empty T ?c P"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel)
  have cq: "ri_config_rep ?J Map.empty T ?c Q"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel)
  have raw_p: "ri_public_discharge_raw G Map.empty T n K b ?c P A"
    unfolding ri_public_discharge_raw_def ri_root_env by (fact gp)
  have raw_q: "ri_public_discharge_raw G Map.empty T n K b ?c Q B"
    unfolding ri_public_discharge_raw_def ri_root_env by (fact gq)
  have dp: "ri_public_discharge G Map.empty T n K b (ri_root_class ?J T P) (ri_root_class G T A)"
    unfolding ri_root_class_def
    by (rule ri_public_dischargeI, fact nf, fact decl, fact cp, fact raw_p)
  have dq: "ri_public_discharge G Map.empty T n K b (ri_root_class ?J T Q) (ri_root_class G T B)"
    unfolding ri_root_class_def
    by (rule ri_public_dischargeI, fact nf, fact decl, fact cq, fact raw_q)
  note fld = ri_nwss_obligations_parts(6)[OF ri_nwss_equiv_parts(4)[OF rel[unfolded ri_root_nwss_def]]]
  show ?thesis unfolding ri_root_nwss_def
    using fld dp dq unfolding ri_nwss_pdis_at_def by blast
qed

lemma ri_root_nwss_value_discharge:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_root_nwss k G (T(x := Some D)) P Q"
    and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and gp: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
    and gq: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) Q B"
  shows "ri_root_nwss k G T A B"
proof -
  let ?c = ri_root_chart
  let ?U = "T(x := Some D)"
  have cp: "ri_config_rep G Map.empty ?U ?c P"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel)
  have cq: "ri_config_rep G Map.empty ?U ?c Q"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel)
  have raw_p: "ri_value_discharge_raw G Map.empty T x D v ?c P A"
    unfolding ri_value_discharge_raw_def ri_root_env by (fact gp)
  have raw_q: "ri_value_discharge_raw G Map.empty T x D v ?c Q B"
    unfolding ri_value_discharge_raw_def ri_root_env by (fact gq)
  have dp: "ri_value_discharge G Map.empty T x D v (ri_root_class G ?U P) (ri_root_class G T A)"
    unfolding ri_root_class_def
    by (rule ri_value_dischargeI, fact xf, fact adm, fact cp, fact raw_p)
  have dq: "ri_value_discharge G Map.empty T x D v (ri_root_class G ?U Q) (ri_root_class G T B)"
    unfolding ri_root_class_def
    by (rule ri_value_dischargeI, fact xf, fact adm, fact cq, fact raw_q)
  note fld = ri_nwss_obligations_parts(7)[OF ri_nwss_equiv_parts(4)[OF rel[unfolded ri_root_nwss_def]]]
  show ?thesis unfolding ri_root_nwss_def
    using fld dp dq unfolding ri_nwss_vdis_at_def by blast
qed

lemma ri_root_nwss_name_receive:
  assumes rel: "ri_root_nwss k (G(n := Some K)) T P Q"
    and nf: "n \<notin> dom G" and decl: "G b = Some K"
    and gp: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
  shows "\<exists>B. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B \<and> ri_root_nwss k G T A B"
proof -
  have pair_at: "ri_subst_pair (G(n := Some K)) T G T (id(n := b)) RI_X"
    by (rule ri_proc_subst_pair, fact gp)
  have wf: "ri_proc_wf (G(n := Some K)) T Q" by (rule ri_root_nwss_typed(2), fact rel)
  from ri_proc_subst_total[OF wf pair_at] obtain B where gq: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B" by (elim exE)
  have rr: "ri_root_nwss k G T A B"
    by (rule ri_root_nwss_name_discharge[where n=n and K=K and b=b], fact rel, fact nf, fact decl, fact gp, fact gq)
  show ?thesis by (rule exI[where x=B], rule conjI, fact gq, fact rr)
qed

lemma ri_root_nwss_value_receive:
  assumes rel: "ri_root_nwss k G (T(x := Some D)) P Q"
    and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and gp: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
  shows "\<exists>B. ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) Q B \<and> ri_root_nwss k G T A B"
proof -
  have pair_at: "ri_subst_pair G (T(x := Some D)) G T id (RI_X(x := v))"
    by (rule ri_proc_subst_pair, fact gp)
  have wf: "ri_proc_wf G (T(x := Some D)) Q" by (rule ri_root_nwss_typed(2), fact rel)
  from ri_proc_subst_total[OF wf pair_at] obtain B where gq: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) Q B" by (elim exE)
  have rr: "ri_root_nwss k G T A B"
    by (rule ri_root_nwss_value_discharge[where x=x and D=D and v=v], fact rel, fact xf, fact adm, fact gp, fact gq)
  show ?thesis by (rule exI[where x=B], rule conjI, fact gq, fact rr)
qed

text \<open>Both actual fresh receive graphs, with a prescribed fresh name.
  The closed result is compared at the original root world.\<close>
lemma ri_root_nwss_fresh_receive:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_root_nwss k (G(n := Some K)) T P Q"
    and nf: "n \<notin> dom G" and mf: "m \<notin> dom G"
    and gp: "ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X P A"
  shows "\<exists>B. ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X Q B \<and>
    ri_root_nwss k G T (RIPNew m K A) (RIPNew m K B)"
proof -
  let ?c = ri_root_chart
  have cp: "ri_config_rep (G(n := Some K)) Map.empty T ?c P"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel)
  have cq: "ri_config_rep (G(n := Some K)) Map.empty T ?c Q"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel)
  have fresh_at: "m \<notin> dom (ri_chart_env G Map.empty ?c)" unfolding ri_root_env by (fact mf)
  from ri_fresh_receive_subst[OF cp nf fresh_at] obtain A0 where
    ga: "ri_proc_subst ((ri_chart_env G Map.empty ?c)(n := Some K)) T ((ri_chart_env G Map.empty ?c)(m := Some K)) T (id(n := m)) RI_X P A0"
    and ea: "ri_config_class G Map.empty T ?c (RIPNew n K P) = ri_config_class G Map.empty T ?c (RIPNew m K A0)" by (elim exE conjE)
  have aa: "A0 = A" by (rule ri_proc_subst_unique, fact ga[unfolded ri_root_env], fact gp)
  from ri_fresh_receive_subst[OF cq nf fresh_at] obtain B where
    gb: "ri_proc_subst ((ri_chart_env G Map.empty ?c)(n := Some K)) T ((ri_chart_env G Map.empty ?c)(m := Some K)) T (id(n := m)) RI_X Q B"
    and eb: "ri_config_class G Map.empty T ?c (RIPNew n K Q) = ri_config_class G Map.empty T ?c (RIPNew m K B)" by (elim exE conjE)
  have rr0: "ri_root_nwss k G T (RIPNew n K P) (RIPNew n K Q)" by (rule ri_root_nwss_new, fact nf, fact rel)
  have rr: "ri_root_nwss k G T (RIPNew m K A) (RIPNew m K B)"
    unfolding ri_root_nwss_def ri_root_class_def
    by (fact rr0[unfolded ri_root_nwss_def ri_root_class_def ea aa eb])
  show ?thesis by (rule exI[where x=B], rule conjI, fact gb[unfolded ri_root_env], fact rr)
qed

text \<open>Actual primitive completion, including an arbitrary chosen
  provider enumeration and the original aggregate; no injection assumption
  on the name receive, and no choice of a different attacking derivative.\<close>
theorem ri_root_nwss_ncom_continuation:
  assumes rel: "ri_root_nwss k (G(n := Some K)) T P Q"
    and ch: "G a = Some RINameKind" and nf: "n \<notin> dom G" and decl: "G b = Some K"
    and gp: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
  shows "\<exists>B. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B \<and>
    ri_red k G T (RIPPar (RIPNOut a b) (RIPNIn a n K Q)) B \<and> ri_root_nwss k G T A B"
proof -
  from ri_root_nwss_name_receive[OF rel nf decl gp] obtain B where gb: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B" and rr: "ri_root_nwss k G T A B" by (elim exE conjE)
  have edge: "ri_red k G T (RIPPar (RIPNOut a b) (RIPNIn a n K Q)) B"
    by (rule ri_red.Prim, rule ri_prim.NCom, fact ch, fact decl, fact nf, fact gb)
  show ?thesis by (rule exI[where x=B], rule conjI, fact gb, rule conjI, fact edge, fact rr)
qed

theorem ri_root_nwss_vsync_continuation:
  assumes rel: "ri_root_nwss k G (T(x := Some D)) P Q"
    and en: "ri_provider_enum k e rs" and pay: "ri_payload_resources G T k e u"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T"
    and gp: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P A"
  shows "\<exists>B. ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) Q B \<and>
    ri_red k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x Q)) B \<and> ri_root_nwss k G T A B"
proof -
  have adm: "ri_value_adm T (ri_aggregate k e u) D" by (rule ri_aggregate_adm, fact dim, fact pay)
  from ri_root_nwss_value_receive[OF rel xf adm gp] obtain B where gb: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) Q B" and rr: "ri_root_nwss k G T A B" by (elim exE conjE)
  have edge: "ri_red k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x Q)) B"
    by (rule ri_red.Prim, rule ri_prim.VSync, fact en, fact pay, fact dim, fact xf, fact gb)
  show ?thesis by (rule exI[where x=B], rule conjI, fact gb, rule conjI, fact edge, fact rr)
qed

end
