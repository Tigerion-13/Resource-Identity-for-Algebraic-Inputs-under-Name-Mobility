theory RI_Owner_Demand_Fill_Transport
  imports RI_Demand_LTS_Weakening
begin

lemma ri_demand_passive_wf:
  assumes wf_at: "ri_proc_wf G T P" and ok: "ri_demand_ok G T d"
  shows "ri_proc_wf G (ri_demand_target G T d) P"
proof -
  note fin_at = ri_proc_wf_finite[OF wf_at]
  show ?thesis by (rule ri_proc_wf_weaken, fact wf_at, fact fin_at[THEN conjunct1],
      rule ri_demand_target_finite, fact ok, fact fin_at[THEN conjunct2],
      simp add: ri_ctx_extends_def, rule ri_demand_target_extends, fact ok)
qed

lemma ri_demand_par_wf:
  assumes pw: "ri_proc_wf G T P" and qw: "ri_proc_wf G T Q"
  shows "ri_proc_wf G T (RIPPar P Q)"
proof -
  note fin_at = ri_proc_wf_finite[OF pw]
  show ?thesis by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact pw, fact qw)
qed

text \<open>Actual partial-substitution square. The old graph fixes the
value map and value contexts. Totality is used on the opened derivative,
and original SC substitution relates the prescribed old result to its
reclosure. The retained owner is allowed to become vacuous.\<close>
lemma ri_owner_partial_value_square:
  assumes nf: "n \<notin> dom G"
    and sc_at: "ri_sc G T A (RIPNew n K B)"
    and graph: "ri_proc_subst G T G U id s A R"
  shows "\<exists>S. ri_proc_subst (G(n := Some K)) T (G(n := Some K)) U id s B S \<and>
    ri_sc G U R (RIPNew n K S)"
proof -
  have bw: "ri_proc_wf (G(n := Some K)) T B"
    by (rule ri_boundary_wf_new_body, rule ri_sc_target, fact sc_at, fact nf)
  have big_graph: "ri_proc_subst (G(n := Some K)) T (G(n := Some K)) U id s A R"
    by (rule ri_value_graph_extend_name, fact graph, fact nf)
  note pair_at = ri_proc_subst_pair[OF big_graph]
  from ri_proc_subst_total[OF bw pair_at] obtain S where graph_b:
    "ri_proc_subst (G(n := Some K)) T (G(n := Some K)) U id s B S" by (elim exE)
  have closed_graph: "ri_proc_subst G T G U id s (RIPNew n K B) (RIPNew n K S)"
    by (rule ri_seal_value_graph_new, fact nf, fact graph_b)
  have post_at: "ri_sc G U R (RIPNew n K S)" by (rule ri_sc_subst, fact sc_at, fact graph, fact closed_graph)
  show ?thesis by (rule exI[where x=S], rule conjI, fact graph_b, fact post_at)
qed

text \<open>Common reconstruction of the original LVFill rule in the
extended name environment. Both the original full and remainder demand
are typed in G, not in a smaller context with another owner removed.\<close>
lemma ri_owner_fill_reconstruct:
  fixes G :: "'d::fs ri_nctx"
  assumes old: "ri_lts k G T P (RIADemand d) A" and nf: "n \<notin> dom G"
    and child: "ri_lts k (G(n := Some K)) T D (RIADemand d) E"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc_at: "ri_sc (G(n := Some K)) T V (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) V')"
    and graph: "ri_proc_subst (G(n := Some K)) (ri_demand_target G T d) (G(n := Some K))
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) E S"
    and rem_ne: "dom (ri_demand_restrict d (dom d - set js)) \<noteq> {}"
  shows "ri_lts k (G(n := Some K)) T (RIPPar D V) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar S V')"
proof -
  let ?J = "G(n := Some K)"
  let ?r = "ri_demand_restrict d (dom d - set js)"
  note ok = ri_lts_demand_ok[OF old]
  have rem_ok: "ri_demand_ok G T ?r" by (rule ri_demand_ok_restrict, fact ok)
  have rem_big: "ri_demand_ok ?J T ?r" by (rule ri_demand_ok_name_extend, fact rem_ok, fact nf)
  have eq_d: "ri_demand_target ?J T d = ri_demand_target G T d" by (rule ri_demand_target_extend_name, fact ok, fact nf)
  have eq_r: "ri_demand_target ?J T ?r = ri_demand_target G T ?r" by (rule ri_demand_target_extend_name, fact rem_ok, fact nf)
  have graph_big: "ri_proc_subst ?J (ri_demand_target ?J T d) ?J (ri_demand_target ?J T ?r) id (ri_demand_subst (set js) u) E S"
    unfolding eq_d eq_r by (fact graph)
  have vw: "ri_proc_wf ?J T V" by (rule ri_sc_source, fact sc_at)
  have vpw: "ri_proc_wf ?J T V'" by (fact ri_completion_wf_par_components[OF ri_sc_target[OF sc_at], THEN conjunct2])
  have src: "ri_proc_wf ?J T (RIPPar D V)" by (rule ri_demand_par_wf, rule ri_lts_source, fact child, fact vw)
  have tgt: "ri_proc_wf ?J (ri_demand_target ?J T ?r) (RIPPar S V')"
    by (rule ri_demand_par_wf, rule ri_proc_subst_target, fact graph_big, rule ri_demand_passive_wf, fact vpw, fact rem_big)
  show ?thesis by (rule ri_lts.LVFill, fact child, fact dist, fact ne, fact proper,
      rule ri_demand_assignment_name_extend, fact pay, fact nf, fact sc_at, fact graph_big,
      rule ri_demand_formationI, fact src, fact rem_big, fact rem_ne, fact tgt)
qed

text \<open>The selected owner occurs in the active/input leg of LVFill.
The exact premise of the induction hypothesis is explicit; this lemma
is not by itself the full arbitrary-demand inversion.\<close>
lemma ri_owner_fill_input_transport:
  fixes G :: "'d::fs ri_nctx"
  assumes old: "ri_lts k G T P (RIADemand d) A"
    and ext_at: "ri_owner_extract G T n K P D"
    and child: "ri_lts k (G(n := Some K)) T D (RIADemand d) E"
    and child_post: "ri_sc G (ri_demand_target G T d) A (RIPNew n K E)"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc_at: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) A R"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
  shows "\<exists>B. ri_lts k (G(n := Some K)) T (RIPPar D Q) (RIADemand (ri_demand_restrict d (dom d - set js))) B \<and>
    ri_sc G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') (RIPNew n K B)"
proof -
  let ?r = "ri_demand_restrict d (dom d - set js)"
  let ?U = "ri_demand_target G T ?r"
  let ?J = "G(n := Some K)"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  note label_at = ri_lts_ok_label[OF form, unfolded ri_action_wf.simps]
  from ri_owner_partial_value_square[OF nf child_post graph] obtain S where
    new_graph: "ri_proc_subst ?J (ri_demand_target G T d) ?J ?U id (ri_demand_subst (set js) u) E S"
    and post_at: "ri_sc G ?U R (RIPNew n K S)" by (elim exE conjE)
  have sc_big: "ri_sc ?J T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    by (rule ri_demand_sc_extend_name, fact sc_at, fact nf)
  have step_at: "ri_lts k ?J T (RIPPar D Q) (RIADemand ?r) (RIPPar S Q')"
    by (rule ri_owner_fill_reconstruct, fact old, fact nf, fact child, fact dist, fact ne, fact proper,
        fact pay, fact sc_big, fact new_graph, fact label_at[THEN conjunct2])
  have qw: "ri_proc_wf G T Q'" by (fact ri_completion_wf_par_components[OF ri_sc_target[OF sc_at], THEN conjunct2])
  have qu: "ri_proc_wf G ?U Q'" by (rule ri_demand_passive_wf, fact qw, fact label_at[THEN conjunct1])
  have first_at: "ri_sc G ?U (RIPPar R Q') (RIPPar (RIPNew n K S) Q')"
    by (rule ri_sc_par_left, fact post_at, fact qu)
  have last_at: "ri_sc G ?U (RIPPar (RIPNew n K S) Q') (RIPNew n K (RIPPar S Q'))"
    by (rule ri_owner_hoist_left, fact nf, rule ri_proc_subst_target, fact new_graph, fact qu)
  show ?thesis by (rule exI[where x="RIPPar S Q'"], rule conjI, fact step_at, rule ri_sc.SCTrans, fact first_at, fact last_at)
qed

text \<open>The selected owner occurs in the provider leg. The actual
partial graph is transported unchanged; the provider factorization
keeps exactly the original finite packet and its remaining process.\<close>
lemma ri_owner_fill_provider_transport:
  fixes G :: "'d::fs ri_nctx"
  assumes old: "ri_lts k G T P (RIADemand d) A"
    and ext_at: "ri_owner_extract G T n K Q D"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc_at: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) A R"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
  shows "\<exists>B. ri_lts k (G(n := Some K)) T (RIPPar P D) (RIADemand (ri_demand_restrict d (dom d - set js))) B \<and>
    ri_sc G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') (RIPNew n K B)"
proof -
  let ?r = "ri_demand_restrict d (dom d - set js)"
  let ?U = "ri_demand_target G T ?r"
  let ?J = "G(n := Some K)"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  note label_at = ri_lts_ok_label[OF form, unfolded ri_action_wf.simps]
  from ri_owner_fill_provider_factor[OF ext_at sc_at] obtain S where
    sc_big: "ri_sc ?J T D (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) S)"
    and post_at: "ri_sc G T Q' (RIPNew n K S)" by (elim exE conjE)
  have child: "ri_lts k ?J T P (RIADemand d) A" by (rule ri_lts_demand_weaken_one, fact old, fact nf)
  have graph_big: "ri_proc_subst ?J (ri_demand_target G T d) ?J ?U id (ri_demand_subst (set js) u) A R"
    by (rule ri_value_graph_extend_name, fact graph, fact nf)
  have step_at: "ri_lts k ?J T (RIPPar P D) (RIADemand ?r) (RIPPar R S)"
    by (rule ri_owner_fill_reconstruct, fact old, fact nf, fact child, fact dist, fact ne, fact proper,
        fact pay, fact sc_big, fact graph_big, fact label_at[THEN conjunct2])
  note rw = ri_proc_subst_target[OF graph]
  note fin_at = ri_proc_wf_finite[OF rw]
  have post_big: "ri_sc G ?U Q' (RIPNew n K S)"
    by (rule ri_sc_weaken, fact post_at, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2],
        simp add: ri_ctx_extends_def, rule ri_demand_target_extends, fact label_at[THEN conjunct1])
  have sw: "ri_proc_wf ?J ?U S" by (rule ri_boundary_wf_new_body, rule ri_sc_target, fact post_big, fact nf)
  have first_at: "ri_sc G ?U (RIPPar R Q') (RIPPar R (RIPNew n K S))"
    by (rule ri_sc_par_right, fact rw, fact post_big)
  have last_at: "ri_sc G ?U (RIPPar R (RIPNew n K S)) (RIPNew n K (RIPPar R S))"
    by (rule ri_owner_red_hoist_right, fact nf, fact sw, fact rw)
  show ?thesis by (rule exI[where x="RIPPar R S"], rule conjI, fact step_at, rule ri_sc.SCTrans, fact first_at, fact last_at)
qed

text \<open>LVFill case for a future induction over the original LTS.
The only recursive premise is transport of its actual demand child;
no other inversion theorem is assumed.\<close>
lemma ri_owner_fill_transport:
  fixes G :: "'d::fs ri_nctx"
  assumes old: "ri_lts k G T P (RIADemand d) A"
    and ih: "\<And>n K D. ri_owner_extract G T n K P D \<Longrightarrow>
      \<exists>E. ri_lts k (G(n := Some K)) T D (RIADemand d) E \<and>
        ri_sc G (ri_demand_target G T d) A (RIPNew n K E)"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc_at: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) A R"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
    and ext_at: "ri_owner_extract G T n K (RIPPar P Q) C"
  shows "\<exists>B. ri_lts k (G(n := Some K)) T C (RIADemand (ri_demand_restrict d (dom d - set js))) B \<and>
    ri_sc G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') (RIPNew n K B)"
proof -
  from ri_owner_extract_par_inv[OF ext_at] show ?thesis
  proof (rule disjE)
    assume ex_at: "\<exists>D. C = RIPPar D Q \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "C = RIPPar D Q" and ed: "ri_owner_extract G T n K P D" by (elim exE conjE)
    from ih[OF ed] obtain E where child: "ri_lts k (G(n := Some K)) T D (RIADemand d) E"
      and child_post: "ri_sc G (ri_demand_target G T d) A (RIPNew n K E)" by (elim exE conjE)
    show ?thesis unfolding eq_at
      by (rule ri_owner_fill_input_transport, fact old, fact ed, fact child, fact child_post,
          fact dist, fact ne, fact proper, fact pay, fact sc_at, fact graph, fact form)
  next
    assume ex_at: "\<exists>D. C = RIPPar P D \<and> ri_owner_extract G T n K Q D"
    from ex_at obtain D where eq_at: "C = RIPPar P D" and ed: "ri_owner_extract G T n K Q D" by (elim exE conjE)
    show ?thesis unfolding eq_at
      by (rule ri_owner_fill_provider_transport, fact old, fact ed, fact dist, fact ne, fact proper,
          fact pay, fact sc_at, fact graph, fact form)
  qed
qed

end
