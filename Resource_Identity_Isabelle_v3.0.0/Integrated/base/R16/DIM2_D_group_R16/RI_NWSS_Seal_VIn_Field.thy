theory RI_NWSS_Seal_VIn_Field
  imports RI_Demand_LTS_Weakening
begin

section \<open>Owner Demand Fill Transport\<close>

(* Source theory: RI_Owner_Demand_Fill_Transport (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Owner Demand Transport\<close>

(* Source theory: RI_Owner_Demand_Transport (v1.1.0). Original body follows. *)

text \<open>Endpoint transport of a fixed indexed demand across opening an
active owner. The result is reclosed in the actual demand target context.
No live-owner condition is imposed on the derivative.\<close>
definition ri_owner_demand_transport where
  "ri_owner_demand_transport k G T P d Q \<longleftrightarrow>
    (\<forall>n K A. ri_owner_extract G T n K P A \<longrightarrow>
      (\<exists>B. ri_lts k (G(n := Some K)) T A (RIADemand d) B \<and>
        ri_sc G (ri_demand_target G T d) Q (RIPNew n K B)))"

lemma ri_owner_demand_transportI:
  assumes at: "\<And>n K A. ri_owner_extract G T n K P A \<Longrightarrow>
    \<exists>B. ri_lts k (G(n := Some K)) T A (RIADemand d) B \<and>
      ri_sc G (ri_demand_target G T d) Q (RIPNew n K B)"
  shows "ri_owner_demand_transport k G T P d Q"
  unfolding ri_owner_demand_transport_def by (intro allI impI, rule at, assumption)

lemma ri_owner_demand_transport_at:
  assumes tr: "ri_owner_demand_transport k G T P d Q" and ext_at: "ri_owner_extract G T n K P A"
  shows "\<exists>B. ri_lts k (G(n := Some K)) T A (RIADemand d) B \<and>
    ri_sc G (ri_demand_target G T d) Q (RIPNew n K B)"
  using tr[unfolded ri_owner_demand_transport_def] ext_at by blast

lemma ri_owner_demand_par_step:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes st: "ri_lts k G T P (RIADemand d) Q" and rw: "ri_proc_wf G T R"
  shows "ri_lts k G T (RIPPar P R) (RIADemand d) (RIPPar Q R)"
proof -
  note lab = ri_lts_label[OF st]
  note lab_parts = lab[unfolded ri_action_wf.simps]
  note fr = ri_action_par_fresh[OF lab rw]
  have src: "ri_proc_wf G T (RIPPar P R)" by (rule ri_demand_par_wf, rule ri_lts_source, fact st, fact rw)
  have tgt: "ri_proc_wf G (ri_demand_target G T d) (RIPPar Q R)"
    by (rule ri_demand_par_wf, fact ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps],
        rule ri_demand_passive_wf, fact rw, fact lab_parts[THEN conjunct1])
  show ?thesis by (rule ri_lts.LPar, fact st, fact rw, fact fr[THEN conjunct1], fact fr[THEN conjunct2],
      rule ri_demand_formationI, fact src, fact lab_parts[THEN conjunct1], fact lab_parts[THEN conjunct2], fact tgt)
qed

lemma ri_owner_demand_cong_step:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pre_at: "ri_sc G T P P'" and st: "ri_lts k G T P' (RIADemand d) Q'"
    and post_at: "ri_sc G (ri_demand_target G T d) Q' Q"
  shows "ri_lts k G T P (RIADemand d) Q"
proof -
  note lab = ri_lts_label[OF st, unfolded ri_action_wf.simps]
  have form: "ri_lts_ok G T P (RIADemand d) Q"
    by (rule ri_demand_formationI, rule ri_sc_source, fact pre_at, fact lab[THEN conjunct1],
        fact lab[THEN conjunct2], rule ri_sc_target, fact post_at)
  show ?thesis by (rule ri_lts.LCong, fact pre_at, fact st,
      unfold ri_action_nctx.simps ri_action_vctx.simps, fact post_at, fact form)
qed

lemma ri_owner_demand_vacuous:
  assumes st: "ri_lts k G T P (RIADemand d) Q" and ext_at: "ri_owner_extract G T n K P A"
    and unused_at: "n \<notin> ri_proc_names A"
  shows "ri_lts k (G(n := Some K)) T A (RIADemand d) Q"
    and "ri_sc G (ri_demand_target G T d) Q (RIPNew n K Q)"
proof -
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps]
  have small: "ri_sc G T P A" by (rule ri_owner_extract_vacuous(2), fact ext_at, fact unused_at)
  have edge: "ri_lts k G T A (RIADemand d) Q"
    by (rule ri_owner_demand_cong_step, rule ri_sc.SCSym, fact small, fact st, rule ri_sc.SCRef, fact qw)
  show "ri_lts k (G(n := Some K)) T A (RIADemand d) Q" by (rule ri_lts_demand_weaken_one, fact edge, fact nf)
  show "ri_sc G (ri_demand_target G T d) Q (RIPNew n K Q)"
    by (rule ri_sc.SCSym, rule ri_sc_vacuous_new, fact qw, fact nf)
qed

lemma ri_owner_demand_par:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes st: "ri_lts k G T P (RIADemand d) Q" and tr: "ri_owner_demand_transport k G T P d Q"
    and rw: "ri_proc_wf G T R"
  shows "ri_owner_demand_transport k G T (RIPPar P R) d (RIPPar Q R)"
proof (rule ri_owner_demand_transportI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar P R) A"
  let ?U = "ri_demand_target G T d"
  let ?J = "G(n := Some K)"
  note ok = ri_lts_demand_ok[OF st]
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  have tgt_eq: "ri_demand_target ?J T d = ?U" by (rule ri_demand_target_extend_name, fact ok, fact nf)
  have ru: "ri_proc_wf G ?U R" by (rule ri_demand_passive_wf, fact rw, fact ok)
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps]
  from ri_owner_extract_par_inv[OF ext_at] show "\<exists>B. ri_lts k ?J T A (RIADemand d) B \<and> ri_sc G ?U (RIPPar Q R) (RIPNew n K B)"
  proof (rule disjE)
    assume ex_at: "\<exists>D. A = RIPPar D R \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "A = RIPPar D R" and de: "ri_owner_extract G T n K P D" by (elim exE conjE)
    from ri_owner_demand_transport_at[OF tr de] obtain E where edge: "ri_lts k ?J T D (RIADemand d) E"
      and post_at: "ri_sc G ?U Q (RIPNew n K E)" by (elim exE conjE)
    have child: "ri_lts k ?J T A (RIADemand d) (RIPPar E R)" unfolding eq_at
      by (rule ri_owner_demand_par_step, fact edge, rule ri_owner_weaken_one, fact rw, fact nf)
    note ew = ri_lts_subject[OF edge, unfolded ri_action_nctx.simps ri_action_vctx.simps tgt_eq]
    have first_at: "ri_sc G ?U (RIPPar Q R) (RIPPar (RIPNew n K E) R)"
      by (rule ri_sc_par_left, fact post_at, fact ru)
    have last_at: "ri_sc G ?U (RIPPar (RIPNew n K E) R) (RIPNew n K (RIPPar E R))"
      by (rule ri_owner_hoist_left, fact nf, fact ew, fact ru)
    show ?thesis by (rule exI[where x="RIPPar E R"], rule conjI, fact child, rule ri_sc.SCTrans, fact first_at, fact last_at)
  next
    assume ex_at: "\<exists>D. A = RIPPar P D \<and> ri_owner_extract G T n K R D"
    from ex_at obtain D where eq_at: "A = RIPPar P D" and de: "ri_owner_extract G T n K R D" by (elim exE conjE)
    have child: "ri_lts k ?J T A (RIADemand d) (RIPPar Q D)" unfolding eq_at
      by (rule ri_owner_demand_par_step, rule ri_lts_demand_weaken_one, fact st, fact nf, rule ri_owner_extract_target, fact de)
    have dw_mid: "ri_proc_wf ?J (ri_demand_target ?J T d) D"
      by (rule ri_demand_passive_wf, rule ri_owner_extract_target, fact de,
          rule ri_demand_ok_name_extend, fact ok, fact nf)
    have dw: "ri_proc_wf ?J ?U D" by (fact dw_mid[unfolded tgt_eq])
    have first_at: "ri_sc G T R (RIPNew n K D)" by (rule ri_owner_extract_reclose, fact de)
    note fin_at = ri_proc_wf_finite[OF qw]
    have post_at: "ri_sc G ?U R (RIPNew n K D)"
      by (rule ri_sc_weaken, fact first_at, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2],
          simp add: ri_ctx_extends_def, rule ri_demand_target_extends, fact ok)
    have first_big: "ri_sc G ?U (RIPPar Q R) (RIPPar Q (RIPNew n K D))"
      by (rule ri_sc_par_right, fact qw, fact post_at)
    have last_at: "ri_sc G ?U (RIPPar Q (RIPNew n K D)) (RIPNew n K (RIPPar Q D))"
      by (rule ri_owner_red_hoist_right, fact nf, fact dw, fact qw)
    show ?thesis by (rule exI[where x="RIPPar Q D"], rule conjI, fact child, rule ri_sc.SCTrans, fact first_big, fact last_at)
  qed
qed


section \<open>Owner Demand Restriction\<close>

(* Source theory: RI_Owner_Demand_Restriction (v1.1.0). Original body follows. *)

lemma ri_owner_demand_finite_avoidance:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes finite_at: "finite F" and st: "ri_lts k G T P (RIADemand d) Q"
    and local_at: "\<And>n K A. n \<notin> F \<Longrightarrow> ri_owner_extract G T n K P A \<Longrightarrow>
      \<exists>B. ri_lts k (G(n := Some K)) T A (RIADemand d) B \<and> ri_sc G (ri_demand_target G T d) Q (RIPNew n K B)"
  shows "ri_owner_demand_transport k G T P d Q"
proof (rule ri_owner_demand_transportI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A"
  let ?U = "ri_demand_target G T d"
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps]
  note fin_at = ri_proc_wf_finite[OF ri_lts_source[OF st]]
  note fin_u = ri_proc_wf_finite[OF qw]
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  have finite_big: "finite (atom ` (F \<union> dom G))" using finite_at fin_at[THEN conjunct1] by simp
  obtain c :: ri_name where outside_at: "atom c \<notin> atom ` (F \<union> dom G)"
    by (rule obtain_at_base[OF finite_big])
  have cf: "c \<notin> dom G" and cF: "c \<notin> F" using outside_at by auto+
  let ?p = "(atom n \<rightleftharpoons> atom c)"
  note fixed_at = ri_name_swap_outer[OF fin_at[THEN conjunct1] fin_at[THEN conjunct2] nf cf]
  have pn: "?p \<bullet> n = c" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have inv_n_mid: "(- ?p) \<bullet> (?p \<bullet> n) = n" by (rule permute_minus_cancel)
  have inv_n: "(- ?p) \<bullet> c = n" by (fact inv_n_mid[unfolded pn])
  have inv_g_mid: "(- ?p) \<bullet> (?p \<bullet> G) = G" by (rule permute_minus_cancel)
  have inv_g: "(- ?p) \<bullet> G = G" by (fact inv_g_mid[unfolded fixed_at(1)])
  have inv_t_mid: "(- ?p) \<bullet> (?p \<bullet> T) = T" by (rule permute_minus_cancel)
  have inv_t: "(- ?p) \<bullet> T = T" by (fact inv_t_mid[unfolded fixed_at(2)])
  note fixed_u = ri_name_swap_outer[OF fin_u[THEN conjunct1] fin_u[THEN conjunct2] nf cf]
  have inv_u_mid: "(- ?p) \<bullet> (?p \<bullet> ?U) = ?U" by (rule permute_minus_cancel)
  have inv_u: "(- ?p) \<bullet> ?U = ?U" by (fact inv_u_mid[unfolded fixed_u(2)])
  have dfix: "ri_demand_move ?p d = d" by (rule ri_demand_swap_fixed, rule ri_lts_demand_ok, fact st, fact nf, fact cf)
  have inv_d: "ri_demand_move (- ?p) d = d"
    by (fact ri_demand_move_inverse[where p="?p" and d=d, unfolded dfix])
  have q_fixed: "?p \<bullet> Q = Q" by (rule ri_name_swap_proc_fixed, fact qw, fact nf, fact cf)
  have inv_q_mid: "(- ?p) \<bullet> (?p \<bullet> Q) = Q" by (rule permute_minus_cancel)
  have inv_q: "(- ?p) \<bullet> Q = Q" by (fact inv_q_mid[unfolded q_fixed])
  have ext_c: "ri_owner_extract G T c K P (?p \<bullet> A)" by (rule ri_owner_extract_refresh, fact ext_at, fact cf)
  from local_at[OF cF ext_c] obtain B where edge: "ri_lts k (G(c := Some K)) T (?p \<bullet> A) (RIADemand d) B"
    and post_at: "ri_sc G (ri_demand_target G T d) Q (RIPNew c K B)" by (elim exE conjE)
  have env_at: "(- ?p) \<bullet> (G(c := Some K)) = G(n := Some K)"
    by (simp only: ri_ctx_update_perm inv_g inv_n)
  have moved: "ri_lts k ((- ?p) \<bullet> (G(c := Some K))) ((- ?p) \<bullet> T)
      ((- ?p) \<bullet> (?p \<bullet> A)) (ri_action_move (- ?p) (RIADemand d)) ((- ?p) \<bullet> B)"
    by (rule ri_lts_move_forward, fact edge)
  have child: "ri_lts k (G(n := Some K)) T A (RIADemand d) ((- ?p) \<bullet> B)"
    by (fact moved[unfolded env_at inv_t permute_minus_cancel ri_action_move.simps inv_d])
  have new_eq: "(- ?p) \<bullet> RIPNew c K B = RIPNew n K ((- ?p) \<bullet> B)"
    by (simp only: ri_proc.perm_simps permute_pure inv_n)
  have sc_move: "ri_sc ((- ?p) \<bullet> G) ((- ?p) \<bullet> ?U) ((- ?p) \<bullet> Q) ((- ?p) \<bullet> RIPNew c K B)"
    by (rule ri_sc_perm_forward, fact post_at)
  have sc_new: "ri_sc G (ri_demand_target G T d) Q (RIPNew n K ((- ?p) \<bullet> B))"
    by (fact sc_move[unfolded inv_g inv_u inv_q new_eq])
  show "\<exists>B. ri_lts k (G(n := Some K)) T A (RIADemand d) B \<and> ri_sc G (ri_demand_target G T d) Q (RIPNew n K B)"
    by (rule exI[where x="(- ?p) \<bullet> B"], rule conjI, fact child, fact sc_new)
qed

lemma ri_owner_demand_new:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes mf: "m \<notin> dom G" and fg: "finite (dom G)" and ft: "finite (dom T)"
    and st: "ri_lts k (G(m := Some L)) T P (RIADemand d) Q"
    and tr: "ri_owner_demand_transport k (G(m := Some L)) T P d Q"
    and no: "m \<notin> ri_action_names (RIADemand d :: 'd ri_action)"
    and form: "ri_lts_ok G T (RIPNew m L P) (RIADemand d) (RIPNew m L Q)"
  shows "ri_owner_demand_transport k G T (RIPNew m L P) d (RIPNew m L Q)"
proof (rule ri_owner_demand_finite_avoidance[where F="{m}"])
  show "finite {m}" by simp
  show "ri_lts k G T (RIPNew m L P) (RIADemand d) (RIPNew m L Q)"
    by (rule ri_lts.LRes, fact fg, fact ft, fact mf, fact st, fact no, fact form)
  fix n K A assume outside_at: "n \<notin> {m}" and ext_at: "ri_owner_extract G T n K (RIPNew m L P) A"
  let ?U = "ri_demand_target G T d"
  note ok = ri_lts_ok_demand_ok[OF form]
  have mn: "m \<noteq> n" using outside_at by simp
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  have tgt_m: "ri_demand_target (G(m := Some L)) T d = ?U" by (rule ri_demand_target_extend_name, fact ok, fact mf)
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps tgt_m]
  have fu: "finite (dom ?U)" by (rule ri_demand_target_finite, fact ok, fact ft)
  from ri_owner_extract_new_inv[OF ext_at mf mn]
  show "\<exists>B. ri_lts k (G(n := Some K)) T A (RIADemand d) B \<and> ri_sc G ?U (RIPNew m L Q) (RIPNew n K B)"
  proof (rule disjE)
    let ?p = "(atom m \<rightleftharpoons> atom n)"
    assume here_at: "K = L \<and> A = ?p \<bullet> P"
    note kind_at = here_at[THEN conjunct1]
    note eq_at = here_at[THEN conjunct2]
    note fixed_at = ri_name_swap_outer[OF fg ft mf nf]
    have pm: "?p \<bullet> m = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    have env_at: "?p \<bullet> (G(m := Some L)) = G(n := Some L)"
      by (simp only: ri_ctx_update_perm fixed_at pm)
    have dfix: "ri_demand_move ?p d = d" by (rule ri_demand_swap_fixed, fact ok, fact mf, fact nf)
    have moved: "ri_lts k (?p \<bullet> (G(m := Some L))) (?p \<bullet> T) (?p \<bullet> P) (ri_action_move ?p (RIADemand d)) (?p \<bullet> Q)"
      by (rule ri_lts_move_forward, fact st)
    have child: "ri_lts k (G(n := Some K)) T A (RIADemand d) (?p \<bullet> Q)"
      unfolding kind_at eq_at by (fact moved[unfolded env_at fixed_at(2) ri_action_move.simps dfix])
    have eq_q: "RIPNew m L Q = RIPNew n L (?p \<bullet> Q)"
      by (rule ri_new_typed_alpha, fact qw, fact nf)
    have post_at: "ri_sc G ?U (RIPNew m L Q) (RIPNew n K (?p \<bullet> Q))"
      unfolding kind_at
    proof -
      have refl_at: "ri_sc G ?U (RIPNew m L Q) (RIPNew m L Q)"
        by (rule ri_sc.SCRef, rule ri_owner_close_wf, fact mf, fact qw)
      show "ri_sc G ?U (RIPNew m L Q) (RIPNew n L (?p \<bullet> Q))"
        by (metis eq_q refl_at)
    qed
    show ?thesis by (rule exI[where x="?p \<bullet> Q"], rule conjI, fact child, fact post_at)
  next
    assume deep_at: "\<exists>D. A = RIPNew m L D \<and> ri_owner_extract (G(m := Some L)) T n K P D"
    from deep_at obtain D where eq_at: "A = RIPNew m L D"
      and ext_d: "ri_owner_extract (G(m := Some L)) T n K P D" by (elim exE conjE)
    from ri_owner_demand_transport_at[OF tr ext_d] obtain E where
      de: "ri_lts k ((G(m := Some L))(n := Some K)) T D (RIADemand d) E"
      and post_mid: "ri_sc (G(m := Some L)) (ri_demand_target (G(m := Some L)) T d) Q (RIPNew n K E)" by (elim exE conjE)
    have post_at: "ri_sc (G(m := Some L)) ?U Q (RIPNew n K E)" by (fact post_mid[unfolded tgt_m])
    have env_at: "(G(m := Some L))(n := Some K) = (G(n := Some K))(m := Some L)"
      by (rule ri_sc_update_comm, fact mn)
    have mf_big: "m \<notin> dom (G(n := Some K))" using mf mn unfolding ri_scope_dom_update by auto
    have avoid: "m \<notin> ri_demand_subjects d" by (fact no[unfolded ri_action_names.simps])
    have ok_big: "ri_demand_ok (G(n := Some K)) T d" by (rule ri_demand_ok_name_extend, fact ok, fact nf)
    have child: "ri_lts k (G(n := Some K)) T A (RIADemand d) (RIPNew m L E)" unfolding eq_at
      by (rule ri_seal_raw_demand_forward, fact mf_big, fact avoid, fact ok_big, fact de[unfolded env_at])
    have nf_m: "n \<notin> dom (G(m := Some L))" by (rule ri_owner_extract_fresh, fact ext_d)
    have tgt_de: "ri_demand_target ((G(m := Some L))(n := Some K)) T d = ri_demand_target (G(m := Some L)) T d"
      by (rule ri_demand_target_extend_name, rule ri_lts_demand_ok, fact st, fact nf_m)
    note ew = ri_lts_subject[OF de, unfolded ri_action_nctx.simps ri_action_vctx.simps tgt_de tgt_m]
    have first_at: "ri_sc G ?U (RIPNew m L Q) (RIPNew m L (RIPNew n K E))"
      by (rule ri_sc.SCNew, fact fg, fact fu, fact mf, fact post_at)
    have last_at: "ri_sc G ?U (RIPNew m L (RIPNew n K E)) (RIPNew n K (RIPNew m L E))"
      by (rule ri_owner_new_comm_wf, fact mf, fact nf, fact mn, fact fg, fact fu, fact ew)
    show ?thesis by (rule exI[where x="RIPNew m L E"], rule conjI, fact child, rule ri_sc.SCTrans, fact first_at, fact last_at)
  qed
qed

lemma ri_owner_demand_cong:
  assumes pre_at: "ri_sc G T P P'" and st: "ri_lts k G T P' (RIADemand d) Q'"
    and tr: "ri_owner_demand_transport k G T P' d Q'" and post_at: "ri_sc G (ri_demand_target G T d) Q' Q"
  shows "ri_owner_demand_transport k G T P d Q"
proof (rule ri_owner_demand_transportI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A"
  let ?U = "ri_demand_target G T d"
  let ?J = "G(n := Some K)"
  show "\<exists>B. ri_lts k ?J T A (RIADemand d) B \<and> ri_sc G ?U Q (RIPNew n K B)"
  proof (cases "n \<in> ri_proc_names A")
    case True
    from ri_owner_extract_sc_transport[OF pre_at ext_at True] obtain D where
      ext_d: "ri_owner_extract G T n K P' D" and ad: "ri_sc ?J T A D" by (elim exE conjE)
    from ri_owner_demand_transport_at[OF tr ext_d] obtain B where
      db: "ri_lts k ?J T D (RIADemand d) B" and post_b: "ri_sc G ?U Q' (RIPNew n K B)" by (elim exE conjE)
    have child: "ri_lts k ?J T A (RIADemand d) B"
      by (rule ri_owner_demand_cong_step, fact ad, fact db, rule ri_sc.SCRef,
          fact ri_lts_subject[OF db, unfolded ri_action_nctx.simps ri_action_vctx.simps])
    have final_at: "ri_sc G ?U Q (RIPNew n K B)" by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact post_at, fact post_b)
    show ?thesis by (rule exI[where x=B], rule conjI, fact child, fact final_at)
  next
    case False
    have full_at: "ri_lts k G T P (RIADemand d) Q" by (rule ri_owner_demand_cong_step, fact pre_at, fact st, fact post_at)
    show ?thesis by (rule exI[where x=Q], rule conjI,
        rule ri_owner_demand_vacuous(1), fact full_at, fact ext_at, fact False,
        rule ri_owner_demand_vacuous(2), fact full_at, fact ext_at, fact False)
  qed
qed


section \<open>Seal Raw Demand Inversion\<close>

(* Source theory: RI_Seal_Raw_Demand_Inversion (v1.1.0). Original body follows. *)

lemma ri_owner_demand_fill:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes old: "ri_lts k G T P (RIADemand d) A"
    and tr: "ri_owner_demand_transport k G T P d A"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc_at: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) A R"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
  shows "ri_owner_demand_transport k G T (RIPPar P Q) (ri_demand_restrict d (dom d - set js)) (RIPPar R Q')"
proof (rule ri_owner_demand_transportI)
  fix n K C assume ext_at: "ri_owner_extract G T n K (RIPPar P Q) C"
  from ri_owner_extract_par_inv[OF ext_at] show "\<exists>B. ri_lts k (G(n := Some K)) T C (RIADemand (ri_demand_restrict d (dom d - set js))) B \<and>
    ri_sc G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') (RIPNew n K B)"
  proof (rule disjE)
    assume ex_at: "\<exists>D. C = RIPPar D Q \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "C = RIPPar D Q" and ed: "ri_owner_extract G T n K P D" by (elim exE conjE)
    from ri_owner_demand_transport_at[OF tr ed] obtain E where child: "ri_lts k (G(n := Some K)) T D (RIADemand d) E"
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

lemma ri_owner_demand_vin_empty:
  "ri_owner_demand_transport k G T (RIPVIn e x P) d Q"
proof (rule ri_owner_demand_transportI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPVIn e x P) A"
  from ri_owner_extract_vin_impossible ext_at
  show "\<exists>B. ri_lts k (G(n := Some K)) T A (RIADemand d) B \<and>
    ri_sc G (ri_demand_target G T d) Q (RIPNew n K B)" by (rule notE)
qed

lemma ri_owner_demand_transport_aux:
  assumes st: "ri_lts k G T P l Q" and eq_at: "l = RIADemand d"
  shows "ri_owner_demand_transport k G T P d Q"
  using st eq_at
proof (induction arbitrary: d rule: ri_lts.induct)
  case LNIn then show ?case by simp
next
  case LVIn
  show ?case by (rule ri_owner_demand_vin_empty)
next
  case LVOut then show ?case by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  show ?case by (rule ri_owner_demand_par, fact LPar.hyps(1)[unfolded LPar.prems],
      rule LPar.IH, fact LPar.prems, fact LPar.hyps(2))
next
  case LRes
  show ?case by (rule ri_owner_demand_new, fact LRes.hyps(3), fact LRes.hyps(1), fact LRes.hyps(2),
      fact LRes.hyps(4)[unfolded LRes.prems], rule LRes.IH, fact LRes.prems,
      fact LRes.hyps(5)[unfolded LRes.prems], fact LRes.hyps(6)[unfolded LRes.prems])
next
  case LOpen then show ?case by simp
next
  case LCong
  show ?case by (rule ri_owner_demand_cong, fact LCong.hyps(1), fact LCong.hyps(2)[unfolded LCong.prems],
      rule LCong.IH, fact LCong.prems,
      fact LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps])
next
  case LTau then show ?case by simp
next
  case LVFill
  note child = ri_owner_demand_fill[OF LVFill.hyps(1) LVFill.IH[OF refl] LVFill.hyps(2,3,4,5,6,7,8)]
  note deq = LVFill.prems[unfolded ri_action.inject]
  show ?case by (fact child[unfolded deq])
qed

lemma ri_owner_demand_transport_all:
  assumes st: "ri_lts k G T P (RIADemand d) Q"
  shows "ri_owner_demand_transport k G T P d Q"
  by (rule ri_owner_demand_transport_aux, fact st, rule refl)

lemma ri_seal_raw_demand_inversion:
  assumes nf: "n \<notin> dom G" and outer_at: "ri_lts k G T (RIPNew n K P) (RIADemand d) Q"
  shows "\<exists>S. ri_lts k (G(n := Some K)) T P (RIADemand d) S \<and>
    ri_sc G (ri_demand_target G T d) Q (RIPNew n K S)"
proof -
  have body_at: "ri_proc_wf (G(n := Some K)) T P"
    by (rule ri_boundary_wf_new_body, rule ri_lts_source, fact outer_at, fact nf)
  have ext_at: "ri_owner_extract G T n K (RIPNew n K P) P"
    by (rule ri_owner_extract.OEHere, fact nf, fact body_at)
  show ?thesis by (rule ri_owner_demand_transport_at, rule ri_owner_demand_transport_all, fact outer_at, fact ext_at)
qed


section \<open>Seal Semantic Demand Inversion\<close>

(* Source theory: RI_Seal_Semantic_Demand_Inversion (v1.1.0). Original body follows. *)

lemma ri_seal_demand_inversion:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U"
    and st: "ri_sem_demand_class_step k G H T U d M"
  shows "\<exists>A. ri_sem_demand_class_step k G (H(h := Some K)) T X d A \<and>
    ri_handle_seal G H (ri_sem_demand_target G H T d) h K A M"
proof -
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  let ?D = "ri_sem_demand_target G H T d"
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have chart: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have chart_small: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, fact chart)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have ok: "ri_sem_demand_ok G H T d" by (fact st[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have big_ok: "ri_sem_demand_ok G (H(h := Some K)) T d" by (rule ri_seal_demand_ok, fact ok, fact hf)
  have tgt_eq: "ri_sem_demand_target G (H(h := Some K)) T d = ?D" by (rule ri_seal_demand_target, fact ok, fact hf)
  have raw_tgt: "ri_demand_target ?E T (ri_realize_demand c d) = ?D" by (rule ri_sem_demand_target_realize, fact chart_small, fact ok)
  have ex_at: "\<exists>Q. ri_lts k ?E T (RIPNew (c h) K P) (RIADemand (ri_realize_demand c d)) Q \<and>
      M = ri_config_class G H ?D c Q"
    by (rule ri_sem_demand_class_step_rep[THEN iffD1], fact small_at, fact ok, fact st[unfolded uu])
  from ex_at obtain Q where raw_at: "ri_lts k ?E T (RIPNew (c h) K P) (RIADemand (ri_realize_demand c d)) Q"
    and mm: "M = ri_config_class G H ?D c Q" by (elim exE conjE)
  from ri_seal_raw_demand_inversion[OF nf raw_at] obtain S where
    child: "ri_lts k (?E(c h := Some K)) T P (RIADemand (ri_realize_demand c d)) S"
    and post_mid: "ri_sc ?E (ri_demand_target ?E T (ri_realize_demand c d)) Q (RIPNew (c h) K S)" by (elim exE conjE)
  have post_at: "ri_sc ?E ?D Q (RIPNew (c h) K S)" by (fact post_mid[unfolded raw_tgt])
  have child_at: "ri_lts k ?J T P (RIADemand (ri_realize_demand c d)) S" unfolding env_eq by (fact child)
  let ?A = "ri_config_class G (H(h := Some K)) ?D c S"
  have step_at: "ri_sem_demand_class_step k G (H(h := Some K)) T X d ?A" unfolding xx
    by (rule ri_sem_demand_class_step_rep[THEN iffD2], fact cp, fact big_ok,
        rule exI[where x=S], rule conjI, fact child_at, unfold tgt_eq, rule refl)
  have cs_mid: "ri_config_rep G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T d) c S"
    by (rule ri_sem_demand_endpoint, fact cp, fact big_ok, fact child_at)
  have cs: "ri_config_rep G (H(h := Some K)) ?D c S" by (fact cs_mid[unfolded tgt_eq])
  have cq: "ri_config_rep G H ?D c Q" by (rule ri_sem_demand_endpoint, fact small_at, fact ok, fact raw_at)
  have orb: "ri_config_orbit G H ?D c Q c (RIPNew (c h) K S)" by (rule ri_config_orbit_sc, fact cq, fact post_at)
  have eq_at: "ri_config_class G H ?D c Q = ri_config_class G H ?D c (RIPNew (c h) K S)"
    by (rule ri_config_class_eq[THEN iffD2], fact cq, rule ri_config_orbit_rep(2), fact orb, fact orb)
  have seal_at: "ri_handle_seal G H ?D h K ?A M" unfolding mm eq_at by (rule ri_handle_sealI, fact hf, fact cs)
  show ?thesis by (rule exI[where x="?A"], rule conjI, fact step_at, fact seal_at)
qed


section \<open>NWSS Seal VIn Field\<close>

(* Source theory: RI_NWSS_Seal_VIn_Field (v1.1.0). Original body follows. *)

lemma ri_nwss_seal_vin_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_vin_at k (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_vin_at_def, intro allI impI)
  fix d A v
  assume edge_at: "ri_sem_demand_class_step k G H T U d A"
    and pay_at: "ri_sem_supply_ok G H T d v"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have ok: "ri_sem_demand_ok G H T d" by (fact edge_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have pay_old: "ri_sem_supply_ok G (H(h := Some K)) T d v"
    by (rule ri_seal_supply_iff[THEN iffD2], fact ok, fact hf, fact pay_at)
  from ri_seal_demand_inversion[OF sx edge_at] obtain A0 where
    old_step: "ri_sem_demand_class_step k G (H(h := Some K)) T X d A0"
    and sa: "ri_handle_seal G H (ri_sem_demand_target G H T d) h K A0 A" by (elim exE conjE)
  have obs_at: "ri_nwss_obligations k R G (H(h := Some K)) T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have vin_at: "ri_nwss_vin_at k R G (H(h := Some K)) T X Y" by (rule ri_nwss_obligations_parts(3), fact obs_at)
  have ex_at: "\<exists>B C Z. ri_sem_discharge G (H(h := Some K)) T d v A0 B \<and>
      ri_demand_challenge G (H(h := Some K)) T d v Y C \<and>
      ri_sem_tau_star k G (H(h := Some K)) T C Z \<and> R G (H(h := Some K)) T B Z"
    using vin_at old_step pay_old unfolding ri_nwss_vin_at_def by blast
  from ex_at obtain B0 C0 Z0 where dis_at: "ri_sem_discharge G (H(h := Some K)) T d v A0 B0"
    and ch_at: "ri_demand_challenge G (H(h := Some K)) T d v Y C0"
    and path_at: "ri_sem_tau_star k G (H(h := Some K)) T C0 Z0"
    and rel_end: "R G (H(h := Some K)) T B0 Z0" by (elim exE conjE)
  from ri_seal_demand_discharge_forward[OF sa ok dis_at] obtain B where
    new_dis: "ri_sem_discharge G H T d v A B" and sb: "ri_handle_seal G H T h K B0 B" by (elim exE conjE)
  from ri_seal_demand_challenge_forward[OF sy ok ch_at] obtain C where
    new_ch: "ri_demand_challenge G H T d v V C" and sc_at: "ri_handle_seal G H T h K C0 C" by (elim exE conjE)
  from ri_seal_tau_star_forward[OF sc_at path_at] obtain Z where
    new_path: "ri_sem_tau_star k G H T C Z" and sz: "ri_handle_seal G H T h K Z0 Z" by (elim exE conjE)
  show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
      ri_demand_challenge G H T d v V C \<and> ri_sem_tau_star k G H T C Z \<and> ri_nwss_seal_image R G H T B Z"
    by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=Z], rule conjI, fact new_dis,
        rule conjI, fact new_ch, rule conjI, fact new_path, rule ri_nwss_seal_imageI, fact rel_end, fact sb, fact sz)
qed

lemma ri_nwss_seal_image_vin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_vin_at k (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_vin_at k R G H T U V" by (rule ri_nwss_obligations_parts(3), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_vin_mono[where R=R])
      fix J L T' A B assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_vin_at k R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_vin_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_five_fields:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_vin_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_tau_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
  by (rule conjI, rule ri_nwss_seal_image_vin, fact family_at, fact pair_at,
      rule ri_nwss_seal_image_four_fields, fact family_at, fact pair_at)

end
