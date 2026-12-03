theory RI_Owner_Demand_Transport
  imports RI_Owner_Demand_Fill_Transport
begin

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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
