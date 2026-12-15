theory RI_Causal_Fresh_Challenge_Absorption
  imports RI_Causal_Budget_One_Tau
begin

section \<open>Causal Challenge Absorption\<close>

(* Source theory: RI_Causal_Challenge_Absorption (v1.1.0). Original body follows. *)

text \<open>A supplied environmental challenge is part of the common
spectator, not an additional layer of the relation. The actual completed
attack is matched at the already proved one-parallel Tau theorem.\<close>
lemma ri_cpar_supplied_tau_unary:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and cs: "ri_config_rep G H T c S"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar S (RIPPar F P))) A"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar S (RIPPar F Q))) Z \<and>
    ri_unary_closure (ri_cpar_image R) G H T A Z"
proof -
  let ?E = "ri_chart_env G H c"
  have csp: "ri_config_rep G H T c (RIPPar S F)" by (rule ri_cpar_rep, fact cs, fact cf)
  have ap: "ri_sc ?E T (RIPPar (RIPPar S F) P) (RIPPar S (RIPPar F P))"
    by (rule ri_sc_par_assoc_wf, rule ri_config_rep_proc, fact cs, rule ri_config_rep_proc, fact cf, rule ri_config_rep_proc, fact cp)
  have aq: "ri_sc ?E T (RIPPar (RIPPar S F) Q) (RIPPar S (RIPPar F Q))"
    by (rule ri_sc_par_assoc_wf, rule ri_config_rep_proc, fact cs, rule ri_config_rep_proc, fact cf, rule ri_config_rep_proc, fact cq)
  have ep: "ri_config_class G H T c (RIPPar (RIPPar S F) P) = ri_config_class G H T c (RIPPar S (RIPPar F P))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact csp, fact cp, fact ap)
  have eq: "ri_config_class G H T c (RIPPar (RIPPar S F) Q) = ri_config_class G H T c (RIPPar S (RIPPar F Q))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact csp, fact cq, fact aq)
  have at: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPPar S F) P)) A"
    unfolding ep by (fact attack)
  from ri_cpar_nwss_tau_unary[OF nw csp cp cq rel at] obtain Z where
    run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar (RIPPar S F) Q)) Z"
    and end_rel: "ri_unary_closure (ri_cpar_image R) G H T A Z" by (elim exE conjE)
  have path: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar S (RIPPar F Q))) Z"
    by (fact run[unfolded eq])
  show ?thesis by (rule exI[where x=Z], rule conjI, fact path, fact end_rel)
qed

lemma ri_cpar_known_challenge_unary:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPPar F P)) u K C"
    and decl: "ri_ref_kind G H w = Some K"
  shows "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and>
    ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar F Q)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_unary_closure (ri_cpar_image R) G H T A Z"
proof -
  let ?S = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c w) :: 'd ri_proc"
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have both: "ri_config_rep G H T c (RIPPar F P)" by (rule ri_cpar_rep, fact cf, fact cp)
  have bothq: "ri_config_rep G H T c (RIPPar F Q)" by (rule ri_cpar_rep, fact cf, fact cq)
  have csp: "ri_config_rep G H T c (RIPPar ?S P)" by (rule ri_known_challenge_rep_wf, fact cp, fact chan, fact decl)
  have cs: "ri_config_rep G H T c ?S"
    by (rule ri_causal_rep_from_wf, fact cp, rule ri_completion_wf_par_components[THEN conjunct1], rule ri_config_rep_proc, fact csp)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  from ri_known_receive_res_exists_unique[OF cc decl] obtain A where recv_at: "ri_known_receive_res G H T K w C A" by blast
  have chp: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar F P))
      (ri_config_class G H T c (RIPPar ?S (RIPPar F P)))"
    by (rule ri_known_challengeI, fact both, fact chan, fact decl)
  have chq: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar ?S (RIPPar F Q)))"
    by (rule ri_known_challengeI, fact bothq, fact chan, fact decl)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar F P))) A"
    by (rule ri_known_challenge_completion, fact step_at, fact recv_at, fact chp)
  from ri_cpar_supplied_tau_unary[OF nw cf cp cq cs rel attack] obtain Z where
    run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar F Q))) Z"
    and end_rel: "ri_unary_closure (ri_cpar_image R) G H T A Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=A], rule exI[where x="ri_config_class G H T c (RIPPar ?S (RIPPar F Q))"],
    rule exI[where x=Z], rule conjI, fact recv_at, rule conjI, fact chq, rule conjI, fact run, fact end_rel)
qed

theorem ri_cpar_demand_challenge_unary:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and step_at: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPPar F P)) d A"
    and pay: "ri_sem_supply_ok G H T d v"
  shows "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
    ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar F Q)) C \<and>
    ri_sem_tau_star k G H T C Z \<and> ri_unary_closure (ri_cpar_image R) G H T B Z"
proof -
  have dem: "ri_sem_demand_ok G H T d" by (fact step_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have fd: "finite (dom d)" by (fact dem[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  from ri_sem_provider_enum[OF fd] obtain zs where dist: "distinct zs" and enum_at: "set zs = dom d" by (elim exE conjE)
  let ?S = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  have both: "ri_config_rep G H T c (RIPPar F P)" by (rule ri_cpar_rep, fact cf, fact cp)
  have bothq: "ri_config_rep G H T c (RIPPar F Q)" by (rule ri_cpar_rep, fact cf, fact cq)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have cs: "ri_config_rep G H T c ?S"
    by (rule ri_sem_provider_rep, fact world, rule ri_config_rep_chart, fact cp, fact dem, fact pay, fact enum_at)
  from ri_sem_demand_class_step_rep[OF both dem, THEN iffD1, OF step_at] obtain W where
    raw: "ri_lts k (ri_chart_env G H c) T (RIPPar F P) (RIADemand (ri_realize_demand c d)) W"
    and aeq: "A = ri_config_class G H (ri_sem_demand_target G H T d) c W" by (elim exE conjE)
  have cw: "ri_config_rep G H (ri_sem_demand_target G H T d) c W"
    by (rule ri_sem_demand_endpoint, fact both, fact dem, fact raw)
  have ac: "A \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    unfolding aeq by (rule ri_config_class_member, fact cw)
  from ri_sem_discharge_total[OF world dem pay ac] obtain B where dis: "ri_sem_discharge G H T d v A B" by (elim exE)
  have chp: "ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar F P))
      (ri_config_class G H T c (RIPPar ?S (RIPPar F P)))"
    by (rule ri_demand_challengeI, fact both, fact dem, fact pay, fact dist, fact enum_at)
  have chq: "ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar ?S (RIPPar F Q)))"
    by (rule ri_demand_challengeI, fact bothq, fact dem, fact pay, fact dist, fact enum_at)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar F P))) B"
    by (rule ri_demand_challenge_completion, fact step_at, fact dis, fact chp)
  from ri_cpar_supplied_tau_unary[OF nw cf cp cq cs rel attack] obtain Z where
    run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar F Q))) Z"
    and end_rel: "ri_unary_closure (ri_cpar_image R) G H T B Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=B], rule exI[where x="ri_config_class G H T c (RIPPar ?S (RIPPar F Q))"],
    rule exI[where x=Z], rule conjI, fact dis, rule conjI, fact chq, rule conjI, fact run, fact end_rel)
qed

lemma ri_cpar_nwss_vin_field_unary:
  assumes nw: "ri_nwss k R" and image_at: "ri_cpar_image R G H T X Y"
  shows "ri_nwss_vin_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y"
proof -
  from image_at obtain c F P Q where cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)" and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  show ?thesis unfolding x y ri_nwss_vin_at_def
  proof (intro allI impI)
    fix d A v assume st: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPPar F P)) d A"
      and pay: "ri_sem_supply_ok G H T d v"
    show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
      ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar F Q)) C \<and>
      ri_sem_tau_star k G H T C Z \<and> ri_unary_closure (ri_cpar_image R) G H T B Z"
      by (rule ri_cpar_demand_challenge_unary, fact nw, fact cf, fact cp, fact cq, fact rel, fact st, fact pay)
  qed
qed


section \<open>Causal Fresh Challenge Absorption\<close>

(* Source theory: RI_Causal_Fresh_Challenge_Absorption (v1.1.0). Original body follows. *)

text \<open>Close a matched finite path at the same public coordinate.
The result uses only the unary closure of the given endpoint family.\<close>
lemma ri_causal_name_close_star:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep (G(e := Some K)) H T c P" and ef: "e \<notin> dom (ri_chart_env G H c)"
    and run: "ri_sem_tau_star k (G(e := Some K)) H T (ri_config_class (G(e := Some K)) H T c P) Z"
  shows "\<exists>V. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPNew e K P)) V \<and>
    ri_name_close_at G H T e K Z V"
proof -
  let ?J = "G(e := Some K)"
  let ?E = "ri_chart_env G H c"
  have nf: "e \<notin> dom G" using ef unfolding ri_chart_env_dom by auto
  have env: "ri_chart_env ?J H c = ?E(e := Some K)" by (rule ri_chart_public_single_env, fact ef)
  from ri_sem_tau_star_rep[OF cp, THEN iffD1, OF run] obtain Q where
    path: "ri_red_star k (ri_chart_env ?J H c) T P Q" and eq: "Z = ri_config_class ?J H T c Q" by (elim exE conjE)
  have cq: "ri_config_rep ?J H T c Q" by (rule ri_cpar_star_rep, fact cp, fact path)
  have closedp: "ri_config_rep G H T c (RIPNew e K P)" by (rule ri_name_close_rep_wf, fact nf, fact cp)
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF closedp]]
  have path_closed: "ri_red_star k ?E T (RIPNew e K P) (RIPNew e K Q)"
    by (rule ri_seal_red_star_new, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact ef, fact path[unfolded env])
  have run_closed: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPNew e K P)) (ri_config_class G H T c (RIPNew e K Q))"
    by (rule ri_sem_tau_star_raw_reverse, fact closedp, fact path_closed)
  have close_q: "ri_name_close_at G H T e K Z (ri_config_class G H T c (RIPNew e K Q))"
    unfolding eq by (rule ri_name_close_atI, fact nf, fact cq)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPNew e K Q)"], rule conjI, fact run_closed, fact close_q)
qed

text \<open>Open the entire supplied attack, not just its input component.
The chosen auxiliary coordinate is fresh for the original LTS. The
requested challenge index is recovered by the existing closed-challenge
index-independence theorem, even if it collides with a chart coordinate.\<close>
theorem ri_cpar_fresh_challenge_unary:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPPar F P)) u K C"
    and df: "d \<notin> dom G"
  shows "\<exists>A B Z. ri_fresh_receive G H T K C A \<and>
    ri_fresh_challenge G H T u d K (ri_config_class G H T c (RIPPar F Q)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_unary_closure (ri_cpar_image R) G H T A Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?a = "ri_realize_ref c u"
  let ?FP = "RIPPar F P"
  let ?FQ = "RIPPar F Q"
  have both: "ri_config_rep G H T c ?FP" by (rule ri_cpar_rep, fact cf, fact cp)
  have bothq: "ri_config_rep G H T c ?FQ" by (rule ri_cpar_rep, fact cf, fact cq)
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have um: "u \<in> ri_refs G H" by (fact step_at[unfolded ri_nin_res_step_def, THEN conjunct1])
  from ri_nin_res_step_rep[OF both um, THEN iffD1, OF step_at] obtain n X where
    raw: "ri_lts k ?E T ?FP (RIANIn ?a n K) X"
    and ce: "C = ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c X)" by (elim exE conjE)
  have cx: "ri_config_rep (G(n := Some K)) H T c X" by (rule ri_nin_raw_open_at(1), fact both, fact raw)
  have nf: "n \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact both, fact raw)
  have open_at: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c X)"
    unfolding ce by (rule ri_nin_raw_open_at(3), fact both, fact raw)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  have aux: "\<exists>e. e \<notin> {} \<and> e \<notin> dom ?E \<and> e \<noteq> n \<and> ri_lts k (?E(e := Some K)) T ?FP (RIANIn ?a n K) X"
    by (rule ri_lts_nin_auxiliary_name, fact raw, simp)
  from aux obtain e where ef: "e \<notin> dom ?E" and en: "e \<noteq> n" by (elim exE conjE)
  let ?J = "G(e := Some K)"
  let ?D = "?E(e := Some K)"
  let ?S = "RIPNOut ?a e :: 'd ri_proc"
  have efg: "e \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact ef)
  have env: "ri_chart_env ?J H c = ?D" by (rule ri_chart_public_single_env, fact ef)
  from ri_fresh_receive_subst[OF cx nf ef] obtain W where
    graph: "ri_proc_subst (?E(n := Some K)) T ?D T (id(n := e)) RI_X X W"
    and cw: "ri_config_rep ?J H T c W"
    and closed_eq: "ri_config_class G H T c (RIPNew n K X) = ri_config_class G H T c (RIPNew e K W)"
    by (elim exE conjE)
  have ne: "n \<noteq> e" by (rule not_sym, fact en)
  have raw_big: "ri_lts k ?D T ?FP (RIANIn ?a n K) X"
    by (rule ri_causal_fresh_input_graph_open(1), fact raw, fact ef, fact ne, fact graph)
  have graph_big: "ri_proc_subst (?D(n := Some K)) T ?D T (id(n := e)) RI_X X W"
    by (rule ri_causal_fresh_input_graph_open(2), fact raw, fact ef, fact ne, fact graph)
  have decl: "?D e = Some K" by simp
  have red: "ri_red k ?D T (RIPPar ?S ?FP) W"
    by (rule ri_lts_nin_full_red, fact raw_big, fact decl, fact graph_big)
  have cfj: "ri_config_rep ?J H T c F" by (rule ri_causal_public_open_rep(1), fact cf, fact ef)
  have cpj: "ri_config_rep ?J H T c P" by (rule ri_causal_public_open_rep(1), fact cp, fact ef)
  have cqj: "ri_config_rep ?J H T c Q" by (rule ri_causal_public_open_rep(1), fact cq, fact ef)
  have px: "ri_public_extension G H T ?J (ri_config_class G H T c P) (ri_config_class ?J H T c P)"
    by (rule ri_causal_public_open_rep(2), fact cp, fact ef)
  have qx: "ri_public_extension G H T ?J (ri_config_class G H T c Q) (ri_config_class ?J H T c Q)"
    by (rule ri_causal_public_open_rep(2), fact cq, fact ef)
  have mon: "ri_nwss_mon_at R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_nwss_obligations_parts(8), rule ri_nwss_parts(4), fact nw, fact rel)
  have relj: "R ?J H T (ri_config_class ?J H T c P) (ri_config_class ?J H T c Q)"
    using mon px qx unfolding ri_nwss_mon_at_def by blast
  have cs: "ri_config_rep ?J H T c ?S"
    by (rule ri_causal_rep_from_wf, fact cpj, unfold env, rule ri_completion_wf_par_components[THEN conjunct1], rule ri_red_source, fact red)
  have srcp: "ri_config_rep ?J H T c (RIPPar ?S ?FP)" by (rule ri_cpar_rep, fact cs, rule ri_cpar_rep, fact cfj, fact cpj)
  have srcq: "ri_config_rep ?J H T c (RIPPar ?S ?FQ)" by (rule ri_cpar_rep, fact cs, rule ri_cpar_rep, fact cfj, fact cqj)
  have red_sem: "ri_red k (ri_chart_env ?J H c) T (RIPPar ?S ?FP) W" unfolding env by (fact red)
  have attack: "ri_sem_tau k ?J H T (ri_config_class ?J H T c (RIPPar ?S ?FP)) (ri_config_class ?J H T c W)"
    by (rule ri_sem_tau_rep[THEN iffD2], fact srcp, rule exI[where x=W], rule conjI, fact red_sem, rule refl)
  from ri_cpar_supplied_tau_unary[OF nw cfj cpj cqj cs relj attack] obtain Z0 where
    run: "ri_sem_tau_star k ?J H T (ri_config_class ?J H T c (RIPPar ?S ?FQ)) Z0"
    and end_rel: "ri_unary_closure (ri_cpar_image R) ?J H T (ri_config_class ?J H T c W) Z0" by (elim exE conjE)
  from ri_causal_name_close_star[OF srcq ef run] obtain Z where
    closed_run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPNew e K (RIPPar ?S ?FQ))) Z"
    and close_z: "ri_name_close_at G H T e K Z0 Z" by (elim exE conjE)
  have close_w: "ri_name_close_at G H T e K (ri_config_class ?J H T c W) (ri_config_class G H T c (RIPNew e K W))"
    by (rule ri_name_close_atI, fact efg, fact cw)
  have final_rel: "ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c (RIPNew e K W)) Z"
    by (rule ri_cpar_unary_common_close, fact end_rel, fact close_w, fact close_z)
  have close_x: "ri_name_close_at G H T n K (ri_config_class (G(n := Some K)) H T c X) (ri_config_class G H T c (RIPNew n K X))"
    by (rule ri_name_close_atI, fact nf, fact cx)
  have recv_n: "ri_fresh_receive G H T K C (ri_config_class G H T c (RIPNew n K X))" unfolding ri_fresh_receive_def
    by (rule conjI, fact cc, rule exI[where x=n], rule exI[where x="ri_config_class (G(n := Some K)) H T c X"], rule conjI, fact open_at, fact close_x)
  have recv_e: "ri_fresh_receive G H T K C (ri_config_class G H T c (RIPNew e K W))" by (fact recv_n[unfolded closed_eq])
  have ch_e: "ri_fresh_challenge G H T u e K (ri_config_class G H T c ?FQ) (ri_config_class G H T c (RIPNew e K (RIPPar ?S ?FQ)))"
    by (rule ri_fresh_challengeI, fact bothq, fact chan, fact ef)
  have car_q: "ri_config_class G H T c ?FQ \<in> ri_config_carrier G H T" by (rule ri_config_class_member, fact bothq)
  from ri_fresh_challenge_exists_unique[OF car_q chan df] obtain B where
    ch_d: "ri_fresh_challenge G H T u d K (ri_config_class G H T c ?FQ) B" by blast
  have be: "B = ri_config_class G H T c (RIPNew e K (RIPPar ?S ?FQ))"
    by (rule ri_fresh_challenge_index_equal, fact car_q, fact ch_d, fact ch_e)
  have run_d: "ri_sem_tau_star k G H T B Z" unfolding be by (fact closed_run)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPNew e K W)"], rule exI[where x=B], rule exI[where x=Z],
    rule conjI, fact recv_e, rule conjI, fact ch_d, rule conjI, fact run_d, fact final_rel)
qed

lemma ri_cpar_nwss_nin_field_unary:
  assumes nw: "ri_nwss k R" and image_at: "ri_cpar_image R G H T X Y"
  shows "ri_nwss_nin_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y"
proof -
  from image_at obtain c F P Q where cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)" and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  show ?thesis unfolding x y ri_nwss_nin_at_def
  proof (intro allI impI)
    fix u K C assume st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPPar F P)) u K C"
    show "(\<forall>w. ri_ref_kind G H w = Some K \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar F Q)) B \<and>
        ri_sem_tau_star k G H T B Z \<and> ri_unary_closure (ri_cpar_image R) G H T A Z)) \<and>
      (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K (ri_config_class G H T c (RIPPar F Q)) B \<and>
        ri_sem_tau_star k G H T B Z \<and> ri_unary_closure (ri_cpar_image R) G H T A Z))"
    proof (rule conjI)
      show "\<forall>w. ri_ref_kind G H w = Some K \<longrightarrow>
        (\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar F Q)) B \<and>
        ri_sem_tau_star k G H T B Z \<and> ri_unary_closure (ri_cpar_image R) G H T A Z)"
      proof (intro allI impI)
        fix w assume decl: "ri_ref_kind G H w = Some K"
        show "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar F Q)) B \<and>
          ri_sem_tau_star k G H T B Z \<and> ri_unary_closure (ri_cpar_image R) G H T A Z"
          by (rule ri_cpar_known_challenge_unary, fact nw, fact cf, fact cp, fact cq, fact rel, fact st, fact decl)
      qed
    next
      show "\<forall>d. d \<notin> dom G \<longrightarrow>
        (\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K (ri_config_class G H T c (RIPPar F Q)) B \<and>
        ri_sem_tau_star k G H T B Z \<and> ri_unary_closure (ri_cpar_image R) G H T A Z)"
      proof (intro allI impI)
        fix d assume df: "d \<notin> dom G"
        show "\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K (ri_config_class G H T c (RIPPar F Q)) B \<and>
          ri_sem_tau_star k G H T B Z \<and> ri_unary_closure (ri_cpar_image R) G H T A Z"
          by (rule ri_cpar_fresh_challenge_unary, fact nw, fact cf, fact cp, fact cq, fact rel, fact st, fact df)
      qed
    qed
  qed
qed

end
