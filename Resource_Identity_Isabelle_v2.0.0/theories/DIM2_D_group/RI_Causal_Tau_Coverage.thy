theory RI_Causal_Tau_Coverage
  imports RI_Causal_Tau_Cases
    RI_NWSS_Seal_Out_Field
begin

section \<open>Causal Output Replay\<close>

(* Source theory: RI_Causal_Output_Replay (v1.1.0). Original body follows. *)

text \<open>All replay takes place on the original shared chart. A visible
  output is not a reduction: its exposure SC retains the provider, and
  only the surrounding finite Tau paths are replayed.\<close>
lemma ri_causal_rep_from_wf:
  assumes cp: "ri_config_rep G H T c P" and wf: "ri_proc_wf (ri_chart_env G H c) T Q"
  shows "ri_config_rep G H T c Q"
  unfolding ri_config_rep_def
  by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp, fact wf)

lemma ri_causal_sem_star_par:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q"
    and run: "ri_sem_tau_star k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
proof -
  let ?G = "ri_chart_env G H c"
  from ri_sem_tau_star_rep[OF cp, THEN iffD1, OF run] obtain A where
    raw: "ri_red_star k ?G T P A" and eq: "ri_config_class G H T c Q = ri_config_class G H T c A"
    by (elim exE conjE)
  have ca: "ri_config_rep G H T c A" by (rule ri_cpar_star_rep, fact cp, fact raw)
  have lifted: "ri_red_star k ?G T (RIPPar F P) (RIPPar F A)"
    by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cf, fact raw)
  have path: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F A))"
    by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact cf, fact cp, fact lifted)
  have end_eq: "ri_config_class G H T c (RIPPar F Q) = ri_config_class G H T c (RIPPar F A)"
    by (rule ri_cpar_representative, fact cq, fact cf, fact ca, fact eq)
  show ?thesis unfolding end_eq by (fact path)
qed

lemma ri_causal_replay_one:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and exposed: "ri_sc (ri_chart_env G H c) T P (RIPPar (RIPVOut a v) S)"
    and field: "ri_nwss_out_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (RIPVOut a v) Q'))"
proof -
  let ?G = "ri_chart_env G H c"
  let ?O = "RIPVOut a v :: 'd ri_proc"
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF exposed]]
  have wo: "ri_proc_wf ?G T ?O" by (fact parts[THEN conjunct1])
  have co: "ri_config_rep G H T c ?O" by (rule ri_causal_rep_from_wf, fact cp, fact wo)
  obtain D where chan: "?G a = Some (RIValueKind D)" and adm: "ri_value_adm T v D"
    using wo by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cp] chan] obtain u where
    real: "ri_realize_ref c u = a" and decl: "ri_ref_kind G H u = Some (RIValueKind D)" by (elim exE conjE)
  let ?l = "RISNVOut u v"
  have ok: "ri_nb_ok G H T ?l" unfolding ri_nb_ok.simps
    by (rule exI[where x=D], rule conjI, fact decl, fact adm)
  have label: "ri_sem_output_label ?l" by simp
  have raw_out: "ri_lts k ?G T P (RIAVOut a v) S" by (rule ri_vout_exposure_lts, fact exposed)
  have raw_label: "ri_lts k ?G T P (ri_nb_realize c ?l) S" by (simp only: ri_nb_realize.simps real, fact raw_out)
  have attack0: "ri_nb_class_step k G H T (ri_config_class G H T c P) ?l
    (ri_config_class G H (ri_nb_target G H T ?l) c S)"
    by (rule ri_nb_class_step_intro, fact cp, fact ok, fact raw_label)
  have attack: "ri_nb_class_step k G H T (ri_config_class G H T c P) ?l (ri_config_class G H T c S)"
    by (fact attack0[unfolded ri_nb_target.simps])
  from field label attack obtain Z where weak: "ri_sem_weak_out k G H T (ri_config_class G H T c Q) ?l Z"
    and rel: "R G H T (ri_config_class G H T c S) Z" unfolding ri_nwss_out_at_def by blast
  from ri_sem_weak_out_rep[OF cq label ok, THEN iffD1, OF weak] obtain A B Q' where
    pre: "ri_red_star k ?G T Q A" and visible0: "ri_lts k ?G T A (ri_nb_realize c ?l) B"
    and post: "ri_red_star k ?G T B Q'" and eq: "Z = ri_config_class G H T c Q'" by (elim exE conjE)
  have visible: "ri_lts k ?G T A (RIAVOut a v) B" by (fact visible0[unfolded ri_nb_realize.simps real])
  have ca: "ri_config_rep G H T c A" by (rule ri_cpar_star_rep, fact cq, fact pre)
  have expose: "ri_sc ?G T A (RIPPar ?O B)" by (rule ri_lts_vout_exposure, fact visible)
  have cb: "ri_config_rep G H T c B"
    by (rule ri_causal_rep_from_wf, fact ca, rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, fact expose)
  have cq': "ri_config_rep G H T c Q'" by (rule ri_cpar_star_rep, fact cb, fact post)
  have eq_a: "ri_config_class G H T c A = ri_config_class G H T c (RIPPar ?O B)"
    by (rule ri_cpar_sc_class, fact ca, fact expose)
  have p0: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c A)"
    by (rule ri_sem_tau_star_raw_reverse, fact cq, fact pre)
  have p1: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?O B))
    (ri_config_class G H T c (RIPPar ?O Q'))"
    by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact co, fact cb,
        rule ri_cpar_red_star_right, fact wo, fact post)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?O Q'))"
    by (rule ri_sem_tau_star_trans, fact p0[unfolded eq_a], fact p1)
  show ?thesis by (rule exI[where x=Q'], rule conjI, fact cq', rule conjI, fact rel[unfolded eq], fact run)
qed


section \<open>Causal Packet Replay\<close>

(* Source theory: RI_Causal_Packet_Replay (v1.1.0). Original body follows. *)

text \<open>Consume the attacker's indexed provider list as observations,
  but retain every matched defender provider as a parallel component.
  The child Out contract is needed at every related residual, not just
  the initial pair. This is a local matching contract, not Common Parallel.\<close>
theorem ri_causal_packet_replay:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes field: "\<And>X Y. R G H T X Y \<Longrightarrow> ri_nwss_out_at k R G H T X Y"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and exposed: "ri_sc (ri_chart_env G H c) T P (RIPPar (ri_demand_providers delta nu zs) S)"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (ri_demand_providers delta nu zs) Q'))"
  using cp cq exposed rel
proof (induction zs arbitrary: P Q)
  case Nil
  let ?G = "ri_chart_env G H c"
  have ex: "ri_sc ?G T P (RIPPar RIPZero S)"
    by (fact Nil.prems(3)[unfolded ri_demand_providers_def ri_test_list.simps])
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF ex]]
  have wz: "ri_proc_wf ?G T RIPZero" by (fact parts[THEN conjunct1])
  have ws: "ri_proc_wf ?G T S" by (fact parts[THEN conjunct2])
  have wq: "ri_proc_wf ?G T Q" by (rule ri_config_rep_proc, fact Nil.prems(2))
  have sc: "ri_sc ?G T P S"
    by (rule ri_sc.SCTrans, fact ex, rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact wz, fact ws, rule ri_sc_par_unit, fact ws)
  have pe: "ri_config_class G H T c P = ri_config_class G H T c S"
    by (rule ri_cpar_sc_class, fact Nil.prems(1), fact sc)
  have cz: "ri_config_rep G H T c RIPZero" by (rule ri_causal_rep_from_wf, fact Nil.prems(2), fact wz)
  have qsc: "ri_sc ?G T (RIPPar RIPZero Q) Q"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact wz, fact wq, rule ri_sc_par_unit, fact wq)
  have qe: "ri_config_class G H T c (RIPPar RIPZero Q) = ri_config_class G H T c Q"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cz, fact Nil.prems(2), fact qsc)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar RIPZero Q))"
    unfolding qe by (rule ri_sem_tau_star_refl, rule ri_config_class_member, fact Nil.prems(2))
  show ?case unfolding ri_demand_providers_def ri_test_list.simps
    by (rule exI[where x=Q], rule conjI, fact Nil.prems(2), rule conjI, fact Nil.prems(4)[unfolded pe], fact run)
next
  case (Cons z zs)
  let ?G = "ri_chart_env G H c"
  let ?O = "RIPVOut (the (delta z)) (nu z) :: 'd ri_proc"
  let ?K = "ri_demand_providers delta nu zs :: 'd ri_proc"
  have packet_eq: "ri_demand_providers delta nu (z # zs) = RIPPar ?O ?K"
    unfolding ri_demand_providers_def ri_test_list.simps by (rule refl)
  have ex: "ri_sc ?G T P (RIPPar (RIPPar ?O ?K) S)" by (fact Cons.prems(3)[unfolded packet_eq])
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF ex]]
  note inner = ri_completion_wf_par_components[OF parts[THEN conjunct1]]
  have wo: "ri_proc_wf ?G T ?O" by (fact inner[THEN conjunct1])
  have wk: "ri_proc_wf ?G T ?K" by (fact inner[THEN conjunct2])
  have ws: "ri_proc_wf ?G T S" by (fact parts[THEN conjunct2])
  have co: "ri_config_rep G H T c ?O" by (rule ri_causal_rep_from_wf, fact Cons.prems(1), fact wo)
  have ck: "ri_config_rep G H T c ?K" by (rule ri_causal_rep_from_wf, fact Cons.prems(1), fact wk)
  have cs: "ri_config_rep G H T c S" by (rule ri_causal_rep_from_wf, fact Cons.prems(1), fact ws)
  have exp1: "ri_sc ?G T P (RIPPar ?O (RIPPar ?K S))"
    by (rule ri_sc.SCTrans, fact ex, rule ri_sc_par_assoc_wf, fact wo, fact wk, fact ws)
  have out_at: "ri_nwss_out_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule field, fact Cons.prems(4))
  from ri_causal_replay_one[OF Cons.prems(1,2) exp1 out_at] obtain Q1 where
    cq1: "ri_config_rep G H T c Q1" and rel1: "R G H T (ri_config_class G H T c (RIPPar ?K S)) (ri_config_class G H T c Q1)"
    and run1: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?O Q1))"
    by (elim exE conjE)
  have cp1: "ri_config_rep G H T c (RIPPar ?K S)" by (rule ri_cpar_rep, fact ck, fact cs)
  have exp_rest: "ri_sc ?G T (RIPPar ?K S) (RIPPar ?K S)"
    by (rule ri_sc.SCRef, rule ri_config_rep_proc, fact cp1)
  from Cons.IH[OF cp1 cq1 exp_rest rel1] obtain Q' where cq': "ri_config_rep G H T c Q'"
    and rel': "R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q')"
    and run2: "ri_sem_tau_star k G H T (ri_config_class G H T c Q1) (ri_config_class G H T c (RIPPar ?K Q'))"
    by (elim exE conjE)
  have lift: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?O Q1))
    (ri_config_class G H T c (RIPPar ?O (RIPPar ?K Q')))"
    by (rule ri_causal_sem_star_par, fact co, fact cq1, rule ri_cpar_rep, fact ck, fact cq', fact run2)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c Q)
    (ri_config_class G H T c (RIPPar ?O (RIPPar ?K Q')))"
    by (rule ri_sem_tau_star_trans, fact run1, fact lift)
  have eq: "ri_config_class G H T c (RIPPar (RIPPar ?O ?K) Q') = ri_config_class G H T c (RIPPar ?O (RIPPar ?K Q'))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, rule ri_cpar_rep, fact co, fact ck, fact cq',
        rule ri_sc_par_assoc_wf, fact wo, fact wk, rule ri_config_rep_proc, fact cq')
  have run_final: "ri_sem_tau_star k G H T (ri_config_class G H T c Q)
    (ri_config_class G H T c (RIPPar (ri_demand_providers delta nu (z # zs)) Q'))"
    unfolding packet_eq eq by (rule run)
  have result_package: "ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (ri_demand_providers delta nu (z # zs)) Q'))"
    by (rule conjI, fact cq', rule conjI, fact rel', fact run_final)
  show ?case by (rule exI[where x=Q'], fact result_package)
qed


section \<open>Causal Spectator VSync\<close>

(* Source theory: RI_Causal_Spectator_VSync (v1.1.0). Original body follows. *)

text \<open>Complete the actual supplied receiver after replaying the
  entire indexed packet. The same residual S from the source extraction
  is related to the final defender residual; Y is the original receive
  endpoint and is now the common spectator.\<close>
lemma ri_cpar_spectator_demand_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes field: "\<And>X Z. R G H T X Z \<Longrightarrow> ri_nwss_out_at k R G H T X Z"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and exposed: "ri_sc (ri_chart_env G H c) T P (RIPPar (ri_demand_providers delta nu zs) S)"
    and pay: "ri_demand_assignment (ri_chart_env G H c) T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIADemand delta) B"
    and graph: "ri_proc_subst (ri_chart_env G H c) (ri_demand_target (ri_chart_env G H c) T delta)
      (ri_chart_env G H c) T id (ri_demand_subst (dom delta) nu) B Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S Y) V"
  shows "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (ri_demand_providers delta nu zs) Q')) \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar Y Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar Y Q'))"
proof -
  let ?G = "ri_chart_env G H c"
  let ?K = "ri_demand_providers delta nu zs :: 'd ri_proc"
  have ex: "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?K Q'))"
    by (rule ri_causal_packet_replay, (rule field; assumption), fact cp, fact cq, fact exposed, fact rel)
  from ex obtain Q' where cq': "ri_config_rep G H T c Q'"
    and rel': "R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q')"
    and replay: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?K Q'))"
    by (elim exE conjE)
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF exposed]]
  have wk: "ri_proc_wf ?G T ?K" by (fact parts[THEN conjunct1])
  have ws: "ri_proc_wf ?G T S" by (fact parts[THEN conjunct2])
  have wf: "ri_proc_wf ?G T F" by (rule ri_config_rep_proc, fact cf)
  have wq: "ri_proc_wf ?G T Q'" by (rule ri_config_rep_proc, fact cq')
  have ck: "ri_config_rep G H T c ?K" by (rule ri_causal_rep_from_wf, fact cp, fact wk)
  have cs: "ri_config_rep G H T c S" by (rule ri_causal_rep_from_wf, fact cp, fact ws)
  have replay_lift: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
    (ri_config_class G H T c (RIPPar F (RIPPar ?K Q')))"
    by (rule ri_causal_sem_star_par, fact cf, fact cq, rule ri_cpar_rep, fact ck, fact cq', fact replay)
  have sc: "ri_sc ?G T (RIPPar F (RIPPar ?K Q')) (RIPPar (RIPPar ?K F) Q')"
    by (rule ri_sc.SCTrans, rule ri_sc_par_swap_heads, fact wf, fact wk, fact wq,
        rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact wk, fact wf, fact wq)
  have source_eq: "ri_config_class G H T c (RIPPar F (RIPPar ?K Q')) =
    ri_config_class G H T c (RIPPar (RIPPar ?K F) Q')"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, rule ri_cpar_rep, fact ck, fact cq', fact sc)
  have recv: "ri_red k ?G T (RIPPar ?K F) Y"
    by (rule ri_lts_demand_full_red, fact step, fact pay, fact dz, fact sz, fact graph)
  have cy: "ri_config_rep G H T c Y" by (rule ri_cpar_red_rep, rule ri_cpar_rep, fact ck, fact cf, fact recv)
  have raw: "ri_red k ?G T (RIPPar (RIPPar ?K F) Q') (RIPPar Y Q')"
    by (rule ri_red.ActLeft, fact recv, fact wq)
  have final_step: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPPar ?K F) Q'))
    (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_sem_tau_rep[THEN iffD2], rule ri_cpar_rep, rule ri_cpar_rep, fact ck, fact cf, fact cq',
        rule exI[where x="RIPPar Y Q'"], rule conjI, fact raw, rule refl)
  have defender: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
    (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_sem_tau_star_trans, fact replay_lift[unfolded source_eq], rule ri_sem_tau_star_one, fact final_step)
  have end_sc: "ri_sc ?G T (RIPPar Y S) V"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cy, fact ws, fact terminal)
  have end_eq: "ri_config_class G H T c (RIPPar Y S) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cy, fact cs, fact end_sc)
  have rel_end: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar Y S)) (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_cpar_imageI, fact cy, fact cs, fact cq', fact rel')
  show ?thesis by (rule exI[where x=Q'], rule conjI, fact cq', rule conjI, fact rel', rule conjI, fact replay,
      rule conjI, fact defender, fact rel_end[unfolded end_eq])
qed


section \<open>Causal Actual VSync Left\<close>

(* Source theory: RI_Causal_Actual_VSync_Left (v1.1.0). Original body follows. *)

text \<open>Crossing V-Sync with its receiver in F. Swap only the source
  certificate, so the selected providers in P come from the original
  record. The extracted receiver endpoint Y is the common spectator
  after the actual communication.\<close>
theorem ri_cpar_actual_vsync_left:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes field: "\<And>X Z. R G H T X Z \<Longrightarrow> ri_nwss_out_at k R G H T X Z"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e D x A W rs v)"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # i"
    and provider: "n < length rs" "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_swap_record[OF red leaf] obtain r' where
    red_swap: "ri_red_cert k (ri_chart_env G H c) T (RIPPar P F) V r'"
    and leaf_eq: "ri_red_leaf r' = ri_red_leaf r"
    and side: "\<forall>t i j. (t,i) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v)) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin r' t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin r' t i = RIBLeft # j)"
    by (elim exE conjE)
  have leaf_swap: "ri_red_leaf r' = (J,U,L,W0,RIBPVSync e D x A W rs v)" by (fact leaf_eq[unfolded leaf])
  have recv_slot: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by simp
  have idx_n: "n \<in> set [0..<length rs]" using provider(1) by simp
  have out_mem: "(RITagVOut,ri_boundary_slot n) \<in> set (map (\<lambda>j. (RITagVOut,ri_boundary_slot j)) [0..<length rs])"
    by (simp only: set_map, rule imageI, fact idx_n)
  have out_slot: "(RITagVOut,ri_boundary_slot n) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))"
    using out_mem by simp
  have recv_swap: "ri_record_prefix_origin r' RITagVIn [RIBRight] = RIBRight # i"
    using side recv_slot recv by blast
  have out_swap: "ri_record_prefix_origin r' RITagVOut (ri_boundary_slot n) = RIBLeft # j"
    using side out_slot provider(2) by blast
  have mem: "n \<in> set (ri_causal_external_indices r' rs)"
    unfolding ri_causal_external_indices_exact using provider(1) out_swap by blast
  have cross_swap: "ri_causal_external_indices r' rs \<noteq> []" using mem by auto
  let ?G = "ri_chart_env G H c"
  let ?js = "ri_causal_external_indices r' rs"
  have idx: "\<forall>n\<in>set ?js. n < length rs" by (rule ri_causal_external_indices_valid(2))
  have dis: "distinct ?js" by (rule ri_causal_external_indices_valid(1))
  have left: "\<forall>n\<in>set ?js. \<exists>j. ri_record_prefix_origin r' RITagVOut (ri_boundary_slot n) = RIBLeft # j"
    by (rule ri_causal_external_indices_valid(3))
  have right: "\<forall>n<length rs. n \<notin> set ?js \<longrightarrow> (\<exists>j. ri_record_prefix_origin r' RITagVOut (ri_boundary_slot n) = RIBRight # j)"
    by (rule ri_causal_external_indices_cover, fact red_swap, fact leaf_swap)
  from ri_causal_record_fresh_coordinates[OF red_swap leaf_swap] obtain z where
    inj: "inj_on z (ri_resources k e)" and fresh: "z ` ri_resources k e \<inter> insert x (dom U) = {}" by (elim exE conjE)
  let ?E = "set (map ((!) rs) ?js)"
  let ?delta = "ri_demand_restrict (ri_canonical_demand k e z) (z ` ?E)"
  let ?zs = "map z (map ((!) rs) ?js)"
  have assembled: "\<exists>nu F0 C0 B Y0 Y1 Z d M ps q.
    ri_demand_ok ?G T ?delta \<and> ri_demand_assignment ?G T ?delta nu \<and>
    distinct ?zs \<and> set ?zs = dom ?delta \<and> dom ?delta \<noteq> {} \<and>
    ri_boundary_cuts ?G T P (ri_cpar_left_paths (ri_cpar_vsync_sources r' ?js)) F0 \<and>
    ri_sc ?G T P (RIPPar (ri_demand_providers ?delta nu ?zs) F0) \<and>
    (\<forall>n\<in>set ?js. ri_public_output_at P
      (tl (ri_record_prefix_origin r' RITagVOut (ri_boundary_slot n)))
      (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. ?G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_all_sc_route ?G T (RIPPar F0 F) Z d M \<and>
    ri_act_wf ?G T C0 J U \<and> ri_active_address C0 = ri_active_address (ri_red_path r') \<and>
    distinct ps \<and> set ps = ri_all_positions F0 \<and>
    (\<forall>B. ri_proc_wf J U B \<longrightarrow> ri_all_cuts ?G T (ri_act_plug (ri_red_path r') B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C0 B)) \<and>
    ri_sc_route ?G T (ri_act_plug (ri_red_path r') W) V q (ri_red_post_route r') \<and>
    ri_lts k ?G T F (RIADemand ?delta) B \<and>
    ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) (v \<circ> inv_into (ri_resources k e) z)) B Y0 \<and>
    ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) nu) B Y1 \<and>
    ri_sc ?G T Y1 Y0 \<and> ri_sc ?G T Y0 (ri_act_plug C0 W) \<and>
    ri_sc ?G T (RIPPar F0 Y1) V"
    by (rule ri_cpar_record_vsync_localized_demand_recombined[OF red_swap leaf_swap idx dis cross_swap recv_swap left right inj fresh]; (rule reflexive | rule refl))
  from assembled obtain nu F0 C0 B Y0 Y Z d M ps q where
    ok: "ri_demand_ok ?G T ?delta" and pay: "ri_demand_assignment ?G T ?delta nu"
    and dz: "distinct ?zs" and sz: "set ?zs = dom ?delta" and ne: "dom ?delta \<noteq> {}"
    and cut: "ri_boundary_cuts ?G T P (ri_cpar_left_paths (ri_cpar_vsync_sources r' ?js)) F0"
    and exposed: "ri_sc ?G T P (RIPPar (ri_demand_providers ?delta nu ?zs) F0)"
    and payload: "\<forall>n\<in>set ?js. ri_public_output_at P
      (tl (ri_record_prefix_origin r' RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. ?G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))"
    and step: "ri_lts k ?G T F (RIADemand ?delta) B"
    and graph: "ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) nu) B Y"
    and terminal: "ri_sc ?G T (RIPPar F0 Y) V" by (elim exE conjE)
  have result: "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c F0) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (ri_demand_providers ?delta nu ?zs) Q')) \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar Y Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_cpar_spectator_demand_match, (rule field; assumption), fact cf, fact cp, fact cq, fact rel,
        fact exposed, fact pay, fact dz, fact sz, fact step, fact graph, fact terminal)
  from result obtain Q' where
    run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar Y Q'))"
    and related: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar Y Q'))"
    by (elim exE conjE)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPPar Y Q')"], rule conjI, fact run, fact related)
qed


section \<open>Causal Full VSync\<close>

(* Source theory: RI_Causal_Full_VSync (v1.1.0). Original body follows. *)

lemma ri_cpar_slot_side:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and selected: "(t,i) \<in> set (ri_primitive_slots p)"
  shows "(\<exists>j. ri_record_prefix_origin r t i = RIBLeft # j) \<or>
    (\<exists>j. ri_record_prefix_origin r t i = RIBRight # j)"
proof -
  have at: "ri_record_prefix_origin r t i \<in> ri_prefix_positions t (RIPPar F P)"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact selected)
  from ri_cpar_prefix_partition[OF at] show ?thesis by blast
qed

text \<open>No orientation or nonempty external selection assumption remains
  for V-Sync. The two receiver sides and absence/presence of a crossing
  provider are exhaustive for the actual certificate.\<close>
theorem ri_cpar_record_vsync_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes field: "\<And>X Z. R G H T X Z \<Longrightarrow> ri_nwss_out_at k R G H T X Z"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e D x A W rs v)"
    and tau: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and vin: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  have selected: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by simp
  from ri_cpar_slot_side[OF red leaf selected] show ?thesis
  proof (rule disjE)
    assume ex: "\<exists>i. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # i"
    from ex obtain i where recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # i" by (elim exE)
    show ?thesis
    proof (cases "\<exists>n<length rs. \<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j")
      case True
      from True obtain n j where n: "n < length rs" and out_at: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j" by (elim exE conjE)
      show ?thesis by (rule ri_cpar_actual_vsync_left, (rule field; assumption), fact cf, fact cp, fact cq, fact rel,
          fact red, fact leaf, fact recv, fact n, fact out_at)
    next
      case False
      have every: "\<forall>(t,j)\<in>set (ri_primitive_slots (RIBPVSync e D x A W rs v)). \<exists>a. ri_record_prefix_origin r t j = RIBLeft # a"
      proof (rule ballI)
        fix slot assume at: "slot \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))"
        obtain t j where eq: "slot = (t,j)" by (cases slot) blast
        have in_slot: "(t,j) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by (fact at[unfolded eq])
        have cases_at: "(t = RITagVIn \<and> j = [RIBRight]) \<or> (\<exists>n<length rs. t = RITagVOut \<and> j = ri_boundary_slot n)"
          using in_slot by (auto simp: ri_boundary_enum_set)
        have goal: "\<exists>a. ri_record_prefix_origin r t j = RIBLeft # a"
          using cases_at
        proof (rule disjE)
          assume at_in: "t = RITagVIn \<and> j = [RIBRight]"
          show ?thesis using at_in recv by blast
        next
          assume at_out: "\<exists>n<length rs. t = RITagVOut \<and> j = ri_boundary_slot n"
          from at_out obtain n where n: "n < length rs" and t: "t = RITagVOut" and j: "j = ri_boundary_slot n" by (elim exE conjE)
          have sides: "(\<exists>a. ri_record_prefix_origin r t j = RIBLeft # a) \<or> (\<exists>a. ri_record_prefix_origin r t j = RIBRight # a)"
            by (rule ri_cpar_slot_side, fact red, fact leaf, fact in_slot)
          have no: "\<not>(\<exists>a. ri_record_prefix_origin r t j = RIBRight # a)" unfolding t j using False n by blast
          show ?thesis using sides no by blast
        qed
        show "case slot of (t,j) \<Rightarrow> (\<exists>a. ri_record_prefix_origin r t j = RIBLeft # a)"
          unfolding eq using goal by simp
      qed
      show ?thesis by (rule ri_cpar_record_internal_left_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact every, fact rel)
    qed
  next
    assume ex: "\<exists>i. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    from ex obtain i where recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i" by (elim exE)
    show ?thesis by (rule ri_cpar_record_vsync_right_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact recv, fact tau, fact vin)
  qed
qed


section \<open>Causal Tau Coverage\<close>

(* Source theory: RI_Causal_Tau_Coverage (v1.1.0). Original body follows. *)

text \<open>A singleton-slot primitive must be monochromatic.\<close>
lemma ri_cpar_single_slot_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and slots: "ri_primitive_slots p = [(t,i)]"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and tau: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  have selected: "(t,i) \<in> set (ri_primitive_slots p)" unfolding slots by simp
  from ri_cpar_slot_side[OF red leaf selected] show ?thesis
  proof (rule disjE)
    assume left: "\<exists>j. ri_record_prefix_origin r t i = RIBLeft # j"
    have every: "\<forall>(s,b)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r s b = RIBLeft # j"
      unfolding slots using left by simp
    show ?thesis by (rule ri_cpar_record_internal_left_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact every, fact rel)
  next
    assume right: "\<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
    have every: "\<forall>(s,b)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r s b = RIBRight # j"
      unfolding slots using right by simp
    show ?thesis by (rule ri_cpar_record_internal_right_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact every, fact tau)
  qed
qed

text \<open>Classify the remaining N-Com case precisely by the origin of
  each actual prefix, not by equality of the transmitted name.\<close>
lemma ri_cpar_ncom_sides:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
  shows "(\<forall>(t,i)\<in>set (ri_primitive_slots (RIBPNCom a m n K A B)). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j) \<or>
    (\<forall>(t,i)\<in>set (ri_primitive_slots (RIBPNCom a m n K A B)). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j) \<or>
    (\<exists>i j. (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
      (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j))"
proof -
  have o_slot: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have i_slot: "(RITagNIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  note outs = ri_cpar_slot_side[OF red leaf o_slot]
  note ins = ri_cpar_slot_side[OF red leaf i_slot]
  show ?thesis using outs ins by (simp add: ri_primitive_slots.simps; blast)
qed

text \<open>Exhaustive actual Tau record classification: the only uncovered
  primitive is a crossing name communication. All V-Sync, Spawn, guards
  and internal N-Com are matched using the child's fields.\<close>
theorem ri_cpar_record_tau_or_crossing_ncom:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes field: "\<And>X Z. R G H T X Z \<Longrightarrow> ri_nwss_out_at k R G H T X Z"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and tau: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and vin: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "(\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z) \<or>
    (\<exists>a m n K A B i j. p = RIBPNCom a m n K A B \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)))"
proof (cases p)
  case (RIBPNCom a m n K A B)
  have leaf': "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)" by (fact leaf[unfolded RIBPNCom])
  have sides: "(\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j) \<or>
    (\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j) \<or>
    (\<exists>i j. (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
      (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j))"
    unfolding RIBPNCom by (rule ri_cpar_ncom_sides, fact red, fact leaf')
  from sides show ?thesis
  proof (elim disjE)
    assume left: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j"
    show ?thesis by (rule disjI1, rule ri_cpar_record_internal_left_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact left, fact rel)
  next
    assume right: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
    show ?thesis by (rule disjI1, rule ri_cpar_record_internal_right_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact right, fact tau)
  next
    assume cross: "\<exists>i j. (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
      (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)"
    from cross obtain i j where chosen: "(ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
      (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)" by (elim exE)
    show ?thesis by (rule disjI2, rule exI[where x=a], rule exI[where x=m], rule exI[where x=n],
        rule exI[where x=K], rule exI[where x=A], rule exI[where x=B], rule exI[where x=i], rule exI[where x=j],
        rule conjI, fact RIBPNCom, fact chosen)
  qed
next
  case RIBPSpawn
  have slots: "ri_primitive_slots p = [(RITagRep,[])]" unfolding RIBPSpawn by simp
  show ?thesis by (rule disjI1, rule ri_cpar_single_slot_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact slots, fact rel, fact tau)
next
  case RIBPNGTrue
  have slots: "ri_primitive_slots p = [(RITagNGuard,[])]" unfolding RIBPNGTrue by simp
  show ?thesis by (rule disjI1, rule ri_cpar_single_slot_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact slots, fact rel, fact tau)
next
  case RIBPNGFalse
  have slots: "ri_primitive_slots p = [(RITagNGuard,[])]" unfolding RIBPNGFalse by simp
  show ?thesis by (rule disjI1, rule ri_cpar_single_slot_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact slots, fact rel, fact tau)
next
  case RIBPVGTrue
  have slots: "ri_primitive_slots p = [(RITagVGuard,[])]" unfolding RIBPVGTrue by simp
  show ?thesis by (rule disjI1, rule ri_cpar_single_slot_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact slots, fact rel, fact tau)
next
  case RIBPVGFalse
  have slots: "ri_primitive_slots p = [(RITagVGuard,[])]" unfolding RIBPVGFalse by simp
  show ?thesis by (rule disjI1, rule ri_cpar_single_slot_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact slots, fact rel, fact tau)
next
  case (RIBPVSync e D x A B rs v)
  have leaf': "ri_red_leaf r = (J,U,L,W,RIBPVSync e D x A B rs v)" by (fact leaf[unfolded RIBPVSync])
  show ?thesis by (rule disjI1, rule ri_cpar_record_vsync_match, (rule field; assumption), fact cf, fact cp, fact cq,
      fact rel, fact red, fact leaf', fact tau, fact vin)
qed

text \<open>Actual semantic Tau consumer for an NWSS child. Extract an
  original certificate from the concrete reduction and retain it in
  the exceptional branch. No premise of Common Parallel closure.\<close>
theorem ri_cpar_nwss_tau_or_crossing_record:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F P)) X"
  shows "(\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and> ri_cpar_image R G H T X Z) \<or>
    (\<exists>V r J U L W a m n K A B i j.
      X = ri_config_class G H T c V \<and>
      ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r \<and>
      ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B) \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)))"
proof -
  let ?G = "ri_chart_env G H c"
  have both: "ri_config_rep G H T c (RIPPar F P)" by (rule ri_cpar_rep, fact cf, fact cp)
  from ri_sem_tau_rep[OF both, THEN iffD1, OF attack] obtain V where
    raw: "ri_red k ?G T (RIPPar F P) V" and eq: "X = ri_config_class G H T c V" by (elim exE conjE)
  from ri_red_cert_iff[THEN iffD1, OF raw] obtain r where red: "ri_red_cert k ?G T (RIPPar F P) V r" by (elim exE)
  from ri_red_cert_normalize[OF red] obtain J U L W p d q where leaf: "ri_red_leaf r = (J,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by (elim exE conjE)
  have out_at: "\<And>A B. R G H T A B \<Longrightarrow> ri_nwss_out_at k R G H T A B"
  proof -
    fix A B assume ab: "R G H T A B"
    show "ri_nwss_out_at k R G H T A B"
      by (rule ri_nwss_obligations_parts(4), rule ri_nwss_parts(4), fact nw, fact ab)
  qed
  have tau: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_nwss_obligations_parts(1), rule ri_nwss_parts(4), fact nw, fact rel)
  have vin: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_nwss_obligations_parts(3), rule ri_nwss_parts(4), fact nw, fact rel)
  have cases_at: "(\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
      ri_cpar_image R G H T (ri_config_class G H T c V) Z) \<or>
    (\<exists>a m n K A B i j. p = RIBPNCom a m n K A B \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)))"
    by (rule ri_cpar_record_tau_or_crossing_ncom, (rule out_at; assumption), fact cf, fact cp, fact cq,
        fact rel, fact red, fact leaf, fact tau, fact vin)
  from cases_at show ?thesis
  proof (rule disjE)
    assume matched: "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
      ri_cpar_image R G H T (ri_config_class G H T c V) Z"
    show ?thesis unfolding eq by (rule disjI1, fact matched)
  next
    assume cross: "\<exists>a m n K A B i j. p = RIBPNCom a m n K A B \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j))"
    from cross obtain a m n K A B i j where p: "p = RIBPNCom a m n K A B" and side:
      "(ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)" by (elim exE conjE)
    have leaf': "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)" by (fact leaf[unfolded p])
    show ?thesis by (rule disjI2, rule exI[where x=V], rule exI[where x=r], rule exI[where x=J], rule exI[where x=U],
        rule exI[where x=L], rule exI[where x=W], rule exI[where x=a], rule exI[where x=m], rule exI[where x=n],
        rule exI[where x=K], rule exI[where x=A], rule exI[where x=B], rule exI[where x=i], rule exI[where x=j],
        rule conjI, fact eq, rule conjI, fact red, rule conjI, fact leaf', fact side)
  qed
qed

end
