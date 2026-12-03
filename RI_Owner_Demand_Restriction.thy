theory RI_Owner_Demand_Restriction
  imports RI_Owner_Demand_Transport
begin

lemma ri_owner_demand_finite_avoidance:
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
