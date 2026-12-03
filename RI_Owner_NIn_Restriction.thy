theory RI_Owner_NIn_Restriction
  imports RI_Owner_NIn_Transport
begin

lemma ri_owner_nin_finite_avoidance:
  fixes G :: "'d::fs ri_nctx"
  assumes finite_at: "finite F" and st: "ri_lts k G T P (RIANIn a b L) Q"
    and local_at: "\<And>n K A. n \<notin> F \<Longrightarrow> n \<noteq> b \<Longrightarrow>
      ri_owner_extract G T n K P A \<Longrightarrow>
      \<exists>B. ri_lts k (G(n := Some K)) T A (RIANIn a b L) B \<and>
        ri_sc (G(b := Some L)) T Q (RIPNew n K B)"
  shows "ri_owner_nin_transport k G T P a b L Q"
proof (rule ri_owner_nin_transportI)
  fix n K A assume nb: "n \<noteq> b" and ext_at: "ri_owner_extract G T n K P A"
  let ?U = "G(b := Some L)"
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps]
  note fin_at = ri_proc_wf_finite[OF ri_lts_source[OF st]]
  note fin_u = ri_proc_wf_finite[OF qw]
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  have nf_big: "n \<notin> dom ?U" using nf nb unfolding ri_scope_dom_update by auto
  have finite_big: "finite (atom ` (F \<union> dom ?U))" using finite_at fin_u[THEN conjunct1] by simp
  obtain c :: ri_name where outside_at: "atom c \<notin> atom ` (F \<union> dom ?U)"
    by (rule obtain_at_base[OF finite_big])
  have cf_big: "c \<notin> dom ?U" and cF: "c \<notin> F" using outside_at by auto+
  have cf: "c \<notin> dom G" and cb: "c \<noteq> b" using cf_big unfolding ri_scope_dom_update by auto+
  let ?p = "(atom n \<rightleftharpoons> atom c)"
  note fixed_at = ri_name_swap_outer[OF fin_at[THEN conjunct1] fin_at[THEN conjunct2] nf cf]
  note fixed_u = ri_name_swap_outer[OF fin_u[THEN conjunct1] fin_u[THEN conjunct2] nf_big cf_big]
  have pn: "?p \<bullet> n = c" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have inv_n_mid: "(- ?p) \<bullet> (?p \<bullet> n) = n" by (rule permute_minus_cancel)
  have inv_n: "(- ?p) \<bullet> c = n" by (fact inv_n_mid[unfolded pn])
  have inv_g_mid: "(- ?p) \<bullet> (?p \<bullet> G) = G" by (rule permute_minus_cancel)
  have inv_g: "(- ?p) \<bullet> G = G" by (fact inv_g_mid[unfolded fixed_at(1)])
  have inv_t_mid: "(- ?p) \<bullet> (?p \<bullet> T) = T" by (rule permute_minus_cancel)
  have inv_t: "(- ?p) \<bullet> T = T" by (fact inv_t_mid[unfolded fixed_at(2)])
  have inv_u_mid: "(- ?p) \<bullet> (?p \<bullet> ?U) = ?U" by (rule permute_minus_cancel)
  have inv_u: "(- ?p) \<bullet> ?U = ?U" by (fact inv_u_mid[unfolded fixed_u(1)])
  have lfix: "ri_action_move ?p (RIANIn a b L) = RIANIn a b L"
    by (fact ri_nin_label_swap_fixed[OF ri_lts_label[OF st] nf_big cf_big])
  have inv_l_mid: "ri_action_move (- ?p) (ri_action_move ?p (RIANIn a b L)) = RIANIn a b L"
    by (rule ri_action_move_inverse)
  have inv_l: "ri_action_move (- ?p) (RIANIn a b L) = RIANIn a b L" by (fact inv_l_mid[unfolded lfix])
  have q_fixed: "?p \<bullet> Q = Q" by (rule ri_name_swap_proc_fixed, fact qw, fact nf_big, fact cf_big)
  have inv_q_mid: "(- ?p) \<bullet> (?p \<bullet> Q) = Q" by (rule permute_minus_cancel)
  have inv_q: "(- ?p) \<bullet> Q = Q" by (fact inv_q_mid[unfolded q_fixed])
  have ext_c: "ri_owner_extract G T c K P (?p \<bullet> A)" by (rule ri_owner_extract_refresh, fact ext_at, fact cf)
  from local_at[OF cF cb ext_c] obtain B where edge: "ri_lts k (G(c := Some K)) T (?p \<bullet> A) (RIANIn a b L) B"
    and post_at: "ri_sc ?U T Q (RIPNew c K B)" by (elim exE conjE)
  have env_at: "(- ?p) \<bullet> (G(c := Some K)) = G(n := Some K)"
    by (simp only: ri_ctx_update_perm inv_g inv_n)
  have moved: "ri_lts k ((- ?p) \<bullet> (G(c := Some K))) ((- ?p) \<bullet> T)
      ((- ?p) \<bullet> (?p \<bullet> A)) (ri_action_move (- ?p) (RIANIn a b L)) ((- ?p) \<bullet> B)"
    by (rule ri_lts_move_forward, fact edge)
  have child: "ri_lts k (G(n := Some K)) T A (RIANIn a b L) ((- ?p) \<bullet> B)"
    by (fact moved[unfolded env_at inv_t permute_minus_cancel inv_l])
  have new_eq: "(- ?p) \<bullet> RIPNew c K B = RIPNew n K ((- ?p) \<bullet> B)"
    by (simp only: ri_proc.perm_simps permute_pure inv_n)
  have sc_move: "ri_sc ((- ?p) \<bullet> ?U) ((- ?p) \<bullet> T) ((- ?p) \<bullet> Q) ((- ?p) \<bullet> RIPNew c K B)"
    by (rule ri_sc_perm_forward, fact post_at)
  have sc_new: "ri_sc ?U T Q (RIPNew n K ((- ?p) \<bullet> B))"
    by (fact sc_move[unfolded inv_u inv_t inv_q new_eq])
  show "\<exists>B. ri_lts k (G(n := Some K)) T A (RIANIn a b L) B \<and> ri_sc ?U T Q (RIPNew n K B)"
    by (rule exI[where x="(- ?p) \<bullet> B"], rule conjI, fact child, fact sc_new)
qed

lemma ri_owner_nin_new:
  fixes G :: "'d::fs ri_nctx"
  assumes mf: "m \<notin> dom G" and fg: "finite (dom G)" and ft: "finite (dom T)"
    and st: "ri_lts k (G(m := Some M)) T P (RIANIn a b L) Q"
    and tr: "ri_owner_nin_transport k (G(m := Some M)) T P a b L Q"
    and no: "m \<notin> ri_action_names (RIANIn a b L)"
    and form: "ri_lts_ok G T (RIPNew m M P) (RIANIn a b L) (RIPNew m M Q)"
  shows "ri_owner_nin_transport k G T (RIPNew m M P) a b L (RIPNew m M Q)"
proof (rule ri_owner_nin_finite_avoidance[where F="{m}"])
  show "finite {m}" by simp
  show "ri_lts k G T (RIPNew m M P) (RIANIn a b L) (RIPNew m M Q)"
    by (rule ri_lts.LRes, fact fg, fact ft, fact mf, fact st, fact no, fact form)
  fix n K A assume outside_at: "n \<notin> {m}" and nb: "n \<noteq> b"
    and ext_at: "ri_owner_extract G T n K (RIPNew m M P) A"
  let ?U = "G(b := Some L)"
  note lab = ri_lts_ok_label[OF form]
  have bf: "b \<notin> dom G" by (fact lab[unfolded ri_action_wf.simps, THEN conjunct2])
  have mb: "m \<noteq> b" using no by simp
  have mn: "m \<noteq> n" using outside_at by simp
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  have mf_big: "m \<notin> dom ?U" using mf mb unfolding ri_scope_dom_update by auto
  have nf_big: "n \<notin> dom ?U" using nf nb unfolding ri_scope_dom_update by auto
  have env_m: "(G(m := Some M))(b := Some L) = ?U(m := Some M)" by (rule ri_sc_update_comm, fact mb)
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps env_m]
  have fu: "finite (dom ?U)" by (rule ri_ctx_update_finite, fact fg)
  from ri_owner_extract_new_inv[OF ext_at mf mn]
  show "\<exists>B. ri_lts k (G(n := Some K)) T A (RIANIn a b L) B \<and> ri_sc ?U T (RIPNew m M Q) (RIPNew n K B)"
  proof (rule disjE)
    let ?p = "(atom m \<rightleftharpoons> atom n)"
    assume here_at: "K = M \<and> A = ?p \<bullet> P"
    note kind_at = here_at[THEN conjunct1]
    note eq_at = here_at[THEN conjunct2]
    note fixed_at = ri_name_swap_outer[OF fg ft mf nf]
    have pm: "?p \<bullet> m = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    have env_at: "?p \<bullet> (G(m := Some M)) = G(n := Some M)"
      by (simp only: ri_ctx_update_perm fixed_at pm)
    have lfix: "ri_action_move ?p (RIANIn a b L) = RIANIn a b L"
      by (fact ri_nin_label_swap_fixed[OF lab mf_big nf_big])
    have moved: "ri_lts k (?p \<bullet> (G(m := Some M))) (?p \<bullet> T) (?p \<bullet> P) (ri_action_move ?p (RIANIn a b L)) (?p \<bullet> Q)"
      by (rule ri_lts_move_forward, fact st)
    have child: "ri_lts k (G(n := Some K)) T A (RIANIn a b L) (?p \<bullet> Q)"
      unfolding kind_at eq_at by (fact moved[unfolded env_at fixed_at(2) lfix])
    have eq_q: "RIPNew m M Q = RIPNew n M (?p \<bullet> Q)"
      by (rule ri_new_typed_alpha, fact qw, fact nf_big)
    have post_at: "ri_sc ?U T (RIPNew m M Q) (RIPNew n K (?p \<bullet> Q))"
      unfolding kind_at
    proof -
      have refl_at: "ri_sc ?U T (RIPNew m M Q) (RIPNew m M Q)"
        by (rule ri_sc.SCRef, rule ri_owner_close_wf, fact mf_big, fact qw)
      show "ri_sc ?U T (RIPNew m M Q) (RIPNew n M (?p \<bullet> Q))"
        by (metis eq_q refl_at)
    qed
    show ?thesis by (rule exI[where x="?p \<bullet> Q"], rule conjI, fact child, fact post_at)
  next
    assume deep_at: "\<exists>D. A = RIPNew m M D \<and> ri_owner_extract (G(m := Some M)) T n K P D"
    from deep_at obtain D where eq_at: "A = RIPNew m M D"
      and ext_d: "ri_owner_extract (G(m := Some M)) T n K P D" by (elim exE conjE)
    from ri_owner_nin_transport_at[OF tr nb ext_d] obtain E where
      de: "ri_lts k ((G(m := Some M))(n := Some K)) T D (RIANIn a b L) E"
      and post_mid: "ri_sc ((G(m := Some M))(b := Some L)) T Q (RIPNew n K E)" by (elim exE conjE)
    have post_at: "ri_sc (?U(m := Some M)) T Q (RIPNew n K E)" by (fact post_mid[unfolded env_m])
    have env_at: "(G(m := Some M))(n := Some K) = (G(n := Some K))(m := Some M)"
      by (rule ri_sc_update_comm, fact mn)
    have mf_n: "m \<notin> dom (G(n := Some K))" using mf mn unfolding ri_scope_dom_update by auto
    have lab_n: "ri_action_wf (G(n := Some K)) T (RIANIn a b L)"
    proof -
      have decl: "G a = Some RINameKind" by (fact lab[unfolded ri_action_wf.simps, THEN conjunct1])
      have decl_n: "(G(n := Some K)) a = Some RINameKind"
        by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, fact nf, fact decl)
      have bf_n: "b \<notin> dom (G(n := Some K))" using bf nb unfolding ri_scope_dom_update by auto
      show ?thesis unfolding ri_action_wf.simps by (rule conjI, fact decl_n, fact bf_n)
    qed
    have child: "ri_lts k (G(n := Some K)) T A (RIANIn a b L) (RIPNew m M E)" unfolding eq_at
      by (rule ri_nin_rebuild_res, fact mf_n, fact lab_n, fact mb, fact de[unfolded env_at])
    have env_b: "((G(m := Some M))(n := Some K))(b := Some L) = ((G(m := Some M))(b := Some L))(n := Some K)"
      by (rule ri_sc_update_comm, fact nb)
    note ew = ri_lts_subject[OF de, unfolded ri_action_nctx.simps ri_action_vctx.simps env_b env_m]
    have first_at: "ri_sc ?U T (RIPNew m M Q) (RIPNew m M (RIPNew n K E))"
      by (rule ri_sc.SCNew, fact fu, fact ft, fact mf_big, fact post_at)
    have last_at: "ri_sc ?U T (RIPNew m M (RIPNew n K E)) (RIPNew n K (RIPNew m M E))"
      by (rule ri_owner_new_comm_wf, fact mf_big, fact nf_big, fact mn, fact fu, fact ft, fact ew)
    show ?thesis by (rule exI[where x="RIPNew m M E"], rule conjI, fact child, rule ri_sc.SCTrans, fact first_at, fact last_at)
  qed
qed

end
