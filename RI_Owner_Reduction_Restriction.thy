theory RI_Owner_Reduction_Restriction
  imports RI_Owner_Reduction_Transport
begin

lemma ri_owner_red_finite_avoidance:
  fixes G :: "'d::fs ri_nctx"
  assumes finite_at: "finite F" and qw: "ri_proc_wf G T Q"
    and local_at: "\<And>n K A. n \<notin> F \<Longrightarrow> ri_owner_extract G T n K P A \<Longrightarrow>
      \<exists>B. ri_red k (G(n := Some K)) T A B \<and> ri_sc G T Q (RIPNew n K B)"
  shows "ri_owner_red_transport k G T P Q"
proof (rule ri_owner_red_transportI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A"
  note fin_at = ri_proc_wf_finite[OF qw]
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
  have q_fixed: "?p \<bullet> Q = Q" by (rule ri_name_swap_proc_fixed, fact qw, fact nf, fact cf)
  have inv_q_mid: "(- ?p) \<bullet> (?p \<bullet> Q) = Q" by (rule permute_minus_cancel)
  have inv_q: "(- ?p) \<bullet> Q = Q" by (fact inv_q_mid[unfolded q_fixed])
  have ext_c: "ri_owner_extract G T c K P (?p \<bullet> A)" by (rule ri_owner_extract_refresh, fact ext_at, fact cf)
  from local_at[OF cF ext_c] obtain B where edge: "ri_red k (G(c := Some K)) T (?p \<bullet> A) B"
    and post_at: "ri_sc G T Q (RIPNew c K B)" by (elim exE conjE)
  have env_at: "(- ?p) \<bullet> (G(c := Some K)) = G(n := Some K)"
    by (simp only: ri_ctx_update_perm inv_g inv_n)
  have moved: "ri_red k ((- ?p) \<bullet> (G(c := Some K))) ((- ?p) \<bullet> T)
      ((- ?p) \<bullet> (?p \<bullet> A)) ((- ?p) \<bullet> B)"
    by (rule ri_red_perm_forward, fact edge)
  have child: "ri_red k (G(n := Some K)) T A ((- ?p) \<bullet> B)"
    by (fact moved[unfolded env_at inv_t permute_minus_cancel])
  have new_eq: "(- ?p) \<bullet> RIPNew c K B = RIPNew n K ((- ?p) \<bullet> B)"
    by (simp only: ri_proc.perm_simps permute_pure inv_n)
  have sc_move: "ri_sc ((- ?p) \<bullet> G) ((- ?p) \<bullet> T) ((- ?p) \<bullet> Q) ((- ?p) \<bullet> RIPNew c K B)"
    by (rule ri_sc_perm_forward, fact post_at)
  have sc_new: "ri_sc G T Q (RIPNew n K ((- ?p) \<bullet> B))"
    by (fact sc_move[unfolded inv_g inv_t inv_q new_eq])
  show "\<exists>B. ri_red k (G(n := Some K)) T A B \<and> ri_sc G T Q (RIPNew n K B)"
    by (rule exI[where x="(- ?p) \<bullet> B"], rule conjI, fact child, fact sc_new)
qed

lemma ri_owner_red_new:
  fixes G :: "'d::fs ri_nctx"
  assumes mf: "m \<notin> dom G" and fg: "finite (dom G)" and ft: "finite (dom T)"
    and step: "ri_red k (G(m := Some L)) T P Q"
    and tr: "ri_owner_red_transport k (G(m := Some L)) T P Q"
  shows "ri_owner_red_transport k G T (RIPNew m L P) (RIPNew m L Q)"
proof (rule ri_owner_red_finite_avoidance[where F="{m}"])
  show "finite {m}" by simp
  show "ri_proc_wf G T (RIPNew m L Q)" by (rule ri_owner_close_wf, fact mf, rule ri_red_subject, fact step)
  fix n K A assume outside_at: "n \<notin> {m}" and ext_at: "ri_owner_extract G T n K (RIPNew m L P) A"
  have mn: "m \<noteq> n" using outside_at by simp
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  from ri_owner_extract_new_inv[OF ext_at mf mn]
  show "\<exists>B. ri_red k (G(n := Some K)) T A B \<and> ri_sc G T (RIPNew m L Q) (RIPNew n K B)"
  proof (rule disjE)
    let ?p = "(atom m \<rightleftharpoons> atom n)"
    assume here_at: "K = L \<and> A = ?p \<bullet> P"
    note kind_at = here_at[THEN conjunct1]
    note eq_at = here_at[THEN conjunct2]
    note fixed_at = ri_name_swap_outer[OF fg ft mf nf]
    have pm: "?p \<bullet> m = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    have env_at: "?p \<bullet> (G(m := Some L)) = G(n := Some L)"
      by (simp only: ri_ctx_update_perm fixed_at pm)
    have moved: "ri_red k (?p \<bullet> (G(m := Some L))) (?p \<bullet> T) (?p \<bullet> P) (?p \<bullet> Q)"
      by (rule ri_red_perm_forward, fact step)
    have child: "ri_red k (G(n := Some K)) T A (?p \<bullet> Q)"
      unfolding kind_at eq_at by (fact moved[unfolded env_at fixed_at(2)])
    have eq_q: "RIPNew m L Q = RIPNew n L (?p \<bullet> Q)"
      by (rule ri_new_typed_alpha, rule ri_red_subject, fact step, fact nf)
    have post_at: "ri_sc G T (RIPNew m L Q) (RIPNew n K (?p \<bullet> Q))"
      unfolding kind_at
    proof -
      have refl_at: "ri_sc G T (RIPNew m L Q) (RIPNew m L Q)"
        by (rule ri_sc.SCRef, rule ri_owner_close_wf, fact mf, rule ri_red_subject, fact step)
      show "ri_sc G T (RIPNew m L Q) (RIPNew n L (?p \<bullet> Q))"
        by (metis eq_q refl_at)
    qed
    show ?thesis by (rule exI[where x="?p \<bullet> Q"], rule conjI, fact child, fact post_at)
  next
    assume deep_at: "\<exists>D. A = RIPNew m L D \<and> ri_owner_extract (G(m := Some L)) T n K P D"
    from deep_at obtain D where eq_at: "A = RIPNew m L D"
      and ext_d: "ri_owner_extract (G(m := Some L)) T n K P D" by (elim exE conjE)
    from ri_owner_red_transport_at[OF tr ext_d] obtain E where
      de: "ri_red k ((G(m := Some L))(n := Some K)) T D E"
      and post_at: "ri_sc (G(m := Some L)) T Q (RIPNew n K E)" by (elim exE conjE)
    have env_at: "(G(m := Some L))(n := Some K) = (G(n := Some K))(m := Some L)"
      by (rule ri_sc_update_comm, fact mn)
    have mf_big: "m \<notin> dom (G(n := Some K))" using mf mn unfolding ri_scope_dom_update by auto
    have child: "ri_red k (G(n := Some K)) T A (RIPNew m L E)" unfolding eq_at
      by (rule ri_red.ActNew, rule ri_ctx_update_finite, fact fg, fact ft, fact mf_big, fact de[unfolded env_at])
    have first_at: "ri_sc G T (RIPNew m L Q) (RIPNew m L (RIPNew n K E))"
      by (rule ri_sc.SCNew, fact fg, fact ft, fact mf, fact post_at)
    have last_at: "ri_sc G T (RIPNew m L (RIPNew n K E)) (RIPNew n K (RIPNew m L E))"
      by (rule ri_owner_new_comm_wf, fact mf, fact nf, fact mn, fact fg, fact ft, rule ri_red_subject, fact de)
    show ?thesis by (rule exI[where x="RIPNew m L E"], rule conjI, fact child, rule ri_sc.SCTrans, fact first_at, fact last_at)
  qed
qed

lemma ri_owner_red_cong:
  assumes pre_at: "ri_sc G T P P'" and step: "ri_red k G T P' Q'"
    and tr: "ri_owner_red_transport k G T P' Q'" and post_at: "ri_sc G T Q' Q"
  shows "ri_owner_red_transport k G T P Q"
proof (rule ri_owner_red_transportI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A"
  show "\<exists>B. ri_red k (G(n := Some K)) T A B \<and> ri_sc G T Q (RIPNew n K B)"
  proof (cases "n \<in> ri_proc_names A")
    case True
    from ri_owner_extract_sc_transport[OF pre_at ext_at True] obtain D where
      ext_d: "ri_owner_extract G T n K P' D" and ad: "ri_sc (G(n := Some K)) T A D" by (elim exE conjE)
    from ri_owner_red_transport_at[OF tr ext_d] obtain B where
      db: "ri_red k (G(n := Some K)) T D B" and post_b: "ri_sc G T Q' (RIPNew n K B)" by (elim exE conjE)
    have child: "ri_red k (G(n := Some K)) T A B"
      by (rule ri_red.RedCong, fact ad, fact db, rule ri_sc.SCRef, rule ri_red_subject, fact db)
    have final_at: "ri_sc G T Q (RIPNew n K B)" by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact post_at, fact post_b)
    show ?thesis by (rule exI[where x=B], rule conjI, fact child, fact final_at)
  next
    case False
    have full_at: "ri_red k G T P Q" by (rule ri_red.RedCong, fact pre_at, fact step, fact post_at)
    show ?thesis by (rule exI[where x=Q], rule conjI,
        rule ri_owner_red_vacuous(1), fact full_at, fact ext_at, fact False,
        rule ri_owner_red_vacuous(2), fact full_at, fact ext_at, fact False)
  qed
qed

lemma ri_owner_red_transport_all:
  assumes step: "ri_red k G T P Q"
  shows "ri_owner_red_transport k G T P Q"
  using step
proof (induction rule: ri_red.induct)
  case (Prim k G T P Q)
  show ?case
  proof (rule ri_owner_red_transportI)
    fix n K A assume ext_at: "ri_owner_extract G T n K P A"
    from ri_owner_prim_no_extract[OF Prim.hyps] ext_at show "\<exists>B. ri_red k (G(n := Some K)) T A B \<and> ri_sc G T Q (RIPNew n K B)" by (rule notE)
  qed
next
  case ActLeft
  show ?case by (rule ri_owner_red_par_left, fact ActLeft.hyps(1), fact ActLeft.IH, fact ActLeft.hyps(2))
next
  case ActRight
  show ?case by (rule ri_owner_red_par_right, fact ActRight.hyps(2), fact ActRight.IH, fact ActRight.hyps(1))
next
  case ActNew
  show ?case by (rule ri_owner_red_new, fact ActNew.hyps(3), fact ActNew.hyps(1), fact ActNew.hyps(2), fact ActNew.hyps(4), fact ActNew.IH)
next
  case RedCong
  show ?case by (rule ri_owner_red_cong, fact RedCong.hyps(1), fact RedCong.hyps(2), fact RedCong.IH, fact RedCong.hyps(3))
qed

lemma ri_seal_raw_tau_inversion:
  assumes nf: "n \<notin> dom G" and outer_at: "ri_red k G T (RIPNew n K P) Q"
  shows "\<exists>S. ri_red k (G(n := Some K)) T P S \<and> ri_sc G T Q (RIPNew n K S)"
proof -
  have body_at: "ri_proc_wf (G(n := Some K)) T P"
    by (rule ri_boundary_wf_new_body, rule ri_red_source, fact outer_at, fact nf)
  have ext_at: "ri_owner_extract G T n K (RIPNew n K P) P" by (rule ri_owner_extract.OEHere, fact nf, fact body_at)
  show ?thesis by (rule ri_owner_red_transport_at, rule ri_owner_red_transport_all, fact outer_at, fact ext_at)
qed

end
