theory RI_Owner_Live_Transport
  imports RI_Owner_Extraction_Inversion
begin

text \<open>One direction of live-owner transport. The selected opening
  coordinate and its kind are preserved, and the lower edge is original
  typed SC. Composition uses the actual intermediate extraction.
  Vacuous owners are deliberately excluded: NewUnit deletes them.\<close>

definition ri_owner_transfer :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_owner_transfer G T P Q \<longleftrightarrow>
    (\<forall>n K A. ri_owner_extract G T n K P A \<longrightarrow> n \<in> ri_proc_names A \<longrightarrow>
      (\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B))"

lemma ri_owner_transferI:
  assumes step: "\<And>n K A. ri_owner_extract G T n K P A \<Longrightarrow> n \<in> ri_proc_names A \<Longrightarrow>
    \<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B"
  shows "ri_owner_transfer G T P Q"
  unfolding ri_owner_transfer_def by (intro allI impI, rule step, assumption+)

lemma ri_owner_transfer_at:
  assumes tr: "ri_owner_transfer G T P Q" and ext_at: "ri_owner_extract G T n K P A"
    and live_at: "n \<in> ri_proc_names A"
  shows "\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B"
  using tr[unfolded ri_owner_transfer_def] ext_at live_at by blast

lemma ri_owner_transfer_refl:
  "ri_owner_transfer G T P P"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A" and live_at: "n \<in> ri_proc_names A"
  show "\<exists>B. ri_owner_extract G T n K P B \<and> ri_sc (G(n := Some K)) T A B"
    by (rule exI[where x=A], rule conjI, fact ext_at, rule ri_sc.SCRef, rule ri_owner_extract_target, fact ext_at)
qed

lemma ri_owner_transfer_trans:
  assumes pq: "ri_owner_transfer G T P Q" and qr: "ri_owner_transfer G T Q R"
  shows "ri_owner_transfer G T P R"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A" and live_at: "n \<in> ri_proc_names A"
  from ri_owner_transfer_at[OF pq ext_at live_at] obtain B where
    qb: "ri_owner_extract G T n K Q B" and ab: "ri_sc (G(n := Some K)) T A B" by (elim exE conjE)
  have live_b: "n \<in> ri_proc_names B" by (fact live_at[unfolded ri_sc_names[OF ab]])
  from ri_owner_transfer_at[OF qr qb live_b] obtain C where
    rc: "ri_owner_extract G T n K R C" and bc: "ri_sc (G(n := Some K)) T B C" by (elim exE conjE)
  show "\<exists>C. ri_owner_extract G T n K R C \<and> ri_sc (G(n := Some K)) T A C"
    by (rule exI[where x=C], rule conjI, fact rc, rule ri_sc.SCTrans, fact ab, fact bc)
qed

lemma ri_owner_transfer_empty:
  assumes impossible: "\<And>n K A. ri_owner_extract G T n K P A \<Longrightarrow> False"
  shows "ri_owner_transfer G T P Q"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A" and live_at: "n \<in> ri_proc_names A"
  have bad: False by (rule impossible, fact ext_at)
  from bad show "\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B" by (rule FalseE)
qed

lemma ri_owner_transfer_finite_avoidance:
  fixes G :: "'d::fs ri_nctx"
  assumes finite_at: "finite F" and sc_at: "ri_sc G T P Q"
    and local_at: "\<And>n K A. n \<notin> F \<Longrightarrow> ri_owner_extract G T n K P A \<Longrightarrow>
      n \<in> ri_proc_names A \<Longrightarrow>
      \<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B"
  shows "ri_owner_transfer G T P Q"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A" and live_at: "n \<in> ri_proc_names A"
  have pw: "ri_proc_wf G T P" by (rule ri_sc_source, fact sc_at)
  have qw: "ri_proc_wf G T Q" by (rule ri_sc_target, fact sc_at)
  note fin_at = ri_proc_wf_finite[OF pw]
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
  have ext_c: "ri_owner_extract G T c K P (?p \<bullet> A)"
    by (rule ri_owner_extract_refresh, fact ext_at, fact cf)
  have live_c: "c \<in> ri_proc_names (?p \<bullet> A)"
  proof (rule ccontr)
    assume no: "c \<notin> ri_proc_names (?p \<bullet> A)"
    have old: "(- ?p) \<bullet> c \<notin> ri_proc_names ((- ?p) \<bullet> (?p \<bullet> A))"
      by (rule ri_sc_name_fresh_perm, fact no)
    have bad: "n \<notin> ri_proc_names A" by (fact old[unfolded inv_n permute_minus_cancel])
    from bad live_at show False by (rule notE)
  qed
  have ex_at: "\<exists>B. ri_owner_extract G T c K Q B \<and> ri_sc (G(c := Some K)) T (?p \<bullet> A) B"
    by (rule local_at, fact cF, fact ext_c, fact live_c)
  from ex_at obtain B where qb: "ri_owner_extract G T c K Q B"
    and ab: "ri_sc (G(c := Some K)) T (?p \<bullet> A) B" by (elim exE conjE)
  have env_at: "(- ?p) \<bullet> (G(c := Some K)) = G(n := Some K)"
    by (simp only: ri_ctx_update_perm inv_g inv_n)
  have moved: "ri_owner_extract ((- ?p) \<bullet> G) ((- ?p) \<bullet> T) ((- ?p) \<bullet> c) K ((- ?p) \<bullet> Q) ((- ?p) \<bullet> B)"
    by (rule ri_owner_extract_perm, fact qb)
  have qb_at: "ri_owner_extract G T n K Q ((- ?p) \<bullet> B)"
    by (fact moved[unfolded inv_g inv_t inv_n inv_q])
  have sc_move: "ri_sc ((- ?p) \<bullet> (G(c := Some K))) ((- ?p) \<bullet> T) ((- ?p) \<bullet> (?p \<bullet> A)) ((- ?p) \<bullet> B)"
    by (rule ri_sc_perm_forward, fact ab)
  have sc_new: "ri_sc (G(n := Some K)) T A ((- ?p) \<bullet> B)"
    by (fact sc_move[unfolded env_at inv_t permute_minus_cancel])
  show "\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B"
    by (rule exI[where x="(- ?p) \<bullet> B"], rule conjI, fact qb_at, fact sc_new)
qed

lemma ri_owner_transfer_par:
  assumes lsc: "ri_sc G T P P'" and rsc: "ri_sc G T Q Q'"
    and lt: "ri_owner_transfer G T P P'" and rt: "ri_owner_transfer G T Q Q'"
  shows "ri_owner_transfer G T (RIPPar P Q) (RIPPar P' Q')"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar P Q) A" and live_at: "n \<in> ri_proc_names A"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  note fin_at = ri_proc_wf_finite[OF ri_sc_source[OF lsc]]
  have pw: "ri_proc_wf G T P" by (rule ri_sc_source, fact lsc)
  have qw: "ri_proc_wf G T Q" by (rule ri_sc_source, fact rsc)
  have p_unused: "n \<notin> ri_proc_names P" using ri_proc_wf_names[OF pw] nf by blast
  have q_unused: "n \<notin> ri_proc_names Q" using ri_proc_wf_names[OF qw] nf by blast
  from ri_owner_extract_par_inv[OF ext_at]
  show "\<exists>B. ri_owner_extract G T n K (RIPPar P' Q') B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume ex_at: "\<exists>D. A = RIPPar D Q \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "A = RIPPar D Q" and de: "ri_owner_extract G T n K P D" by (elim exE conjE)
    have dl: "n \<in> ri_proc_names D" using live_at q_unused unfolding eq_at ri_names_par by blast
    from ri_owner_transfer_at[OF lt de dl] obtain E where ee: "ri_owner_extract G T n K P' E"
      and sc_de: "ri_sc (G(n := Some K)) T D E" by (elim exE conjE)
    have out_at: "ri_owner_extract G T n K (RIPPar P' Q') (RIPPar E Q')"
      by (rule ri_owner_extract.OELeft, fact ee, rule ri_sc_target, fact rsc)
    have sc_q: "ri_sc (G(n := Some K)) T Q Q'"
      by (rule ri_sc_weaken, fact rsc, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1],
          fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
    show ?thesis unfolding eq_at by (rule exI[where x="RIPPar E Q'"], rule conjI, fact out_at, rule ri_sc.SCPar, fact sc_de, fact sc_q)
  next
    assume ex_at: "\<exists>D. A = RIPPar P D \<and> ri_owner_extract G T n K Q D"
    from ex_at obtain D where eq_at: "A = RIPPar P D" and de: "ri_owner_extract G T n K Q D" by (elim exE conjE)
    have dl: "n \<in> ri_proc_names D" using live_at p_unused unfolding eq_at ri_names_par by blast
    from ri_owner_transfer_at[OF rt de dl] obtain E where ee: "ri_owner_extract G T n K Q' E"
      and sc_de: "ri_sc (G(n := Some K)) T D E" by (elim exE conjE)
    have out_at: "ri_owner_extract G T n K (RIPPar P' Q') (RIPPar P' E)"
      by (rule ri_owner_extract.OERight, rule ri_sc_target, fact lsc, fact ee)
    have sc_p: "ri_sc (G(n := Some K)) T P P'"
      by (rule ri_sc_weaken, fact lsc, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1],
          fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
    show ?thesis unfolding eq_at by (rule exI[where x="RIPPar P' E"], rule conjI, fact out_at, rule ri_sc.SCPar, fact sc_p, fact sc_de)
  qed
qed

end
