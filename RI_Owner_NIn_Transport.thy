theory RI_Owner_NIn_Transport
  imports RI_NIn_Name_Weakening
begin

text \<open>The input coordinate b is kept fixed. The owner coordinate n
is quantified over all distinct fresh openings. The reclosed target is
typed at the actual input target context, not at the source context.\<close>
definition ri_owner_nin_transport where
  "ri_owner_nin_transport k G T P a b L Q \<longleftrightarrow>
    (\<forall>n K A. n \<noteq> b \<longrightarrow> ri_owner_extract G T n K P A \<longrightarrow>
      (\<exists>B. ri_lts k (G(n := Some K)) T A (RIANIn a b L) B \<and>
        ri_sc (G(b := Some L)) T Q (RIPNew n K B)))"

lemma ri_owner_nin_transportI:
  assumes at: "\<And>n K A. n \<noteq> b \<Longrightarrow> ri_owner_extract G T n K P A \<Longrightarrow>
    \<exists>B. ri_lts k (G(n := Some K)) T A (RIANIn a b L) B \<and>
      ri_sc (G(b := Some L)) T Q (RIPNew n K B)"
  shows "ri_owner_nin_transport k G T P a b L Q"
  unfolding ri_owner_nin_transport_def by (intro allI impI, rule at, assumption+)

lemma ri_owner_nin_transport_at:
  assumes tr: "ri_owner_nin_transport k G T P a b L Q"
    and nb: "n \<noteq> b" and ext_at: "ri_owner_extract G T n K P A"
  shows "\<exists>B. ri_lts k (G(n := Some K)) T A (RIANIn a b L) B \<and>
    ri_sc (G(b := Some L)) T Q (RIPNew n K B)"
  using tr[unfolded ri_owner_nin_transport_def] nb ext_at by blast

lemma ri_owner_nin_vacuous:
  assumes st: "ri_lts k G T P (RIANIn a b L) Q"
    and nb: "n \<noteq> b" and ext_at: "ri_owner_extract G T n K P A"
    and unused_at: "n \<notin> ri_proc_names A"
  shows "ri_lts k (G(n := Some K)) T A (RIANIn a b L) Q"
    and "ri_sc (G(b := Some L)) T Q (RIPNew n K Q)"
proof -
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  have nf_big: "n \<notin> dom (G(b := Some L))" using nf nb unfolding ri_scope_dom_update by auto
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps]
  have small: "ri_sc G T P A" by (rule ri_owner_extract_vacuous(2), fact ext_at, fact unused_at)
  have edge: "ri_lts k G T A (RIANIn a b L) Q"
    by (rule ri_nin_rebuild_cong, rule ri_sc.SCSym, fact small, fact st, rule ri_sc.SCRef, fact qw)
  show "ri_lts k (G(n := Some K)) T A (RIANIn a b L) Q"
    by (rule ri_lts_nin_weaken_one, fact edge, fact nf, fact nb)
  show "ri_sc (G(b := Some L)) T Q (RIPNew n K Q)"
    by (rule ri_sc.SCSym, rule ri_sc_vacuous_new, fact qw, fact nf_big)
qed

lemma ri_owner_nin_par:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_lts k G T P (RIANIn a b L) Q"
    and tr: "ri_owner_nin_transport k G T P a b L Q"
    and rw: "ri_proc_wf G T R"
  shows "ri_owner_nin_transport k G T (RIPPar P R) a b L (RIPPar Q R)"
proof (rule ri_owner_nin_transportI)
  fix n K A assume nb: "n \<noteq> b" and ext_at: "ri_owner_extract G T n K (RIPPar P R) A"
  let ?U = "G(b := Some L)"
  let ?J = "G(n := Some K)"
  have bf: "b \<notin> dom G" by (fact ri_lts_label[OF st, unfolded ri_action_wf.simps, THEN conjunct2])
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  have nf_big: "n \<notin> dom ?U" using nf nb unfolding ri_scope_dom_update by auto
  have bf_big: "b \<notin> dom ?J" using bf nb unfolding ri_scope_dom_update by auto
  have env_eq: "?J(b := Some L) = ?U(n := Some K)" by (rule ri_sc_update_comm, fact nb)
  have ru: "ri_proc_wf ?U T R" by (rule ri_owner_weaken_one, fact rw, fact bf)
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps]
  from ri_owner_extract_par_inv[OF ext_at]
  show "\<exists>B. ri_lts k ?J T A (RIANIn a b L) B \<and> ri_sc ?U T (RIPPar Q R) (RIPNew n K B)"
  proof (rule disjE)
    assume ex_at: "\<exists>D. A = RIPPar D R \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "A = RIPPar D R" and de: "ri_owner_extract G T n K P D" by (elim exE conjE)
    from ri_owner_nin_transport_at[OF tr nb de] obtain E where
      edge: "ri_lts k ?J T D (RIANIn a b L) E"
      and post_at: "ri_sc ?U T Q (RIPNew n K E)" by (elim exE conjE)
    have child: "ri_lts k ?J T A (RIANIn a b L) (RIPPar E R)" unfolding eq_at
      by (rule ri_nin_rebuild_par, fact edge, rule ri_owner_weaken_one, fact rw, fact nf)
    note ew = ri_lts_subject[OF edge, unfolded ri_action_nctx.simps ri_action_vctx.simps env_eq]
    have first_at: "ri_sc ?U T (RIPPar Q R) (RIPPar (RIPNew n K E) R)"
      by (rule ri_sc_par_left, fact post_at, fact ru)
    have last_at: "ri_sc ?U T (RIPPar (RIPNew n K E) R) (RIPNew n K (RIPPar E R))"
      by (rule ri_owner_hoist_left, fact nf_big, fact ew, fact ru)
    show ?thesis by (rule exI[where x="RIPPar E R"], rule conjI, fact child, rule ri_sc.SCTrans, fact first_at, fact last_at)
  next
    assume ex_at: "\<exists>D. A = RIPPar P D \<and> ri_owner_extract G T n K R D"
    from ex_at obtain D where eq_at: "A = RIPPar P D" and de: "ri_owner_extract G T n K R D" by (elim exE conjE)
    have dw: "ri_proc_wf ?J T D" by (rule ri_owner_extract_target, fact de)
    have child: "ri_lts k ?J T A (RIANIn a b L) (RIPPar Q D)" unfolding eq_at
      by (rule ri_nin_rebuild_par, rule ri_lts_nin_weaken_one, fact st, fact nf, fact nb, fact dw)
    have dw_big: "ri_proc_wf (?J(b := Some L)) T D" by (rule ri_owner_weaken_one, fact dw, fact bf_big)
    have dw_at: "ri_proc_wf (?U(n := Some K)) T D" by (fact dw_big[unfolded env_eq])
    have first_at: "ri_sc G T R (RIPNew n K D)" by (rule ri_owner_extract_reclose, fact de)
    note fin_at = ri_proc_wf_finite[OF rw]
    have post_at: "ri_sc ?U T R (RIPNew n K D)"
      by (rule ri_sc_weaken, fact first_at, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1],
          fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact bf, simp add: ri_ctx_extends_def)
    have first_big: "ri_sc ?U T (RIPPar Q R) (RIPPar Q (RIPNew n K D))"
      by (rule ri_sc_par_right, fact qw, fact post_at)
    have last_at: "ri_sc ?U T (RIPPar Q (RIPNew n K D)) (RIPNew n K (RIPPar Q D))"
      by (rule ri_owner_red_hoist_right, fact nf_big, fact dw_at, fact qw)
    show ?thesis by (rule exI[where x="RIPPar Q D"], rule conjI, fact child, rule ri_sc.SCTrans, fact first_big, fact last_at)
  qed
qed

lemma ri_owner_nin_cong:
  assumes pre_at: "ri_sc G T P P'" and st: "ri_lts k G T P' (RIANIn a b L) Q'"
    and tr: "ri_owner_nin_transport k G T P' a b L Q'" and post_at: "ri_sc (G(b := Some L)) T Q' Q"
  shows "ri_owner_nin_transport k G T P a b L Q"
proof (rule ri_owner_nin_transportI)
  fix n K A assume nb: "n \<noteq> b" and ext_at: "ri_owner_extract G T n K P A"
  let ?U = "G(b := Some L)"
  let ?J = "G(n := Some K)"
  show "\<exists>B. ri_lts k ?J T A (RIANIn a b L) B \<and> ri_sc ?U T Q (RIPNew n K B)"
  proof (cases "n \<in> ri_proc_names A")
    case True
    from ri_owner_extract_sc_transport[OF pre_at ext_at True] obtain D where
      ext_d: "ri_owner_extract G T n K P' D" and ad: "ri_sc ?J T A D" by (elim exE conjE)
    from ri_owner_nin_transport_at[OF tr nb ext_d] obtain B where
      db: "ri_lts k ?J T D (RIANIn a b L) B" and post_b: "ri_sc ?U T Q' (RIPNew n K B)" by (elim exE conjE)
    have child: "ri_lts k ?J T A (RIANIn a b L) B"
      by (rule ri_nin_rebuild_cong, fact ad, fact db, rule ri_sc.SCRef,
          fact ri_lts_subject[OF db, unfolded ri_action_nctx.simps ri_action_vctx.simps])
    have final_at: "ri_sc ?U T Q (RIPNew n K B)" by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact post_at, fact post_b)
    show ?thesis by (rule exI[where x=B], rule conjI, fact child, fact final_at)
  next
    case False
    have full_at: "ri_lts k G T P (RIANIn a b L) Q" by (rule ri_nin_rebuild_cong, fact pre_at, fact st, fact post_at)
    show ?thesis by (rule exI[where x=Q], rule conjI,
        rule ri_owner_nin_vacuous(1), fact full_at, fact nb, fact ext_at, fact False,
        rule ri_owner_nin_vacuous(2), fact full_at, fact nb, fact ext_at, fact False)
  qed
qed

end
