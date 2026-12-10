theory RI_Seal_Semantic_NIn_Inversion
  imports RI_NWSS_Seal_VIn_Field
begin

section \<open>NIn Name Weakening\<close>

(* Source theory: RI_NIn_Name_Weakening (v1.1.0). Original body follows. *)

text \<open>Keep the actual input binder fixed. Unlike demand weakening,
name input changes the name context, so the two added coordinates must
be distinct. A finite avoidance set is used only internally.\<close>
lemma ri_nin_label_swap_fixed:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes lab: "ri_action_wf G T (RIANIn a b L)"
    and ef: "e \<notin> dom (G(b := Some L))"
    and nf: "n \<notin> dom (G(b := Some L))"
  shows "ri_action_move (atom e \<rightleftharpoons> atom n) (RIANIn a b L) = RIANIn a b L"
proof -
  have decl: "G a = Some RINameKind" by (fact lab[unfolded ri_action_wf.simps, THEN conjunct1])
  have ad: "a \<in> dom G" by (rule domI, fact decl)
  have ae: "a \<noteq> e" and an: "a \<noteq> n" using ad ef nf unfolding ri_scope_dom_update by auto+
  have be: "b \<noteq> e" and bn: "b \<noteq> n" using ef nf unfolding ri_scope_dom_update by auto+
  note pa = ri_public_name_swap_fixed[OF ae an]
  note pb = ri_public_name_swap_fixed[OF be bn]
  show ?thesis by (simp only: ri_action_move.simps pa pb)
qed

lemma ri_lts_nin_weaken_one:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes st: "ri_lts k G T P (RIANIn a b L) Q" and nf: "n \<notin> dom G" and nb: "n \<noteq> b"
  shows "ri_lts k (G(n := Some K)) T P (RIANIn a b L) Q"
proof -
  have ext_at: "ri_nin_finite_extension k G T P a b L Q" by (rule ri_lts_nin_finite_extension_aux, fact st, rule refl)
  from ext_at obtain F where fin: "finite F" and sub: "insert b (dom G) \<subseteq> F"
    and all_at: "\<forall>e M. e \<notin> F \<longrightarrow> ri_lts k (G(e := Some M)) T P (RIANIn a b L) Q"
    unfolding ri_nin_finite_extension_def by (elim exE conjE)
  have fin_atoms: "finite (atom ` (insert n F))" using fin by simp
  obtain e :: ri_name where outside_at: "atom e \<notin> atom ` (insert n F)" by (rule obtain_at_base[OF fin_atoms])
  have eF: "e \<notin> F" using outside_at by auto
  have ef: "e \<notin> dom G" and eb: "e \<noteq> b" using sub eF by auto+
  have child: "ri_lts k (G(e := Some K)) T P (RIANIn a b L) Q" using all_at eF by blast
  let ?p = "(atom e \<rightleftharpoons> atom n)"
  let ?J = "G(b := Some L)"
  note pw = ri_lts_source[OF st]
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps]
  note fin_at = ri_proc_wf_finite[OF pw]
  note fixed_at = ri_name_swap_outer[OF fin_at[THEN conjunct1] fin_at[THEN conjunct2] ef nf]
  have pe: "?p \<bullet> e = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env_eq: "?p \<bullet> (G(e := Some K)) = G(n := Some K)" by (simp only: ri_ctx_update_perm fixed_at(1) pe)
  have ef_big: "e \<notin> dom ?J" using ef eb unfolding ri_scope_dom_update by auto
  have nf_big: "n \<notin> dom ?J" using nf nb unfolding ri_scope_dom_update by auto
  have pfix: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, fact pw, fact ef, fact nf)
  have qfix: "?p \<bullet> Q = Q" by (rule ri_name_swap_proc_fixed, fact qw, fact ef_big, fact nf_big)
  have lfix: "ri_action_move ?p (RIANIn a b L) = RIANIn a b L"
    by (fact ri_nin_label_swap_fixed[OF ri_lts_label[OF st] ef_big nf_big])
  have moved: "ri_lts k (?p \<bullet> (G(e := Some K))) (?p \<bullet> T) (?p \<bullet> P)
      (ri_action_move ?p (RIANIn a b L)) (?p \<bullet> Q)" by (rule ri_lts_move_forward, fact child)
  show ?thesis by (fact moved[unfolded env_eq fixed_at(2) pfix qfix lfix])
qed

lemma ri_nin_rebuild_par:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes st: "ri_lts k G T P (RIANIn a b L) Q" and rw: "ri_proc_wf G T R"
  shows "ri_lts k G T (RIPPar P R) (RIANIn a b L) (RIPPar Q R)"
proof -
  note lab = ri_lts_label[OF st]
  note fr = ri_action_par_fresh[OF lab rw]
  have bf: "b \<notin> dom G" by (fact lab[unfolded ri_action_wf.simps, THEN conjunct2])
  have src: "ri_proc_wf G T (RIPPar P R)" by (rule ri_demand_par_wf, rule ri_lts_source, fact st, fact rw)
  have tgt: "ri_proc_wf (G(b := Some L)) T (RIPPar Q R)"
    by (rule ri_demand_par_wf, fact ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps],
        rule ri_owner_weaken_one, fact rw, fact bf)
  have form: "ri_lts_ok G T (RIPPar P R) (RIANIn a b L) (RIPPar Q R)"
    unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps by (rule conjI, fact src, rule conjI, fact lab, fact tgt)
  show ?thesis by (rule ri_lts.LPar, fact st, fact rw, fact fr[THEN conjunct1], fact fr[THEN conjunct2], fact form)
qed

lemma ri_nin_rebuild_cong:
  assumes pre_at: "ri_sc G T P P'" and st: "ri_lts k G T P' (RIANIn a b L) Q'"
    and post_at: "ri_sc (G(b := Some L)) T Q' Q"
  shows "ri_lts k G T P (RIANIn a b L) Q"
proof -
  have form: "ri_lts_ok G T P (RIANIn a b L) Q"
    unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, rule ri_sc_source, fact pre_at, rule conjI, rule ri_lts_label, fact st, rule ri_sc_target, fact post_at)
  show ?thesis by (rule ri_lts.LCong, fact pre_at, fact st,
      unfold ri_action_nctx.simps ri_action_vctx.simps, fact post_at, fact form)
qed

lemma ri_nin_rebuild_res:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and lab: "ri_action_wf G T (RIANIn a b L)"
    and nb: "n \<noteq> b" and st: "ri_lts k (G(n := Some K)) T P (RIANIn a b L) Q"
  shows "ri_lts k G T (RIPNew n K P) (RIANIn a b L) (RIPNew n K Q)"
proof -
  have src: "ri_proc_wf G T (RIPNew n K P)" by (rule ri_owner_close_wf, fact nf, rule ri_lts_source, fact st)
  note fin_at = ri_proc_wf_finite[OF src]
  have decl: "G a = Some RINameKind" by (fact lab[unfolded ri_action_wf.simps, THEN conjunct1])
  have ad: "a \<in> dom G" by (rule domI, fact decl)
  have na: "n \<noteq> a" using nf ad by auto
  have avoid: "n \<notin> ri_action_names (RIANIn a b L)" using na nb by simp
  have nf_big: "n \<notin> dom (G(b := Some L))" using nf nb unfolding ri_scope_dom_update by auto
  have env_eq: "(G(n := Some K))(b := Some L) = (G(b := Some L))(n := Some K)" by (rule ri_sc_update_comm, fact nb)
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps env_eq]
  have tgt: "ri_proc_wf (G(b := Some L)) T (RIPNew n K Q)" by (rule ri_owner_close_wf, fact nf_big, fact qw)
  have form: "ri_lts_ok G T (RIPNew n K P) (RIANIn a b L) (RIPNew n K Q)"
    unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps by (rule conjI, fact src, rule conjI, fact lab, fact tgt)
  show ?thesis by (rule ri_lts.LRes, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact nf, fact st, fact avoid, fact form)
qed


section \<open>Owner NIn Transport\<close>

(* Source theory: RI_Owner_NIn_Transport (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Owner NIn Restriction\<close>

(* Source theory: RI_Owner_NIn_Restriction (v1.1.0). Original body follows. *)

lemma ri_owner_nin_finite_avoidance:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Seal Raw NIn Inversion\<close>

(* Source theory: RI_Seal_Raw_NIn_Inversion (v1.1.0). Original body follows. *)

lemma ri_owner_nin_prefix_empty:
  "ri_owner_nin_transport k G T (RIPNIn a m M P) c b L Q"
proof (rule ri_owner_nin_transportI)
  fix n K A assume nb: "n \<noteq> b" and ext_at: "ri_owner_extract G T n K (RIPNIn a m M P) A"
  from ri_owner_extract_nin_impossible ext_at
  show "\<exists>B. ri_lts k (G(n := Some K)) T A (RIANIn c b L) B \<and>
    ri_sc (G(b := Some L)) T Q (RIPNew n K B)" by (rule notE)
qed

lemma ri_owner_nin_transport_aux:
  assumes st: "ri_lts k G T P l Q" and eq_at: "l = RIANIn a b L"
  shows "ri_owner_nin_transport k G T P a b L Q"
  using st eq_at
proof (induction arbitrary: a b L rule: ri_lts.induct)
  case LNIn
  show ?case by (rule ri_owner_nin_prefix_empty)
next
  case LVIn then show ?case by simp
next
  case LVOut then show ?case by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  show ?case by (rule ri_owner_nin_par, fact LPar.hyps(1)[unfolded LPar.prems],
      rule LPar.IH, fact LPar.prems, fact LPar.hyps(2))
next
  case LRes
  show ?case by (rule ri_owner_nin_new, fact LRes.hyps(3), fact LRes.hyps(1), fact LRes.hyps(2),
      fact LRes.hyps(4)[unfolded LRes.prems], rule LRes.IH, fact LRes.prems,
      fact LRes.hyps(5)[unfolded LRes.prems], fact LRes.hyps(6)[unfolded LRes.prems])
next
  case LOpen then show ?case by simp
next
  case LCong
  show ?case by (rule ri_owner_nin_cong, fact LCong.hyps(1), fact LCong.hyps(2)[unfolded LCong.prems],
      rule LCong.IH, fact LCong.prems,
      fact LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps])
next
  case LTau then show ?case by simp
next
  case LVFill then show ?case by simp
qed

lemma ri_owner_nin_transport_all:
  assumes st: "ri_lts k G T P (RIANIn a b L) Q"
  shows "ri_owner_nin_transport k G T P a b L Q"
  by (rule ri_owner_nin_transport_aux, fact st, rule refl)

lemma ri_seal_raw_nin_inversion:
  assumes nf: "n \<notin> dom G" and nb: "n \<noteq> b"
    and outer_at: "ri_lts k G T (RIPNew n K P) (RIANIn a b L) Q"
  shows "\<exists>S. ri_lts k (G(n := Some K)) T P (RIANIn a b L) S \<and>
    ri_sc (G(b := Some L)) T Q (RIPNew n K S)"
proof -
  have body_at: "ri_proc_wf (G(n := Some K)) T P"
    by (rule ri_boundary_wf_new_body, rule ri_lts_source, fact outer_at, fact nf)
  have ext_at: "ri_owner_extract G T n K (RIPNew n K P) P"
    by (rule ri_owner_extract.OEHere, fact nf, fact body_at)
  note tr = ri_owner_nin_transport_all[OF outer_at]
  show ?thesis by (fact ri_owner_nin_transport_at[OF tr nb ext_at])
qed


section \<open>Seal NIn Opening Refresh\<close>

(* Source theory: RI_Seal_NIn_Opening_Refresh (v1.1.0). Original body follows. *)

text \<open>Refresh the concrete input binder, not the source class.
The input residual is the same name-residual class after refresh.\<close>
lemma ri_seal_nin_opening_refresh:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H"
    and df: "d \<notin> dom (ri_chart_env G H c)"
    and edge_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m L) Q"
  shows "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) d L) ((atom m \<rightleftharpoons> atom d) \<bullet> Q)"
    and "ri_name_res_class G H T L m (ri_config_class (G(m := Some L)) H T c Q) =
      ri_name_res_class G H T L d (ri_config_class (G(d := Some L)) H T c ((atom m \<rightleftharpoons> atom d) \<bullet> Q))"
proof -
  let ?p = "(atom m \<rightleftharpoons> atom d)"
  let ?E = "ri_chart_env G H c"
  have mf: "m \<notin> dom ?E" by (fact ri_lts_label[OF edge_at, unfolded ri_action_wf.simps, THEN conjunct2])
  have r: "ri_chart_refresh G H T c c ?p" by (rule ri_seal_bout_swap_refresh, fact mf, fact df)
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have env_at: "?p \<bullet> ?E = ?E" by (rule ri_chart_refresh_env, fact r, fact chart_at, fact chart_at)
  have vals_at: "?p \<bullet> T = T" by (rule ri_base_contexts_fixed(2), fact r[unfolded ri_chart_refresh_def, THEN conjunct1])
  have ref_eq: "?p \<bullet> ri_realize_ref c u = ri_realize_ref c u" by (rule ri_chart_refresh_ref, fact r, fact ref_at)
  have fixed_at: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact cp, fact mf, fact df)
  have pm: "?p \<bullet> m = d" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have moved: "ri_lts k (?p \<bullet> ?E) (?p \<bullet> T) (?p \<bullet> P)
    (ri_action_move ?p (RIANIn (ri_realize_ref c u) m L)) (?p \<bullet> Q)"
    by (rule ri_lts_move_forward, fact edge_at)
  show new_edge: "ri_lts k ?E T P (RIANIn (ri_realize_ref c u) d L) (?p \<bullet> Q)"
    by (fact moved[unfolded env_at vals_at fixed_at ri_action_move.simps ref_eq pm])
  note cq = ri_nin_endpoint[OF cp edge_at]
  note dq = ri_nin_endpoint[OF cp new_edge]
  have mG: "m \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact chart_at, fact mf)
  have dG: "d \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact chart_at, fact df)
  have realize_mid: "ri_iso_realizes (G(m := Some L)) H (ri_single_move m (?p \<bullet> m)) id c c ?p"
    by (rule ri_nin_refresh_realizes, fact r, fact mG)
  have realize_at: "ri_iso_realizes (G(m := Some L)) H (ri_single_move m d) id c c ?p"
    by (fact realize_mid[unfolded pm])
  let ?A = "ri_config_class (G(m := Some L)) H T c Q"
  let ?B = "ri_config_class (G(d := Some L)) H T c (?p \<bullet> Q)"
  have act: "ri_world_action (G(m := Some L)) H T (G(d := Some L)) H (ri_single_move m d) id ?A ?B"
    by (rule ri_world_action_intro, rule ri_name_res_iso, fact mG, fact dG, fact cq,
        rule ri_config_rep_chart, fact dq, fact realize_at)
  have al: "ri_name_res_alpha G H T L m ?A d ?B" unfolding ri_name_res_alpha_def
    by (rule conjI, fact mG, rule conjI, fact dG, fact act)
  show "ri_name_res_class G H T L m ?A = ri_name_res_class G H T L d ?B"
    by (rule ri_name_res_class_eq[THEN iffD2], fact mG, rule ri_config_class_member, fact cq,
        fact dG, rule ri_config_class_member, fact dq, fact al)
qed

lemma ri_seal_nin_res_fresh_raw:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H"
    and fin_at: "finite F"
    and st: "ri_nin_res_step k G H T (ri_config_class G H T c P) u L C"
  shows "\<exists>m Q. m \<notin> F \<and> ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m L) Q \<and>
    C = ri_name_res_class G H T L m (ri_config_class (G(m := Some L)) H T c Q)"
proof -
  have ex_at: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m L) Q \<and>
    C = ri_name_res_class G H T L m (ri_config_class (G(m := Some L)) H T c Q)"
    by (rule ri_nin_res_step_rep[THEN iffD1], fact cp, fact ref_at, fact st)
  from ex_at obtain m Q where
    raw_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m L) Q"
    and cc: "C = ri_name_res_class G H T L m (ri_config_class (G(m := Some L)) H T c Q)" by (elim exE conjE)
  note fin_w = ri_proc_wf_finite[OF ri_config_rep_proc[OF cp]]
  have fin: "finite (atom ` (F \<union> dom (ri_chart_env G H c)))" using fin_at fin_w[THEN conjunct1] by simp
  obtain d :: ri_name where d_at: "atom d \<notin> atom ` (F \<union> dom (ri_chart_env G H c))" by (rule obtain_at_base[OF fin])
  have df: "d \<notin> dom (ri_chart_env G H c)" and avoid: "d \<notin> F" using d_at by auto+
  let ?Q = "(atom m \<rightleftharpoons> atom d) \<bullet> Q"
  note edge_new = ri_seal_nin_opening_refresh(1)[OF cp ref_at df raw_at]
  note eq_at = ri_seal_nin_opening_refresh(2)[OF cp ref_at df raw_at]
  have cc_new: "C = ri_name_res_class G H T L d (ri_config_class (G(d := Some L)) H T c ?Q)" by (rule trans, fact cc, fact eq_at)
  show ?thesis by (rule exI[where x=d], rule exI[where x="?Q"], rule conjI, fact avoid, rule conjI, fact edge_new, fact cc_new)
qed


section \<open>Seal Semantic NIn Inversion\<close>

(* Source theory: RI_Seal_Semantic_NIn_Inversion (v1.1.0). Original body follows. *)

text \<open>Reflect any outer name-input residual, with a common fresh
public opening for the reflected inner residual. The opening can avoid
any additional finite set, including the concrete sealed coordinate.
The original outer residual is preserved, not replaced by a new one.\<close>
lemma ri_seal_nin_res_inversion:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U"
    and st: "ri_nin_res_step k G H T U u L C"
    and finite_at: "finite F"
  shows "\<exists>D b A B. b \<notin> F \<and> b \<notin> dom G \<and>
    ri_nin_res_step k G (H(h := Some K)) T X u L D \<and>
    ri_name_res_open G (H(h := Some K)) T L D b A \<and>
    ri_name_res_open G H T L C b B \<and>
    ri_handle_seal (G(b := Some L)) H T h K A B"
proof -
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have chart: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have chart_small: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, fact chart)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have ref_at: "u \<in> ri_refs G H" by (fact st[unfolded ri_nin_res_step_def, THEN conjunct1])
  have ref_big: "u \<in> ri_refs G (H(h := Some K))" using ref_at unfolding ri_refs_def ri_scope_dom_update by auto
  have fin: "finite (insert (c h) F)" using finite_at by simp
  have ex_at: "\<exists>b Q. b \<notin> insert (c h) F \<and>
    ri_lts k ?E T (RIPNew (c h) K P) (RIANIn (ri_realize_ref c u) b L) Q \<and>
    C = ri_name_res_class G H T L b (ri_config_class (G(b := Some L)) H T c Q)"
    by (rule ri_seal_nin_res_fresh_raw, fact small_at, fact ref_at, fact fin, fact st[unfolded uu])
  from ex_at obtain b Q where avoid_at: "b \<notin> insert (c h) F"
    and raw_at: "ri_lts k ?E T (RIPNew (c h) K P) (RIANIn (ri_realize_ref c u) b L) Q"
    and cc: "C = ri_name_res_class G H T L b (ri_config_class (G(b := Some L)) H T c Q)" by (elim exE conjE)
  have nb: "c h \<noteq> b" and bF: "b \<notin> F" using avoid_at by auto+
  from ri_seal_raw_nin_inversion[OF nf nb raw_at] obtain S where
    child: "ri_lts k (?E(c h := Some K)) T P (RIANIn (ri_realize_ref c u) b L) S"
    and post_at: "ri_sc (?E(b := Some L)) T Q (RIPNew (c h) K S)" by (elim exE conjE)
  have child_at: "ri_lts k ?J T P (RIANIn (ri_realize_ref c u) b L) S" unfolding env_eq by (fact child)
  let ?G = "G(b := Some L)"
  let ?A = "ri_config_class ?G (H(h := Some K)) T c S"
  let ?B = "ri_config_class ?G H T c Q"
  let ?D = "ri_name_res_class G (H(h := Some K)) T L b ?A"
  have step_at: "ri_nin_res_step k G (H(h := Some K)) T X u L ?D" unfolding xx
    by (rule ri_nin_res_step_rep[THEN iffD2], fact cp, fact ref_big,
        rule exI[where x=b], rule exI[where x=S], rule conjI, fact child_at, rule refl)
  note open_inner = ri_nin_raw_open_at(3)[OF cp child_at]
  note open_outer = ri_nin_raw_open_at(3)[OF small_at raw_at]
  note cs = ri_nin_raw_open_at(1)[OF cp child_at]
  note cq = ri_nin_raw_open_at(1)[OF small_at raw_at]
  note bf = ri_nin_raw_open_at(2)[OF small_at raw_at]
  have open_c: "ri_name_res_open G H T L C b ?B" unfolding cc by (fact open_outer)
  have concrete_fresh: "b \<notin> dom ?E" by (fact ri_lts_label[OF raw_at, unfolded ri_action_wf.simps, THEN conjunct2])
  have tgt_env: "ri_chart_env ?G H c = ?E(b := Some L)" by (rule ri_chart_public_single_env, fact concrete_fresh)
  have post_big: "ri_sc (ri_chart_env ?G H c) T Q (RIPNew (c h) K S)" unfolding tgt_env by (fact post_at)
  have orb: "ri_config_orbit ?G H T c Q c (RIPNew (c h) K S)" by (rule ri_config_orbit_sc, fact cq, fact post_big)
  have eq_at: "?B = ri_config_class ?G H T c (RIPNew (c h) K S)"
    by (rule ri_config_class_eq[THEN iffD2], fact cq, rule ri_config_orbit_rep(2), fact orb, fact orb)
  have seal_at: "ri_handle_seal ?G H T h K ?A ?B" unfolding eq_at by (rule ri_handle_sealI, fact hf, fact cs)
  show ?thesis by (rule exI[where x="?D"], rule exI[where x=b], rule exI[where x="?A"], rule exI[where x="?B"],
      rule conjI, fact bF, rule conjI, fact bf, rule conjI, fact step_at,
      rule conjI, fact open_inner, rule conjI, fact open_c, fact seal_at)
qed


text \<open>Common opening certificates imply certificates at every
public fresh opening, even when the requested coordinate coincides
with a concrete chart name in some earlier representative.\<close>
lemma ri_seal_nin_open_transport:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ic: "D \<in> ri_name_res_carrier G (H(h := Some K)) T L"
    and oc: "C \<in> ri_name_res_carrier G H T L"
    and oi: "ri_name_res_open G (H(h := Some K)) T L D b A"
    and oo: "ri_name_res_open G H T L C b B"
    and seal_at: "ri_handle_seal (G(b := Some L)) H T h K A B"
    and oi2: "ri_name_res_open G (H(h := Some K)) T L D e A'"
    and oo2: "ri_name_res_open G H T L C e B'"
  shows "ri_handle_seal (G(e := Some L)) H T h K A' B'"
proof -
  note inner_eq = ri_name_res_open_data(3)[OF ic oi]
  note outer_eq = ri_name_res_open_data(3)[OF oc oo]
  have alpha_i: "ri_name_res_alpha G (H(h := Some K)) T L b A e A'"
    by (fact oi2[unfolded inner_eq ri_name_res_open_rep])
  have alpha_o: "ri_name_res_alpha G H T L b B e B'"
    by (fact oo2[unfolded outer_eq ri_name_res_open_rep])
  note act_i = ri_name_res_alpha_parts(3)[OF alpha_i]
  note act_o = ri_name_res_alpha_parts(3)[OF alpha_o]
  have hf: "h \<notin> dom H" by (fact seal_at[unfolded ri_handle_seal_def, THEN conjunct1])
  have ac: "A' \<in> ri_config_carrier (G(e := Some L)) (H(h := Some K)) T"
    by (rule ri_name_res_alpha_target, fact alpha_i)
  from ri_handle_seal_total[OF hf ac] obtain Z where z: "ri_handle_seal (G(e := Some L)) H T h K A' Z" by (elim exE)
  have act_ext: "ri_world_action (G(b := Some L)) (H(h := Some K)) T (G(e := Some L)) (H(h := Some K))
    (ri_single_move b e) (id(h := h)) A A'"
    unfolding ri_id_update_self by (fact act_i)
  have eq_at: "B' = Z" by (rule ri_seal_world_naturality, fact seal_at, fact act_ext, fact act_o, fact z)
  show ?thesis unfolding eq_at by (fact z)
qed

lemma ri_seal_nin_res_inversion_all_openings:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U"
    and st: "ri_nin_res_step k G H T U u L C"
  shows "\<exists>D. ri_nin_res_step k G (H(h := Some K)) T X u L D \<and>
    (\<forall>e A B. ri_name_res_open G (H(h := Some K)) T L D e A \<longrightarrow>
      ri_name_res_open G H T L C e B \<longrightarrow>
      ri_handle_seal (G(e := Some L)) H T h K A B)"
proof -
  have ex_at: "\<exists>D b A B. b \<notin> {} \<and> b \<notin> dom G \<and>
    ri_nin_res_step k G (H(h := Some K)) T X u L D \<and>
    ri_name_res_open G (H(h := Some K)) T L D b A \<and>
    ri_name_res_open G H T L C b B \<and>
    ri_handle_seal (G(b := Some L)) H T h K A B"
    by (rule ri_seal_nin_res_inversion, fact sx, fact st, simp)
  from ex_at obtain D b A B where
    inner_at: "ri_nin_res_step k G (H(h := Some K)) T X u L D"
    and oi: "ri_name_res_open G (H(h := Some K)) T L D b A"
    and oo: "ri_name_res_open G H T L C b B"
    and seal_at: "ri_handle_seal (G(b := Some L)) H T h K A B" by (elim exE conjE)
  note ic = ri_nin_res_step_target[OF inner_at]
  note oc = ri_nin_res_step_target[OF st]
  show ?thesis
  proof (rule exI[where x=D], rule conjI, fact inner_at, intro allI impI)
    fix e A' B'
    assume oi2: "ri_name_res_open G (H(h := Some K)) T L D e A'"
      and oo2: "ri_name_res_open G H T L C e B'"
    show "ri_handle_seal (G(e := Some L)) H T h K A' B'"
      by (rule ri_seal_nin_open_transport, fact ic, fact oc, fact oi, fact oo, fact seal_at, fact oi2, fact oo2)
  qed
qed

end
