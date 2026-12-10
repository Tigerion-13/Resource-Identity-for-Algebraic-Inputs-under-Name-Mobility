theory RI_NWSS_Seal_Tau_Field
  imports RI_NWSS_Seal_Out_Field
begin

section \<open>Owner Reduction Transport\<close>

(* Source theory: RI_Owner_Reduction_Transport (v1.1.0). Original body follows. *)

text \<open>Opening a selected active restriction across one actual reduction.
The target need not have a live owner: it is related by original SC to
its reclosure. This is an endpoint contract, not a physical-ID map.\<close>
definition ri_owner_red_transport where
  "ri_owner_red_transport k G T P Q \<longleftrightarrow>
    (\<forall>n K A. ri_owner_extract G T n K P A \<longrightarrow>
      (\<exists>B. ri_red k (G(n := Some K)) T A B \<and> ri_sc G T Q (RIPNew n K B)))"

lemma ri_owner_red_transportI:
  assumes step: "\<And>n K A. ri_owner_extract G T n K P A \<Longrightarrow>
    \<exists>B. ri_red k (G(n := Some K)) T A B \<and> ri_sc G T Q (RIPNew n K B)"
  shows "ri_owner_red_transport k G T P Q"
  unfolding ri_owner_red_transport_def by (intro allI impI, rule step, assumption)

lemma ri_owner_red_transport_at:
  assumes tr: "ri_owner_red_transport k G T P Q" and ext_at: "ri_owner_extract G T n K P A"
  shows "\<exists>B. ri_red k (G(n := Some K)) T A B \<and> ri_sc G T Q (RIPNew n K B)"
  using tr[unfolded ri_owner_red_transport_def] ext_at by blast

lemma ri_owner_provider_no_extract:
  "\<not> ri_owner_extract G T n K (ri_provider_list e u rs) A"
proof (induction rs arbitrary: A)
  case Nil
  show ?case unfolding ri_provider_list.simps by (rule ri_owner_extract_zero_impossible)
next
  case (Cons r rs)
  show ?case
  proof
    assume at: "ri_owner_extract G T n K (ri_provider_list e u (r # rs)) A"
    from ri_owner_extract_par_inv[OF at[unfolded ri_provider_list.simps]] Cons.IH
    show False using ri_owner_extract_vout_impossible by blast
  qed
qed

lemma ri_owner_prim_no_extract:
  assumes prim_at: "ri_prim k G T P Q"
  shows "\<not> ri_owner_extract G T n K P A"
  using prim_at
proof (induction rule: ri_prim.induct)
  case NCom
  show ?case by (metis ri_owner_extract_par_inv ri_owner_extract_nout_impossible ri_owner_extract_nin_impossible)
next
  case Spawn
  show ?case by (rule ri_owner_extract_rep_impossible)
next
  case NGTrue
  show ?case by (rule ri_owner_extract_ng_impossible)
next
  case NGFalse
  show ?case by (rule ri_owner_extract_ng_impossible)
next
  case VGTrue
  show ?case by (rule ri_owner_extract_vg_impossible)
next
  case VGFalse
  show ?case by (rule ri_owner_extract_vg_impossible)
next
  case VSync
  show ?case by (metis ri_owner_extract_par_inv ri_owner_provider_no_extract ri_owner_extract_vin_impossible)
qed

lemma ri_owner_red_weaken_one:
  assumes step: "ri_red k G T P Q" and nf: "n \<notin> dom G"
  shows "ri_red k (G(n := Some K)) T P Q"
proof -
  note fin_at = ri_proc_wf_finite[OF ri_red_source[OF step]]
  show ?thesis by (rule ri_red_weaken, fact step, rule ri_ctx_update_finite,
      fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend,
      fact nf, simp add: ri_ctx_extends_def)
qed

lemma ri_owner_red_vacuous:
  assumes step: "ri_red k G T P Q" and ext_at: "ri_owner_extract G T n K P A"
    and unused_at: "n \<notin> ri_proc_names A"
  shows "ri_red k (G(n := Some K)) T A Q" and "ri_sc G T Q (RIPNew n K Q)"
proof -
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  have small: "ri_sc G T P A" by (rule ri_owner_extract_vacuous(2), fact ext_at, fact unused_at)
  have edge: "ri_red k G T A Q"
    by (rule ri_red.RedCong, rule ri_sc.SCSym, fact small, fact step, rule ri_sc.SCRef, rule ri_red_subject, fact step)
  show "ri_red k (G(n := Some K)) T A Q" by (rule ri_owner_red_weaken_one, fact edge, fact nf)
  show "ri_sc G T Q (RIPNew n K Q)"
    by (rule ri_sc.SCSym, rule ri_sc_vacuous_new, rule ri_red_subject, fact step, fact nf)
qed

lemma ri_owner_red_hoist_right:
  assumes nf: "n \<notin> dom G" and bw: "ri_proc_wf (G(n := Some K)) T B"
    and pw: "ri_proc_wf G T P"
  shows "ri_sc G T (RIPPar P (RIPNew n K B)) (RIPNew n K (RIPPar P B))"
proof -
  have unused_at: "n \<notin> ri_proc_names P" using ri_proc_wf_names[OF pw] nf by blast
  show ?thesis by (rule ri_sc.SCSym, rule ri_sc_extrusion, fact nf, fact unused_at,
      rule ri_owner_weaken_one, fact pw, fact nf, fact bw)
qed

lemma ri_owner_red_par_left:
  assumes step: "ri_red k G T P Q" and tr: "ri_owner_red_transport k G T P Q"
    and rw: "ri_proc_wf G T R"
  shows "ri_owner_red_transport k G T (RIPPar P R) (RIPPar Q R)"
proof (rule ri_owner_red_transportI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar P R) A"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  from ri_owner_extract_par_inv[OF ext_at] show "\<exists>B. ri_red k (G(n := Some K)) T A B \<and> ri_sc G T (RIPPar Q R) (RIPNew n K B)"
  proof (rule disjE)
    assume ex_at: "\<exists>D. A = RIPPar D R \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "A = RIPPar D R" and de: "ri_owner_extract G T n K P D" by (elim exE conjE)
    from ri_owner_red_transport_at[OF tr de] obtain E where edge: "ri_red k (G(n := Some K)) T D E"
      and post_at: "ri_sc G T Q (RIPNew n K E)" by (elim exE conjE)
    have child: "ri_red k (G(n := Some K)) T A (RIPPar E R)" unfolding eq_at
      by (rule ri_red.ActLeft, fact edge, rule ri_owner_weaken_one, fact rw, fact nf)
    have first_at: "ri_sc G T (RIPPar Q R) (RIPPar (RIPNew n K E) R)"
      by (rule ri_sc_par_left, fact post_at, fact rw)
    have last_at: "ri_sc G T (RIPPar (RIPNew n K E) R) (RIPNew n K (RIPPar E R))"
      by (rule ri_owner_hoist_left, fact nf, rule ri_red_subject, fact edge, fact rw)
    show ?thesis by (rule exI[where x="RIPPar E R"], rule conjI, fact child, rule ri_sc.SCTrans, fact first_at, fact last_at)
  next
    assume ex_at: "\<exists>D. A = RIPPar P D \<and> ri_owner_extract G T n K R D"
    from ex_at obtain D where eq_at: "A = RIPPar P D" and de: "ri_owner_extract G T n K R D" by (elim exE conjE)
    have child: "ri_red k (G(n := Some K)) T A (RIPPar Q D)" unfolding eq_at
      by (rule ri_red.ActLeft, rule ri_owner_red_weaken_one, fact step, fact nf, rule ri_owner_extract_target, fact de)
    have out_at: "ri_owner_extract G T n K (RIPPar Q R) (RIPPar Q D)"
      by (rule ri_owner_extract.OERight, rule ri_red_subject, fact step, fact de)
    show ?thesis by (rule exI[where x="RIPPar Q D"], rule conjI, fact child, rule ri_owner_extract_reclose, fact out_at)
  qed
qed

lemma ri_owner_red_par_right:
  assumes step: "ri_red k G T P Q" and tr: "ri_owner_red_transport k G T P Q"
    and rw: "ri_proc_wf G T R"
  shows "ri_owner_red_transport k G T (RIPPar R P) (RIPPar R Q)"
proof (rule ri_owner_red_transportI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar R P) A"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  from ri_owner_extract_par_inv[OF ext_at] show "\<exists>B. ri_red k (G(n := Some K)) T A B \<and> ri_sc G T (RIPPar R Q) (RIPNew n K B)"
  proof (rule disjE)
    assume ex_at: "\<exists>D. A = RIPPar D P \<and> ri_owner_extract G T n K R D"
    from ex_at obtain D where eq_at: "A = RIPPar D P" and de: "ri_owner_extract G T n K R D" by (elim exE conjE)
    have child: "ri_red k (G(n := Some K)) T A (RIPPar D Q)" unfolding eq_at
      by (rule ri_red.ActRight, rule ri_owner_extract_target, fact de, rule ri_owner_red_weaken_one, fact step, fact nf)
    have out_at: "ri_owner_extract G T n K (RIPPar R Q) (RIPPar D Q)"
      by (rule ri_owner_extract.OELeft, fact de, rule ri_red_subject, fact step)
    show ?thesis by (rule exI[where x="RIPPar D Q"], rule conjI, fact child, rule ri_owner_extract_reclose, fact out_at)
  next
    assume ex_at: "\<exists>D. A = RIPPar R D \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "A = RIPPar R D" and de: "ri_owner_extract G T n K P D" by (elim exE conjE)
    from ri_owner_red_transport_at[OF tr de] obtain E where edge: "ri_red k (G(n := Some K)) T D E"
      and post_at: "ri_sc G T Q (RIPNew n K E)" by (elim exE conjE)
    have child: "ri_red k (G(n := Some K)) T A (RIPPar R E)" unfolding eq_at
      by (rule ri_red.ActRight, rule ri_owner_weaken_one, fact rw, fact nf, fact edge)
    have first_at: "ri_sc G T (RIPPar R Q) (RIPPar R (RIPNew n K E))"
      by (rule ri_sc_par_right, fact rw, fact post_at)
    have last_at: "ri_sc G T (RIPPar R (RIPNew n K E)) (RIPNew n K (RIPPar R E))"
      by (rule ri_owner_red_hoist_right, fact nf, rule ri_red_subject, fact edge, fact rw)
    show ?thesis by (rule exI[where x="RIPPar R E"], rule conjI, fact child, rule ri_sc.SCTrans, fact first_at, fact last_at)
  qed
qed


section \<open>Owner Reduction Restriction\<close>

(* Source theory: RI_Owner_Reduction_Restriction (v1.1.0). Original body follows. *)

lemma ri_owner_red_finite_avoidance:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>NWSS Seal Tau Field\<close>

(* Source theory: RI_NWSS_Seal_Tau_Field (v1.1.0). Original body follows. *)

text \<open>Semantic endpoint reflection for an arbitrary outer tau.
The original outer class is fixed by the exact post-SC certificate.\<close>
lemma ri_seal_tau_inversion:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U" and st: "ri_sem_tau k G H T U M"
  shows "\<exists>A. ri_sem_tau k G (H(h := Some K)) T X A \<and> ri_handle_seal G H T h K A M"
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
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have ex_at: "\<exists>Q. ri_red k ?E T (RIPNew (c h) K P) Q \<and> M = ri_config_class G H T c Q"
    by (rule ri_sem_tau_rep[THEN iffD1], fact small_at, fact st[unfolded uu])
  from ex_at obtain Q where raw_at: "ri_red k ?E T (RIPNew (c h) K P) Q"
    and mm: "M = ri_config_class G H T c Q" by (elim exE conjE)
  from ri_seal_raw_tau_inversion[OF nf raw_at] obtain S where
    child: "ri_red k (?E(c h := Some K)) T P S"
    and post_at: "ri_sc ?E T Q (RIPNew (c h) K S)" by (elim exE conjE)
  have child_at: "ri_red k ?J T P S" unfolding env_eq by (fact child)
  let ?A = "ri_config_class G (H(h := Some K)) T c S"
  have step_at: "ri_sem_tau k G (H(h := Some K)) T X ?A" unfolding xx
    by (rule ri_sem_tau_rep[THEN iffD2], fact cp, rule exI[where x=S], rule conjI, fact child_at, rule refl)
  have cs: "ri_config_rep G (H(h := Some K)) T c S" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp,
        rule ri_red_subject, fact child_at)
  have cq: "ri_config_rep G H T c Q" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact small_at, rule conjI, rule ri_config_rep_chart, fact small_at,
        rule ri_red_subject, fact raw_at)
  have orb: "ri_config_orbit G H T c Q c (RIPNew (c h) K S)" by (rule ri_config_orbit_sc, fact cq, fact post_at)
  have eq_at: "ri_config_class G H T c Q = ri_config_class G H T c (RIPNew (c h) K S)"
    by (rule ri_config_class_eq[THEN iffD2], fact cq, rule ri_config_orbit_rep(2), fact orb, fact orb)
  have seal_at: "ri_handle_seal G H T h K ?A M" unfolding mm eq_at by (rule ri_handle_sealI, fact hf, fact cs)
  show ?thesis by (rule exI[where x="?A"], rule conjI, fact step_at, fact seal_at)
qed

lemma ri_nwss_seal_tau_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_tau_at k (ri_nwss_seal_image R) G H T U V"
  unfolding ri_nwss_tau_at_def
proof (intro allI impI)
  fix M assume st: "ri_sem_tau k G H T U M"
  from ri_seal_tau_inversion[OF sx st] obtain A where
    child: "ri_sem_tau k G (H(h := Some K)) T X A"
    and sa: "ri_handle_seal G H T h K A M" by (elim exE conjE)
  from ri_nwss_tau_match[OF family_at rel_at child] obtain B where
    run_at: "ri_sem_tau_star k G (H(h := Some K)) T Y B"
    and rel_new: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  from ri_seal_tau_star_forward[OF sy run_at] obtain N where
    run_new: "ri_sem_tau_star k G H T V N" and sb: "ri_handle_seal G H T h K B N" by (elim exE conjE)
  have pair_new: "ri_nwss_seal_image R G H T M N" by (rule ri_nwss_seal_imageI, fact rel_new, fact sa, fact sb)
  show "\<exists>B. ri_sem_tau_star k G H T V B \<and> ri_nwss_seal_image R G H T M B"
    by (rule exI[where x=N], rule conjI, fact run_new, fact pair_new)
qed

lemma ri_nwss_seal_image_tau:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_tau_at k (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_tau_at k R G H T U V" by (rule ri_nwss_obligations_parts(1), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_tau_mono[where R=R])
      fix J L T' A B assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_tau_at k R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_tau_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_four_fields:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_tau_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
  by (rule conjI, rule ri_nwss_seal_image_tau, fact family_at, fact pair_at,
      rule ri_nwss_seal_image_three_fields, fact family_at, fact pair_at)

end
