theory RI_NWSS_Seal_BOut_Field
  imports RI_Owner_SC_Transport
begin

section \<open>Seal Bound Output Inversion\<close>

(* Source theory: RI_Seal_Bound_Output_Inversion (v1.1.0). Original body follows. *)

text \<open>Recover a retained restriction from an exposed name output.
  If it is live, the original SC transports its extraction to the
  literal residual Q, not to the output prefix. If it is vacuous,
  actual SC removal and weakening suffice. Both cases preserve the
  same output label and give a lower SC to the literal residual.\<close>
lemma ri_owner_retained_output_factor:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cf: "c \<notin> dom G" and sc_at: "ri_sc G T (RIPNew c K B) (RIPPar (RIPNOut a m) Q)"
  shows "\<exists>S. ri_sc (G(c := Some K)) T B (RIPPar (RIPNOut a m) S) \<and>
    ri_sc G T Q (RIPNew c K S)"
proof -
  have bw: "ri_proc_wf (G(c := Some K)) T B"
    by (rule ri_boundary_wf_new_body, rule ri_sc_source, fact sc_at, fact cf)
  have parw: "ri_proc_wf G T (RIPPar (RIPNOut a m) Q)" by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF parw]
  note fin_at = ri_proc_wf_finite[OF parw]
  show ?thesis
  proof (cases "c \<in> ri_proc_names B")
    case True
    have open_at: "ri_owner_extract G T c K (RIPNew c K B) B" by (rule ri_owner_extract.OEHere, fact cf, fact bw)
    from ri_owner_extract_sc_transport[OF sc_at open_at True] obtain D where
      ed: "ri_owner_extract G T c K (RIPPar (RIPNOut a m) Q) D"
      and bd: "ri_sc (G(c := Some K)) T B D" by (elim exE conjE)
    from ri_owner_extract_par_inv[OF ed] show ?thesis
    proof (rule disjE)
      assume bad_at: "\<exists>S. D = RIPPar S Q \<and> ri_owner_extract G T c K (RIPNOut a m) S"
      from bad_at obtain S where bad: "ri_owner_extract G T c K (RIPNOut a m) S" by (elim exE conjE)
      from ri_owner_extract_nout_impossible bad show ?thesis by (rule notE)
    next
      assume right_at: "\<exists>S. D = RIPPar (RIPNOut a m) S \<and> ri_owner_extract G T c K Q S"
      from right_at obtain S where eq_at: "D = RIPPar (RIPNOut a m) S"
        and ext_s: "ri_owner_extract G T c K Q S" by (elim exE conjE)
      have post_at: "ri_sc G T Q (RIPNew c K S)" by (rule ri_owner_extract_reclose, fact ext_s)
      show ?thesis by (rule exI[where x=S], rule conjI, fact bd[unfolded eq_at], fact post_at)
    qed
  next
    case False
    have small: "ri_proc_wf G T B" by (rule ri_proc_wf_drop_name, fact bw, fact cf, fact False)
    have vac_at: "ri_sc G T (RIPNew c K B) B" by (rule ri_sc_vacuous_new, fact small, fact cf)
    have lower: "ri_sc G T B (RIPPar (RIPNOut a m) Q)"
      by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact vac_at, fact sc_at)
    have big_at: "ri_sc (G(c := Some K)) T B (RIPPar (RIPNOut a m) Q)"
      by (rule ri_sc_weaken, fact lower, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1],
          fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact cf, simp add: ri_ctx_extends_def)
    have post_at: "ri_sc G T Q (RIPNew c K Q)"
      by (rule ri_sc.SCSym, rule ri_sc_vacuous_new, fact parts_at[THEN conjunct2], fact cf)
    show ?thesis by (rule exI[where x=Q], rule conjI, fact big_at, fact post_at)
  qed
qed

text \<open>Existential outer-to-child inversion for arbitrary BOut
  derivations, including Cong. The actual outer label and target are
  fixed. This proves an own/foreign endpoint disjunction, not equality
  of a physical owner ID attached to a particular derivation record.
  The distinct retained coordinate is discharged by the next theorem.\<close>
lemma ri_seal_raw_bout_inversion_distinct:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cf: "c \<notin> dom G" and cm: "c \<noteq> m"
    and outer_at: "ri_lts k G T (RIPNew c K P) (RIABOut a m L) Q"
  shows "(K = L \<and> ri_lts k (G(c := Some K)) T P (RIANOut a c)
          ((- (atom c \<rightleftharpoons> atom m)) \<bullet> Q)) \<or>
    (\<exists>S. ri_lts k (G(c := Some K)) T P (RIABOut a m L) S \<and>
      ri_sc (G(m := Some L)) T Q (RIPNew c K S))"
proof -
  note lab_at = ri_lts_label[OF outer_at, unfolded ri_action_wf.simps]
  have mf: "m \<notin> dom G" by (fact lab_at[THEN conjunct2])
  have chan_at: "G a = Some RINameKind" by (fact lab_at[THEN conjunct1])
  have ca: "c \<noteq> a" and ma: "m \<noteq> a" using cf mf chan_at by (auto intro: domI)+
  have mn: "m \<noteq> c" using cm by simp
  have cf_big: "c \<notin> dom (G(m := Some L))" using cf cm unfolding ri_scope_dom_update by auto
  have mf_big: "m \<notin> dom (G(c := Some K))" using mf cm unfolding ri_scope_dom_update by auto
  have env_comm: "(G(m := Some L))(c := Some K) = (G(c := Some K))(m := Some L)"
    by (rule ri_sc_update_comm, fact mn)
  have exposure: "ri_sc G T (RIPNew c K P) (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    by (rule ri_lts_bout_exposure, fact outer_at)
  note fin_at = ri_sc_finite[OF exposure]
  have exp_w: "ri_proc_wf (G(m := Some L)) T (RIPPar (RIPNOut a m) Q)"
    by (rule ri_boundary_wf_new_body, rule ri_sc_target, fact exposure, fact mf)
  have exp_ext: "ri_owner_extract G T m L (RIPNew m L (RIPPar (RIPNOut a m) Q)) (RIPPar (RIPNOut a m) Q)"
    by (rule ri_owner_extract.OEHere, fact mf, fact exp_w)
  have exp_live: "m \<in> ri_proc_names (RIPPar (RIPNOut a m) Q)" unfolding ri_names_par ri_names_nout by simp
  have rev_sc: "ri_sc G T (RIPNew m L (RIPPar (RIPNOut a m) Q)) (RIPNew c K P)"
    by (rule ri_sc.SCSym, fact exposure)
  from ri_owner_extract_sc_transport[OF rev_sc exp_ext exp_live] obtain A where
    ext_a: "ri_owner_extract G T m L (RIPNew c K P) A"
    and lower: "ri_sc (G(m := Some L)) T (RIPPar (RIPNOut a m) Q) A" by (elim exE conjE)
  from ri_owner_extract_new_inv[OF ext_a cf cm] show ?thesis
  proof (rule disjE)
    let ?p = "(atom c \<rightleftharpoons> atom m)"
    assume here_at: "L = K \<and> A = ?p \<bullet> P"
    note kind_at = here_at[THEN conjunct1]
    note eq_at = here_at[THEN conjunct2]
    have child_m: "ri_lts k (G(m := Some L)) T A (RIANOut a m) Q"
      by (rule ri_nout_exposure_lts, rule ri_sc.SCSym, fact lower)
    note fixed_at = ri_name_swap_outer[OF fin_at[THEN conjunct1] fin_at[THEN conjunct2] cf mf]
    have pc: "?p \<bullet> c = m" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    have aa: "atom c \<noteq> atom a" using ca by simp
    have ba: "atom m \<noteq> atom a" using ma by simp
    have pa: "?p \<bullet> a = a" by (rule ri_swap_fix_atom, fact aa, fact ba)
    have inv_c_mid: "(- ?p) \<bullet> (?p \<bullet> c) = c" by (rule permute_minus_cancel)
    have inv_c: "(- ?p) \<bullet> m = c" by (fact inv_c_mid[unfolded pc])
    have inv_a_mid: "(- ?p) \<bullet> (?p \<bullet> a) = a" by (rule permute_minus_cancel)
    have inv_a: "(- ?p) \<bullet> a = a" by (fact inv_a_mid[unfolded pa])
    have inv_g_mid: "(- ?p) \<bullet> (?p \<bullet> G) = G" by (rule permute_minus_cancel)
    have inv_g: "(- ?p) \<bullet> G = G" by (fact inv_g_mid[unfolded fixed_at(1)])
    have inv_t_mid: "(- ?p) \<bullet> (?p \<bullet> T) = T" by (rule permute_minus_cancel)
    have inv_t: "(- ?p) \<bullet> T = T" by (fact inv_t_mid[unfolded fixed_at(2)])
    have env_at: "(- ?p) \<bullet> (G(m := Some L)) = G(c := Some L)"
      by (simp only: ri_ctx_update_perm inv_g inv_c)
    have moved: "ri_lts k ((- ?p) \<bullet> (G(m := Some L))) ((- ?p) \<bullet> T) ((- ?p) \<bullet> A)
      (ri_action_move (- ?p) (RIANOut a m)) ((- ?p) \<bullet> Q)"
      by (rule ri_lts_move_forward, fact child_m)
    have moved_mid: "ri_lts k (G(c := Some L)) T ((- ?p) \<bullet> (?p \<bullet> P))
      (RIANOut a c) ((- ?p) \<bullet> Q)"
      by (fact moved[unfolded env_at inv_t eq_at ri_action_move.simps inv_a inv_c])
    have child_at: "ri_lts k (G(c := Some K)) T P (RIANOut a c) ((- ?p) \<bullet> Q)"
      by (fact moved_mid[unfolded permute_minus_cancel kind_at])
    have kind_out: "K = L" by (fact kind_at[symmetric])
    show ?thesis by (rule disjI1, rule conjI, fact kind_out, fact child_at)
  next
    assume foreign_at: "\<exists>B. A = RIPNew c K B \<and> ri_owner_extract (G(c := Some K)) T m L P B"
    from foreign_at obtain B where eq_at: "A = RIPNew c K B"
      and ext_b: "ri_owner_extract (G(c := Some K)) T m L P B" by (elim exE conjE)
    have retained_sc: "ri_sc (G(m := Some L)) T (RIPNew c K B) (RIPPar (RIPNOut a m) Q)"
      by (rule ri_sc.SCSym, fact lower[unfolded eq_at])
    from ri_owner_retained_output_factor[OF cf_big retained_sc] obtain S where
      mid_at: "ri_sc ((G(m := Some L))(c := Some K)) T B (RIPPar (RIPNOut a m) S)"
      and post_at: "ri_sc (G(m := Some L)) T Q (RIPNew c K S)" by (elim exE conjE)
    have first_at: "ri_sc (G(c := Some K)) T P (RIPNew m L B)"
      by (rule ri_owner_extract_reclose, fact ext_b)
    have next_at: "ri_sc (G(c := Some K)) T (RIPNew m L B) (RIPNew m L (RIPPar (RIPNOut a m) S))"
      by (rule ri_sc.SCNew, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact mf_big, fact mid_at[unfolded env_comm])
    have sc_at: "ri_sc (G(c := Some K)) T P (RIPNew m L (RIPPar (RIPNOut a m) S))"
      by (rule ri_sc.SCTrans, fact first_at, fact next_at)
    have chan_big: "(G(c := Some K)) a = Some RINameKind" using ca chan_at by simp
    have lab_big: "ri_action_wf (G(c := Some K)) T (RIABOut a m L)"
      unfolding ri_action_wf.simps by (rule conjI, fact chan_big, fact mf_big)
    have child_at: "ri_lts k (G(c := Some K)) T P (RIABOut a m L) S"
      by (rule ri_bout_exposure_lts, fact sc_at, fact lab_big)
    show ?thesis by (rule disjI2, rule exI[where x=S], rule conjI, fact child_at, fact post_at)
  qed
qed

lemma ri_seal_raw_bout_inversion:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and outer_at: "ri_lts k G T (RIPNew n K P) (RIABOut a m L) Q"
  shows "\<exists>c P'. c \<notin> dom G \<and> c \<noteq> m \<and>
    P' = (atom n \<rightleftharpoons> atom c) \<bullet> P \<and> RIPNew n K P = RIPNew c K P' \<and>
    ((K = L \<and> ri_lts k (G(c := Some K)) T P' (RIANOut a c) ((- (atom c \<rightleftharpoons> atom m)) \<bullet> Q)) \<or>
      (\<exists>S. ri_lts k (G(c := Some K)) T P' (RIABOut a m L) S \<and>
        ri_sc (G(m := Some L)) T Q (RIPNew c K S)))"
proof -
  have src_at: "ri_proc_wf G T (RIPNew n K P)" by (rule ri_lts_source, fact outer_at)
  have body_at: "ri_proc_wf (G(n := Some K)) T P" by (rule ri_boundary_wf_new_body, fact src_at, fact nf)
  note fin_at = ri_proc_wf_finite[OF src_at]
  have finite_at: "finite (atom ` insert m (dom G))" using fin_at[THEN conjunct1] by simp
  obtain c :: ri_name where outside_at: "atom c \<notin> atom ` insert m (dom G)" by (rule obtain_at_base[OF finite_at])
  have cf: "c \<notin> dom G" and cm: "c \<noteq> m" using outside_at by auto+
  let ?P = "(atom n \<rightleftharpoons> atom c) \<bullet> P"
  have eq_at: "RIPNew n K P = RIPNew c K ?P" by (rule ri_new_typed_alpha, fact body_at, fact cf)
  have edge_at: "ri_lts k G T (RIPNew c K ?P) (RIABOut a m L) Q" by (fact outer_at[unfolded eq_at])
  have cases_at: "(K = L \<and> ri_lts k (G(c := Some K)) T ?P (RIANOut a c) ((- (atom c \<rightleftharpoons> atom m)) \<bullet> Q)) \<or>
    (\<exists>S. ri_lts k (G(c := Some K)) T ?P (RIABOut a m L) S \<and> ri_sc (G(m := Some L)) T Q (RIPNew c K S))"
    by (rule ri_seal_raw_bout_inversion_distinct, fact cf, fact cm, fact edge_at)
  show ?thesis by (rule exI[where x=c], rule exI[where x="?P"], rule conjI, fact cf,
      rule conjI, fact cm, rule conjI, rule refl, rule conjI, fact eq_at, fact cases_at)
qed


section \<open>Seal BOut Opening Refresh\<close>

(* Source theory: RI_Seal_BOut_Opening_Refresh (v1.1.0). Original body follows. *)

text \<open>Refresh only the concrete object of an actual bound output.
The source chart and source process stay fixed, and the opened target
class stays fixed. This lets the raw seal inversion use a distinct
retained coordinate without any extra semantic freshness premise.\<close>
lemma ri_seal_bout_swap_refresh:
  assumes nf: "n \<notin> dom (ri_chart_env G H c)"
    and mf: "m \<notin> dom (ri_chart_env G H c)"
  shows "ri_chart_refresh G H T c c (atom n \<rightleftharpoons> atom m)"
proof (rule ri_chart_refresh_from_refs)
  show "ri_name_only_perm (atom n \<rightleftharpoons> atom m)" by (rule ri_name_only_swap)
next
  fix u assume u: "u \<in> ri_refs G H"
  have im: "ri_realize_ref c u \<in> ri_realize_ref c ` ri_refs G H" by (rule imageI, fact u)
  have hit: "ri_realize_ref c u \<in> dom (ri_chart_env G H c)" by (fact im[unfolded ri_chart_ref_image])
  have na: "atom n \<noteq> atom (ri_realize_ref c u)" using nf hit by auto
  have ma: "atom m \<noteq> atom (ri_realize_ref c u)" using mf hit by auto
  show "(atom n \<rightleftharpoons> atom m) \<bullet> ri_realize_ref c u = ri_realize_ref c u"
    by (rule ri_swap_fix_atom, fact na, fact ma)
qed

lemma ri_seal_bout_opening_refresh:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H"
    and bf: "b \<notin> dom H" and df: "d \<notin> dom (ri_chart_env G H c)"
    and edge_at: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m L) Q"
  shows "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) d L) ((atom m \<rightleftharpoons> atom d) \<bullet> Q)"
    and "ri_config_class G (H(b := Some L)) T (c(b := m)) Q =
      ri_config_class G (H(b := Some L)) T (c(b := d)) ((atom m \<rightleftharpoons> atom d) \<bullet> Q)"
proof -
  let ?p = "(atom m \<rightleftharpoons> atom d)"
  have label_at: "ri_action_wf (ri_chart_env G H c) T (RIABOut (ri_realize_ref c u) m L)"
    by (rule ri_lts_label, fact edge_at)
  have mf: "m \<notin> dom (ri_chart_env G H c)" by (fact label_at[unfolded ri_action_wf.simps, THEN conjunct2])
  have r: "ri_chart_refresh G H T c c ?p" by (rule ri_seal_bout_swap_refresh, fact mf, fact df)
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have fixed_at: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact cp, fact mf, fact df)
  have pm: "?p \<bullet> m = d" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have moved: "ri_lts k (ri_chart_env G H c) T (?p \<bullet> P) (RIABOut (ri_realize_ref c u) (?p \<bullet> m) L) (?p \<bullet> Q)"
    by (rule ri_bout_step_refresh, fact r, fact chart_at, fact chart_at, fact ref_at, fact edge_at)
  show new_edge: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) d L) (?p \<bullet> Q)"
    by (fact moved[unfolded fixed_at pm])
  have cq: "ri_config_rep G (H(b := Some L)) T (c(b := m)) Q" by (rule ri_bout_endpoint, fact cp, fact bf, fact edge_at)
  have dq: "ri_config_rep G (H(b := Some L)) T (c(b := d)) (?p \<bullet> Q)" by (rule ri_bout_endpoint, fact cp, fact bf, fact new_edge)
  have r_mid: "ri_chart_refresh G (H(b := Some L)) T (c(b := m)) (c(b := ?p \<bullet> m)) ?p"
    by (rule ri_chart_refresh_handle_single, fact r)
  have r_new: "ri_chart_refresh G (H(b := Some L)) T (c(b := m)) (c(b := d)) ?p" by (fact r_mid[unfolded pm])
  have orb: "ri_config_orbit G (H(b := Some L)) T (c(b := m)) Q (c(b := d)) (?p \<bullet> Q)"
    by (rule ri_config_refresh_rep, fact cq, rule ri_config_rep_chart, fact dq, fact r_new)
  show "ri_config_class G (H(b := Some L)) T (c(b := m)) Q = ri_config_class G (H(b := Some L)) T (c(b := d)) (?p \<bullet> Q)"
    by (rule ri_config_class_eq[THEN iffD2], fact cq, fact dq, fact orb)
qed

lemma ri_seal_bout_class_fresh_raw:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H"
    and bf: "b \<notin> dom H" and fin_at: "finite F"
    and st: "ri_bout_class_step k G H T (ri_config_class G H T c P) u L b A"
  shows "\<exists>m Q. m \<notin> F \<and> ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m L) Q \<and>
      A = ri_config_class G (H(b := Some L)) T (c(b := m)) Q"
proof -
  have ex_at: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m L) Q \<and>
    A = ri_config_class G (H(b := Some L)) T (c(b := m)) Q"
    by (rule ri_bout_class_step_rep[THEN iffD1], fact cp, fact ref_at, fact bf, fact st)
  from ex_at obtain m Q where raw_at: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m L) Q"
    and aa: "A = ri_config_class G (H(b := Some L)) T (c(b := m)) Q" by (elim exE conjE)
  have finite_env: "finite (dom (ri_chart_env G H c))" by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_config_rep_proc, fact cp)
  have fin: "finite (atom ` (F \<union> dom (ri_chart_env G H c)))" using fin_at finite_env by simp
  obtain d :: ri_name where d_at: "atom d \<notin> atom ` (F \<union> dom (ri_chart_env G H c))" by (rule obtain_at_base[OF fin])
  have df: "d \<notin> dom (ri_chart_env G H c)" and avoid: "d \<notin> F" using d_at by auto+
  let ?Q = "(atom m \<rightleftharpoons> atom d) \<bullet> Q"
  have edge_new: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) d L) ?Q"
    by (rule ri_seal_bout_opening_refresh(1)[where b=b], fact cp, fact ref_at, fact bf, fact df, fact raw_at)
  have eq_at: "ri_config_class G (H(b := Some L)) T (c(b := m)) Q = ri_config_class G (H(b := Some L)) T (c(b := d)) ?Q"
    by (rule ri_seal_bout_opening_refresh(2), fact cp, fact ref_at, fact bf, fact df, fact raw_at)
  have aa_new: "A = ri_config_class G (H(b := Some L)) T (c(b := d)) ?Q" by (rule trans, fact aa, fact eq_at)
  show ?thesis by (rule exI[where x=d], rule exI[where x="?Q"], rule conjI, fact avoid, rule conjI, fact edge_new, fact aa_new)
qed


section \<open>Seal Semantic BOut Inversion\<close>

(* Source theory: RI_Seal_Semantic_BOut_Inversion (v1.1.0). Original body follows. *)

text \<open>Endpoint inversion at a common opening fresh also in the
inner world. The outer transition and its opened target are given,
not chosen by the inversion. The underlying existential decomposition
is sufficient for the NWSS field; no derivation-ID claim is made.\<close>
lemma ri_seal_bout_class_inversion:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U"
    and bf: "b \<notin> dom (H(h := Some K))"
    and st: "ri_bout_class_step k G H T U u L b M"
  shows "(K = L \<and> (\<exists>A. ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A \<and>
      ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) A M)) \<or>
    (\<exists>A. ri_bout_class_step k G (H(h := Some K)) T X u L b A \<and>
      ri_handle_seal G (H(b := Some L)) T h K A M)"
proof -
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  let ?l = "RISNNOut u (RIHandle h)"
  have bf0: "b \<notin> dom H" and bh: "b \<noteq> h" using bf unfolding ri_scope_dom_update by auto+
  have hf2: "h \<notin> dom (H(b := Some L))" using hf bh unfolding ri_scope_dom_update by auto
  have comm_at: "(H(b := Some L))(h := Some K) = (H(h := Some K))(b := Some L)"
    by (rule ri_prom_distinct_updates, fact bh)
  have ref_at: "u \<in> ri_refs G H" by (fact st[unfolded ri_bout_class_step_def, THEN conjunct1])
  have ref_big: "u \<in> ri_refs G (H(h := Some K))" using ref_at unfolding ri_refs_def ri_scope_dom_update by auto
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have ok_at: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have small_ok: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, fact ok_at)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact ok_at, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact ok_at, fact hf)
  have ex_at: "\<exists>m Q. m \<notin> {c h} \<and> ri_lts k ?E T (RIPNew (c h) K P) (RIABOut (ri_realize_ref c u) m L) Q \<and>
      M = ri_config_class G (H(b := Some L)) T (c(b := m)) Q"
    by (rule ri_seal_bout_class_fresh_raw, fact small_at, fact ref_at, fact bf0, simp, fact st[unfolded uu])
  from ex_at obtain m Q where avoid: "m \<notin> {c h}"
    and raw_at: "ri_lts k ?E T (RIPNew (c h) K P) (RIABOut (ri_realize_ref c u) m L) Q"
    and mm: "M = ri_config_class G (H(b := Some L)) T (c(b := m)) Q" by (elim exE conjE)
  have nm: "c h \<noteq> m" using avoid by auto
  have cq: "ri_config_rep G (H(b := Some L)) T (c(b := m)) Q" by (rule ri_bout_endpoint, fact small_at, fact bf0, fact raw_at)
  have label_at: "ri_action_wf ?E T (RIABOut (ri_realize_ref c u) m L)" by (rule ri_lts_label, fact raw_at)
  have mf: "m \<notin> dom ?E" by (fact label_at[unfolded ri_action_wf.simps, THEN conjunct2])
  have decomp: "(K = L \<and> ri_lts k (?E(c h := Some K)) T P (RIANOut (ri_realize_ref c u) (c h))
        ((- (atom (c h) \<rightleftharpoons> atom m)) \<bullet> Q)) \<or>
      (\<exists>S. ri_lts k (?E(c h := Some K)) T P (RIABOut (ri_realize_ref c u) m L) S \<and>
        ri_sc (?E(m := Some L)) T Q (RIPNew (c h) K S))"
    by (rule ri_seal_raw_bout_inversion_distinct, fact nf, fact nm, fact raw_at)
  from decomp show ?thesis
  proof (rule disjE)
    let ?p = "(atom (c h) \<rightleftharpoons> atom m)"
    let ?S = "(- ?p) \<bullet> Q"
    assume own_at: "K = L \<and> ri_lts k (?E(c h := Some K)) T P (RIANOut (ri_realize_ref c u) (c h)) ?S"
    have kinds: "K = L" by (fact own_at[THEN conjunct1])
    have child_at: "ri_lts k ?J T P (RIANOut (ri_realize_ref c u) (c h)) ?S" unfolding env_eq by (fact own_at[THEN conjunct2])
    have child: "ri_lts k ?J T P (ri_nb_realize c ?l) ?S" unfolding ri_nb_realize.simps ri_realize_ref.simps by (fact child_at)
    have child_lab: "ri_action_wf ?J T (RIANOut (ri_realize_ref c u) (c h))" by (rule ri_lts_label, fact child_at)
    have chan_at: "?J (ri_realize_ref c u) = Some RINameKind" by (fact child_lab[unfolded ri_action_wf.simps, THEN conjunct1])
    have chart_kind: "?J (ri_realize_ref c u) = ri_ref_kind G (H(h := Some K)) u"
      by (rule ri_chart_ref_at, fact ok_at, fact ref_big)
    have ref_kind: "ri_ref_kind G (H(h := Some K)) u = Some RINameKind" by (fact chan_at[unfolded chart_kind])
    have h_ref: "RIHandle h \<in> ri_refs G (H(h := Some K))" unfolding ri_refs_def ri_scope_dom_update by auto
    have nb_ok: "ri_nb_ok G (H(h := Some K)) T ?l" unfolding ri_nb_ok.simps by (rule conjI, fact ref_kind, fact h_ref)
    let ?A = "ri_config_class G (H(h := Some K)) T c ?S"
    have child_step: "ri_nb_class_step k G (H(h := Some K)) T X ?l ?A" unfolding xx
      by (rule ri_nb_class_step_rep[THEN iffD2], fact cp, fact nb_ok, rule exI[where x="?S"], rule conjI, fact child, simp only: ri_nb_target.simps)
    have cs_mid: "ri_config_rep G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T ?l) c ?S" by (rule ri_nb_endpoint, fact cp, fact nb_ok, fact child)
    have cs: "ri_config_rep G (H(h := Some K)) T c ?S" by (fact cs_mid[unfolded ri_nb_target.simps])
    let ?B = "ri_config_class G (H(b := Some K)) T (c(b := c h)) ?S"
    have move_at: "ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) ?A ?B"
      by (rule ri_seal_handle_recoordinate, fact hf, fact bf0, fact cs)
    have r: "ri_chart_refresh G H T c c ?p" by (rule ri_seal_bout_swap_refresh, fact nf, fact mf)
    have pm: "?p \<bullet> c h = m" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    have rb_mid: "ri_chart_refresh G (H(b := Some L)) T (c(b := c h)) (c(b := ?p \<bullet> c h)) ?p"
      by (rule ri_chart_refresh_handle_single, fact r)
    have rb: "ri_chart_refresh G (H(b := Some L)) T (c(b := c h)) (c(b := m)) ?p" by (fact rb_mid[unfolded pm])
    have ri: "ri_chart_refresh G (H(b := Some L)) T (c(b := m)) (c(b := c h)) (- ?p)" by (rule ri_chart_refresh_inverse, fact rb)
    have new_ok: "ri_chart_ok G (H(b := Some L)) (c(b := c h))" by (rule ri_chart_handle_single, fact small_ok, fact bf0, fact nf)
    have orb: "ri_config_orbit G (H(b := Some L)) T (c(b := m)) Q (c(b := c h)) ?S" by (rule ri_config_refresh_rep, fact cq, fact new_ok, fact ri)
    have eq_at: "ri_config_class G (H(b := Some L)) T (c(b := m)) Q = ri_config_class G (H(b := Some L)) T (c(b := c h)) ?S"
      by (rule ri_config_class_eq[THEN iffD2], fact cq, rule ri_config_orbit_rep(2), fact orb, fact orb)
    have m_eq_mid: "M = ri_config_class G (H(b := Some L)) T (c(b := c h)) ?S"
      by (rule trans, fact mm, fact eq_at)
    have m_eq: "M = ?B" unfolding kinds by (fact m_eq_mid)
    have move_new: "ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) ?A M" unfolding m_eq by (fact move_at)
    show ?thesis by (rule disjI1, rule conjI, fact kinds, rule exI[where x="?A"], rule conjI, fact child_step, fact move_new)
  next
    assume foreign_at: "\<exists>S. ri_lts k (?E(c h := Some K)) T P (RIABOut (ri_realize_ref c u) m L) S \<and>
      ri_sc (?E(m := Some L)) T Q (RIPNew (c h) K S)"
    from foreign_at obtain S where child_raw: "ri_lts k (?E(c h := Some K)) T P (RIABOut (ri_realize_ref c u) m L) S"
      and post_at: "ri_sc (?E(m := Some L)) T Q (RIPNew (c h) K S)" by (elim exE conjE)
    have child: "ri_lts k ?J T P (RIABOut (ri_realize_ref c u) m L) S" unfolding env_eq by (fact child_raw)
    let ?A = "ri_config_class G ((H(h := Some K))(b := Some L)) T (c(b := m)) S"
    have step_at: "ri_bout_class_step k G (H(h := Some K)) T X u L b ?A" unfolding xx
      by (rule ri_bout_class_step_rep[THEN iffD2], fact cp, fact ref_big, fact bf, rule exI[where x=m], rule exI[where x=S], rule conjI, fact child, rule refl)
    have cs: "ri_config_rep G ((H(h := Some K))(b := Some L)) T (c(b := m)) S" by (rule ri_bout_endpoint, fact cp, fact bf, fact child)
    have cs2: "ri_config_rep G ((H(b := Some L))(h := Some K)) T (c(b := m)) S" unfolding comm_at by (fact cs)
    have coord: "(c(b := m)) h = c h" using bh by simp
    let ?B = "ri_config_class G (H(b := Some L)) T (c(b := m)) (RIPNew (c h) K S)"
    have seal_mid: "ri_handle_seal G (H(b := Some L)) T h K
      (ri_config_class G ((H(b := Some L))(h := Some K)) T (c(b := m)) S)
      (ri_config_class G (H(b := Some L)) T (c(b := m)) (RIPNew ((c(b := m)) h) K S))"
      by (rule ri_handle_sealI, fact hf2, fact cs2)
    have seal_at: "ri_handle_seal G (H(b := Some L)) T h K ?A ?B" by (fact seal_mid[unfolded comm_at coord])
    have env_new: "ri_chart_env G (H(b := Some L)) (c(b := m)) = ?E(m := Some L)"
      by (rule ri_chart_handle_single_env, fact small_ok, fact bf0, fact mf)
    have post_new: "ri_sc (ri_chart_env G (H(b := Some L)) (c(b := m))) T Q (RIPNew (c h) K S)" unfolding env_new by (fact post_at)
    have orb: "ri_config_orbit G (H(b := Some L)) T (c(b := m)) Q (c(b := m)) (RIPNew (c h) K S)"
      by (rule ri_config_orbit_sc, fact cq, fact post_new)
    have eq_at: "ri_config_class G (H(b := Some L)) T (c(b := m)) Q = ?B"
      by (rule ri_config_class_eq[THEN iffD2], fact cq, rule ri_config_orbit_rep(2), fact orb, fact orb)
    have m_eq: "M = ?B" by (rule trans, fact mm, fact eq_at)
    have seal_new: "ri_handle_seal G (H(b := Some L)) T h K ?A M" unfolding m_eq by (fact seal_at)
    show ?thesis by (rule disjI2, rule exI[where x="?A"], rule conjI, fact step_at, fact seal_new)
  qed
qed


section \<open>NWSS Seal BOut Field\<close>

(* Source theory: RI_NWSS_Seal_BOut_Field (v1.1.0). Original body follows. *)

lemma ri_seal_image_open_pair_transport:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R"
    and cc: "C \<in> ri_handle_res_carrier G H T L" and dc: "D \<in> ri_handle_res_carrier G H T L"
    and cb: "ri_handle_res_open G H T L C b A" and db: "ri_handle_res_open G H T L D b B"
    and ca: "ri_handle_res_open G H T L C a M" and af: "a \<notin> dom H"
    and rel_at: "ri_nwss_seal_image R G (H(b := Some L)) T A B"
  shows "\<exists>N. ri_handle_res_open G H T L D a N \<and> ri_nwss_seal_image R G (H(a := Some L)) T M N"
proof -
  have bf: "b \<notin> dom H" by (rule ri_handle_res_open_data(1), fact cc, fact cb)
  have bc: "B \<in> ri_config_carrier G (H(b := Some L)) T" by (rule ri_handle_res_open_data(2), fact dc, fact db)
  have cls_c: "C = ri_handle_res_class G H T L b A" by (rule ri_handle_res_open_data(3), fact cc, fact cb)
  have cls_d: "D = ri_handle_res_class G H T L b B" by (rule ri_handle_res_open_data(3), fact dc, fact db)
  have al_a: "ri_handle_res_alpha G H T L b A a M" by (fact ca[unfolded cls_c ri_handle_res_open_rep])
  have ex_at: "\<exists>N. ri_handle_res_alpha G H T L b B a N" by (rule ri_handle_res_alpha_total, fact bf, fact af, fact bc)
  from ex_at obtain N where al_b: "ri_handle_res_alpha G H T L b B a N" by (elim exE)
  have act_a: "ri_world_action G (H(b := Some L)) T G (H(a := Some L)) id (ri_single_move b a) A M"
    by (rule ri_handle_res_alpha_parts(3), fact al_a)
  have act_b: "ri_world_action G (H(b := Some L)) T G (H(a := Some L)) id (ri_single_move b a) B N"
    by (rule ri_handle_res_alpha_parts(3), fact al_b)
  have field_at: "ri_nwss_world_at (ri_nwss_seal_image R) G (H(b := Some L)) T A B"
    by (rule ri_nwss_seal_image_world, fact family_at, fact rel_at)
  have rel_new: "ri_nwss_seal_image R G (H(a := Some L)) T M N" using field_at act_a act_b unfolding ri_nwss_world_at_def by blast
  have op_at: "ri_handle_res_open G H T L D a N" unfolding cls_d ri_handle_res_open_rep by (fact al_b)
  show ?thesis by (rule exI[where x=N], rule conjI, fact op_at, fact rel_new)
qed

text \<open>The selected-owner consumers of RI6c9/10 now receive their
endpoint certificates from arbitrary actual outer BOut transitions.
The auxiliary opening b is fresh in the inner world. The final opening
a is arbitrary in the outer world, including the old handle h.\<close>
lemma ri_nwss_seal_bout_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_bout_at_def, intro allI impI)
  fix u L C a
  assume st: "ri_bout_res_step k G H T U u L C" and af: "a \<notin> dom H"
  have cc: "C \<in> ri_handle_res_carrier G H T L" by (rule ri_bout_res_step_target, fact st)
  have ex_a: "\<exists>!M. ri_handle_res_open G H T L C a M" by (rule ri_handle_res_open_total_unique, fact cc, fact af)
  from ex_a obtain M where ca: "ri_handle_res_open G H T L C a M" by (elim ex1E)
  from sx obtain c P where cp: "ri_config_rep G (H(h := Some K)) T c P" unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  have fh: "finite (dom (H(h := Some K)))" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have fin: "finite (atom ` dom (H(h := Some K)))" using fh by simp
  obtain b :: ri_handle where avoid: "atom b \<notin> atom ` dom (H(h := Some K))" by (rule obtain_at_base[OF fin])
  have bf: "b \<notin> dom (H(h := Some K))" using avoid by auto
  have bf0: "b \<notin> dom H" using bf unfolding ri_scope_dom_update by auto
  have ex_b: "\<exists>!M'. ri_handle_res_open G H T L C b M'" by (rule ri_handle_res_open_total_unique, fact cc, fact bf0)
  from ex_b obtain M' where cb: "ri_handle_res_open G H T L C b M'" by (elim ex1E)
  have opened_step: "ri_bout_class_step k G H T U u L b M'" by (rule ri_bout_res_step_open, fact st, fact cb)
  have ref_at: "u \<in> ri_refs G H" by (fact opened_step[unfolded ri_bout_class_step_def, THEN conjunct1])
  have cases_at: "(K = L \<and> (\<exists>A. ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A \<and>
      ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) A M')) \<or>
    (\<exists>A. ri_bout_class_step k G (H(h := Some K)) T X u L b A \<and>
      ri_handle_seal G (H(b := Some L)) T h K A M')"
    by (rule ri_seal_bout_class_inversion, fact sx, fact bf, fact opened_step)
  from cases_at show "\<exists>D A B. ri_weak_bout_res k G H T V u L D \<and>
      ri_handle_res_open G H T L C a A \<and> ri_handle_res_open G H T L D a B \<and>
      ri_nwss_seal_image R G (H(a := Some L)) T A B"
  proof (rule disjE)
    assume own_at: "K = L \<and> (\<exists>A. ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A \<and>
      ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) A M')"
    have kinds: "K = L" by (fact own_at[THEN conjunct1])
    from own_at[THEN conjunct2] obtain A where edge_at: "ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A"
      and move_at: "ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) A M'" by (elim exE conjE)
    have ex_at: "\<exists>D B. ri_weak_bout_res k G H T V u K D \<and>
      ri_handle_res_open G H T K D b B \<and> R G (H(b := Some K)) T M' B"
      by (rule ri_nwss_seal_own_res_match, fact family_at, fact rel_at, fact sy, fact ref_at, fact bf0, fact edge_at, fact move_at)
    from ex_at[unfolded kinds] obtain D B where weak_at: "ri_weak_bout_res k G H T V u L D"
      and db: "ri_handle_res_open G H T L D b B" and rel_mid: "R G (H(b := Some L)) T M' B" by (elim exE conjE)
    have dc: "D \<in> ri_handle_res_carrier G H T L" by (rule ri_weak_bout_res_target, fact weak_at)
    have rel_img: "ri_nwss_seal_image R G (H(b := Some L)) T M' B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_mid)
    have ex_n: "\<exists>N. ri_handle_res_open G H T L D a N \<and> ri_nwss_seal_image R G (H(a := Some L)) T M N"
      by (rule ri_seal_image_open_pair_transport, fact family_at, fact cc, fact dc, fact cb, fact db, fact ca, fact af, fact rel_img)
    from ex_n obtain N where da: "ri_handle_res_open G H T L D a N" and rel_new: "ri_nwss_seal_image R G (H(a := Some L)) T M N" by (elim exE conjE)
    show ?thesis by (rule exI[where x=D], rule exI[where x=M], rule exI[where x=N], rule conjI, fact weak_at, rule conjI, fact ca, rule conjI, fact da, fact rel_new)
  next
    assume foreign_at: "\<exists>A. ri_bout_class_step k G (H(h := Some K)) T X u L b A \<and>
      ri_handle_seal G (H(b := Some L)) T h K A M'"
    from foreign_at obtain A where child_at: "ri_bout_class_step k G (H(h := Some K)) T X u L b A"
      and seal_at: "ri_handle_seal G (H(b := Some L)) T h K A M'" by (elim exE conjE)
    have ex_at: "\<exists>D N. ri_weak_bout_res k G H T V u L D \<and>
      ri_handle_res_open G H T L D a N \<and> ri_nwss_seal_image R G (H(a := Some L)) T M N"
      by (rule ri_nwss_seal_foreign_res_match, fact family_at, fact rel_at, fact sy, fact ref_at, fact bf,
          fact child_at, fact seal_at, fact cc, fact cb, fact ca)
    from ex_at obtain D N where weak_at: "ri_weak_bout_res k G H T V u L D"
      and da: "ri_handle_res_open G H T L D a N" and rel_new: "ri_nwss_seal_image R G (H(a := Some L)) T M N" by (elim exE conjE)
    show ?thesis by (rule exI[where x=D], rule exI[where x=M], rule exI[where x=N], rule conjI, fact weak_at, rule conjI, fact ca, rule conjI, fact da, fact rel_new)
  qed
qed

lemma ri_nwss_seal_image_bout:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_bout_at k R G H T U V" by (rule ri_nwss_obligations_parts(5), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_bout_mono[where R=R])
      fix J L T' A B assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_bout_at k R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_bout_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_bout_world:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
  by (rule conjI, rule ri_nwss_seal_image_bout, fact family_at, fact pair_at,
      rule ri_nwss_seal_image_world, fact family_at, fact pair_at)

end
