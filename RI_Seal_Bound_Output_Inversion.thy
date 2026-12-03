theory RI_Seal_Bound_Output_Inversion
  imports RI_Owner_SC_Transport
begin

text \<open>Recover a retained restriction from an exposed name output.
  If it is live, the original SC transports its extraction to the
  literal residual Q, not to the output prefix. If it is vacuous,
  actual SC removal and weakening suffice. Both cases preserve the
  same output label and give a lower SC to the literal residual.\<close>
lemma ri_owner_retained_output_factor:
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
