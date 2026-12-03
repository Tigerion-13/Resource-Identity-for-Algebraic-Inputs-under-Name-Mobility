theory RI_Owner_Reduction_Transport
  imports RI_NWSS_Seal_Out_Field
begin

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

end
