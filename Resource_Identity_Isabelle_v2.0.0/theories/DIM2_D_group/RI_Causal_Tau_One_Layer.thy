theory RI_Causal_Tau_One_Layer
  imports RI_Causal_Complete_Tau
    RI_NWSS_Finite_Unary
begin

section \<open>Causal Local Progress\<close>

(* Source theory: RI_Causal_Local_Progress (v1.1.0). Original body follows. *)

lemma ri_causal_local_tau_match:
  assumes child_obs: "ri_nwss_obligations k R G H T X Y"
    and step_at: "ri_sem_tau k G H T X A"
  shows "\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B"
proof -
  have tau_at: "ri_nwss_tau_at k R G H T X Y"
    by (rule ri_nwss_obligations_parts(1), fact child_obs)
  have all_at: "\<forall>A. ri_sem_tau k G H T X A \<longrightarrow> (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B)"
    by (fact tau_at[unfolded ri_nwss_tau_at_def])
  have impl_at: "ri_sem_tau k G H T X A \<longrightarrow> (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B)"
    by (rule all_at[THEN spec])
  show ?thesis by (rule mp, fact impl_at, fact step_at)
qed

lemma ri_causal_local_out_match:
  assumes child_obs: "ri_nwss_obligations k R G H T X Y"
    and label_at: "ri_sem_output_label l" and step_at: "ri_nb_class_step k G H T X l A"
  shows "\<exists>B. ri_sem_weak_out k G H T Y l B \<and> R G H T A B"
proof -
  have field_at: "ri_nwss_out_at k R G H T X Y" by (rule ri_nwss_obligations_parts(4), fact child_obs)
  show ?thesis using field_at label_at step_at unfolding ri_nwss_out_at_def by blast
qed

lemma ri_causal_local_bout_match:
  assumes child_obs: "ri_nwss_obligations k R G H T X Y"
    and step_at: "ri_bout_res_step k G H T X u K C" and fresh_at: "a \<notin> dom H"
  shows "\<exists>D A B. ri_weak_bout_res k G H T Y u K D \<and> ri_handle_res_open G H T K C a A \<and>
    ri_handle_res_open G H T K D a B \<and> R G (H(a := Some K)) T A B"
proof -
  have field_at: "ri_nwss_bout_at k R G H T X Y" by (rule ri_nwss_obligations_parts(5), fact child_obs)
  show ?thesis using field_at step_at fresh_at unfolding ri_nwss_bout_at_def by blast
qed

definition ri_causal_unary_closed :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> bool" where
  "ri_causal_unary_closed R \<longleftrightarrow>
    (\<forall>G H T n h K X Y U V. R (G(n := Some K)) H T X Y \<longrightarrow>
      ri_promotion G H T n h K X U \<longrightarrow> ri_promotion G H T n h K Y V \<longrightarrow> R G (H(h := Some K)) T U V) \<and>
    (\<forall>G H T h K X Y U V. R G (H(h := Some K)) T X Y \<longrightarrow>
      ri_handle_seal G H T h K X U \<longrightarrow> ri_handle_seal G H T h K Y V \<longrightarrow> R G H T U V)"

lemma ri_causal_target_prom:
  assumes closed: "ri_causal_unary_closed R" and rel: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "R G (H(h := Some K)) T U V"
  using closed rel px py unfolding ri_causal_unary_closed_def by blast

lemma ri_causal_target_seal:
  assumes closed: "ri_causal_unary_closed R" and rel: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "R G H T U V"
  using closed rel sx sy unfolding ri_causal_unary_closed_def by blast

lemma ri_causal_unary_closure_closed:
  "ri_causal_unary_closed (ri_unary_closure R)"
  unfolding ri_causal_unary_closed_def
  by (blast intro: ri_unary_closure_prom ri_unary_closure_seal)


section \<open>Causal Local Promotion\<close>

(* Source theory: RI_Causal_Local_Promotion (v1.1.0). Original body follows. *)

lemma ri_causal_local_prom_tau:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_tau_at k R G (H(h := Some K)) T U V"
proof (unfold ri_nwss_tau_at_def, intro allI impI)
  fix A assume edge_at: "ri_sem_tau k G (H(h := Some K)) T U A"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have ac: "A \<in> ri_config_carrier G (H(h := Some K)) T" using ri_nb_class_carriers(2)[OF edge_at] by (simp only: ri_nb_target.simps)
  obtain A0 where pa: "ri_promotion G H T n h K A0 A" using ri_promotion_surjective[OF nf hf ac] by (elim exE)
  have pa_tgt: "ri_promotion G H (ri_nb_target (G(n := Some K)) H T RISNTau) n h K A0 A" by (simp only: ri_nb_target.simps pa)
  have lab_at: "ri_nb_ok (G(n := Some K)) H T RISNTau" by simp
  have iff_at: "ri_sem_tau k (G(n := Some K)) H T X A0 \<longleftrightarrow>
    ri_nb_class_step k G (H(h := Some K)) T U (ri_prom_nb n h RISNTau) A"
    by (rule ri_prom_nb_step_iff, fact px, fact pa_tgt, fact lab_at)
  have edge_old: "ri_sem_tau k (G(n := Some K)) H T X A0"
    by (rule iff_at[unfolded ri_prom_nb.simps, THEN iffD2], fact edge_at)
  obtain B0 where path_at: "ri_sem_tau_star k (G(n := Some K)) H T Y B0" and rel_end: "R (G(n := Some K)) H T A0 B0"
    using ri_causal_local_tau_match[OF child_obs edge_old] by (elim exE conjE)
  have bc: "B0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
  obtain B where pb: "ri_promotion G H T n h K B0 B" using ri_promotion_total[OF nf hf bc] by (elim exE)
  have path_new: "ri_sem_tau_star k G (H(h := Some K)) T V B"
    by (rule ri_prom_tau_star_iff[THEN iffD1], fact py, fact pb, fact path_at)
  show "\<exists>B. ri_sem_tau_star k G (H(h := Some K)) T V B \<and> R G (H(h := Some K)) T A B"
    by (rule exI[where x=B], rule conjI, fact path_new, rule ri_causal_target_prom, fact closed, fact rel_end, fact pa, fact pb)
qed

lemma ri_causal_local_prom_out:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_out_at k R G (H(h := Some K)) T U V"
proof (unfold ri_nwss_out_at_def, intro allI impI)
  fix l A assume label_at: "ri_sem_output_label l" and edge_at: "ri_nb_class_step k G (H(h := Some K)) T U l A"
  let ?b = "ri_prom_nb n h l"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have lab_old: "ri_sem_output_label ?b" unfolding ri_prom_output_label_iff by (fact label_at)
  have target_new: "ri_nb_target G (H(h := Some K)) T l = T" by (rule ri_sem_output_target, fact label_at)
  have ac: "A \<in> ri_config_carrier G (H(h := Some K)) T" by (fact ri_nb_class_carriers(2)[OF edge_at, unfolded target_new])
  obtain A0 where pa: "ri_promotion G H T n h K A0 A" using ri_promotion_surjective[OF nf hf ac] by (elim exE)
  have target_old: "ri_nb_target (G(n := Some K)) H T ?b = T" by (rule ri_sem_output_target, fact lab_old)
  have pa_tgt: "ri_promotion G H (ri_nb_target (G(n := Some K)) H T ?b) n h K A0 A" unfolding target_old by (fact pa)
  have ok_new: "ri_nb_ok G (H(h := Some K)) T l" by (fact edge_at[unfolded ri_nb_class_step_def, THEN conjunct1])
  have ok_eq: "ri_nb_ok G (H(h := Some K)) T (ri_prom_nb n h ?b) \<longleftrightarrow> ri_nb_ok (G(n := Some K)) H T ?b"
    by (rule ri_prom_nb_ok_iff, fact nf, fact hf)
  have ok_old: "ri_nb_ok (G(n := Some K)) H T ?b" by (rule ok_eq[unfolded ri_prom_nb_invol, THEN iffD1], fact ok_new)
  have iff_at: "ri_nb_class_step k (G(n := Some K)) H T X ?b A0 \<longleftrightarrow>
    ri_nb_class_step k G (H(h := Some K)) T U (ri_prom_nb n h ?b) A"
    by (rule ri_prom_nb_step_iff, fact px, fact pa_tgt, fact ok_old)
  have edge_old: "ri_nb_class_step k (G(n := Some K)) H T X ?b A0"
    by (rule iff_at[unfolded ri_prom_nb_invol, THEN iffD2], fact edge_at)
  obtain B0 where weak_at: "ri_sem_weak_out k (G(n := Some K)) H T Y ?b B0" and rel_end: "R (G(n := Some K)) H T A0 B0"
    using ri_causal_local_out_match[OF child_obs lab_old edge_old] by (elim exE conjE)
  have ex_at: "\<exists>B. ri_sem_weak_out k G (H(h := Some K)) T V (ri_prom_nb n h ?b) B \<and> ri_promotion G H T n h K B0 B"
    by (rule ri_prom_weak_out_forward, fact py, fact weak_at)
  from ex_at obtain B where weak_new: "ri_sem_weak_out k G (H(h := Some K)) T V l B" and pb: "ri_promotion G H T n h K B0 B"
    unfolding ri_prom_nb_invol by (elim exE conjE)
  show "\<exists>B. ri_sem_weak_out k G (H(h := Some K)) T V l B \<and> R G (H(h := Some K)) T A B"
    by (rule exI[where x=B], rule conjI, fact weak_new, rule ri_causal_target_prom, fact closed, fact rel_end, fact pa, fact pb)
qed

lemma ri_causal_local_prom_bout:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_bout_at k R G (H(h := Some K)) T U V"
proof (unfold ri_nwss_bout_at_def, intro allI impI)
  fix u L C a assume edge_at: "ri_bout_res_step k G (H(h := Some K)) T U u L C"
    and fresh_at: "a \<notin> dom (H(h := Some K))"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have af: "a \<notin> dom H" by (rule ri_handle_res_promote_common_fresh(1), fact fresh_at)
  have neq_at: "a \<noteq> h" by (rule ri_handle_res_promote_common_fresh(3), fact fresh_at)
  have cc: "C \<in> ri_handle_res_carrier G (H(h := Some K)) T L" by (rule ri_bout_res_step_target, fact edge_at)
  obtain C0 where pc: "ri_handle_res_promote G H T n h K L C0 C" using ri_handle_res_promote_surjective[OF nf hf cc] by (elim exE)
  from edge_at obtain b Z where raw_at: "ri_bout_class_step k G (H(h := Some K)) T U u L b Z"
    unfolding ri_bout_res_step_def by (elim exE conjE)
  have ref_new: "u \<in> ri_refs G (H(h := Some K))" by (fact raw_at[unfolded ri_bout_class_step_def, THEN conjunct1])
  let ?w = "ri_prom_ref n h u"
  have ref_eq: "(ri_prom_ref n h ?w \<in> ri_refs G (H(h := Some K))) = (?w \<in> ri_refs (G(n := Some K)) H)"
    by (rule ri_prom_ref_mem, fact nf, fact hf)
  have ref_old: "?w \<in> ri_refs (G(n := Some K)) H" by (rule ref_eq[unfolded ri_prom_ref_invol, THEN iffD1], fact ref_new)
  have iff_at: "ri_bout_res_step k (G(n := Some K)) H T X ?w L C0 \<longleftrightarrow>
    ri_bout_res_step k G (H(h := Some K)) T U (ri_prom_ref n h ?w) L C"
    by (rule ri_prom_bout_res_step_iff, fact px, fact pc, fact ref_old)
  have edge_old: "ri_bout_res_step k (G(n := Some K)) H T X ?w L C0"
    by (rule iff_at[unfolded ri_prom_ref_invol, THEN iffD2], fact edge_at)
  obtain D0 A0 B0 where weak_old: "ri_weak_bout_res k (G(n := Some K)) H T Y ?w L D0"
    and oa: "ri_handle_res_open (G(n := Some K)) H T L C0 a A0"
    and ob: "ri_handle_res_open (G(n := Some K)) H T L D0 a B0"
    and rel_end: "R (G(n := Some K)) (H(a := Some L)) T A0 B0"
    using ri_causal_local_bout_match[OF child_obs edge_old af] by (elim exE conjE)
  have ex_a: "\<exists>!A. ri_handle_res_open G (H(h := Some K)) T L C a A" by (rule ri_handle_res_open_total_unique, fact cc, fact fresh_at)
  from ex_a obtain A where oa_new: "ri_handle_res_open G (H(h := Some K)) T L C a A" by (elim ex1E)
  have pa: "ri_promotion G (H(a := Some L)) T n h K A0 A"
    by (rule ri_handle_res_promote_open, fact nf, fact hf, fact pc, fact fresh_at, fact oa, fact oa_new)
  have dc: "D0 \<in> ri_handle_res_carrier (G(n := Some K)) H T L" by (rule ri_weak_bout_res_target, fact weak_old)
  have weak_fixed: "ri_weak_bout_at k (G(n := Some K)) H T Y ?w L a B0"
    by (rule ri_weak_bout_res_open_iff[THEN iffD1], fact dc, fact ob, fact weak_old)
  have ex_b: "\<exists>B. ri_weak_bout_at k G (H(h := Some K)) T V (ri_prom_ref n h ?w) L a B \<and>
    ri_promotion G (H(a := Some L)) T n h K B0 B"
    by (rule ri_prom_weak_bout_forward, fact py, fact ref_old, fact fresh_at, fact weak_fixed)
  from ex_b obtain B where weak_new: "ri_weak_bout_at k G (H(h := Some K)) T V u L a B"
    and pb: "ri_promotion G (H(a := Some L)) T n h K B0 B" unfolding ri_prom_ref_invol by (elim exE conjE)
  let ?D = "ri_handle_res_class G (H(h := Some K)) T L a B"
  have ob_new: "ri_handle_res_open G (H(h := Some K)) T L ?D a B" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact fresh_at, rule ri_weak_bout_at_parts(2), fact weak_new)
  have weak_res: "ri_weak_bout_res k G (H(h := Some K)) T V u L ?D" unfolding ri_weak_bout_res_def
    by (rule exI[where x=a], rule exI[where x=B], rule conjI, fact weak_new, rule refl)
  have comm_at: "(H(a := Some L))(h := Some K) = (H(h := Some K))(a := Some L)" by (rule ri_prom_distinct_updates, fact neq_at)
  have pair_new: "R G ((H(h := Some K))(a := Some L)) T A B" unfolding comm_at[symmetric]
    by (rule ri_causal_target_prom, fact closed, fact rel_end, fact pa, fact pb)
  show "\<exists>D A B. ri_weak_bout_res k G (H(h := Some K)) T V u L D \<and>
    ri_handle_res_open G (H(h := Some K)) T L C a A \<and> ri_handle_res_open G (H(h := Some K)) T L D a B \<and>
    R G ((H(h := Some K))(a := Some L)) T A B"
    by (rule exI[where x="?D"], rule exI[where x=A], rule exI[where x=B], rule conjI, fact weak_res,
        rule conjI, fact oa_new, rule conjI, fact ob_new, fact pair_new)
qed

lemma ri_causal_local_prom_nin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_nin_at k R G (H(h := Some K)) T U V"
proof (unfold ri_nwss_nin_at_def, intro allI impI)
  fix u L D assume edge_at: "ri_nin_res_step k G (H(h := Some K)) T U u L D"
  let ?s = "ri_prom_ref n h u"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have dc: "D \<in> ri_name_res_carrier G (H(h := Some K)) T L" by (rule ri_nin_res_step_target, fact edge_at)
  obtain C where pc: "ri_name_res_promote G H T n h K L C D"
    using ri_name_res_promote_surjective[OF nf hf dc] by (elim exE)
  have um: "u \<in> ri_refs G (H(h := Some K))" by (fact edge_at[unfolded ri_nin_res_step_def, THEN conjunct1])
  have ref_eq: "(ri_prom_ref n h ?s \<in> ri_refs G (H(h := Some K))) = (?s \<in> ri_refs (G(n := Some K)) H)"
    by (rule ri_prom_ref_mem, fact nf, fact hf)
  have sm: "?s \<in> ri_refs (G(n := Some K)) H" by (rule ref_eq[unfolded ri_prom_ref_invol, THEN iffD1], fact um)
  have step_iff: "ri_nin_res_step k (G(n := Some K)) H T X ?s L C \<longleftrightarrow>
      ri_nin_res_step k G (H(h := Some K)) T U (ri_prom_ref n h ?s) L D"
    by (rule ri_prom_nin_res_step_iff, fact px, fact pc, fact sm)
  have old_step: "ri_nin_res_step k (G(n := Some K)) H T X ?s L C"
    by (rule step_iff[unfolded ri_prom_ref_invol, THEN iffD2], fact edge_at)
  have nin_at: "ri_nwss_nin_at k R (G(n := Some K)) H T X Y" by (rule ri_nwss_obligations_parts(2), fact child_obs)
  have matches_at: "(\<forall>w. ri_ref_kind (G(n := Some K)) H w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res (G(n := Some K)) H T L w C A \<and>
        ri_known_challenge (G(n := Some K)) H T ?s w L Y B \<and> ri_sem_tau_star k (G(n := Some K)) H T B Z \<and> R (G(n := Some K)) H T A Z)) \<and>
      (\<forall>d. d \<notin> dom (G(n := Some K)) \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive (G(n := Some K)) H T L C A \<and>
        ri_fresh_challenge (G(n := Some K)) H T ?s d L Y B \<and> ri_sem_tau_star k (G(n := Some K)) H T B Z \<and> R (G(n := Some K)) H T A Z))"
    using nin_at old_step unfolding ri_nwss_nin_at_def by blast
  show "(\<forall>w. ri_ref_kind G (H(h := Some K)) w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G (H(h := Some K)) T L w D A \<and>
        ri_known_challenge G (H(h := Some K)) T u w L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        R G (H(h := Some K)) T A Z)) \<and>
      (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G (H(h := Some K)) T L D A \<and>
        ri_fresh_challenge G (H(h := Some K)) T u d L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        R G (H(h := Some K)) T A Z))"
  proof (rule conjI)
    show "\<forall>w. ri_ref_kind G (H(h := Some K)) w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G (H(h := Some K)) T L w D A \<and>
        ri_known_challenge G (H(h := Some K)) T u w L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        R G (H(h := Some K)) T A Z)"
    proof (intro allI impI)
      fix w assume kind_at: "ri_ref_kind G (H(h := Some K)) w = Some L"
      let ?t = "ri_prom_ref n h w"
      have kind_eq: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h ?t) = ri_ref_kind (G(n := Some K)) H ?t"
        by (rule ri_prom_ref_kind, fact nf, fact hf)
      have kind_old: "ri_ref_kind (G(n := Some K)) H ?t = Some L"
        by (rule trans, fact kind_eq[unfolded ri_prom_ref_invol, symmetric], fact kind_at)
      have ex_at: "\<exists>A B Z. ri_known_receive_res (G(n := Some K)) H T L ?t C A \<and>
        ri_known_challenge (G(n := Some K)) H T ?s ?t L Y B \<and> ri_sem_tau_star k (G(n := Some K)) H T B Z \<and> R (G(n := Some K)) H T A Z"
        using matches_at kind_old by blast
      from ex_at obtain A0 B0 Z0 where recv_at: "ri_known_receive_res (G(n := Some K)) H T L ?t C A0"
        and ch_at: "ri_known_challenge (G(n := Some K)) H T ?s ?t L Y B0"
        and path_at: "ri_sem_tau_star k (G(n := Some K)) H T B0 Z0" and rel_end: "R (G(n := Some K)) H T A0 Z0"
        by (elim exE conjE)
      have recv_ex: "\<exists>A. ri_known_receive_res G (H(h := Some K)) T L (ri_prom_ref n h ?t) D A \<and> ri_promotion G H T n h K A0 A"
        by (rule ri_prom_known_receive_forward, fact pc, fact recv_at)
      from recv_ex obtain A where new_recv: "ri_known_receive_res G (H(h := Some K)) T L w D A" and pa: "ri_promotion G H T n h K A0 A"
        unfolding ri_prom_ref_invol by (elim exE conjE)
      have ch_ex: "\<exists>B. ri_known_challenge G (H(h := Some K)) T (ri_prom_ref n h ?s) (ri_prom_ref n h ?t) L V B \<and> ri_promotion G H T n h K B0 B"
        by (rule ri_prom_known_challenge_forward, fact py, fact ch_at)
      from ch_ex obtain B where new_ch: "ri_known_challenge G (H(h := Some K)) T u w L V B" and pb: "ri_promotion G H T n h K B0 B"
        unfolding ri_prom_ref_invol by (elim exE conjE)
      have zc: "Z0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
      obtain Z where pz: "ri_promotion G H T n h K Z0 Z" using ri_promotion_total[OF nf hf zc] by (elim exE)
      have new_path: "ri_sem_tau_star k G (H(h := Some K)) T B Z"
        by (rule ri_prom_tau_star_iff[THEN iffD1], fact pb, fact pz, fact path_at)
      show "\<exists>A B Z. ri_known_receive_res G (H(h := Some K)) T L w D A \<and>
        ri_known_challenge G (H(h := Some K)) T u w L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        R G (H(h := Some K)) T A Z"
        by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule conjI, fact new_recv, rule conjI, fact new_ch,
            rule conjI, fact new_path, rule ri_causal_target_prom, fact closed, fact rel_end, fact pa, fact pz)
    qed
  next
    show "\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G (H(h := Some K)) T L D A \<and>
        ri_fresh_challenge G (H(h := Some K)) T u d L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        R G (H(h := Some K)) T A Z)"
    proof (intro allI impI)
      fix d assume df: "d \<notin> dom G"
      from py obtain c P where cp: "ri_config_rep (G(n := Some K)) H T c P" and norm_at: "c h = n"
        and yy: "Y = ri_config_class (G(n := Some K)) H T c P" unfolding ri_promotion_def by (elim exE conjE)
      have fin_at: "finite (dom (ri_chart_env (G(n := Some K)) H c))"
        by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_config_rep_proc, fact cp)
      have atoms_at: "finite (atom ` dom (ri_chart_env (G(n := Some K)) H c))" by (rule finite_imageI, fact fin_at)
      obtain e :: ri_name where atom_at: "atom e \<notin> atom ` dom (ri_chart_env (G(n := Some K)) H c)"
        by (rule obtain_at_base[OF atoms_at])
      have ef: "e \<notin> dom (ri_chart_env (G(n := Some K)) H c)" using atom_at by auto
      have ef_pub: "e \<notin> dom (G(n := Some K))" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact ef)
      have ex_at: "\<exists>A B Z. ri_fresh_receive (G(n := Some K)) H T L C A \<and>
        ri_fresh_challenge (G(n := Some K)) H T ?s e L Y B \<and> ri_sem_tau_star k (G(n := Some K)) H T B Z \<and> R (G(n := Some K)) H T A Z"
        using matches_at ef_pub by blast
      from ex_at obtain A0 B0 Z0 where recv_at: "ri_fresh_receive (G(n := Some K)) H T L C A0"
        and ch_at: "ri_fresh_challenge (G(n := Some K)) H T ?s e L Y B0"
        and path_at: "ri_sem_tau_star k (G(n := Some K)) H T B0 Z0" and rel_end: "R (G(n := Some K)) H T A0 Z0"
        by (elim exE conjE)
      have recv_ex: "\<exists>A. ri_fresh_receive G (H(h := Some K)) T L D A \<and> ri_promotion G H T n h K A0 A"
        by (rule ri_prom_fresh_receive_forward, fact pc, fact recv_at)
      from recv_ex obtain A where new_recv: "ri_fresh_receive G (H(h := Some K)) T L D A" and pa: "ri_promotion G H T n h K A0 A"
        by (elim exE conjE)
      have ch_ex: "\<exists>B. ri_fresh_challenge G (H(h := Some K)) T (ri_prom_ref n h ?s) e L V B \<and> ri_promotion G H T n h K B0 B"
        by (rule ri_prom_fresh_challenge_forward_at, fact py, fact cp, fact norm_at, fact yy, fact ef, fact ch_at)
      from ch_ex obtain B where new_ch: "ri_fresh_challenge G (H(h := Some K)) T u e L V B" and pb: "ri_promotion G H T n h K B0 B"
        unfolding ri_prom_ref_invol by (elim exE conjE)
      have vc: "V \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_promotion_carriers(2), fact py)
      have chan_at: "ri_ref_kind G (H(h := Some K)) u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact edge_at)
      have d_ex: "\<exists>!B'. ri_fresh_challenge G (H(h := Some K)) T u d L V B'"
        by (rule ri_fresh_challenge_exists_unique, fact vc, fact chan_at, fact df)
      from d_ex obtain B' where d_ch: "ri_fresh_challenge G (H(h := Some K)) T u d L V B'" by (elim ex1E)
      have eq_at: "B' = B" by (rule ri_fresh_challenge_index_equal, fact vc, fact d_ch, fact new_ch)
      have new_d: "ri_fresh_challenge G (H(h := Some K)) T u d L V B" by (fact d_ch[unfolded eq_at])
      have zc: "Z0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
      obtain Z where pz: "ri_promotion G H T n h K Z0 Z" using ri_promotion_total[OF nf hf zc] by (elim exE)
      have new_path: "ri_sem_tau_star k G (H(h := Some K)) T B Z"
        by (rule ri_prom_tau_star_iff[THEN iffD1], fact pb, fact pz, fact path_at)
      show "\<exists>A B Z. ri_fresh_receive G (H(h := Some K)) T L D A \<and>
        ri_fresh_challenge G (H(h := Some K)) T u d L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        R G (H(h := Some K)) T A Z"
        by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule conjI, fact new_recv, rule conjI, fact new_d,
            rule conjI, fact new_path, rule ri_causal_target_prom, fact closed, fact rel_end, fact pa, fact pz)
    qed
  qed
qed

lemma ri_causal_local_prom_vin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_vin_at k R G (H(h := Some K)) T U V"
proof (unfold ri_nwss_vin_at_def, intro allI impI)
  fix d A v
  assume edge_at: "ri_sem_demand_class_step k G (H(h := Some K)) T U d A"
    and pay_at: "ri_sem_supply_ok G (H(h := Some K)) T d v"
  let ?e = "ri_prom_demand n h d"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have dem_new: "ri_sem_demand_ok G (H(h := Some K)) T d"
    by (fact edge_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have ok_iff: "ri_sem_demand_ok G (H(h := Some K)) T (ri_prom_demand n h ?e) \<longleftrightarrow>
      ri_sem_demand_ok (G(n := Some K)) H T ?e"
    by (rule ri_prom_demand_ok_iff, fact nf, fact hf)
  have dem_old: "ri_sem_demand_ok (G(n := Some K)) H T ?e"
    by (rule ok_iff[unfolded ri_prom_demand_invol, THEN iffD1], fact dem_new)
  have pay_iff: "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h ?e) v \<longleftrightarrow>
      ri_sem_supply_ok (G(n := Some K)) H T ?e v"
    by (rule ri_prom_supply_iff, fact nf, fact hf)
  have pay_old: "ri_sem_supply_ok (G(n := Some K)) H T ?e v"
    by (rule pay_iff[unfolded ri_prom_demand_invol, THEN iffD1], fact pay_at)
  have tgt_eq: "ri_sem_demand_target G (H(h := Some K)) T d = ri_sem_demand_target (G(n := Some K)) H T ?e"
  proof -
    have eq_at: "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h ?e) = ri_sem_demand_target (G(n := Some K)) H T ?e"
      by (rule ri_prom_demand_target, fact nf, fact hf)
    show ?thesis by (fact eq_at[unfolded ri_prom_demand_invol])
  qed
  have nb_at: "ri_nb_class_step k G (H(h := Some K)) T U (RISNDemand d) A"
    by (rule ri_nb_class_demand_agrees[THEN iffD2], fact edge_at)
  have ac: "A \<in> ri_config_carrier G (H(h := Some K)) (ri_sem_demand_target (G(n := Some K)) H T ?e)"
    by (fact ri_nb_class_carriers(2)[OF nb_at, unfolded ri_nb_target.simps tgt_eq])
  obtain A0 where pa: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T ?e) n h K A0 A"
    using ri_promotion_surjective[OF nf hf ac] by (elim exE)
  have step_iff: "ri_sem_demand_class_step k (G(n := Some K)) H T X ?e A0 \<longleftrightarrow>
      ri_sem_demand_class_step k G (H(h := Some K)) T U (ri_prom_demand n h ?e) A"
    by (rule ri_prom_fixed_demand_step_iff, fact px, fact pa, fact dem_old)
  have old_step: "ri_sem_demand_class_step k (G(n := Some K)) H T X ?e A0"
    by (rule step_iff[unfolded ri_prom_demand_invol, THEN iffD2], fact edge_at)
  have vin_at: "ri_nwss_vin_at k R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_obligations_parts(3), fact child_obs)
  have ex_at: "\<exists>B C Z. ri_sem_discharge (G(n := Some K)) H T ?e v A0 B \<and>
      ri_demand_challenge (G(n := Some K)) H T ?e v Y C \<and>
      ri_sem_tau_star k (G(n := Some K)) H T C Z \<and> R (G(n := Some K)) H T B Z"
    using vin_at old_step pay_old unfolding ri_nwss_vin_at_def by blast
  from ex_at obtain B0 C0 Z0 where dis_at: "ri_sem_discharge (G(n := Some K)) H T ?e v A0 B0"
    and ch_at: "ri_demand_challenge (G(n := Some K)) H T ?e v Y C0"
    and path_at: "ri_sem_tau_star k (G(n := Some K)) H T C0 Z0"
    and rel_end: "R (G(n := Some K)) H T B0 Z0" by (elim exE conjE)
  have dis_ex: "\<exists>B. ri_sem_discharge G (H(h := Some K)) T (ri_prom_demand n h ?e) v A B \<and>
      ri_promotion G H T n h K B0 B"
    by (rule ri_prom_demand_discharge_forward, fact pa, fact dis_at)
  from dis_ex obtain B where new_dis: "ri_sem_discharge G (H(h := Some K)) T d v A B"
    and pb: "ri_promotion G H T n h K B0 B" unfolding ri_prom_demand_invol by (elim exE conjE)
  have ch_ex: "\<exists>C. ri_demand_challenge G (H(h := Some K)) T (ri_prom_demand n h ?e) v V C \<and>
      ri_promotion G H T n h K C0 C"
    by (rule ri_prom_demand_challenge_forward, fact py, fact ch_at)
  from ch_ex obtain C where new_ch: "ri_demand_challenge G (H(h := Some K)) T d v V C"
    and pc: "ri_promotion G H T n h K C0 C" unfolding ri_prom_demand_invol by (elim exE conjE)
  have zc: "Z0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
  obtain Z where pz: "ri_promotion G H T n h K Z0 Z" using ri_promotion_total[OF nf hf zc] by (elim exE)
  have new_path: "ri_sem_tau_star k G (H(h := Some K)) T C Z"
    by (rule ri_prom_tau_star_iff[THEN iffD1], fact pc, fact pz, fact path_at)
  show "\<exists>B C Z. ri_sem_discharge G (H(h := Some K)) T d v A B \<and>
      ri_demand_challenge G (H(h := Some K)) T d v V C \<and>
      ri_sem_tau_star k G (H(h := Some K)) T C Z \<and> R G (H(h := Some K)) T B Z"
    by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=Z], rule conjI, fact new_dis,
        rule conjI, fact new_ch, rule conjI, fact new_path, rule ri_causal_target_prom, fact closed, fact rel_end, fact pb, fact pz)
qed



section \<open>Causal Local Seal\<close>

(* Source theory: RI_Causal_Local_Seal (v1.1.0). Original body follows. *)

lemma ri_causal_local_seal_tau:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_tau_at k R G H T U V"
  unfolding ri_nwss_tau_at_def
proof (intro allI impI)
  fix M assume st: "ri_sem_tau k G H T U M"
  from ri_seal_tau_inversion[OF sx st] obtain A where
    child: "ri_sem_tau k G (H(h := Some K)) T X A"
    and sa: "ri_handle_seal G H T h K A M" by (elim exE conjE)
  from ri_causal_local_tau_match[OF child_obs child] obtain B where
    run_at: "ri_sem_tau_star k G (H(h := Some K)) T Y B"
    and rel_new: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  from ri_seal_tau_star_forward[OF sy run_at] obtain N where
    run_new: "ri_sem_tau_star k G H T V N" and sb: "ri_handle_seal G H T h K B N" by (elim exE conjE)
  have pair_new: "R G H T M N" by (rule ri_causal_target_seal, fact closed, fact rel_new, fact sa, fact sb)
  show "\<exists>B. ri_sem_tau_star k G H T V B \<and> R G H T M B"
    by (rule exI[where x=N], rule conjI, fact run_new, fact pair_new)
qed

lemma ri_causal_local_seal_out:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_out_at k R G H T U V"
  unfolding ri_nwss_out_at_def
proof (intro allI impI)
  fix l M
  assume lab: "ri_sem_output_label l" and st: "ri_nb_class_step k G H T U l M"
  have ok: "ri_nb_ok G H T l" by (fact st[unfolded ri_nb_class_step_def, THEN conjunct1])
  from ri_seal_output_inversion[OF sx lab st] obtain A where
    child: "ri_nb_class_step k G (H(h := Some K)) T X l A"
    and sa: "ri_handle_seal G H T h K A M" by (elim exE conjE)
  from ri_causal_local_out_match[OF child_obs lab child] obtain B where
    weak_at: "ri_sem_weak_out k G (H(h := Some K)) T Y l B"
    and rel_new: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  from ri_seal_weak_output_forward[OF sy ok weak_at] obtain N where
    weak_new: "ri_sem_weak_out k G H T V l N" and sb: "ri_handle_seal G H T h K B N" by (elim exE conjE)
  have pair_new: "R G H T M N" by (rule ri_causal_target_seal, fact closed, fact rel_new, fact sa, fact sb)
  show "\<exists>B. ri_sem_weak_out k G H T V l B \<and> R G H T M B"
    by (rule exI[where x=N], rule conjI, fact weak_new, fact pair_new)
qed

lemma ri_causal_local_seal_nin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_nin_at k R G H T U V"
proof (unfold ri_nwss_nin_at_def, intro allI impI)
  fix u L C assume edge_at: "ri_nin_res_step k G H T U u L C"
  let ?J = "H(h := Some K)"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have chan_at: "ri_ref_kind G H u = Some RINameKind" by (fact ri_nin_step_source_parts(2)[OF edge_at])
  have ex_at: "\<exists>D b A B. b \<notin> {} \<and> b \<notin> dom G \<and>
    ri_nin_res_step k G ?J T X u L D \<and>
    ri_name_res_open G ?J T L D b A \<and> ri_name_res_open G H T L C b B \<and>
    ri_handle_seal (G(b := Some L)) H T h K A B"
    by (rule ri_seal_nin_res_inversion, fact sx, fact edge_at, simp)
  from ex_at obtain D b A B where inner_at: "ri_nin_res_step k G ?J T X u L D"
    and oi: "ri_name_res_open G ?J T L D b A" and oo: "ri_name_res_open G H T L C b B"
    and sb: "ri_handle_seal (G(b := Some L)) H T h K A B" by (elim exE conjE)
  have cc: "C \<in> ri_name_res_carrier G H T L" by (rule ri_nin_res_step_target, fact edge_at)
  have nin_at: "ri_nwss_nin_at k R G ?J T X Y" by (rule ri_nwss_obligations_parts(2), fact child_obs)
  have matches_at: "(\<forall>w. ri_ref_kind G ?J w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G ?J T L w D A \<and>
        ri_known_challenge G ?J T u w L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z)) \<and>
    (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G ?J T L D A \<and>
        ri_fresh_challenge G ?J T u d L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z))"
    using nin_at inner_at unfolding ri_nwss_nin_at_def by blast
  show "(\<forall>w. ri_ref_kind G H w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
        ri_known_challenge G H T u w L V B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z)) \<and>
    (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
        ri_fresh_challenge G H T u d L V B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z))"
  proof (rule conjI)
    show "\<forall>w. ri_ref_kind G H w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
        ri_known_challenge G H T u w L V B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z)"
    proof (intro allI impI)
      fix w assume kind_at: "ri_ref_kind G H w = Some L"
      have kind_big: "ri_ref_kind G ?J w = Some L" by (rule ri_seal_decl_preserved, fact kind_at, fact hf)
      have ex_match: "\<exists>A B Z. ri_known_receive_res G ?J T L w D A \<and>
        ri_known_challenge G ?J T u w L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z"
        using matches_at kind_big by blast
      from ex_match obtain A0 B0 Z0 where recv_at: "ri_known_receive_res G ?J T L w D A0"
        and ch_at: "ri_known_challenge G ?J T u w L Y B0" and path_at: "ri_sem_tau_star k G ?J T B0 Z0"
        and rel_end: "R G ?J T A0 Z0" by (elim exE conjE)
      have recv_open: "ri_known_receive G ?J T b L w A A0" by (rule ri_known_receive_res_open, fact recv_at, fact oi)
      from ri_seal_known_receive_forward[OF sb kind_at recv_open] obtain A1 where recv_new: "ri_known_receive G H T b L w B A1"
        and sa: "ri_handle_seal G H T h K A0 A1" by (elim exE conjE)
      have res_new: "ri_known_receive_res G H T L w C A1" unfolding ri_known_receive_res_def
        by (rule conjI, fact cc, rule exI[where x=b], rule exI[where x=B], rule conjI, fact oo, fact recv_new)
      from ri_seal_known_challenge_forward[OF sy chan_at kind_at ch_at] obtain B1 where ch_new: "ri_known_challenge G H T u w L V B1"
        and s1: "ri_handle_seal G H T h K B0 B1" by (elim exE conjE)
      from ri_seal_tau_star_forward[OF s1 path_at] obtain Z where new_path: "ri_sem_tau_star k G H T B1 Z"
        and sz: "ri_handle_seal G H T h K Z0 Z" by (elim exE conjE)
      show "\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
        ri_known_challenge G H T u w L V B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z"
        by (rule exI[where x=A1], rule exI[where x=B1], rule exI[where x=Z], rule conjI, fact res_new,
          rule conjI, fact ch_new, rule conjI, fact new_path, rule ri_causal_target_seal, fact closed, fact rel_end, fact sa, fact sz)
    qed
  next
    show "\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
        ri_fresh_challenge G H T u d L V B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z)"
    proof (intro allI impI)
      fix d assume df: "d \<notin> dom G"
      have ex_match: "\<exists>A B Z. ri_fresh_receive G ?J T L D A \<and>
        ri_fresh_challenge G ?J T u d L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z"
        using matches_at df by blast
      from ex_match obtain A0 B0 Z0 where recv_at: "ri_fresh_receive G ?J T L D A0"
        and ch_at: "ri_fresh_challenge G ?J T u d L Y B0" and path_at: "ri_sem_tau_star k G ?J T B0 Z0"
        and rel_end: "R G ?J T A0 Z0" by (elim exE conjE)
      have recv_open: "ri_name_close_at G ?J T b L A A0" by (rule ri_fresh_receive_open, fact recv_at, fact oi)
      from ri_seal_name_close_forward[OF sb recv_open] obtain A1 where recv_new: "ri_name_close_at G H T b L B A1"
        and sa: "ri_handle_seal G H T h K A0 A1" by (elim exE conjE)
      have res_new: "ri_fresh_receive G H T L C A1" unfolding ri_fresh_receive_def
        by (rule conjI, fact cc, rule exI[where x=b], rule exI[where x=B], rule conjI, fact oo, fact recv_new)
      from ri_seal_fresh_challenge_forward[OF sy chan_at ch_at] obtain B1 where ch_new: "ri_fresh_challenge G H T u d L V B1"
        and s1: "ri_handle_seal G H T h K B0 B1" by (elim exE conjE)
      from ri_seal_tau_star_forward[OF s1 path_at] obtain Z where new_path: "ri_sem_tau_star k G H T B1 Z"
        and sz: "ri_handle_seal G H T h K Z0 Z" by (elim exE conjE)
      show "\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
        ri_fresh_challenge G H T u d L V B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z"
        by (rule exI[where x=A1], rule exI[where x=B1], rule exI[where x=Z], rule conjI, fact res_new,
          rule conjI, fact ch_new, rule conjI, fact new_path, rule ri_causal_target_seal, fact closed, fact rel_end, fact sa, fact sz)
    qed
  qed
qed

lemma ri_causal_local_seal_vin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_vin_at k R G H T U V"
proof (unfold ri_nwss_vin_at_def, intro allI impI)
  fix d A v
  assume edge_at: "ri_sem_demand_class_step k G H T U d A"
    and pay_at: "ri_sem_supply_ok G H T d v"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have ok: "ri_sem_demand_ok G H T d" by (fact edge_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have pay_old: "ri_sem_supply_ok G (H(h := Some K)) T d v"
    by (rule ri_seal_supply_iff[THEN iffD2], fact ok, fact hf, fact pay_at)
  from ri_seal_demand_inversion[OF sx edge_at] obtain A0 where
    old_step: "ri_sem_demand_class_step k G (H(h := Some K)) T X d A0"
    and sa: "ri_handle_seal G H (ri_sem_demand_target G H T d) h K A0 A" by (elim exE conjE)
  have vin_at: "ri_nwss_vin_at k R G (H(h := Some K)) T X Y" by (rule ri_nwss_obligations_parts(3), fact child_obs)
  have ex_at: "\<exists>B C Z. ri_sem_discharge G (H(h := Some K)) T d v A0 B \<and>
      ri_demand_challenge G (H(h := Some K)) T d v Y C \<and>
      ri_sem_tau_star k G (H(h := Some K)) T C Z \<and> R G (H(h := Some K)) T B Z"
    using vin_at old_step pay_old unfolding ri_nwss_vin_at_def by blast
  from ex_at obtain B0 C0 Z0 where dis_at: "ri_sem_discharge G (H(h := Some K)) T d v A0 B0"
    and ch_at: "ri_demand_challenge G (H(h := Some K)) T d v Y C0"
    and path_at: "ri_sem_tau_star k G (H(h := Some K)) T C0 Z0"
    and rel_end: "R G (H(h := Some K)) T B0 Z0" by (elim exE conjE)
  from ri_seal_demand_discharge_forward[OF sa ok dis_at] obtain B where
    new_dis: "ri_sem_discharge G H T d v A B" and sb: "ri_handle_seal G H T h K B0 B" by (elim exE conjE)
  from ri_seal_demand_challenge_forward[OF sy ok ch_at] obtain C where
    new_ch: "ri_demand_challenge G H T d v V C" and sc_at: "ri_handle_seal G H T h K C0 C" by (elim exE conjE)
  from ri_seal_tau_star_forward[OF sc_at path_at] obtain Z where
    new_path: "ri_sem_tau_star k G H T C Z" and sz: "ri_handle_seal G H T h K Z0 Z" by (elim exE conjE)
  show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
      ri_demand_challenge G H T d v V C \<and> ri_sem_tau_star k G H T C Z \<and> R G H T B Z"
    by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=Z], rule conjI, fact new_dis,
        rule conjI, fact new_ch, rule conjI, fact new_path, rule ri_causal_target_seal, fact closed, fact rel_end, fact sb, fact sz)
qed



section \<open>Causal Local Seal BOut\<close>

(* Source theory: RI_Causal_Local_Seal_BOut (v1.1.0). Original body follows. *)

lemma ri_causal_local_seal_own_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom H"
    and edge_at: "ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A"
    and move_a: "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) A A'"
  shows "\<exists>B'. ri_weak_bout_at k G H T V u K a B' \<and> R G (H(a := Some K)) T A' B'"
proof -
  have lab_at: "ri_sem_output_label (RISNNOut u (RIHandle h))" by simp
  have ex_at: "\<exists>B. ri_sem_weak_out k G (H(h := Some K)) T Y (RISNNOut u (RIHandle h)) B \<and> R G (H(h := Some K)) T A B"
    by (rule ri_causal_local_out_match, fact child_obs, fact lab_at, fact edge_at)
  from ex_at obtain B where weak_at: "ri_sem_weak_out k G (H(h := Some K)) T Y (RISNNOut u (RIHandle h)) B"
    and rel_end: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  obtain B' where weak_new: "ri_weak_bout_at k G H T V u K a B'"
    and move_b: "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) B B'"
    using ri_seal_weak_own_open[OF seal_y ref_at af weak_at] by (elim exE conjE)
  have field_at: "ri_nwss_world_at R G (H(h := Some K)) T A B" by (rule ri_admin_parts(6), fact adm, fact rel_end)
  have rel_new: "R G (H(a := Some K)) T A' B'" using field_at move_a move_b unfolding ri_nwss_world_at_def by blast
  show ?thesis by (rule exI[where x=B'], rule conjI, fact weak_new, fact rel_new)
qed

lemma ri_causal_local_seal_own_res_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom H"
    and edge_at: "ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A"
    and move_a: "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) A A'"
  shows "\<exists>D B'. ri_weak_bout_res k G H T V u K D \<and>
    ri_handle_res_open G H T K D a B' \<and> R G (H(a := Some K)) T A' B'"
proof -
  obtain B' where weak_at: "ri_weak_bout_at k G H T V u K a B'" and rel_end: "R G (H(a := Some K)) T A' B'"
    using ri_causal_local_seal_own_match[OF closed adm child_obs seal_y ref_at af edge_at move_a] by (elim exE conjE)
  let ?D = "ri_handle_res_class G H T K a B'"
  have bc: "B' \<in> ri_config_carrier G (H(a := Some K)) T"
    by (rule ri_weak_bout_at_parts(2), fact weak_at)
  have res_at: "ri_weak_bout_res k G H T V u K ?D" unfolding ri_weak_bout_res_def
    by (rule exI[where x=a], rule exI[where x=B'], rule conjI, fact weak_at, rule refl)
  have open_at: "ri_handle_res_open G H T K ?D a B'" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact af, fact bc)
  show ?thesis by (rule exI[where x="?D"], rule exI[where x=B'], rule conjI, fact res_at, rule conjI, fact open_at, fact rel_end)
qed

lemma ri_causal_local_seal_foreign_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom (H(h := Some K))"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T X u L a A"
    and seal_a: "ri_handle_seal G (H(a := Some L)) T h K A A'"
  shows "\<exists>B'. ri_weak_bout_at k G H T V u L a B' \<and>
    R G (H(a := Some L)) T A' B'"
proof -
  let ?J = "H(h := Some K)"
  let ?C = "ri_handle_res_class G ?J T L a A"
  have ac: "A \<in> ri_config_carrier G (?J(a := Some L)) T" by (rule ri_bout_class_target, fact edge_at)
  have carr_at: "?C \<in> ri_handle_res_carrier G ?J T L"
    by (rule ri_handle_res_carrier_intro, fact af, fact ac)
  have res_at: "ri_bout_res_step k G ?J T X u L ?C" unfolding ri_bout_res_step_def
    by (rule exI[where x=a], rule exI[where x=A], rule conjI, fact edge_at, rule refl)
  have open_a: "ri_handle_res_open G ?J T L ?C a A" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact af, fact ac)
  have ex_at: "\<exists>D M B. ri_weak_bout_res k G ?J T Y u L D \<and>
    ri_handle_res_open G ?J T L ?C a M \<and> ri_handle_res_open G ?J T L D a B \<and>
    R G (?J(a := Some L)) T M B"
    by (rule ri_causal_local_bout_match, fact child_obs, fact res_at, fact af)
  from ex_at obtain D M B where weak_at: "ri_weak_bout_res k G ?J T Y u L D"
    and open_m: "ri_handle_res_open G ?J T L ?C a M"
    and open_b: "ri_handle_res_open G ?J T L D a B"
    and rel_end: "R G (?J(a := Some L)) T M B" by (elim exE conjE)
  have alpha_m: "ri_handle_res_alpha G ?J T L a A a M" by (fact open_m[unfolded ri_handle_res_open_rep])
  have alpha_a: "ri_handle_res_alpha G ?J T L a A a A" by (fact open_a[unfolded ri_handle_res_open_rep])
  have eq_at: "M = A" by (rule ri_handle_res_alpha_unique, fact alpha_m, fact alpha_a)
  have dc: "D \<in> ri_handle_res_carrier G ?J T L" by (rule ri_weak_bout_res_target, fact weak_at)
  have weak_b: "ri_weak_bout_at k G ?J T Y u L a B"
    by (rule ri_weak_bout_res_open_iff[THEN iffD1], fact dc, fact open_b, fact weak_at)
  obtain B' where weak_new: "ri_weak_bout_at k G H T V u L a B'"
    and seal_b: "ri_handle_seal G (H(a := Some L)) T h K B B'"
    using ri_seal_weak_foreign_open[OF seal_y ref_at af weak_b] by (elim exE conjE)
  have ah: "a \<noteq> h" using af unfolding ri_scope_dom_update by auto
  have comm_at: "(H(a := Some L))(h := Some K) = (?J(a := Some L))"
    by (rule ri_prom_distinct_updates, fact ah)
  have rel_mid: "R G ((H(a := Some L))(h := Some K)) T A B"
    unfolding comm_at by (fact rel_end[unfolded eq_at])
  have pair_new: "R G (H(a := Some L)) T A' B'"
    by (rule ri_causal_target_seal, fact closed, fact rel_mid, fact seal_a, fact seal_b)
  show ?thesis by (rule exI[where x=B'], rule conjI, fact weak_new, fact pair_new)
qed

lemma ri_causal_local_seal_foreign_res_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and bf: "b \<notin> dom (H(h := Some K))"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T X u L b A"
    and seal_a: "ri_handle_seal G (H(b := Some L)) T h K A A'"
    and carr_at: "C \<in> ri_handle_res_carrier G H T L"
    and open_b: "ri_handle_res_open G H T L C b A'"
    and open_a: "ri_handle_res_open G H T L C a M"
  shows "\<exists>D N. ri_weak_bout_res k G H T V u L D \<and>
    ri_handle_res_open G H T L D a N \<and> R G (H(a := Some L)) T M N"
proof -
  obtain B' where weak_at: "ri_weak_bout_at k G H T V u L b B'"
    and rel_mid: "R G (H(b := Some L)) T A' B'"
    using ri_causal_local_seal_foreign_match[OF closed adm child_obs seal_y ref_at bf edge_at seal_a] by (elim exE conjE)
  have bf0: "b \<notin> dom H" using bf unfolding ri_scope_dom_update by auto
  have af: "a \<notin> dom H" by (rule ri_handle_res_open_data(1), fact carr_at, fact open_a)
  have cls_at: "C = ri_handle_res_class G H T L b A'"
    by (rule ri_handle_res_open_data(3), fact carr_at, fact open_b)
  have al_a: "ri_handle_res_alpha G H T L b A' a M" by (fact open_a[unfolded cls_at ri_handle_res_open_rep])
  have bc: "B' \<in> ri_config_carrier G (H(b := Some L)) T" by (rule ri_weak_bout_at_parts(2), fact weak_at)
  have ex_at: "\<exists>N. ri_handle_res_alpha G H T L b B' a N"
    by (rule ri_handle_res_alpha_total, fact bf0, fact af, fact bc)
  from ex_at obtain N where al_b: "ri_handle_res_alpha G H T L b B' a N" by (elim exE)
  have field_at: "ri_nwss_world_at R G (H(b := Some L)) T A' B'"
    by (rule ri_admin_parts(6), fact adm, fact rel_mid)
  have act_a: "ri_world_action G (H(b := Some L)) T G (H(a := Some L)) id (ri_single_move b a) A' M"
    by (rule ri_handle_res_alpha_parts(3), fact al_a)
  have act_b: "ri_world_action G (H(b := Some L)) T G (H(a := Some L)) id (ri_single_move b a) B' N"
    by (rule ri_handle_res_alpha_parts(3), fact al_b)
  have rel_new: "R G (H(a := Some L)) T M N"
    using field_at act_a act_b unfolding ri_nwss_world_at_def by blast
  let ?D = "ri_handle_res_class G H T L b B'"
  have res_at: "ri_weak_bout_res k G H T V u L ?D" unfolding ri_weak_bout_res_def
    by (rule exI[where x=b], rule exI[where x=B'], rule conjI, fact weak_at, rule refl)
  have op_at: "ri_handle_res_open G H T L ?D a N" unfolding ri_handle_res_open_rep by (fact al_b)
  show ?thesis by (rule exI[where x="?D"], rule exI[where x=N], rule conjI, fact res_at, rule conjI, fact op_at, fact rel_new)
qed

lemma ri_causal_local_open_pair_transport:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes adm: "ri_admin_closed R"
    and cc: "C \<in> ri_handle_res_carrier G H T L" and dc: "D \<in> ri_handle_res_carrier G H T L"
    and cb: "ri_handle_res_open G H T L C b A" and db: "ri_handle_res_open G H T L D b B"
    and ca: "ri_handle_res_open G H T L C a M" and af: "a \<notin> dom H"
    and rel_at: "R G (H(b := Some L)) T A B"
  shows "\<exists>N. ri_handle_res_open G H T L D a N \<and> R G (H(a := Some L)) T M N"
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
  have field_at: "ri_nwss_world_at R G (H(b := Some L)) T A B"
    by (rule ri_admin_parts(6), fact adm, fact rel_at)
  have rel_new: "R G (H(a := Some L)) T M N" using field_at act_a act_b unfolding ri_nwss_world_at_def by blast
  have op_at: "ri_handle_res_open G H T L D a N" unfolding cls_d ri_handle_res_open_rep by (fact al_b)
  show ?thesis by (rule exI[where x=N], rule conjI, fact op_at, fact rel_new)
qed

lemma ri_causal_local_seal_bout:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_bout_at k R G H T U V"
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
      R G (H(a := Some L)) T A B"
  proof (rule disjE)
    assume own_at: "K = L \<and> (\<exists>A. ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A \<and>
      ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) A M')"
    have kinds: "K = L" by (fact own_at[THEN conjunct1])
    from own_at[THEN conjunct2] obtain A where edge_at: "ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A"
      and move_at: "ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) A M'" by (elim exE conjE)
    have ex_at: "\<exists>D B. ri_weak_bout_res k G H T V u K D \<and>
      ri_handle_res_open G H T K D b B \<and> R G (H(b := Some K)) T M' B"
      by (rule ri_causal_local_seal_own_res_match, fact closed, fact adm, fact child_obs, fact sy, fact ref_at, fact bf0, fact edge_at, fact move_at)
    from ex_at[unfolded kinds] obtain D B where weak_at: "ri_weak_bout_res k G H T V u L D"
      and db: "ri_handle_res_open G H T L D b B" and rel_mid: "R G (H(b := Some L)) T M' B" by (elim exE conjE)
    have dc: "D \<in> ri_handle_res_carrier G H T L" by (rule ri_weak_bout_res_target, fact weak_at)
    have rel_img: "R G (H(b := Some L)) T M' B" by (fact rel_mid)
    have ex_n: "\<exists>N. ri_handle_res_open G H T L D a N \<and> R G (H(a := Some L)) T M N"
      by (rule ri_causal_local_open_pair_transport, fact adm, fact cc, fact dc, fact cb, fact db, fact ca, fact af, fact rel_img)
    from ex_n obtain N where da: "ri_handle_res_open G H T L D a N" and rel_new: "R G (H(a := Some L)) T M N" by (elim exE conjE)
    show ?thesis by (rule exI[where x=D], rule exI[where x=M], rule exI[where x=N], rule conjI, fact weak_at, rule conjI, fact ca, rule conjI, fact da, fact rel_new)
  next
    assume foreign_at: "\<exists>A. ri_bout_class_step k G (H(h := Some K)) T X u L b A \<and>
      ri_handle_seal G (H(b := Some L)) T h K A M'"
    from foreign_at obtain A where child_at: "ri_bout_class_step k G (H(h := Some K)) T X u L b A"
      and seal_at: "ri_handle_seal G (H(b := Some L)) T h K A M'" by (elim exE conjE)
    have ex_at: "\<exists>D N. ri_weak_bout_res k G H T V u L D \<and>
      ri_handle_res_open G H T L D a N \<and> R G (H(a := Some L)) T M N"
      by (rule ri_causal_local_seal_foreign_res_match, fact closed, fact adm, fact child_obs, fact sy, fact ref_at, fact bf,
          fact child_at, fact seal_at, fact cc, fact cb, fact ca)
    from ex_at obtain D N where weak_at: "ri_weak_bout_res k G H T V u L D"
      and da: "ri_handle_res_open G H T L D a N" and rel_new: "R G (H(a := Some L)) T M N" by (elim exE conjE)
    show ?thesis by (rule exI[where x=D], rule exI[where x=M], rule exI[where x=N], rule conjI, fact weak_at, rule conjI, fact ca, rule conjI, fact da, fact rel_new)
  qed
qed



section \<open>Causal Tau One Layer\<close>

(* Source theory: RI_Causal_Tau_One_Layer (v1.1.0). Original body follows. *)

lemma ri_cpar_unary_common_close:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel_at: "ri_unary_closure R (G(n := Some K)) H T X Y"
    and cx: "ri_name_close_at G H T n K X U" and cy: "ri_name_close_at G H T n K Y V"
  shows "ri_unary_closure R G H T U V"
proof -
  from cx obtain c P where cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    unfolding ri_name_close_at_def by (elim conjE exE)
  have xc: "X \<in> ri_config_carrier (G(n := Some K)) H T"
    unfolding xx by (rule ri_config_class_member, fact cp)
  have wf: "ri_world_wf (G(n := Some K)) H T" by (rule ri_config_carrier_world, fact xc)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), fact wf)
  have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
  obtain h :: ri_handle where ah: "atom h \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
  have hf: "h \<notin> dom H" using ah by auto
  from ri_close_prom_seal_reverse[OF cx hf] obtain A where px: "ri_promotion G H T n h K X A"
    and sx: "ri_handle_seal G H T h K A U" by (elim exE conjE)
  from ri_close_prom_seal_reverse[OF cy hf] obtain B where py: "ri_promotion G H T n h K Y B"
    and sy: "ri_handle_seal G H T h K B V" by (elim exE conjE)
  have middle: "ri_unary_closure R G (H(h := Some K)) T A B"
    by (rule ri_unary_closure_prom, fact rel_at, fact px, fact py)
  show ?thesis by (rule ri_unary_closure_seal, fact middle, fact sx, fact sy)
qed

lemma ri_cpar_unary_common_par_close:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and cq: "ri_config_rep (G(n := Some K)) H T c Q"
    and cf: "ri_config_rep (G(n := Some K)) H T c F"
    and rel_at: "R (G(n := Some K)) H T
      (ri_config_class (G(n := Some K)) H T c P) (ri_config_class (G(n := Some K)) H T c Q)"
  shows "ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c (RIPNew n K (RIPPar F P)))
    (ri_config_class G H T c (RIPNew n K (RIPPar F Q)))"
proof -
  have par_at: "ri_unary_closure (ri_cpar_image R) (G(n := Some K)) H T
    (ri_config_class (G(n := Some K)) H T c (RIPPar F P))
    (ri_config_class (G(n := Some K)) H T c (RIPPar F Q))"
    by (rule ri_unary_closure_base, rule ri_cpar_imageI, fact cf, fact cp, fact cq, fact rel_at)
  have cx: "ri_name_close_at G H T n K
    (ri_config_class (G(n := Some K)) H T c (RIPPar F P))
    (ri_config_class G H T c (RIPNew n K (RIPPar F P)))"
    by (rule ri_name_close_atI, fact nf, rule ri_cpar_rep, fact cf, fact cp)
  have cy: "ri_name_close_at G H T n K
    (ri_config_class (G(n := Some K)) H T c (RIPPar F Q))
    (ri_config_class G H T c (RIPNew n K (RIPPar F Q)))"
    by (rule ri_name_close_atI, fact nf, rule ri_cpar_rep, fact cf, fact cq)
  show ?thesis by (rule ri_cpar_unary_common_close, fact par_at, fact cx, fact cy)
qed

lemma ri_cpar_actual_private_input_match_unary:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and mf: "m \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T F (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) Z"
proof -
  let ?J = "G(m := Some K)"
  let ?E = "ri_chart_env G H c"
  let ?D = "?E(m := Some K)"
  let ?Out = "RIPNOut a m :: 'd ri_proc"
  have nf: "m \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cq, fact mf)
  have env: "ri_chart_env ?J H c = ?D" by (rule ri_chart_public_single_env, fact mf)
  have cqj: "ri_config_rep ?J H T c Q" by (rule ri_causal_public_open_rep(1), fact cq, fact mf)
  have cs: "ri_config_rep ?J H T c S"
    by (rule ri_causal_rep_from_wf, fact cqj, unfold env,
      fact ri_lts_subject[OF bout, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have cy: "ri_config_rep ?J H T c Y"
    by (rule ri_causal_rep_from_wf, fact cqj, unfold env, rule ri_proc_subst_target, fact graph)
  from ri_causal_open_input_match[OF nw cp cq rel mf nm step graph] obtain Q' where
    cq': "ri_config_rep ?J H T c Q'"
    and related: "R ?J H T (ri_config_class ?J H T c Y) (ri_config_class ?J H T c Q')"
    and path: "ri_red_star k ?D T (RIPPar ?Out Q) Q'" by (elim exE conjE)
  have inner_run: "ri_red_star k ?D T (RIPPar S (RIPPar ?Out Q)) (RIPPar S Q')"
    by (rule ri_cpar_red_star_right, fact ri_config_rep_proc[OF cs, unfolded env], fact path)
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cq]]
  have outer_run: "ri_red_star k ?E T (RIPNew m K (RIPPar S (RIPPar ?Out Q))) (RIPNew m K (RIPPar S Q'))"
    by (rule ri_seal_red_star_new, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf, fact inner_run)
  have expose: "ri_sc ?E T (RIPPar F Q) (RIPNew m K (RIPPar S (RIPPar ?Out Q)))"
    by (rule ri_causal_bout_par_expose, fact bout, rule ri_config_rep_proc, fact cq)
  have src: "ri_config_rep G H T c (RIPNew m K (RIPPar S (RIPPar ?Out Q)))"
    by (rule ri_causal_rep_from_wf, fact cq, rule ri_sc_target, fact expose)
  have eq: "ri_config_class G H T c (RIPPar F Q) = ri_config_class G H T c (RIPNew m K (RIPPar S (RIPPar ?Out Q)))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cq, fact expose)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPNew m K (RIPPar S Q')))"
    unfolding eq by (rule ri_sem_tau_star_raw_reverse, fact src, fact outer_run)
  have closed: "ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c (RIPNew m K (RIPPar S Y)))
      (ri_config_class G H T c (RIPNew m K (RIPPar S Q')))"
    by (rule ri_cpar_unary_common_par_close, fact nf, fact cy, fact cq', fact cs, fact related)
  have end_eq: "ri_config_class G H T c (RIPNew m K (RIPPar S Y)) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_name_close_rep_wf, fact nf, rule ri_cpar_rep, fact cs, fact cy, fact terminal)
  have final_rel: "ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPNew m K (RIPPar S Q')))"
    by (fact closed[unfolded end_eq])
  show ?thesis by (rule exI, rule conjI, fact run, fact final_rel)
qed

theorem ri_cpar_record_private_ncom_right_match_unary:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and mf: "m \<notin> dom (ri_chart_env G H c)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_private_ncom_raw[OF red leaf sender receiver mf] obtain S X Y where
    ga: "ri_chart_env G H c a = Some RINameKind" and nf: "n \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T F (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V" by (elim exE conjE)
  show ?thesis by (rule ri_cpar_actual_private_input_match_unary, fact nw, fact cf, fact cp, fact cq, fact rel,
    fact mf, fact nm, fact bout, fact step, fact graph, fact terminal)
qed

lemma ri_cpar_actual_private_output_match_unary:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and mf: "m \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T P (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?D = "?E(m := Some K)"
  let ?Out = "RIPNOut a m :: 'd ri_proc"
  have ga: "?E a = Some RINameKind" by (fact ri_lts_label[OF bout, unfolded ri_action_wf.simps, THEN conjunct1])
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cp] ga] obtain u where
    ua: "ri_realize_ref c u = a" and uk: "ri_ref_kind G H u = Some RINameKind" by (elim exE conjE)
  have um: "u \<in> ri_refs G H" unfolding ri_refs_declared using uk by simp
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
  obtain h :: ri_handle where ah: "atom h \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
  have hf: "h \<notin> dom H" using ah by auto
  let ?H = "H(h := Some K)"
  let ?c = "c(h := m)"
  let ?S = "ri_config_class G ?H T ?c S"
  let ?C = "ri_handle_res_class G H T K h ?S"
  have cs: "ri_config_rep G ?H T ?c S" by (rule ri_bout_endpoint, fact cp, fact hf, fact bout)
  have vis: "ri_bout_class_step k G H T (ri_config_class G H T c P) u K h ?S"
    by (rule ri_bout_class_step_rep[OF cp um hf, THEN iffD2], rule exI[where x=m], rule exI[where x=S],
      rule conjI, fact bout[folded ua], rule refl)
  have strong_at: "ri_bout_res_step k G H T (ri_config_class G H T c P) u K ?C"
    unfolding ri_bout_res_step_def by (rule exI[where x=h], rule exI[where x="?S"], rule conjI, fact vis, rule refl)
  have carrier: "?C \<in> ri_handle_res_carrier G H T K"
    by (rule ri_handle_res_carrier_intro, fact hf, rule ri_config_class_member, fact cs)
  have open_at: "ri_handle_res_open G H T K ?C h ?S"
    unfolding ri_handle_res_open_rep by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, fact cs)
  from ri_nwss_bout_match[OF nw rel strong_at hf] obtain D A Z where
    weak_at: "ri_weak_bout_res k G H T (ri_config_class G H T c Q) u K D"
    and oa: "ri_handle_res_open G H T K ?C h A"
    and oz: "ri_handle_res_open G H T K D h Z" and related: "R G ?H T A Z" by (elim exE conjE)
  have uniq: "\<exists>!U. ri_handle_res_open G H T K ?C h U" by (rule ri_handle_res_open_total_unique, fact carrier, fact hf)
  have ae: "A = ?S" using uniq oa open_at by blast
  have weak_open: "ri_weak_bout_at k G H T (ri_config_class G H T c Q) u K h Z"
    by (rule ri_weak_bout_res_open_iff[THEN iffD1], rule ri_weak_bout_res_target, fact weak_at, fact oz, fact weak_at)
  from ri_causal_weak_bout_fixed[OF cq um hf mf weak_open] obtain M N Q' where
    pre: "ri_red_star k ?E T Q M" and visible: "ri_lts k ?E T M (RIABOut (ri_realize_ref c u) m K) N"
    and tail_at: "ri_red_star k ?D T N Q'" and cq': "ri_config_rep G ?H T ?c Q'"
    and ze: "Z = ri_config_class G ?H T ?c Q'" by (elim exE conjE)
  have cm: "ri_config_rep G H T c M" by (rule ri_cpar_star_rep, fact cq, fact pre)
  have bout_m: "ri_lts k ?E T M (RIABOut a m K) N" by (fact visible[unfolded ua])
  have cn: "ri_config_rep G ?H T ?c N" by (rule ri_bout_endpoint, fact cm, fact hf, fact bout_m)
  have env: "ri_chart_env G ?H ?c = ?D" by (rule ri_chart_handle_single_env, rule ri_config_rep_chart, fact cp, fact hf, fact mf)
  have cy: "ri_config_rep G ?H T ?c Y"
    by (rule ri_causal_rep_from_wf, fact cs, unfold env, rule ri_proc_subst_target, fact graph)
  have raw_in: "ri_lts k ?D T F (RIANIn a n K) X"
    by (rule ri_causal_fresh_input_graph_open(1), fact step, fact mf, fact nm, fact graph)
  have raw_graph: "ri_proc_subst (?D(n := Some K)) T ?D T (id(n := m)) RI_X X Y"
    by (rule ri_causal_fresh_input_graph_open(2), fact step, fact mf, fact nm, fact graph)
  have comm_at: "ri_red k ?D T (RIPPar ?Out F) Y"
    by (rule ri_lts_nin_full_red, fact raw_in, rule fun_upd_same, fact raw_graph)
  have edge: "ri_red k ?D T (RIPPar N (RIPPar ?Out F)) (RIPPar N Y)"
    by (rule ri_red.ActRight, fact ri_config_rep_proc[OF cn, unfolded env], fact comm_at)
  have suffix: "ri_red_star k ?D T (RIPPar N Y) (RIPPar Q' Y)"
    by (rule ri_cpar_red_star_left, fact ri_config_rep_proc[OF cy, unfolded env], fact tail_at)
  have one_at: "ri_red_star k ?D T (RIPPar N (RIPPar ?Out F)) (RIPPar N Y)"
    by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, fact edge)
  have inside: "ri_red_star k ?D T (RIPPar N (RIPPar ?Out F)) (RIPPar Q' Y)"
    by (rule rtranclp_trans, fact one_at, fact suffix)
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cf]]
  have outside: "ri_red_star k ?E T (RIPNew m K (RIPPar N (RIPPar ?Out F))) (RIPNew m K (RIPPar Q' Y))"
    by (rule ri_seal_red_star_new, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf, fact inside)
  have exposure: "ri_sc ?E T (RIPPar F M) (RIPNew m K (RIPPar N (RIPPar ?Out F)))"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cf, rule ri_config_rep_proc, fact cm,
        rule ri_causal_bout_par_expose, fact bout_m, rule ri_config_rep_proc, fact cf)
  have src: "ri_config_rep G H T c (RIPNew m K (RIPPar N (RIPPar ?Out F)))"
    by (rule ri_causal_rep_from_wf, fact cf, rule ri_sc_target, fact exposure)
  have eq: "ri_config_class G H T c (RIPPar F M) = ri_config_class G H T c (RIPNew m K (RIPPar N (RIPPar ?Out F)))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cm, fact exposure)
  have pre_run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F M))"
    by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact cf, fact cq,
        rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cf, fact pre)
  have middle_run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F M))
      (ri_config_class G H T c (RIPNew m K (RIPPar Q' Y)))"
    unfolding eq by (rule ri_sem_tau_star_raw_reverse, fact src, fact outside)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPNew m K (RIPPar Q' Y)))"
    by (rule ri_sem_tau_star_trans, fact pre_run, fact middle_run)
  have par_at: "ri_unary_closure (ri_cpar_image R) G ?H T (ri_config_class G ?H T ?c (RIPPar Y S)) (ri_config_class G ?H T ?c (RIPPar Y Q'))"
    by (rule ri_unary_closure_base, rule ri_cpar_imageI, fact cy, fact cs, fact cq', fact related[unfolded ae ze])
  have hm: "?c h = m" by (rule fun_upd_same)
  have sx: "ri_handle_seal G H T h K (ri_config_class G ?H T ?c (RIPPar Y S)) (ri_config_class G H T ?c (RIPNew m K (RIPPar Y S)))"
    using ri_handle_sealI[OF hf ri_cpar_rep[OF cy cs]] unfolding hm by assumption
  have sy: "ri_handle_seal G H T h K (ri_config_class G ?H T ?c (RIPPar Y Q')) (ri_config_class G H T ?c (RIPNew m K (RIPPar Y Q')))"
    using ri_handle_sealI[OF hf ri_cpar_rep[OF cy cq']] unfolding hm by assumption
  have closed: "ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T ?c (RIPNew m K (RIPPar Y S))) (ri_config_class G H T ?c (RIPNew m K (RIPPar Y Q')))"
    by (rule ri_unary_closure_seal, fact par_at, fact sx, fact sy)
  have chart_points: "\<forall>g\<in>dom H. (0::perm) \<bullet> (?c g) = c g"
  proof (rule ballI)
    fix g assume gd: "g \<in> dom H"
    have gh: "g \<noteq> h" using gd hf by auto
    show "(0::perm) \<bullet> (?c g) = c g" using gh by (simp add: permute_zero)
  qed
  have same_chart: "ri_chart_refresh G H T ?c c 0"
    unfolding ri_chart_refresh_def
    by (rule conjI, rule ri_base_fixes_zero, rule conjI, fact chart_points, rule ri_name_only_zero)
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cf)
  have cs_closed: "ri_config_rep G H T ?c (RIPNew m K (RIPPar Y S))"
    using ri_config_seal_rep[OF ri_cpar_rep[OF cy cs] hf] unfolding hm by assumption
  have cq_closed: "ri_config_rep G H T ?c (RIPNew m K (RIPPar Y Q'))"
    using ri_config_seal_rep[OF ri_cpar_rep[OF cy cq'] hf] unfolding hm by assumption
  have os: "ri_config_orbit G H T ?c (RIPNew m K (RIPPar Y S)) c (0 \<bullet> RIPNew m K (RIPPar Y S))"
    by (rule ri_config_refresh_rep, fact cs_closed, fact chart, fact same_chart)
  have oq: "ri_config_orbit G H T ?c (RIPNew m K (RIPPar Y Q')) c (0 \<bullet> RIPNew m K (RIPPar Y Q'))"
    by (rule ri_config_refresh_rep, fact cq_closed, fact chart, fact same_chart)
  have os0: "ri_config_orbit G H T ?c (RIPNew m K (RIPPar Y S)) c (RIPNew m K (RIPPar Y S))"
    by (fact os[unfolded permute_zero])
  have oq0: "ri_config_orbit G H T ?c (RIPNew m K (RIPPar Y Q')) c (RIPNew m K (RIPPar Y Q'))"
    by (fact oq[unfolded permute_zero])
  have eqs: "ri_config_class G H T ?c (RIPNew m K (RIPPar Y S)) = ri_config_class G H T c (RIPNew m K (RIPPar Y S))"
    by (rule ri_config_class_eq[THEN iffD2], fact cs_closed, rule ri_config_orbit_rep(2), fact os0, fact os0)
  have eqq: "ri_config_class G H T ?c (RIPNew m K (RIPPar Y Q')) = ri_config_class G H T c (RIPNew m K (RIPPar Y Q'))"
    by (rule ri_config_class_eq[THEN iffD2], fact cq_closed, rule ri_config_orbit_rep(2), fact oq0, fact oq0)
  have scs: "ri_sc ?E T (RIPNew m K (RIPPar Y S)) V"
    by (rule ri_sc.SCTrans, rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf,
      rule ri_sc_par_comm_wf, fact ri_config_rep_proc[OF cy, unfolded env], fact ri_config_rep_proc[OF cs, unfolded env], fact terminal)
  have scq: "ri_sc ?E T (RIPNew m K (RIPPar Y Q')) (RIPNew m K (RIPPar Q' Y))"
    by (rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf,
      rule ri_sc_par_comm_wf, fact ri_config_rep_proc[OF cy, unfolded env], fact ri_config_rep_proc[OF cq', unfolded env])
  have cps: "ri_config_rep G H T c (RIPNew m K (RIPPar Y S))" by (rule ri_causal_rep_from_wf, fact cf, rule ri_sc_source, fact scs)
  have cpq: "ri_config_rep G H T c (RIPNew m K (RIPPar Y Q'))" by (rule ri_causal_rep_from_wf, fact cf, rule ri_sc_source, fact scq)
  have es: "ri_config_class G H T c (RIPNew m K (RIPPar Y S)) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, fact cps, fact scs)
  have eq_end: "ri_config_class G H T c (RIPNew m K (RIPPar Y Q')) = ri_config_class G H T c (RIPNew m K (RIPPar Q' Y))"
    by (rule ri_cpar_sc_class, fact cpq, fact scq)
  have final_rel: "ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPNew m K (RIPPar Q' Y)))"
    by (fact closed[unfolded eqs eqq es eq_end])
  show ?thesis by (rule exI, rule conjI, fact run, fact final_rel)
qed

theorem ri_cpar_record_private_ncom_left_match_unary:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
    and mf: "m \<notin> dom (ri_chart_env G H c)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_private_ncom_raw_swapped[OF red leaf sender receiver mf] obtain S X Y where
    ga: "ri_chart_env G H c a = Some RINameKind" and nf: "n \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T P (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V" by (elim exE conjE)
  show ?thesis by (rule ri_cpar_actual_private_output_match_unary, fact nw, fact cf, fact cp, fact cq, fact rel,
    fact mf, fact nm, fact bout, fact step, fact graph, fact terminal)
qed

theorem ri_cpar_nwss_tau_unary:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F P)) X"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and> ri_unary_closure (ri_cpar_image R) G H T X Z"
proof -
  from ri_cpar_nwss_tau_or_private_crossing_record[OF nw cf cp cq rel attack] show ?thesis
  proof (rule disjE)
    assume matched: "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and> ri_cpar_image R G H T X Z"
    from matched obtain Z where run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z"
      and image_at: "ri_cpar_image R G H T X Z" by (elim exE conjE)
    have end_rel: "ri_unary_closure (ri_cpar_image R) G H T X Z" by (rule ri_unary_closure_base, fact image_at)
    show ?thesis by (rule exI[where x=Z], rule conjI, fact run, fact end_rel)
  next
    assume private_at: "\<exists>V r J U L W a m n K A B i j.
      X = ri_config_class G H T c V \<and>
      ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r \<and>
      ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B) \<and>
      m \<notin> dom (ri_chart_env G H c) \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j))"
    from private_at obtain V r J U L W a m n K A B i j where
      eq: "X = ri_config_class G H T c V"
      and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
      and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
      and mf: "m \<notin> dom (ri_chart_env G H c)"
      and sides: "(ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)" by (elim exE conjE)
    from sides have result_at: "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
      ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) Z"
    proof (rule disjE)
      assume lr: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
      show ?thesis by (rule ri_cpar_record_private_ncom_right_match_unary, fact nw, fact cf, fact cp, fact cq, fact rel,
        fact red, fact leaf, fact lr[THEN conjunct1], fact lr[THEN conjunct2], fact mf)
    next
      assume rl: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
      show ?thesis by (rule ri_cpar_record_private_ncom_left_match_unary, fact nw, fact cf, fact cp, fact cq, fact rel,
        fact red, fact leaf, fact rl[THEN conjunct1], fact rl[THEN conjunct2], fact mf)
    qed
    show ?thesis unfolding eq by (fact result_at)
  qed
qed

lemma ri_cpar_nwss_tau_field_unary:
  assumes nw: "ri_nwss k R" and image_at: "ri_cpar_image R G H T X Y"
  shows "ri_nwss_tau_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y"
proof -
  from image_at obtain c F P Q where cf: "ri_config_rep G H T c F"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)"
    and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  show ?thesis unfolding x y ri_nwss_tau_at_def
  proof (intro allI impI)
    fix A assume attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F P)) A"
    show "\<exists>B. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) B \<and> ri_unary_closure (ri_cpar_image R) G H T A B"
      by (rule ri_cpar_nwss_tau_unary, fact nw, fact cf, fact cp, fact cq, fact rel, fact attack)
  qed
qed

end
