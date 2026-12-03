theory RI_Replication_Compatibility
  imports RI_Replication_Admin
begin

text \<open>The image itself is administratively closed. A fresh NIn
may require a finite common promotion/sealing word; the endpoint family
is its unary closure. Its action obligations will be proved by strict
word induction, without assuming that the endpoint family is NWSS.\<close>
lemma ri_rep_image_admin:
  "ri_admin_closed (ri_rep_image k :: 'd::fs ri_nwss_family)"
proof (rule ri_admin_closedI)
  fix G H T X Y assume at: "ri_rep_image k G H T X Y"
  from at obtain c P Q F L where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and xe: "X = ri_config_class G H T c (RIPPar (RIPRep P) F)" and ye: "Y = ri_config_class G H T c (RIPPar (RIPRep Q) L)"
    unfolding ri_rep_image_def by (elim exE conjE)
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at (ri_rep_image k) G H T X Y \<and> ri_nwss_vdis_at (ri_rep_image k) G H T X Y \<and>
    ri_nwss_mon_at (ri_rep_image k) G H T X Y \<and> ri_nwss_world_at (ri_rep_image k) G H T X Y"
    unfolding xe ye
    by (rule conjI, rule ri_config_class_member, rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf,
      rule conjI, rule ri_config_class_member, rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl,
      rule conjI, rule ri_rep_pdis_field[OF cp cq cf cl bodies fronts],
      rule conjI, rule ri_rep_vdis_field[OF cp cq cf cl bodies fronts],
      rule conjI, rule ri_rep_mon_field[OF cp cq cf cl bodies fronts],
      rule ri_rep_world_field[OF cp cq cf cl bodies fronts])
qed

lemma ri_rep_unary_word_admin:
  "ri_admin_closed (ri_unary_image (ri_rep_image k :: 'd::fs ri_nwss_family) w)"
proof (induction w)
  case Nil
  show ?case unfolding ri_unary_image.simps by (rule ri_rep_image_admin)
next
  case (Cons a w)
  show ?case
  proof (cases a)
    case RIUProm
    show ?thesis unfolding RIUProm ri_unary_image.simps by (rule ri_admin_prom_image, fact Cons.IH)
  next
    case RIUSeal
    show ?thesis unfolding RIUSeal ri_unary_image.simps by (rule ri_admin_seal_image, fact Cons.IH)
  qed
qed

lemma ri_rep_unary_word_sym:
  fixes G :: "'d::fs ri_nctx"
  assumes at: "ri_unary_image (ri_rep_image k) w G H T X Y"
  shows "ri_unary_image (ri_rep_image k) w G H T Y X"
  using at
proof (induction w arbitrary: G H T X Y)
  case Nil
  show ?case unfolding ri_unary_image.simps by (rule ri_rep_image_sym, fact Nil.prems[unfolded ri_unary_image.simps])
next
  case (Cons a w)
  show ?case
  proof (cases a)
    case RIUProm
    from Cons.prems have cases_at: "ri_unary_image (ri_rep_image k) w G H T X Y \<or>
      (\<exists>J n h K A B. H = J(h := Some K) \<and> ri_unary_image (ri_rep_image k) w (G(n := Some K)) J T A B \<and>
        ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y)"
      unfolding RIUProm ri_unary_image.simps ri_nwss_prom_image_def .
    from cases_at show ?thesis unfolding RIUProm ri_unary_image.simps
    proof (rule disjE)
      assume old: "ri_unary_image (ri_rep_image k) w G H T X Y"
      show "ri_nwss_prom_image (ri_unary_image (ri_rep_image k) w) G H T Y X"
        unfolding ri_nwss_prom_image_def by (rule disjI1, rule Cons.IH, fact old)
    next
      assume ex: "\<exists>J n h K A B. H = J(h := Some K) \<and> ri_unary_image (ri_rep_image k) w (G(n := Some K)) J T A B \<and>
        ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y"
      from ex obtain J n h K A B where he: "H = J(h := Some K)" and old: "ri_unary_image (ri_rep_image k) w (G(n := Some K)) J T A B"
        and px: "ri_promotion G J T n h K A X" and py: "ri_promotion G J T n h K B Y" by (elim exE conjE)
      show "ri_nwss_prom_image (ri_unary_image (ri_rep_image k) w) G H T Y X" unfolding he
        by (rule ri_nwss_prom_imageI, rule Cons.IH, fact old, fact py, fact px)
    qed
  next
    case RIUSeal
    from Cons.prems have cases_at: "ri_unary_image (ri_rep_image k) w G H T X Y \<or>
      (\<exists>h K A B. ri_unary_image (ri_rep_image k) w G (H(h := Some K)) T A B \<and>
        ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y)"
      unfolding RIUSeal ri_unary_image.simps ri_nwss_seal_image_def .
    from cases_at show ?thesis unfolding RIUSeal ri_unary_image.simps
    proof (rule disjE)
      assume old: "ri_unary_image (ri_rep_image k) w G H T X Y"
      show "ri_nwss_seal_image (ri_unary_image (ri_rep_image k) w) G H T Y X"
        unfolding ri_nwss_seal_image_def by (rule disjI1, rule Cons.IH, fact old)
    next
      assume ex: "\<exists>h K A B. ri_unary_image (ri_rep_image k) w G (H(h := Some K)) T A B \<and>
        ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y"
      from ex obtain h K A B where old: "ri_unary_image (ri_rep_image k) w G (H(h := Some K)) T A B"
        and sx: "ri_handle_seal G H T h K A X" and sy: "ri_handle_seal G H T h K B Y" by (elim exE conjE)
      show "ri_nwss_seal_image (ri_unary_image (ri_rep_image k) w) G H T Y X"
        by (rule ri_nwss_seal_imageI, rule Cons.IH, fact old, fact sy, fact sx)
    qed
  qed
qed

lemma ri_rep_unary_admin:
  "ri_admin_closed (ri_unary_closure (ri_rep_image k :: 'd::fs ri_nwss_family))"
proof (rule ri_admin_closedI)
  fix G H T X Y assume at: "ri_unary_closure (ri_rep_image k) G H T X Y"
  from at obtain w where rw: "ri_unary_image (ri_rep_image k) w G H T X Y" by (rule ri_unary_closureE)
  note fields = ri_admin_parts[OF ri_rep_unary_word_admin rw]
  let ?S = "ri_unary_closure (ri_rep_image k)"
  have pd: "ri_nwss_pdis_at ?S G H T X Y"
    by (rule ri_nwss_pdis_mono[where R="ri_unary_image (ri_rep_image k) w"], erule ri_unary_closureI, fact fields(3))
  have vd: "ri_nwss_vdis_at ?S G H T X Y"
    by (rule ri_nwss_vdis_mono[where R="ri_unary_image (ri_rep_image k) w"], erule ri_unary_closureI, fact fields(4))
  have mo: "ri_nwss_mon_at ?S G H T X Y"
    by (rule ri_nwss_mon_mono[where R="ri_unary_image (ri_rep_image k) w"], erule ri_unary_closureI, fact fields(5))
  have wo: "ri_nwss_world_at ?S G H T X Y"
    by (rule ri_nwss_world_mono[where R="ri_unary_image (ri_rep_image k) w"], erule ri_unary_closureI, fact fields(6))
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at ?S G H T X Y \<and> ri_nwss_vdis_at ?S G H T X Y \<and> ri_nwss_mon_at ?S G H T X Y \<and> ri_nwss_world_at ?S G H T X Y"
    by (rule conjI, fact fields(1), rule conjI, fact fields(2), rule conjI, fact pd, rule conjI, fact vd, rule conjI, fact mo, fact wo)
qed

lemma ri_rep_image_obligations:
  fixes G :: "'d::fs ri_nctx"
  assumes at: "ri_rep_image k G H T X Y"
  shows "ri_nwss_obligations k (ri_unary_closure (ri_rep_image k)) G H T X Y"
proof -
  from at obtain c P Q F L where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and xe: "X = ri_config_class G H T c (RIPPar (RIPRep P) F)" and ye: "Y = ri_config_class G H T c (RIPPar (RIPRep Q) L)"
    unfolding ri_rep_image_def by (elim exE conjE)
  let ?S = "ri_unary_closure (ri_rep_image k)"
  have outer: "?S G H T X Y" by (rule ri_unary_closure_base, fact at)
  show ?thesis
  proof (rule ri_nwss_obligationsI)
    show "ri_nwss_tau_at k ?S G H T X Y" unfolding xe ye
      by (rule ri_nwss_tau_mono[where R="ri_rep_image k"], erule ri_unary_closure_base,
        rule ri_rep_tau_field[OF cp cq cf cl bodies fronts])
  next
    show "ri_nwss_nin_at k ?S G H T X Y" unfolding xe ye ri_nwss_nin_at_def
    proof (intro allI impI)
      fix u K C assume st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) u K C"
      show "(\<forall>w. ri_ref_kind G H w = Some K \<longrightarrow>
        (\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
          ri_sem_tau_star k G H T B Z \<and> ?S G H T A Z)) \<and>
        (\<forall>d. d \<notin> dom G \<longrightarrow>
        (\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
          ri_sem_tau_star k G H T B Z \<and> ?S G H T A Z))"
      proof (rule conjI)
        show "\<forall>w. ri_ref_kind G H w = Some K \<longrightarrow>
          (\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
            ri_sem_tau_star k G H T B Z \<and> ?S G H T A Z)"
        proof (intro allI impI)
          fix w assume wk: "ri_ref_kind G H w = Some K"
          from ri_rep_known_challenge[OF cp cq cf cl bodies fronts st wk] obtain A B Z where
            a: "ri_known_receive_res G H T K w C A" and b: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B"
            and run: "ri_sem_tau_star k G H T B Z" and r: "ri_rep_image k G H T A Z" by (elim exE conjE)
          show "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
            ri_sem_tau_star k G H T B Z \<and> ?S G H T A Z"
            by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule conjI, fact a, rule conjI, fact b, rule conjI, fact run, rule ri_unary_closure_base, fact r)
        qed
      next
        show "\<forall>d. d \<notin> dom G \<longrightarrow>
          (\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
            ri_sem_tau_star k G H T B Z \<and> ?S G H T A Z)"
          by (intro allI impI, rule ri_rep_fresh_challenge[OF cp cq cf cl bodies fronts st], assumption)
      qed
    qed
  next
    show "ri_nwss_vin_at k ?S G H T X Y" unfolding xe ye ri_nwss_vin_at_def
    proof (intro allI impI)
      fix d A v assume st: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) d A" and pay: "ri_sem_supply_ok G H T d v"
      from ri_rep_demand_challenge[OF cp cq cf cl bodies fronts st pay] obtain B C Z where
        a: "ri_sem_discharge G H T d v A B" and b: "ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar (RIPRep Q) L)) C"
        and run: "ri_sem_tau_star k G H T C Z" and r: "ri_rep_image k G H T B Z" by (elim exE conjE)
      show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and> ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar (RIPRep Q) L)) C \<and>
        ri_sem_tau_star k G H T C Z \<and> ?S G H T B Z"
        by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=Z], rule conjI, fact a, rule conjI, fact b, rule conjI, fact run, rule ri_unary_closure_base, fact r)
    qed
  next
    show "ri_nwss_out_at k ?S G H T X Y" unfolding xe ye ri_nwss_out_at_def
    proof (intro allI impI)
      fix l A assume lab: "ri_sem_output_label l" and st: "ri_nb_class_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) l A"
      from ri_rep_output_match[OF cp cq cf cl bodies fronts lab st] obtain B where
        run: "ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) l B" and r: "ri_rep_image k G H T A B" by (elim exE conjE)
      show "\<exists>B. ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) l B \<and> ?S G H T A B"
        by (rule exI[where x=B], rule conjI, fact run, rule ri_unary_closure_base, fact r)
    qed
  next
    show "ri_nwss_bout_at k ?S G H T X Y" unfolding xe ye ri_nwss_bout_at_def
    proof (intro allI impI)
      fix u K C h assume st: "ri_bout_res_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) u K C" and hf: "h \<notin> dom H"
      from ri_rep_bout_match[OF cp cq cf cl bodies fronts st hf] obtain D A B where
        run: "ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) u K D"
        and a: "ri_handle_res_open G H T K C h A" and b: "ri_handle_res_open G H T K D h B" and r: "ri_rep_image k G (H(h := Some K)) T A B" by (elim exE conjE)
      show "\<exists>D A B. ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) u K D \<and>
        ri_handle_res_open G H T K C h A \<and> ri_handle_res_open G H T K D h B \<and> ?S G (H(h := Some K)) T A B"
        by (rule exI[where x=D], rule exI[where x=A], rule exI[where x=B], rule conjI, fact run, rule conjI, fact a, rule conjI, fact b, rule ri_unary_closure_base, fact r)
    qed
  next
    show "ri_nwss_pdis_at ?S G H T X Y" by (rule ri_admin_parts(3), rule ri_rep_unary_admin, fact outer)
  next
    show "ri_nwss_vdis_at ?S G H T X Y" by (rule ri_admin_parts(4), rule ri_rep_unary_admin, fact outer)
  next
    show "ri_nwss_mon_at ?S G H T X Y" by (rule ri_admin_parts(5), rule ri_rep_unary_admin, fact outer)
  next
    show "ri_nwss_world_at ?S G H T X Y" by (rule ri_admin_parts(6), rule ri_rep_unary_admin, fact outer)
  qed
qed

lemma ri_rep_unary_word_obligations:
  fixes G :: "'d::fs ri_nctx"
  assumes at: "ri_unary_image (ri_rep_image k) w G H T X Y"
  shows "ri_nwss_obligations k (ri_unary_closure (ri_rep_image k)) G H T X Y"
  using at
proof (induction w arbitrary: G H T X Y)
  case Nil
  show ?case by (rule ri_rep_image_obligations, fact Nil.prems[unfolded ri_unary_image.simps])
next
  case (Cons a w)
  let ?S = "ri_unary_closure (ri_rep_image k)"
  have closed: "ri_causal_unary_closed ?S" by (rule ri_causal_unary_closure_closed)
  have adm: "ri_admin_closed ?S" by (rule ri_rep_unary_admin)
  have outer: "?S G H T X Y" by (rule ri_unary_closureI, fact Cons.prems)
  show ?case
  proof (cases a)
    case RIUProm
    from Cons.prems have cases_at: "ri_unary_image (ri_rep_image k) w G H T X Y \<or>
      (\<exists>J n h K A B. H = J(h := Some K) \<and> ri_unary_image (ri_rep_image k) w (G(n := Some K)) J T A B \<and>
        ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y)"
      unfolding RIUProm ri_unary_image.simps ri_nwss_prom_image_def .
    from cases_at show ?thesis
    proof (rule disjE)
      assume old: "ri_unary_image (ri_rep_image k) w G H T X Y"
      show ?thesis by (rule Cons.IH, fact old)
    next
      assume ex: "\<exists>J n h K A B. H = J(h := Some K) \<and> ri_unary_image (ri_rep_image k) w (G(n := Some K)) J T A B \<and>
        ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y"
      from ex obtain J n h K A B where he: "H = J(h := Some K)" and old: "ri_unary_image (ri_rep_image k) w (G(n := Some K)) J T A B"
        and px: "ri_promotion G J T n h K A X" and py: "ri_promotion G J T n h K B Y" by (elim exE conjE)
      have child: "ri_nwss_obligations k ?S (G(n := Some K)) J T A B" by (rule Cons.IH, fact old)
      show ?thesis unfolding he by (rule ri_causal_local_prom_obligations, fact closed, fact adm, fact child, fact px, fact py, fact outer[unfolded he])
    qed
  next
    case RIUSeal
    from Cons.prems have cases_at: "ri_unary_image (ri_rep_image k) w G H T X Y \<or>
      (\<exists>h K A B. ri_unary_image (ri_rep_image k) w G (H(h := Some K)) T A B \<and>
        ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y)"
      unfolding RIUSeal ri_unary_image.simps ri_nwss_seal_image_def .
    from cases_at show ?thesis
    proof (rule disjE)
      assume old: "ri_unary_image (ri_rep_image k) w G H T X Y"
      show ?thesis by (rule Cons.IH, fact old)
    next
      assume ex: "\<exists>h K A B. ri_unary_image (ri_rep_image k) w G (H(h := Some K)) T A B \<and>
        ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y"
      from ex obtain h K A B where old: "ri_unary_image (ri_rep_image k) w G (H(h := Some K)) T A B"
        and sx: "ri_handle_seal G H T h K A X" and sy: "ri_handle_seal G H T h K B Y" by (elim exE conjE)
      have child: "ri_nwss_obligations k ?S G (H(h := Some K)) T A B" by (rule Cons.IH, fact old)
      show ?thesis by (rule ri_causal_local_seal_obligations, fact closed, fact adm, fact child, fact sx, fact sy, fact outer)
    qed
  qed
qed

theorem ri_rep_unary_nwss:
  "ri_nwss k (ri_unary_closure (ri_rep_image k :: 'd::fs ri_nwss_family))"
proof (rule ri_nwssI)
  fix G H T X Y assume at: "ri_unary_closure (ri_rep_image k) G H T X Y"
  note parts = ri_admin_parts[OF ri_rep_unary_admin at]
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T" by (rule conjI, fact parts(1), fact parts(2))
next
  fix G H T X Y assume at: "ri_unary_closure (ri_rep_image k) G H T X Y"
  from at obtain w where rw: "ri_unary_image (ri_rep_image k) w G H T X Y" by (rule ri_unary_closureE)
  show "ri_unary_closure (ri_rep_image k) G H T Y X" by (rule ri_unary_closureI, rule ri_rep_unary_word_sym, fact rw)
next
  fix G H T X Y assume at: "ri_unary_closure (ri_rep_image k) G H T X Y"
  from at obtain w where rw: "ri_unary_image (ri_rep_image k) w G H T X Y" by (rule ri_unary_closureE)
  show "ri_nwss_obligations k (ri_unary_closure (ri_rep_image k)) G H T X Y" by (rule ri_rep_unary_word_obligations, fact rw)
qed

theorem ri_nwss_equiv_replication:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPRep P)) (ri_config_class G H T c (RIPRep Q))"
proof -
  note rp = ri_rep_config[OF cp]
  note rq = ri_rep_config[OF cq]
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cp]]
  have cz: "ri_config_rep G H T c RIPZero" by (rule ri_causal_rep_from_wf, fact cp, rule ri_proc_wf.WFZero, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  have zrel: "ri_nwss_equiv k G H T (ri_config_class G H T c RIPZero) (ri_config_class G H T c RIPZero)"
    by (rule ri_nwss_equiv_refl, rule ri_config_class_member, fact cz)
  have im: "ri_rep_image k G H T (ri_config_class G H T c (RIPPar (RIPRep P) RIPZero)) (ri_config_class G H T c (RIPPar (RIPRep Q) RIPZero))"
    by (rule ri_rep_imageI, fact cp, fact cq, fact cz, fact cz, fact rel, fact zrel)
  have pe: "ri_config_class G H T c (RIPPar (RIPRep P) RIPZero) = ri_config_class G H T c (RIPRep P)"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact rp, fact cz, rule ri_sc_par_unit, rule ri_config_rep_proc, fact rp)
  have qe: "ri_config_class G H T c (RIPPar (RIPRep Q) RIPZero) = ri_config_class G H T c (RIPRep Q)"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact rq, fact cz, rule ri_sc_par_unit, rule ri_config_rep_proc, fact rq)
  show ?thesis by (rule ri_nwss_equiv_greatest[where R="ri_unary_closure (ri_rep_image k)"], rule ri_rep_unary_nwss,
    rule ri_unary_closure_base, fact im[unfolded pe qe])
qed

theorem ri_root_nwss_replication:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_root_nwss k G T P Q"
  shows "ri_root_nwss k G T (RIPRep P) (RIPRep Q)"
proof -
  have cp: "ri_config_rep G Map.empty T ri_root_chart P" by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel)
  have cq: "ri_config_rep G Map.empty T ri_root_chart Q" by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel)
  show ?thesis unfolding ri_root_nwss_def ri_root_class_def
    by (rule ri_nwss_equiv_replication, fact cp, fact cq, fact rel[unfolded ri_root_nwss_def ri_root_class_def])
qed

end
