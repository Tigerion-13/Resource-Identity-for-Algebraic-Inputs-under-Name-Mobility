theory RI_NWSS_Promotion_VIn
  imports RI_Promotion_Demand_Challenge
begin

lemma ri_nwss_prom_vin_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_vin_at k (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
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
  have obs_at: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have vin_at: "ri_nwss_vin_at k R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_obligations_parts(3), fact obs_at)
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
      ri_sem_tau_star k G (H(h := Some K)) T C Z \<and> ri_nwss_prom_image R G (H(h := Some K)) T B Z"
    by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=Z], rule conjI, fact new_dis,
        rule conjI, fact new_ch, rule conjI, fact new_path, rule ri_nwss_prom_imageI, fact rel_end, fact pb, fact pz)
qed

lemma ri_nwss_prom_image_vin:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_prom_image R G J T U V"
  shows "ri_nwss_vin_at k (ri_nwss_prom_image R) G J T U V"
proof (cases "R G J T U V")
  case True
  have obs_at: "ri_nwss_obligations k R G J T U V" by (rule ri_nwss_parts(4), fact family_at, fact True)
  show ?thesis by (rule ri_nwss_vin_mono, rule ri_nwss_prom_image_includes, assumption,
      rule ri_nwss_obligations_parts(3), fact obs_at)
next
  case False
  have ex_at: "\<exists>H n h K X Y. J = H(h := Some K) \<and> R (G(n := Some K)) H T X Y \<and>
      ri_promotion G H T n h K X U \<and> ri_promotion G H T n h K Y V"
    using pair_at False unfolding ri_nwss_prom_image_def by blast
  from ex_at obtain H n h K X Y where jeq: "J = H(h := Some K)" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V" by (elim exE conjE)
  show ?thesis unfolding jeq by (rule ri_nwss_prom_vin_field, fact family_at, fact rel_at, fact px, fact py)
qed

end
