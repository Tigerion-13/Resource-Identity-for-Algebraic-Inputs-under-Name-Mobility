theory RI_Promotion_Demand_Challenge
  imports RI_NWSS_Promotion_Seven_Fields
begin

text \<open>Promotion changes the semantic subject of each row, not the
resource index or the supply. Discharge and challenge are transported on
one normalized chart with the original concrete witnesses.\<close>
lemma ri_prom_supply_forward:
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and pay_at: "ri_sem_supply_ok (G(n := Some K)) H T d v"
  shows "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h d) v"
  unfolding ri_sem_supply_ok_def
proof (intro allI impI)
  fix z u assume row_at: "ri_prom_demand n h d z = Some u"
  have old_row: "d z = Some (ri_prom_ref n h u)"
  proof (cases "d z")
    case None
    then show ?thesis using row_at unfolding ri_prom_demand_def by simp
  next
    case (Some w)
    have eq_at: "ri_prom_ref n h w = u" using row_at unfolding ri_prom_demand_def Some by simp
    have eq_move: "ri_prom_ref n h (ri_prom_ref n h w) = ri_prom_ref n h u"
      by (rule arg_cong, fact eq_at)
    have ww: "w = ri_prom_ref n h u" by (fact eq_move[unfolded ri_prom_ref_invol])
    show ?thesis unfolding Some ww by (rule refl)
  qed
  obtain D where kind_at: "ri_ref_kind (G(n := Some K)) H (ri_prom_ref n h u) = Some (RIValueKind D)"
    and adm_at: "ri_value_adm T (v z) D" using ri_sem_supply_row[OF pay_at old_row] by (elim exE conjE)
  have eq_at: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h (ri_prom_ref n h u)) = ri_ref_kind (G(n := Some K)) H (ri_prom_ref n h u)"
    by (rule ri_prom_ref_kind, fact nf, fact hf)
  have new_kind: "ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D)"
    by (rule trans, fact eq_at[unfolded ri_prom_ref_invol], fact kind_at)
  show "\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
    by (rule exI[where x=D], rule conjI, fact new_kind, fact adm_at)
qed

lemma ri_prom_supply_iff:
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
  shows "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h d) v \<longleftrightarrow> ri_sem_supply_ok (G(n := Some K)) H T d v"
proof (rule iffI)
  assume new_at: "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h d) v"
  show "ri_sem_supply_ok (G(n := Some K)) H T d v"
    unfolding ri_sem_supply_ok_def
  proof (intro allI impI)
    fix z u assume row_at: "d z = Some u"
    have new_row: "ri_prom_demand n h d z = Some (ri_prom_ref n h u)" unfolding ri_prom_demand_def row_at by simp
    obtain D where kind_at: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h u) = Some (RIValueKind D)"
      and adm_at: "ri_value_adm T (v z) D" using ri_sem_supply_row[OF new_at new_row] by (elim exE conjE)
    have eq_at: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h u) = ri_ref_kind (G(n := Some K)) H u"
      by (rule ri_prom_ref_kind, fact nf, fact hf)
    show "\<exists>D. ri_ref_kind (G(n := Some K)) H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      by (rule exI[where x=D], rule conjI, fact kind_at[unfolded eq_at], fact adm_at)
  qed
next
  assume old_at: "ri_sem_supply_ok (G(n := Some K)) H T d v"
  show "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h d) v"
    by (rule ri_prom_supply_forward, fact nf, fact hf, fact old_at)
qed

lemma ri_prom_demand_discharge_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes prom_at: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U"
    and dis_at: "ri_sem_discharge (G(n := Some K)) H T d v X Y"
  shows "\<exists>V. ri_sem_discharge G (H(h := Some K)) T (ri_prom_demand n h d) v U V \<and>
    ri_promotion G H T n h K Y V"
proof -
  from prom_at obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and norm_at: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H (ri_sem_demand_target (G(n := Some K)) H T d) c P"
    and xx: "X = ri_config_class (G(n := Some K)) H (ri_sem_demand_target (G(n := Some K)) H T d) c P"
    and uu: "U = ri_config_class G (H(h := Some K)) (ri_sem_demand_target (G(n := Some K)) H T d) c P"
    unfolding ri_promotion_def by (elim conjE exE)
  from dis_at obtain j Q where old_world: "ri_world_wf (G(n := Some K)) H T"
    and old_pay: "ri_sem_supply_ok (G(n := Some K)) H T d v"
    and old_rep: "ri_dres_rep (G(n := Some K)) H T d j Q"
    unfolding ri_sem_discharge_def by (elim exE conjE)
  have old_ok: "ri_sem_demand_ok (G(n := Some K)) H T d" by (rule ri_dres_rep_parts(1), fact old_rep)
  have rp: "ri_dres_rep (G(n := Some K)) H T d c P" unfolding ri_dres_rep_def by (rule conjI, fact old_ok, fact cp)
  have ex_at: "\<exists>S. ri_sem_discharge_raw (G(n := Some K)) H T d v c P S \<and> Y = ri_config_class (G(n := Some K)) H T c S"
    by (rule ri_sem_discharge_rep, fact dis_at, fact rp, fact xx)
  from ex_at obtain S where raw_at: "ri_sem_discharge_raw (G(n := Some K)) H T d v c P S"
    and yy: "Y = ri_config_class (G(n := Some K)) H T c S" by (elim exE conjE)
  have sp: "ri_config_rep (G(n := Some K)) H T c S"
    by (rule ri_sem_discharge_raw_endpoint, fact old_world, fact rp, fact raw_at)
  have new_sp: "ri_config_rep G (H(h := Some K)) T c S"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact sp)
  have new_world: "ri_world_wf G (H(h := Some K)) T" by (rule ri_config_rep_world, fact new_sp)
  have new_pay: "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h d) v"
    by (rule ri_prom_supply_forward, fact nf, fact hf, fact old_pay)
  have new_rp: "ri_dres_rep G (H(h := Some K)) T (ri_prom_demand n h d) c P"
    by (rule ri_prom_dres_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact rp)
  have env_eq: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact nf, fact hf, fact norm_at, rule ri_config_rep_chart, fact cp)
  have tgt_eq: "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d) = ri_sem_demand_target (G(n := Some K)) H T d"
    by (rule ri_prom_demand_target, fact nf, fact hf)
  have new_raw: "ri_sem_discharge_raw G (H(h := Some K)) T (ri_prom_demand n h d) v c P S"
    unfolding ri_sem_discharge_raw_def env_eq tgt_eq ri_prom_demand_dom by (fact raw_at[unfolded ri_sem_discharge_raw_def])
  let ?V = "ri_config_class G (H(h := Some K)) T c S"
  have new_dis: "ri_sem_discharge G (H(h := Some K)) T (ri_prom_demand n h d) v U ?V"
  proof -
    have dis_mid: "ri_sem_discharge G (H(h := Some K)) T (ri_prom_demand n h d) v
      (ri_config_class G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d)) c P) ?V"
      by (rule ri_sem_dischargeI, fact new_world, fact new_pay, fact new_rp, fact new_raw)
    show ?thesis unfolding uu by (fact dis_mid[unfolded tgt_eq])
  qed
  have end_prom: "ri_promotion G H T n h K Y ?V" unfolding yy
    by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact sp)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_dis, fact end_prom)
qed

lemma ri_prom_demand_challenge_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes prom_at: "ri_promotion G H T n h K X U"
    and ch_at: "ri_demand_challenge (G(n := Some K)) H T d v X Y"
  shows "\<exists>V. ri_demand_challenge G (H(h := Some K)) T (ri_prom_demand n h d) v U V \<and>
    ri_promotion G H T n h K Y V"
proof -
  from prom_at obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and norm_at: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P" unfolding ri_promotion_def by (elim conjE exE)
  from ch_at obtain zs where old_ok: "ri_sem_demand_ok (G(n := Some K)) H T d"
    and old_pay: "ri_sem_supply_ok (G(n := Some K)) H T d v" and enum_at: "distinct zs" "set zs = dom d"
    unfolding ri_demand_challenge_def by (elim exE conjE)
  let ?Q = "RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P"
  have yy: "Y = ri_config_class (G(n := Some K)) H T c ?Q"
    by (rule ri_demand_challenge_rep, fact ch_at, fact cp, fact xx, fact enum_at(1), fact enum_at(2))
  have cq: "ri_config_rep (G(n := Some K)) H T c ?Q"
    by (rule ri_demand_challenge_rep_wf, fact cp, fact old_ok, fact old_pay, fact enum_at(2))
  have new_cp: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact cp)
  have new_ok: "ri_sem_demand_ok G (H(h := Some K)) T (ri_prom_demand n h d)"
    by (rule ri_prom_demand_ok_iff[THEN iffD2], fact nf, fact hf, fact old_ok)
  have new_pay: "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h d) v"
    by (rule ri_prom_supply_forward, fact nf, fact hf, fact old_pay)
  have new_enum: "set zs = dom (ri_prom_demand n h d)" unfolding ri_prom_demand_dom by (fact enum_at(2))
  have real_eq: "ri_realize_demand c (ri_prom_demand n h d) = ri_realize_demand c d"
    by (rule ri_prom_demand_realize, fact norm_at)
  let ?V = "ri_config_class G (H(h := Some K)) T c ?Q"
  have new_ch: "ri_demand_challenge G (H(h := Some K)) T (ri_prom_demand n h d) v U ?V"
  proof -
    have ch_mid: "ri_demand_challenge G (H(h := Some K)) T (ri_prom_demand n h d) v
      (ri_config_class G (H(h := Some K)) T c P)
      (ri_config_class G (H(h := Some K)) T c (RIPPar (ri_demand_providers (ri_realize_demand c (ri_prom_demand n h d)) v zs) P))"
      by (rule ri_demand_challengeI, fact new_cp, fact new_ok, fact new_pay, fact enum_at(1), fact new_enum)
    show ?thesis unfolding uu by (fact ch_mid[unfolded real_eq])
  qed
  have end_prom: "ri_promotion G H T n h K Y ?V" unfolding yy
    by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_ch, fact end_prom)
qed

end
