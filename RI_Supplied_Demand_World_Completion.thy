theory RI_Supplied_Demand_World_Completion
  imports RI_Demand_World_Providers
begin

text \<open>Transport the concrete completion witness, including its original
reduction. Both worlds use the same demand indices, assignment, and
actual Q,R up to the prescribed realizing permutation.\<close>
lemma ri_supplied_demand_completion_world:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_sem_demand_class_step k G H T X d Y"
    and discharge: "ri_sem_discharge G H T d v Y Z"
    and cp: "ri_config_rep G H T c P" and x: "X = ri_config_class G H T c P"
    and zs: "distinct zs" "set zs = dom d"
    and iso: "ri_world_iso G H J L f g" and j: "ri_chart_ok J L j"
    and p: "ri_iso_realizes G H f g c j p"
  shows "\<exists>Q R.
    ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
    Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q \<and>
    ri_sem_discharge_raw G H T d v c Q R \<and>
    ri_red k (ri_chart_env G H c) T (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P) R \<and>
    Z = ri_config_class G H T c R \<and>
    ri_lts k (ri_chart_env J L j) T (p \<bullet> P) (RIADemand (ri_realize_demand j (ri_iso_demand f g d))) (p \<bullet> Q) \<and>
    ri_sem_discharge_raw J L T (ri_iso_demand f g d) v j (p \<bullet> Q) (p \<bullet> R) \<and>
    ri_red k (ri_chart_env J L j) T (RIPPar (ri_demand_providers (ri_realize_demand j (ri_iso_demand f g d)) v zs) (p \<bullet> P)) (p \<bullet> R) \<and>
    ri_world_action G H (ri_sem_demand_target G H T d) J L f g Y
      (ri_config_class J L (ri_sem_demand_target J L T (ri_iso_demand f g d)) j (p \<bullet> Q)) \<and>
    ri_world_action G H T J L f g Z (ri_config_class J L T j (p \<bullet> R))"
proof -
  have ok: "ri_sem_demand_ok G H T d" by (fact st[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have ex: "\<exists>Q R. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
    Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q \<and>
    ri_sem_discharge_raw G H T d v c Q R \<and>
    ri_red k (ri_chart_env G H c) T (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P) R \<and>
    Z = ri_config_class G H T c R"
    by (rule ri_sem_demand_discharge_completion, fact st, fact discharge, fact cp, fact x, fact zs(1), fact zs(2))
  from ex obtain Q R where step: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    and raw: "ri_sem_discharge_raw G H T d v c Q R"
    and red: "ri_red k (ri_chart_env G H c) T (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P) R"
    and z: "Z = ri_config_class G H T c R" by (elim exE conjE)
  let ?e = "ri_iso_demand f g d"
  let ?A = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  let ?B = "ri_demand_providers (ri_realize_demand j ?e) v zs :: 'd ri_proc"
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L j" by (rule ri_iso_realizes_env, fact iso, fact p, fact c, fact j)
  have vals: "p \<bullet> T = T" by (rule ri_name_only_values, rule ri_iso_realizes_only, fact p)
  have lbl: "ri_demand_move p (ri_realize_demand c d) = ri_realize_demand j ?e"
    by (rule ri_iso_realize_demand, fact p, fact ok)
  have step0: "ri_lts k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P)
      (ri_action_move p (RIADemand (ri_realize_demand c d))) (p \<bullet> Q)"
    by (rule ri_lts_move_forward, fact step)
  have step1: "ri_lts k (ri_chart_env J L j) T (p \<bullet> P) (RIADemand (ri_realize_demand j ?e)) (p \<bullet> Q)"
    by (fact step0[unfolded env vals ri_action_move.simps lbl])
  have graph1: "ri_sem_discharge_raw J L T ?e v j (p \<bullet> Q) (p \<bullet> R)"
    by (rule ri_sem_discharge_raw_world, fact iso, fact ok, fact c, fact j, fact p, fact raw)
  have sub: "set zs \<subseteq> dom d" unfolding zs(2) by (rule subset_refl)
  have prov: "?B = p \<bullet> ?A" by (rule ri_sem_provider_raw_world, fact p, fact ok, fact sub)
  have red0: "ri_red k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> RIPPar ?A P) (p \<bullet> R)"
    by (rule ri_red_perm_forward, fact red)
  have red1: "ri_red k (ri_chart_env J L j) T (RIPPar ?B (p \<bullet> P)) (p \<bullet> R)"
    by (fact red0[unfolded env vals ri_proc.perm_simps prov[symmetric]])
  have cq: "ri_config_rep G H (ri_sem_demand_target G H T d) c Q" by (rule ri_sem_demand_endpoint, fact cp, fact ok, fact step)
  have dr: "ri_dres_rep G H T d c Q" unfolding ri_dres_rep_def by (rule conjI, fact ok, fact cq)
  have cr: "ri_config_rep G H T c R" by (rule ri_sem_discharge_raw_endpoint, fact world, fact dr, fact raw)
  have tgt: "ri_sem_demand_target J L T ?e = ri_sem_demand_target G H T d" by (rule ri_iso_demand_target, fact iso, fact ok)
  have aq: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g Y
      (ri_config_class J L (ri_sem_demand_target J L T ?e) j (p \<bullet> Q))"
    unfolding tgt y by (rule ri_world_action_intro, fact iso, fact cq, fact j, fact p)
  have ar: "ri_world_action G H T J L f g Z (ri_config_class J L T j (p \<bullet> R))"
    unfolding z by (rule ri_world_action_intro, fact iso, fact cr, fact j, fact p)
  show ?thesis by (rule exI[where x=Q], rule exI[where x=R], rule conjI, fact step,
      rule conjI, fact y, rule conjI, fact raw, rule conjI, fact red, rule conjI, fact z,
      rule conjI, fact step1, rule conjI, fact graph1, rule conjI, fact red1, rule conjI, fact aq, fact ar)
qed

end
