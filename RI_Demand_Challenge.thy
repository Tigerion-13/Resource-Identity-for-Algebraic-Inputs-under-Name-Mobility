theory RI_Demand_Challenge
  imports RI_Fresh_Name_Challenge RI_Semantic_Weak_BOut RI_Supplied_Demand_World_Completion
begin

text \<open>FV157 ChV: the provider and defender use the SAME concrete chart.
The enumeration is of resource indices, including distinct indices with equal subjects.\<close>
lemma ri_demand_challenge_rep_wf:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P"
    and dem_at: "ri_sem_demand_ok G H T d" and pay_at: "ri_sem_supply_ok G H T d v"
    and enum_at: "set zs = dom d"
  shows "ri_config_rep G H T c (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P)"
proof -
  have prov_at: "ri_config_rep G H T c (ri_demand_providers (ri_realize_demand c d) v zs)"
    by (rule ri_sem_provider_rep, rule ri_config_rep_world, fact cp, rule ri_config_rep_chart, fact cp,
        fact dem_at, fact pay_at, fact enum_at)
  note finite_at = ri_proc_wf_finite[OF ri_config_rep_proc[OF cp]]
  show ?thesis unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp,
        rule ri_proc_wf.WFPar, fact finite_at[THEN conjunct1], fact finite_at[THEN conjunct2],
        rule ri_config_rep_proc, fact prov_at, rule ri_config_rep_proc, fact cp)
qed

lemma ri_demand_challenge_orbit:
  fixes G :: "'d::fs ri_nctx"
  assumes orb_at: "ri_config_orbit G H T c P j Q"
    and dem_at: "ri_sem_demand_ok G H T d" and pay_at: "ri_sem_supply_ok G H T d v"
    and enum_z: "distinct zs" "set zs = dom d"
    and enum_w: "distinct ws" "set ws = dom d"
  shows "ri_config_orbit G H T c (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P)
    j (RIPPar (ri_demand_providers (ri_realize_demand j d) v ws) Q)"
proof -
  from orb_at obtain p where cp: "ri_config_rep G H T c P" and jq: "ri_config_rep G H T j Q"
    and refresh_at: "ri_chart_refresh G H T c j p" and sc_at: "ri_sc (ri_chart_env G H j) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  let ?A = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  let ?B = "ri_demand_providers (ri_realize_demand j d) v zs :: 'd ri_proc"
  let ?C = "ri_demand_providers (ri_realize_demand j d) v ws :: 'd ri_proc"
  have cr: "ri_config_rep G H T c (RIPPar ?A P)"
    by (rule ri_demand_challenge_rep_wf, fact cp, fact dem_at, fact pay_at, fact enum_z(2))
  have jr: "ri_config_rep G H T j (RIPPar ?C Q)"
    by (rule ri_demand_challenge_rep_wf, fact jq, fact dem_at, fact pay_at, fact enum_w(2))
  have joint_at: "ri_demand_joint_move G H T c d j d p"
    by (rule ri_demand_joint_chart_refresh, fact refresh_at, rule ri_config_rep_chart, fact cp, rule ri_config_rep_chart, fact jq)
  have sub_at: "set zs \<subseteq> dom d" unfolding enum_z(2) by (rule subset_refl)
  have raw_at: "(ri_demand_providers (ri_realize_demand j d) (ri_supply_move p v)
      (map (\<lambda>z. p \<bullet> z) zs) :: 'd ri_proc) = p \<bullet> ?A"
    by (rule ri_demand_alpha_providers, fact joint_at, fact refresh_at, fact dem_at, fact sub_at)
  have pay_eq: "ri_supply_move p v = v" by (rule ri_supply_move_refresh, fact refresh_at)
  have idx_eq: "(\<lambda>z::ri_vvar. p \<bullet> z) = id"
  proof (rule ext)
    fix z :: ri_vvar
    have fixed_at: "p \<bullet> z = z" by (rule ri_chart_refresh_value_fixed, fact refresh_at)
    show "p \<bullet> z = id z" by (simp only: fixed_at id_apply)
  qed
  have enum_eq: "map (\<lambda>z::ri_vvar. p \<bullet> z) zs = zs" unfolding idx_eq by simp
  have moved_at: "?B = p \<bullet> ?A" by (fact raw_at[unfolded pay_eq enum_eq])
  note finite_at = ri_proc_wf_finite[OF ri_config_rep_proc[OF jq]]
  have assn_at: "ri_demand_assignment (ri_chart_env G H j) T (ri_realize_demand j d) v"
    by (rule ri_sem_supply_realize[THEN iffD1], rule ri_config_rep_chart, fact jq, fact dem_at, fact pay_at)
  have sets_eq: "set zs = set ws" by (simp only: enum_z(2) enum_w(2))
  have sub_j: "set zs \<subseteq> dom (ri_realize_demand j d)" unfolding enum_z(2) ri_realize_demand_dom by (rule subset_refl)
  have sc_prov: "ri_sc (ri_chart_env G H j) T ?B ?C"
    by (rule ri_demand_providers_order, fact finite_at[THEN conjunct1], fact finite_at[THEN conjunct2],
        fact assn_at, fact enum_z(1), fact enum_w(1), fact sets_eq, fact sub_j)
  have sc_par: "ri_sc (ri_chart_env G H j) T (RIPPar ?B (p \<bullet> P)) (RIPPar ?C Q)"
    by (rule ri_sc.SCPar, fact sc_prov, fact sc_at)
  have sc_moved: "ri_sc (ri_chart_env G H j) T (p \<bullet> RIPPar ?A P) (RIPPar ?C Q)"
    unfolding ri_proc.perm_simps moved_at[symmetric] by (fact sc_par)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, fact cr, rule conjI, fact jr, rule exI[where x=p], rule conjI, fact refresh_at, fact sc_moved)
qed

definition ri_demand_challenge :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_demand_challenge G H T d v X Y \<longleftrightarrow>
    ri_sem_demand_ok G H T d \<and> ri_sem_supply_ok G H T d v \<and>
    (\<exists>c P zs. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P \<and>
      distinct zs \<and> set zs = dom d \<and>
      Y = ri_config_class G H T c (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P))"

lemma ri_demand_challengeI:
  assumes cp: "ri_config_rep G H T c P" and dem_at: "ri_sem_demand_ok G H T d"
    and pay_at: "ri_sem_supply_ok G H T d v" and enum_at: "distinct zs" "set zs = dom d"
  shows "ri_demand_challenge G H T d v (ri_config_class G H T c P)
    (ri_config_class G H T c (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P))"
  unfolding ri_demand_challenge_def
  by (rule conjI, fact dem_at, rule conjI, fact pay_at, rule exI[where x=c], rule exI[where x=P], rule exI[where x=zs],
      rule conjI, fact cp, rule conjI, rule refl, rule conjI, fact enum_at(1), rule conjI, fact enum_at(2), rule refl)

lemma ri_demand_challenge_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes ch_at: "ri_demand_challenge G H T d v X Y" and jq: "ri_config_rep G H T j Q"
    and x_at: "X = ri_config_class G H T j Q" and enum_w: "distinct ws" "set ws = dom d"
  shows "Y = ri_config_class G H T j (RIPPar (ri_demand_providers (ri_realize_demand j d) v ws) Q)"
proof -
  from ch_at obtain c P zs where dem_at: "ri_sem_demand_ok G H T d" and pay_at: "ri_sem_supply_ok G H T d v"
    and cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    and enum_z: "distinct zs" "set zs = dom d"
    and yy: "Y = ri_config_class G H T c (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P)"
    unfolding ri_demand_challenge_def by (elim conjE exE)
  have eq_at: "ri_config_class G H T c P = ri_config_class G H T j Q" by (rule trans, fact xx[symmetric], fact x_at)
  have orb_at: "ri_config_orbit G H T c P j Q" by (rule ri_config_class_eq[THEN iffD1], fact cp, fact jq, fact eq_at)
  have orb_new: "ri_config_orbit G H T c (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P)
      j (RIPPar (ri_demand_providers (ri_realize_demand j d) v ws) Q)"
    by (rule ri_demand_challenge_orbit, fact orb_at, fact dem_at, fact pay_at, fact enum_z(1), fact enum_z(2), fact enum_w(1), fact enum_w(2))
  show ?thesis unfolding yy
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), fact orb_new,
        rule ri_config_orbit_rep(2), fact orb_new, fact orb_new)
qed

lemma ri_demand_challenge_exists_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes xc: "X \<in> ri_config_carrier G H T" and dem_at: "ri_sem_demand_ok G H T d"
    and pay_at: "ri_sem_supply_ok G H T d v"
  shows "\<exists>!Y. ri_demand_challenge G H T d v X Y"
proof -
  from xc obtain c P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have finite_at: "finite (dom d)" by (fact dem_at[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  from ri_sem_provider_enum[OF finite_at] obtain zs where enum_at: "distinct zs" "set zs = dom d" by (elim exE conjE)
  let ?Y = "ri_config_class G H T c (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P)"
  have ch_at: "ri_demand_challenge G H T d v X ?Y" unfolding xx
    by (rule ri_demand_challengeI, fact cp, fact dem_at, fact pay_at, fact enum_at(1), fact enum_at(2))
  show ?thesis
  proof (rule ex1I[where a="?Y"], fact ch_at)
    fix Z :: "'d ri_conf_class"
    assume z_at: "ri_demand_challenge G H T d v X Z"
    show "Z = ?Y" by (rule ri_demand_challenge_rep, fact z_at, fact cp, fact xx, fact enum_at(1), fact enum_at(2))
  qed
qed

lemma ri_demand_challenge_completion:
  fixes G :: "'d::fs ri_nctx"
  assumes step_at: "ri_sem_demand_class_step k G H T X d Y"
    and discharge_at: "ri_sem_discharge G H T d v Y Z"
    and ch_at: "ri_demand_challenge G H T d v X A"
  shows "ri_sem_tau k G H T A Z"
proof -
  from ch_at obtain c P zs where dem_at: "ri_sem_demand_ok G H T d" and pay_at: "ri_sem_supply_ok G H T d v"
    and cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    and enum_at: "distinct zs" "set zs = dom d"
    and aa: "A = ri_config_class G H T c (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P)"
    unfolding ri_demand_challenge_def by (elim conjE exE)
  let ?P = "RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P"
  have cp_par: "ri_config_rep G H T c ?P"
    by (rule ri_demand_challenge_rep_wf, fact cp, fact dem_at, fact pay_at, fact enum_at(2))
  have ex_at: "\<exists>Q R. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
    Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q \<and>
    ri_sem_discharge_raw G H T d v c Q R \<and>
    ri_red k (ri_chart_env G H c) T ?P R \<and> Z = ri_config_class G H T c R"
    by (rule ri_sem_demand_discharge_completion, fact step_at, fact discharge_at, fact cp, fact xx, fact enum_at(1), fact enum_at(2))
  from ex_at obtain R where red_at: "ri_red k (ri_chart_env G H c) T ?P R" and zz: "Z = ri_config_class G H T c R"
    by (elim exE conjE)
  show ?thesis unfolding aa
    by (rule ri_sem_tau_rep[THEN iffD2], fact cp_par, rule exI[where x=R], rule conjI, fact red_at, fact zz)
qed

end
