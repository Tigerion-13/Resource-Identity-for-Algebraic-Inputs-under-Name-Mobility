theory RI_Semantic_Demand_Discharge
  imports RI_Semantic_Supply
begin

text \<open>Discharge-Signatures: for a fixed typed semantic demand and
admissible assignment, discharge is a function on configuration classes.
The witness is the original capture-avoiding process substitution graph.\<close>
definition ri_sem_discharge_raw :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_sem_discharge_raw G H T d v c P R \<longleftrightarrow>
    ri_proc_subst (ri_chart_env G H c) (ri_sem_demand_target G H T d)
      (ri_chart_env G H c) T id (ri_demand_subst (dom d) v) P R"

lemma ri_sem_discharge_raw_total:
  assumes world: "ri_world_wf G H T" and rep: "ri_dres_rep G H T d c P"
    and pay: "ri_sem_supply_ok G H T d v"
  shows "\<exists>R. ri_sem_discharge_raw G H T d v c P R"
proof -
  note d = ri_dres_rep_parts(1)[OF rep]
  note cp = ri_dres_rep_parts(2)[OF rep]
  note chart = ri_config_rep_chart[OF cp]
  have ok: "ri_demand_ok (ri_chart_env G H c) T (ri_realize_demand c d)"
    by (rule ri_sem_demand_realize_ok, fact chart, fact d)
  have assn: "ri_demand_assignment (ri_chart_env G H c) T (ri_realize_demand c d) v"
    by (rule ri_sem_supply_realize[THEN iffD1], fact chart, fact d, fact pay)
  have eq: "ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d) = ri_sem_demand_target G H T d"
    by (rule ri_sem_demand_target_realize, fact chart, fact d)
  have wf: "ri_proc_wf (ri_chart_env G H c) (ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d)) P"
    unfolding eq by (rule ri_config_rep_proc, fact cp)
  have ex: "\<exists>R. ri_proc_subst (ri_chart_env G H c) (ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d))
      (ri_chart_env G H c) T id (ri_demand_subst (dom (ri_realize_demand c d)) v) P R"
    by (rule ri_demand_full_total, fact ok, fact assn, fact wf, rule ri_world_finite_parts(3), fact world)
  show ?thesis unfolding ri_sem_discharge_raw_def by (fact ex[unfolded eq ri_realize_demand_dom])
qed

lemma ri_sem_discharge_raw_unique:
  assumes g: "ri_sem_discharge_raw G H T d v c P R" and h: "ri_sem_discharge_raw G H T d v c P S"
  shows "R = S"
  by (rule ri_proc_subst_unique, fact g[unfolded ri_sem_discharge_raw_def], fact h[unfolded ri_sem_discharge_raw_def])

lemma ri_sem_discharge_raw_endpoint:
  assumes world: "ri_world_wf G H T" and rep: "ri_dres_rep G H T d c P"
    and g: "ri_sem_discharge_raw G H T d v c P R"
  shows "ri_config_rep G H T c R"
  unfolding ri_config_rep_def
  by (rule conjI, fact world, rule conjI, rule ri_config_rep_chart, rule ri_dres_rep_parts(2), fact rep,
      rule ri_proc_subst_target, fact g[unfolded ri_sem_discharge_raw_def])

lemma ri_sem_discharge_raw_alpha:
  assumes a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e j Q"
    and m: "ri_demand_joint_move G H T c d j e p"
    and sc: "ri_sc (ri_chart_env G H j) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
    and g: "ri_sem_discharge_raw G H T d v c P R"
  shows "\<exists>S. ri_sem_discharge_raw G H T e (ri_supply_move p v) j Q S \<and> ri_config_orbit G H T c R j S"
  unfolding ri_sem_discharge_raw_def
  by (rule ri_demand_alpha_discharge_square, fact a, fact b, fact m, fact sc, fact g[unfolded ri_sem_discharge_raw_def])

lemma ri_sem_discharge_raw_orbit:
  assumes d: "ri_sem_demand_ok G H T d"
    and orb: "ri_config_orbit G H (ri_sem_demand_target G H T d) c P j Q"
    and g: "ri_sem_discharge_raw G H T d v c P R"
  shows "\<exists>S. ri_sem_discharge_raw G H T d v j Q S \<and> ri_config_orbit G H T c R j S"
proof -
  from orb obtain p where cp: "ri_config_rep G H (ri_sem_demand_target G H T d) c P"
    and jq: "ri_config_rep G H (ri_sem_demand_target G H T d) j Q"
    and refresh: "ri_chart_refresh G H (ri_sem_demand_target G H T d) c j p"
    and sc: "ri_sc (ri_chart_env G H j) (ri_sem_demand_target G H T d) (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have a: "ri_dres_rep G H T d c P" unfolding ri_dres_rep_def by (rule conjI, fact d, fact cp)
  have b: "ri_dres_rep G H T d j Q" unfolding ri_dres_rep_def by (rule conjI, fact d, fact jq)
  have m: "ri_demand_joint_move G H T c d j d p"
    by (rule ri_demand_joint_chart_refresh, fact refresh, rule ri_config_rep_chart, fact cp, rule ri_config_rep_chart, fact jq)
  have ex: "\<exists>S. ri_sem_discharge_raw G H T d (ri_supply_move p v) j Q S \<and> ri_config_orbit G H T c R j S"
    by (rule ri_sem_discharge_raw_alpha, fact a, fact b, fact m, fact sc, fact g)
  have same: "ri_supply_move p v = v" by (rule ri_supply_move_refresh, fact refresh)
  show ?thesis by (fact ex[unfolded same])
qed

definition ri_sem_discharge :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_sem_discharge G H T d v X Y \<longleftrightarrow>
    ri_world_wf G H T \<and> ri_sem_supply_ok G H T d v \<and>
    (\<exists>c P R. ri_dres_rep G H T d c P \<and> X = ri_config_class G H (ri_sem_demand_target G H T d) c P \<and>
      ri_sem_discharge_raw G H T d v c P R \<and> Y = ri_config_class G H T c R)"

lemma ri_sem_dischargeI:
  assumes world: "ri_world_wf G H T" and pay: "ri_sem_supply_ok G H T d v"
    and rep: "ri_dres_rep G H T d c P" and g: "ri_sem_discharge_raw G H T d v c P R"
  shows "ri_sem_discharge G H T d v (ri_config_class G H (ri_sem_demand_target G H T d) c P) (ri_config_class G H T c R)"
  unfolding ri_sem_discharge_def
  by (rule conjI, fact world, rule conjI, fact pay, rule exI[where x=c], rule exI[where x=P], rule exI[where x=R],
      rule conjI, fact rep, rule conjI, rule refl, rule conjI, fact g, rule refl)

lemma ri_sem_discharge_rep:
  assumes h: "ri_sem_discharge G H T d v X Y" and rep: "ri_dres_rep G H T d j Q"
    and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) j Q"
  shows "\<exists>S. ri_sem_discharge_raw G H T d v j Q S \<and> Y = ri_config_class G H T j S"
proof -
  from h obtain c P R where a: "ri_dres_rep G H T d c P"
    and xx: "X = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    and graph: "ri_sem_discharge_raw G H T d v c P R" and y: "Y = ri_config_class G H T c R"
    unfolding ri_sem_discharge_def by (elim conjE exE)
  have eq: "ri_config_class G H (ri_sem_demand_target G H T d) c P = ri_config_class G H (ri_sem_demand_target G H T d) j Q"
    by (rule trans, fact xx[symmetric], fact x)
  have orb: "ri_config_orbit G H (ri_sem_demand_target G H T d) c P j Q"
    by (rule ri_config_class_eq[THEN iffD1], rule ri_dres_rep_parts(2), fact a, rule ri_dres_rep_parts(2), fact rep, fact eq)
  have ex: "\<exists>S. ri_sem_discharge_raw G H T d v j Q S \<and> ri_config_orbit G H T c R j S"
    by (rule ri_sem_discharge_raw_orbit, rule ri_dres_rep_parts(1), fact a, fact orb, fact graph)
  from ex obtain S where s: "ri_sem_discharge_raw G H T d v j Q S" and out_orbit: "ri_config_orbit G H T c R j S" by (elim exE conjE)
  have same: "ri_config_class G H T c R = ri_config_class G H T j S"
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), fact out_orbit, rule ri_config_orbit_rep(2), fact out_orbit, fact out_orbit)
  show ?thesis by (rule exI[where x=S], rule conjI, fact s, rule trans, fact y, fact same)
qed

lemma ri_sem_discharge_target:
  assumes h: "ri_sem_discharge G H T d v X Y"
  shows "Y \<in> ri_config_carrier G H T"
proof -
  from h obtain c P R where world: "ri_world_wf G H T" and a: "ri_dres_rep G H T d c P"
    and graph: "ri_sem_discharge_raw G H T d v c P R" and y: "Y = ri_config_class G H T c R"
    unfolding ri_sem_discharge_def by (elim conjE exE)
  show ?thesis unfolding y by (rule ri_config_class_member, rule ri_sem_discharge_raw_endpoint, fact world, fact a, fact graph)
qed

lemma ri_sem_discharge_total:
  assumes world: "ri_world_wf G H T" and d: "ri_sem_demand_ok G H T d"
    and pay: "ri_sem_supply_ok G H T d v" and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
  shows "\<exists>Y. ri_sem_discharge G H T d v X Y"
proof -
  from x obtain c P where cp: "ri_config_rep G H (ri_sem_demand_target G H T d) c P"
    and eq: "X = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have rep: "ri_dres_rep G H T d c P" unfolding ri_dres_rep_def by (rule conjI, fact d, fact cp)
  have ex: "\<exists>R. ri_sem_discharge_raw G H T d v c P R" by (rule ri_sem_discharge_raw_total, fact world, fact rep, fact pay)
  from ex obtain R where g: "ri_sem_discharge_raw G H T d v c P R" by (elim exE)
  show ?thesis unfolding eq by (rule exI[where x="ri_config_class G H T c R"], rule ri_sem_dischargeI, fact world, fact pay, fact rep, fact g)
qed

lemma ri_sem_discharge_unique:
  assumes h: "ri_sem_discharge G H T d v X Y" and k: "ri_sem_discharge G H T d v X Z"
  shows "Y = Z"
proof -
  from h obtain c P R where rep: "ri_dres_rep G H T d c P" and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    and g: "ri_sem_discharge_raw G H T d v c P R" and y: "Y = ri_config_class G H T c R"
    unfolding ri_sem_discharge_def by (elim conjE exE)
  have ex: "\<exists>S. ri_sem_discharge_raw G H T d v c P S \<and> Z = ri_config_class G H T c S"
    by (rule ri_sem_discharge_rep, fact k, fact rep, fact x)
  from ex obtain S where s: "ri_sem_discharge_raw G H T d v c P S" and z: "Z = ri_config_class G H T c S" by (elim exE conjE)
  have eq: "R = S" by (rule ri_sem_discharge_raw_unique, fact g, fact s)
  show ?thesis unfolding y z eq by (rule refl)
qed

lemma ri_sem_discharge_exists_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes world: "ri_world_wf G H T" and d: "ri_sem_demand_ok G H T d"
    and pay: "ri_sem_supply_ok G H T d v" and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
  shows "\<exists>!Y. ri_sem_discharge G H T d v X Y"
proof -
  have ex: "\<exists>Y. ri_sem_discharge G H T d v X Y" by (rule ri_sem_discharge_total, fact world, fact d, fact pay, fact x)
  from ex obtain Y where y: "ri_sem_discharge G H T d v X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y])
    show "ri_sem_discharge G H T d v X Y" by (fact y)
  next
    fix Z :: "'d ri_conf_class"
    assume z: "ri_sem_discharge G H T d v X Z"
    show "Z = Y" by (rule ri_sem_discharge_unique, fact z, fact y)
  qed
qed

lemma ri_sem_discharge_supply_agree:
  assumes h: "ri_sem_discharge G H T d v X Y"
    and eq: "\<And>z. z \<in> dom d \<Longrightarrow> v z = w z"
  shows "ri_sem_discharge G H T d w X Y"
proof -
  from h obtain c P R where world: "ri_world_wf G H T" and pay: "ri_sem_supply_ok G H T d v"
    and rep: "ri_dres_rep G H T d c P" and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    and g: "ri_sem_discharge_raw G H T d v c P R" and y: "Y = ri_config_class G H T c R"
    unfolding ri_sem_discharge_def by (elim conjE exE)
  have subeq: "ri_demand_subst (dom d) v = ri_demand_subst (dom d) w"
  proof (rule ri_demand_subst_on_agree)
    fix z :: ri_vvar assume mem: "z \<in> dom d"
    show "v z = w z" by (rule eq, fact mem)
  qed
  have graph: "ri_sem_discharge_raw G H T d w c P R" unfolding ri_sem_discharge_raw_def by (fact g[unfolded ri_sem_discharge_raw_def subeq])
  have pay_w: "ri_sem_supply_ok G H T d w"
  proof (rule ri_sem_supply_agree[where v=v])
    show "ri_sem_supply_ok G H T d v" by (fact pay)
  next
    fix z :: ri_vvar
    assume z_dom: "z \<in> dom d"
    show "v z = w z" by (rule eq, fact z_dom)
  qed
  have discharge_at: "ri_sem_discharge G H T d w
      (ri_config_class G H (ri_sem_demand_target G H T d) c P)
      (ri_config_class G H T c R)"
    by (rule ri_sem_dischargeI, fact world, fact pay_w, fact rep, fact graph)
  show ?thesis unfolding x y by (fact discharge_at)
qed

text \<open>The second half of Demand-Alpha-Discharge: use the *same*
alpha witness on the assignment and derivative. The result is equality
in the base configuration carrier, not an extra transition rule.\<close>
lemma ri_sem_discharge_alpha:
  assumes h: "ri_sem_discharge G H T d v (ri_config_class G H (ri_sem_demand_target G H T d) c P) Y"
    and a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e j Q"
    and m: "ri_demand_joint_move G H T c d j e p"
    and sc: "ri_sc (ri_chart_env G H j) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
  shows "ri_sem_discharge G H T e (ri_supply_move p v) (ri_config_class G H (ri_sem_demand_target G H T e) j Q) Y"
proof -
  have world: "ri_world_wf G H T" by (fact h[unfolded ri_sem_discharge_def, THEN conjunct1])
  have pay: "ri_sem_supply_ok G H T d v" by (fact h[unfolded ri_sem_discharge_def, THEN conjunct2, THEN conjunct1])
  have ex: "\<exists>R. ri_sem_discharge_raw G H T d v c P R \<and> Y = ri_config_class G H T c R"
    by (rule ri_sem_discharge_rep, fact h, fact a, rule refl)
  from ex obtain R where g: "ri_sem_discharge_raw G H T d v c P R" and y: "Y = ri_config_class G H T c R" by (elim exE conjE)
  have ex2: "\<exists>S. ri_sem_discharge_raw G H T e (ri_supply_move p v) j Q S \<and> ri_config_orbit G H T c R j S"
    by (rule ri_sem_discharge_raw_alpha, fact a, fact b, fact m, fact sc, fact g)
  from ex2 obtain S where s: "ri_sem_discharge_raw G H T e (ri_supply_move p v) j Q S" and out_orbit: "ri_config_orbit G H T c R j S" by (elim exE conjE)
  have eq: "Y = ri_config_class G H T j S"
    by (rule trans, fact y, rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), fact out_orbit, rule ri_config_orbit_rep(2), fact out_orbit, fact out_orbit)
  show ?thesis unfolding eq by (rule ri_sem_dischargeI, fact world, rule ri_sem_supply_transport, fact pay, fact m, fact b, fact s)
qed

end
