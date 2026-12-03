theory RI_Supplied_Demand_Alpha
  imports RI_Semantic_Providers
begin

text \<open>Supply matching is indexed by the actual derivative transport,
not by an existential subject-preserving bijection unrelated to it.
Assignments outside the demand domain carry no information.\<close>
lemma ri_supply_correspondence:
  assumes m: "ri_demand_joint_move G H T c d j e p"
    and rows: "\<And>z. z \<in> dom d \<Longrightarrow> w (p \<bullet> z) = v z"
    and y: "y \<in> dom e"
  shows "ri_supply_move p v y = w y"
proof -
  have im: "(\<lambda>z::ri_vvar. p \<bullet> z) ` dom d = dom e" by (rule ri_demand_joint_dom, fact m)
  have mem: "y \<in> (\<lambda>z::ri_vvar. p \<bullet> z) ` dom d" by (fact y[unfolded im[symmetric]])
  from mem obtain z where z: "z \<in> dom d" and eq: "y = p \<bullet> z" by (elim imageE)
  have row: "w (p \<bullet> z) = v z" by (rule rows, fact z)
  show ?thesis unfolding eq ri_supply_move_at by (fact row[symmetric])
qed

lemma ri_sem_discharge_alpha_assignment:
  assumes h: "ri_sem_discharge G H T d v (ri_config_class G H (ri_sem_demand_target G H T d) c P) Y"
    and a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e j Q"
    and m: "ri_demand_joint_move G H T c d j e p"
    and sc: "ri_sc (ri_chart_env G H j) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
    and rows: "\<And>z. z \<in> dom d \<Longrightarrow> w (p \<bullet> z) = v z"
  shows "ri_sem_discharge G H T e w (ri_config_class G H (ri_sem_demand_target G H T e) j Q) Y"
proof -
  have out: "ri_sem_discharge G H T e (ri_supply_move p v) (ri_config_class G H (ri_sem_demand_target G H T e) j Q) Y"
    by (rule ri_sem_discharge_alpha, fact h, fact a, fact b, fact m, fact sc)
  show ?thesis
  proof (rule ri_sem_discharge_supply_agree, fact out)
    fix y :: ri_vvar assume y: "y \<in> dom e"
    show "ri_supply_move p v y = w y"
    proof (rule ri_supply_correspondence, fact m)
      fix z :: ri_vvar assume z: "z \<in> dom d"
      show "w (p \<bullet> z) = v z" by (rule rows, fact z)
    next
      show "y \<in> dom e" by (fact y)
    qed
  qed
qed

lemma ri_sem_discharge_alpha_equal:
  assumes h: "ri_sem_discharge G H T d v X Y" and k: "ri_sem_discharge G H T e w Z U"
    and a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e j Q"
    and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    and z: "Z = ri_config_class G H (ri_sem_demand_target G H T e) j Q"
    and m: "ri_demand_joint_move G H T c d j e p"
    and sc: "ri_sc (ri_chart_env G H j) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
    and rows: "\<And>i. i \<in> dom d \<Longrightarrow> w (p \<bullet> i) = v i"
  shows "Y = U"
proof -
  have out: "ri_sem_discharge G H T e w (ri_config_class G H (ri_sem_demand_target G H T e) j Q) Y"
  proof (rule ri_sem_discharge_alpha_assignment, fact h[unfolded x], fact a, fact b, fact m, fact sc)
    fix i :: ri_vvar assume i: "i \<in> dom d"
    show "w (p \<bullet> i) = v i" by (rule rows, fact i)
  qed
  show ?thesis by (rule ri_sem_discharge_unique, fact out, fact k[unfolded z])
qed

text \<open>Operational consumer of the quotient discharge: the actual
source representative and enumeration are prescribed. The reduction is
one original ri_red step, not an abstract completion postulate.\<close>
lemma ri_sem_demand_discharge_completion:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_sem_demand_class_step k G H T X d Y"
    and out: "ri_sem_discharge G H T d v Y Z"
    and cp: "ri_config_rep G H T c P" and x: "X = ri_config_class G H T c P"
    and zs: "distinct zs" "set zs = dom d"
  shows "\<exists>Q R. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
    Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q \<and>
    ri_sem_discharge_raw G H T d v c Q R \<and>
    ri_red k (ri_chart_env G H c) T (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P) R \<and>
    Z = ri_config_class G H T c R"
proof -
  have d: "ri_sem_demand_ok G H T d" by (fact st[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have pay: "ri_sem_supply_ok G H T d v" by (fact out[unfolded ri_sem_discharge_def, THEN conjunct2, THEN conjunct1])
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have ex: "\<exists>Q. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
    Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    by (rule ri_sem_demand_class_step_rep[THEN iffD1], fact cp, fact d, fact st[unfolded x])
  from ex obtain Q where step: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q" by (elim exE conjE)
  have cq: "ri_config_rep G H (ri_sem_demand_target G H T d) c Q" by (rule ri_sem_demand_endpoint, fact cp, fact d, fact step)
  have rep: "ri_dres_rep G H T d c Q" unfolding ri_dres_rep_def by (rule conjI, fact d, fact cq)
  have ex2: "\<exists>R. ri_sem_discharge_raw G H T d v c Q R \<and> Z = ri_config_class G H T c R"
    by (rule ri_sem_discharge_rep, fact out, fact rep, fact y)
  from ex2 obtain R where g: "ri_sem_discharge_raw G H T d v c Q R" and z: "Z = ri_config_class G H T c R" by (elim exE conjE)
  have assn: "ri_demand_assignment (ri_chart_env G H c) T (ri_realize_demand c d) v"
    by (rule ri_sem_supply_realize[THEN iffD1], fact chart, fact d, fact pay)
  have eq: "ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d) = ri_sem_demand_target G H T d"
    by (rule ri_sem_demand_target_realize, fact chart, fact d)
  have sets: "set zs = dom (ri_realize_demand c d)" unfolding ri_realize_demand_dom by (fact zs(2))
  have graph: "ri_proc_subst (ri_chart_env G H c) (ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d))
      (ri_chart_env G H c) T id (ri_demand_subst (dom (ri_realize_demand c d)) v) Q R"
    unfolding eq ri_realize_demand_dom by (fact g[unfolded ri_sem_discharge_raw_def])
  have red: "ri_red k (ri_chart_env G H c) T (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P) R"
    by (rule ri_lts_demand_full_red, fact step, fact assn, fact zs(1), fact sets, fact graph)
  show ?thesis by (rule exI[where x=Q], rule exI[where x=R], rule conjI, fact step, rule conjI, fact y, rule conjI, fact g, rule conjI, fact red, fact z)
qed

lemma ri_demand_res_step_discharge_total:
  assumes st: "ri_demand_res_step k G H T X C" and member: "(d,Y) \<in> C"
    and pay: "ri_sem_supply_ok G H T d v"
  shows "\<exists>!Z. ri_sem_discharge G H T d v Y Z"
proof -
  have step: "ri_sem_demand_class_step k G H T X d Y" by (rule ri_demand_res_step_member, fact st, fact member)
  from step obtain c P Q where d: "ri_sem_demand_ok G H T d" and cp: "ri_config_rep G H T c P"
    and raw: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    unfolding ri_sem_demand_class_step_def by (elim conjE exE)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have mem: "Y \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)" unfolding y
    by (rule ri_config_class_member, rule ri_sem_demand_endpoint, fact cp, fact d, fact raw)
  show ?thesis by (rule ri_sem_discharge_exists_unique, fact world, fact d, fact pay, fact mem)
qed

end
