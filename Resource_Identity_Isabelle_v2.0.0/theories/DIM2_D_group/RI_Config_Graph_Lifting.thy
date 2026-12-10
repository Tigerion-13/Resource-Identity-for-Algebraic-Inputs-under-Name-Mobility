theory RI_Config_Graph_Lifting
  imports RI_Demand_Residual_Lifting
begin

section \<open>Semantic Supply\<close>

(* Source theory: RI_Semantic_Supply (v1.1.0). Original body follows. *)

text \<open>Admissibility is a predicate on the actual demand indices.
It is not a predicate on a set of subjects or on a bare residual class.
The assignment is total in HOL; only its restriction to dom d is relevant.\<close>
type_synonym ri_supply = "ri_vvar \<Rightarrow> ri_value_expression"

definition ri_sem_supply_ok :: "'d::ab_group_add ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> bool" where
  "ri_sem_supply_ok G H T d v \<longleftrightarrow>
    (\<forall>z u. d z = Some u \<longrightarrow>
      (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D))"

lemma ri_sem_supply_row:
  assumes pay: "ri_sem_supply_ok G H T d v" and at: "d z = Some u"
  shows "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
proof -
  have row: "\<forall>u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D)"
    by (rule spec[where x=z], fact pay[unfolded ri_sem_supply_ok_def])
  have imp: "d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D)"
    by (rule spec[where x=u], fact row)
  show ?thesis by (rule mp, fact imp, fact at)
qed

lemma ri_sem_supply_realize:
  assumes c: "ri_chart_ok G H c" and d: "ri_sem_demand_ok G H T d"
  shows "ri_sem_supply_ok G H T d v \<longleftrightarrow>
    ri_demand_assignment (ri_chart_env G H c) T (ri_realize_demand c d) v"
proof (rule iffI)
  assume pay: "ri_sem_supply_ok G H T d v"
  show "ri_demand_assignment (ri_chart_env G H c) T (ri_realize_demand c d) v"
  proof (unfold ri_demand_assignment_def, intro allI impI)
    fix z :: ri_vvar and a :: ri_name
    assume at: "ri_realize_demand c d z = Some a"
    obtain u where row: "d z = Some u" and eq: "a = ri_realize_ref c u"
      using at unfolding ri_realize_demand_def by (cases "d z") auto
    have ex: "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      by (rule ri_sem_supply_row, fact pay, fact row)
    from ex obtain D where kind: "ri_ref_kind G H u = Some (RIValueKind D)" and adm: "ri_value_adm T (v z) D"
      by (elim exE conjE)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact d, fact row)
    have dec: "ri_chart_env G H c a = Some (RIValueKind D)"
      unfolding eq by (rule trans, rule ri_chart_ref_at, fact c, fact mem, fact kind)
    show "\<exists>D. ri_chart_env G H c a = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      by (rule exI[where x=D], rule conjI, fact dec, fact adm)
  qed
next
  assume pay: "ri_demand_assignment (ri_chart_env G H c) T (ri_realize_demand c d) v"
  show "ri_sem_supply_ok G H T d v"
  proof (unfold ri_sem_supply_ok_def, intro allI impI)
    fix z :: ri_vvar and u :: ri_reference
    assume row: "d z = Some u"
    have at: "ri_realize_demand c d z = Some (ri_realize_ref c u)"
      unfolding ri_realize_demand_def row by simp
    have ex: "\<exists>D. ri_chart_env G H c (ri_realize_ref c u) = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      using pay at unfolding ri_demand_assignment_def by blast
    from ex obtain D where dec: "ri_chart_env G H c (ri_realize_ref c u) = Some (RIValueKind D)" and adm: "ri_value_adm T (v z) D"
      by (elim exE conjE)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact d, fact row)
    have eq: "ri_chart_env G H c (ri_realize_ref c u) = ri_ref_kind G H u"
      by (rule ri_chart_ref_at, fact c, fact mem)
    have kind: "ri_ref_kind G H u = Some (RIValueKind D)" by (rule trans, fact eq[symmetric], fact dec)
    show "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      by (rule exI[where x=D], rule conjI, fact kind, fact adm)
  qed
qed

lemma ri_sem_supply_transport:
  assumes pay: "ri_sem_supply_ok G H T d v"
    and m: "ri_demand_joint_move G H T c d b e p"
  shows "ri_sem_supply_ok G H T e (ri_supply_move p v)"
proof (unfold ri_sem_supply_ok_def, intro allI impI)
  fix y :: ri_vvar and u :: ri_reference
  assume ey: "e y = Some u"
  let ?z = "(-p) \<bullet> y"
  have py: "p \<bullet> ?z = y" by simp
  have row: "e (p \<bullet> ?z) = d ?z" by (rule spec, rule ri_demand_joint_parts(4), fact m)
  have dz: "d ?z = Some u"
    by (rule trans, fact row[unfolded py, symmetric], fact ey)
  have ex: "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v ?z) D"
    by (rule ri_sem_supply_row, fact pay, fact dz)
  show "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (ri_supply_move p v y) D"
    unfolding ri_supply_move_def by (fact ex)
qed

lemma ri_supply_move_refresh:
  assumes r: "ri_chart_refresh G H T c b p"
  shows "ri_supply_move p v = v"
proof (rule ext)
  fix z :: ri_vvar
  have pz: "p \<bullet> z = z" by (rule ri_chart_refresh_value_fixed, fact r)
  have inv: "(-p) \<bullet> z = z" by (rule ri_boundary_inverse_fixed, fact pz)
  show "ri_supply_move p v z = v z" unfolding ri_supply_move_def inv by (rule refl)
qed

lemma ri_sem_supply_agree:
  assumes pay: "ri_sem_supply_ok G H T d v"
    and eq: "\<And>z. z \<in> dom d \<Longrightarrow> v z = w z"
  shows "ri_sem_supply_ok G H T d w"
proof (unfold ri_sem_supply_ok_def, intro allI impI)
  fix z :: ri_vvar and u :: ri_reference
  assume at: "d z = Some u"
  have mem: "z \<in> dom d" by (rule domI, fact at)
  have same: "v z = w z" by (rule eq, fact mem)
  have ex: "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
    by (rule ri_sem_supply_row, fact pay, fact at)
  show "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (w z) D" by (fact ex[unfolded same])
qed


section \<open>Semantic Demand Discharge\<close>

(* Source theory: RI_Semantic_Demand_Discharge (v1.1.0). Original body follows. *)

text \<open>Discharge-Signatures: for a fixed typed semantic demand and
admissible assignment, discharge is a function on configuration classes.
The witness is the original capture-avoiding process substitution graph.\<close>
definition ri_sem_discharge_raw :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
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

definition ri_sem_discharge :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Semantic Providers\<close>

(* Source theory: RI_Semantic_Providers (v1.1.0). Original body follows. *)

text \<open>The provider multiset is realized using a distinct enumeration
of *indices*, not distinct subjects. The two sides of Demand-Alpha-Discharge
are consequently independent of the enumerations and chart choices.\<close>
lemma ri_sem_provider_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes world: "ri_world_wf G H T" and c: "ri_chart_ok G H c"
    and d: "ri_sem_demand_ok G H T d" and pay: "ri_sem_supply_ok G H T d v"
    and zs: "set zs = dom d"
  shows "ri_config_rep G H T c (ri_demand_providers (ri_realize_demand c d) v zs)"
proof -
  have fg: "finite (dom (ri_chart_env G H c))"
    by (rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world, rule ri_world_finite_parts(2), fact world)
  have assn: "ri_demand_assignment (ri_chart_env G H c) T (ri_realize_demand c d) v"
    by (rule ri_sem_supply_realize[THEN iffD1], fact c, fact d, fact pay)
  have sub: "set zs \<subseteq> dom (ri_realize_demand c d)"
    unfolding zs ri_realize_demand_dom by (rule subset_refl)
  have wf: "ri_proc_wf (ri_chart_env G H c) T (ri_demand_providers (ri_realize_demand c d) v zs)"
    by (rule ri_demand_providers_wf, fact fg, rule ri_world_finite_parts(3), fact world, fact assn, fact sub)
  show ?thesis unfolding ri_config_rep_def by (rule conjI, fact world, rule conjI, fact c, fact wf)
qed

lemma ri_sem_provider_alpha_refresh:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes world: "ri_world_wf G H T" and c: "ri_chart_ok G H c" and j: "ri_chart_ok G H j"
    and d: "ri_sem_demand_ok G H T d" and e: "ri_sem_demand_ok G H T e"
    and pay: "ri_sem_supply_ok G H T d v"
    and m: "ri_demand_joint_move G H T c d j e p" and refresh: "ri_chart_refresh G H T c j q"
    and zs: "distinct zs" "set zs = dom d" and ws: "distinct ws" "set ws = dom e"
  shows "ri_config_orbit G H T c (ri_demand_providers (ri_realize_demand c d) v zs)
    j (ri_demand_providers (ri_realize_demand j e) (ri_supply_move p v) ws)"
proof -
  let ?ms = "map (\<lambda>z::ri_vvar. p \<bullet> z) zs"
  let ?P = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  let ?Q = "ri_demand_providers (ri_realize_demand j e) (ri_supply_move p v) ws :: 'd ri_proc"
  let ?M = "ri_demand_providers (ri_realize_demand j e) (ri_supply_move p v) ?ms :: 'd ri_proc"
  have pay_e: "ri_sem_supply_ok G H T e (ri_supply_move p v)" by (rule ri_sem_supply_transport, fact pay, fact m)
  have cp: "ri_config_rep G H T c ?P" by (rule ri_sem_provider_rep, fact world, fact c, fact d, fact pay, fact zs(2))
  have jq: "ri_config_rep G H T j ?Q" by (rule ri_sem_provider_rep, fact world, fact j, fact e, fact pay_e, fact ws(2))
  have set_ms: "set ?ms = dom e" by (simp only: set_map zs(2) ri_demand_joint_dom[OF m])
  have inj: "inj_on (\<lambda>z::ri_vvar. p \<bullet> z) (set zs)"
    unfolding zs(2) by (fact ri_demand_joint_bijection[OF m, unfolded bij_betw_def, THEN conjunct1])
  have distinct_ms: "distinct ?ms" by (simp only: distinct_map zs(1) inj simp_thms)
  have sub_d: "set zs \<subseteq> dom d" unfolding zs(2) by (rule subset_refl)
  have eq: "?M = q \<bullet> ?P" by (rule ri_demand_alpha_providers, fact m, fact refresh, fact d, fact sub_d)
  have fg: "finite (dom (ri_chart_env G H j))"
    by (rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world, rule ri_world_finite_parts(2), fact world)
  have assn: "ri_demand_assignment (ri_chart_env G H j) T (ri_realize_demand j e) (ri_supply_move p v)"
    by (rule ri_sem_supply_realize[THEN iffD1], fact j, fact e, fact pay_e)
  have same_set: "set ?ms = set ws" by (rule trans, fact set_ms, fact ws(2)[symmetric])
  have sub_e: "set ?ms \<subseteq> dom (ri_realize_demand j e)"
    unfolding set_ms ri_realize_demand_dom by (rule subset_refl)
  have sc: "ri_sc (ri_chart_env G H j) T ?M ?Q"
    by (rule ri_demand_providers_order, fact fg, rule ri_world_finite_parts(3), fact world, fact assn,
        fact distinct_ms, fact ws(1), fact same_set, fact sub_e)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, fact cp, rule conjI, fact jq, rule exI[where x=q], rule conjI, fact refresh, fact sc[unfolded eq])
qed

lemma ri_sem_provider_alpha_orbit:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes world: "ri_world_wf G H T" and c: "ri_chart_ok G H c" and j: "ri_chart_ok G H j"
    and d: "ri_sem_demand_ok G H T d" and e: "ri_sem_demand_ok G H T e"
    and pay: "ri_sem_supply_ok G H T d v" and m: "ri_demand_joint_move G H T c d j e p"
    and zs: "distinct zs" "set zs = dom d" and ws: "distinct ws" "set ws = dom e"
  shows "ri_config_orbit G H T c (ri_demand_providers (ri_realize_demand c d) v zs)
    j (ri_demand_providers (ri_realize_demand j e) (ri_supply_move p v) ws)"
proof -
  have ex: "\<exists>q. ri_chart_refresh G H T c j q"
    by (rule ri_chart_refresh_exists, rule ri_world_finite_parts(2), fact world, fact c, fact j)
  from ex obtain q where refresh: "ri_chart_refresh G H T c j q" by (elim exE)
  show ?thesis by (rule ri_sem_provider_alpha_refresh, fact world, fact c, fact j, fact d, fact e, fact pay, fact m, fact refresh,
      fact zs(1), fact zs(2), fact ws(1), fact ws(2))
qed

lemma ri_sem_provider_alpha_same_chart:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes world: "ri_world_wf G H T" and c: "ri_chart_ok G H c"
    and d: "ri_sem_demand_ok G H T d" and e: "ri_sem_demand_ok G H T e"
    and pay: "ri_sem_supply_ok G H T d v" and m: "ri_demand_joint_move G H T c d c e p"
    and zs: "distinct zs" "set zs = dom d" and ws: "distinct ws" "set ws = dom e"
  shows "ri_sc (ri_chart_env G H c) T (ri_demand_providers (ri_realize_demand c d) v zs)
    (ri_demand_providers (ri_realize_demand c e) (ri_supply_move p v) ws)"
  by (rule ri_config_orbit_same_chart, rule ri_sem_provider_alpha_orbit, fact world, fact c, fact c, fact d, fact e, fact pay, fact m,
      fact zs(1), fact zs(2), fact ws(1), fact ws(2))

lemma ri_sem_provider_chart_order:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes world: "ri_world_wf G H T" and c: "ri_chart_ok G H c" and j: "ri_chart_ok G H j"
    and d: "ri_sem_demand_ok G H T d" and pay: "ri_sem_supply_ok G H T d v"
    and zs: "distinct zs" "set zs = dom d" and ws: "distinct ws" "set ws = dom d"
  shows "ri_config_orbit G H T c (ri_demand_providers (ri_realize_demand c d) v zs)
    j (ri_demand_providers (ri_realize_demand j d) v ws)"
proof -
  have ex: "\<exists>p. ri_chart_refresh G H T c j p"
    by (rule ri_chart_refresh_exists, rule ri_world_finite_parts(2), fact world, fact c, fact j)
  from ex obtain p where refresh: "ri_chart_refresh G H T c j p" by (elim exE)
  have m: "ri_demand_joint_move G H T c d j d p" by (rule ri_demand_joint_chart_refresh, fact refresh, fact c, fact j)
  have orb: "ri_config_orbit G H T c (ri_demand_providers (ri_realize_demand c d) v zs)
    j (ri_demand_providers (ri_realize_demand j d) (ri_supply_move p v) ws)"
    by (rule ri_sem_provider_alpha_refresh, fact world, fact c, fact j, fact d, fact d, fact pay, fact m, fact refresh,
        fact zs(1), fact zs(2), fact ws(1), fact ws(2))
  have eq: "ri_supply_move p v = v" by (rule ri_supply_move_refresh, fact refresh)
  show ?thesis by (fact orb[unfolded eq])
qed

lemma ri_sem_provider_enum:
  fixes A :: "ri_vvar set"
  assumes fin: "finite A"
  shows "\<exists>zs. distinct zs \<and> set zs = A"
  using fin
proof (induction A rule: finite_induct)
  case empty
  show ?case by (rule exI[where x="[] :: ri_vvar list"], simp)
next
  case (insert z A)
  from insert.IH obtain zs where dist: "distinct zs" and sets: "set zs = A" by (elim exE conjE)
  have nz: "z \<notin> set zs" unfolding sets by (fact insert.hyps(2))
  have ds: "distinct (z # zs)" by (simp only: distinct.simps nz dist simp_thms)
  have ss: "set (z # zs) = insert z A" by (simp only: list.set sets)
  show ?case by (rule exI[where x="z # zs"], rule conjI, fact ds, fact ss)
qed

definition ri_sem_provider :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_sem_provider G H T d v X \<longleftrightarrow> ri_world_wf G H T \<and> ri_sem_demand_ok G H T d \<and> ri_sem_supply_ok G H T d v \<and>
    (\<exists>c zs. ri_chart_ok G H c \<and> distinct zs \<and> set zs = dom d \<and>
      X = ri_config_class G H T c (ri_demand_providers (ri_realize_demand c d) v zs))"

lemma ri_sem_provider_total:
  assumes world: "ri_world_wf G H T" and d: "ri_sem_demand_ok G H T d" and pay: "ri_sem_supply_ok G H T d v"
  shows "\<exists>X. ri_sem_provider G H T d v X"
proof -
  have ex: "\<exists>c. ri_chart_ok G H c" by (rule ri_chart_exists, rule ri_world_finite_parts(1), fact world, rule ri_world_finite_parts(2), fact world)
  from ex obtain c where chart: "ri_chart_ok G H c" by (elim exE)
  have fin: "finite (dom d)" by (fact d[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  from ri_sem_provider_enum[OF fin] obtain zs where dist: "distinct zs" and sets: "set zs = dom d" by (elim exE conjE)
  show ?thesis unfolding ri_sem_provider_def
    by (rule exI[where x="ri_config_class G H T c (ri_demand_providers (ri_realize_demand c d) v zs)"], rule conjI, fact world,
        rule conjI, fact d, rule conjI, fact pay, rule exI[where x=c], rule exI[where x=zs], rule conjI, fact chart,
        rule conjI, fact dist, rule conjI, fact sets, rule refl)
qed

lemma ri_sem_provider_target:
  assumes h: "ri_sem_provider G H T d v X"
  shows "X \<in> ri_config_carrier G H T"
proof -
  from h obtain c zs where world: "ri_world_wf G H T" and d: "ri_sem_demand_ok G H T d" and pay: "ri_sem_supply_ok G H T d v"
    and chart: "ri_chart_ok G H c" and sets: "set zs = dom d"
    and eq: "X = ri_config_class G H T c (ri_demand_providers (ri_realize_demand c d) v zs)"
    unfolding ri_sem_provider_def by (elim conjE exE)
  show ?thesis unfolding eq by (rule ri_config_class_member, rule ri_sem_provider_rep, fact world, fact chart, fact d, fact pay, fact sets)
qed

lemma ri_sem_provider_rep_eq:
  assumes h: "ri_sem_provider G H T d v X" and j: "ri_chart_ok G H j"
    and ws: "distinct ws" "set ws = dom d"
  shows "X = ri_config_class G H T j (ri_demand_providers (ri_realize_demand j d) v ws)"
proof -
  from h obtain c zs where world: "ri_world_wf G H T" and d: "ri_sem_demand_ok G H T d" and pay: "ri_sem_supply_ok G H T d v"
    and chart: "ri_chart_ok G H c" and dist: "distinct zs" and sets: "set zs = dom d"
    and eq: "X = ri_config_class G H T c (ri_demand_providers (ri_realize_demand c d) v zs)"
    unfolding ri_sem_provider_def by (elim conjE exE)
  have orb: "ri_config_orbit G H T c (ri_demand_providers (ri_realize_demand c d) v zs)
      j (ri_demand_providers (ri_realize_demand j d) v ws)"
    by (rule ri_sem_provider_chart_order, fact world, fact chart, fact j, fact d, fact pay, fact dist, fact sets, fact ws(1), fact ws(2))
  show ?thesis unfolding eq
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), fact orb, rule ri_config_orbit_rep(2), fact orb, fact orb)
qed

lemma ri_sem_provider_unique:
  assumes h: "ri_sem_provider G H T d v X" and k: "ri_sem_provider G H T d v Y"
  shows "X = Y"
proof -
  from k obtain j ws where chart: "ri_chart_ok G H j" and dist: "distinct ws" and sets: "set ws = dom d"
    and eq: "Y = ri_config_class G H T j (ri_demand_providers (ri_realize_demand j d) v ws)"
    unfolding ri_sem_provider_def by (elim conjE exE)
  show ?thesis unfolding eq by (rule ri_sem_provider_rep_eq, fact h, fact chart, fact dist, fact sets)
qed

lemma ri_sem_provider_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes world: "ri_world_wf G H T" and d: "ri_sem_demand_ok G H T d" and pay: "ri_sem_supply_ok G H T d v"
  shows "\<exists>!X. ri_sem_provider G H T d v X"
proof -
  have ex: "\<exists>X. ri_sem_provider G H T d v X" by (rule ri_sem_provider_total, fact world, fact d, fact pay)
  from ex obtain X where h: "ri_sem_provider G H T d v X" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=X])
    show "ri_sem_provider G H T d v X" by (fact h)
  next
    fix Y :: "'d ri_conf_class"
    assume k: "ri_sem_provider G H T d v Y"
    show "Y = X" by (rule ri_sem_provider_unique, fact k, fact h)
  qed
qed


section \<open>Supplied Demand Alpha\<close>

(* Source theory: RI_Supplied_Demand_Alpha (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Config Graph Lifting\<close>

(* Source theory: RI_Config_Graph_Lifting (v1.1.0). Original body follows. *)

text \<open>Lift an actual graph on representatives. Source and target worlds
may differ. The orbit premise is a proved transport obligation, not an
axiom about substitution. The graph itself requires typed endpoints.\<close>
definition ri_config_graph :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    (ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool) \<Rightarrow>
    'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_config_graph G H T J L U F X Y \<longleftrightarrow>
    (\<exists>c P R. ri_config_rep G H T c P \<and> ri_config_rep J L U c R \<and>
      F c P R \<and> X = ri_config_class G H T c P \<and> Y = ri_config_class J L U c R)"

lemma ri_config_graphI:
  assumes cp: "ri_config_rep G H T c P" and cr: "ri_config_rep J L U c R" and graph: "F c P R"
  shows "ri_config_graph G H T J L U F (ri_config_class G H T c P) (ri_config_class J L U c R)"
  unfolding ri_config_graph_def
  by (rule exI[where x=c], rule exI[where x=P], rule exI[where x=R], rule conjI, fact cp,
      rule conjI, fact cr, rule conjI, fact graph, rule conjI, rule refl, rule refl)

lemma ri_config_graph_target:
  assumes h: "ri_config_graph G H T J L U F X Y"
  shows "Y \<in> ri_config_carrier J L U"
proof -
  from h obtain c P R where cr: "ri_config_rep J L U c R" and y: "Y = ri_config_class J L U c R"
    unfolding ri_config_graph_def by (elim exE conjE)
  show ?thesis unfolding y by (rule ri_config_class_member, fact cr)
qed

lemma ri_config_graph_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes h: "ri_config_graph G H T J L U F X Y"
    and dq: "ri_config_rep G H T d Q" and x: "X = ri_config_class G H T d Q"
    and move: "\<And>c P R d Q. ri_config_orbit G H T c P d Q \<Longrightarrow> F c P R \<Longrightarrow>
      \<exists>S. F d Q S \<and> ri_config_orbit J L U c R d S"
  shows "\<exists>S. F d Q S \<and> ri_config_rep J L U d S \<and> Y = ri_config_class J L U d S"
proof -
  from h obtain c P R where cp: "ri_config_rep G H T c P" and cr: "ri_config_rep J L U c R"
    and graph: "F c P R" and xx: "X = ri_config_class G H T c P" and y: "Y = ri_config_class J L U c R"
    unfolding ri_config_graph_def by (elim exE conjE)
  have eq: "ri_config_class G H T c P = ri_config_class G H T d Q"
    by (rule trans, fact xx[symmetric], fact x)
  have orb: "ri_config_orbit G H T c P d Q"
    by (rule ri_config_class_eq[THEN iffD1], fact cp, fact dq, fact eq)
  have ex: "\<exists>S. F d Q S \<and> ri_config_orbit J L U c R d S"
    by (rule move, fact orb, fact graph)
  from ex obtain S where graph_s: "F d Q S" and out_orbit: "ri_config_orbit J L U c R d S"
    by (elim exE conjE)
  have ds: "ri_config_rep J L U d S" by (rule ri_config_orbit_rep(2), fact out_orbit)
  have same: "ri_config_class J L U c R = ri_config_class J L U d S"
    by (rule ri_config_class_eq[THEN iffD2], fact cr, fact ds, fact out_orbit)
  show ?thesis by (rule exI[where x=S], rule conjI, fact graph_s, rule conjI, fact ds,
      rule trans, fact y, fact same)
qed

lemma ri_config_graph_total:
  assumes x: "X \<in> ri_config_carrier G H T"
    and raw: "\<And>c P. ri_config_rep G H T c P \<Longrightarrow> \<exists>R. F c P R \<and> ri_config_rep J L U c R"
  shows "\<exists>Y. ri_config_graph G H T J L U F X Y"
proof -
  from x obtain c P where cp: "ri_config_rep G H T c P" and x: "X = ri_config_class G H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have ex: "\<exists>R. F c P R \<and> ri_config_rep J L U c R" by (rule raw, fact cp)
  from ex obtain R where graph: "F c P R" and cr: "ri_config_rep J L U c R" by (elim exE conjE)
  show ?thesis unfolding x by (rule exI[where x="ri_config_class J L U c R"], rule ri_config_graphI, fact cp, fact cr, fact graph)
qed

lemma ri_config_graph_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes h: "ri_config_graph G H T J L U F X Y" and k: "ri_config_graph G H T J L U F X Z"
    and move: "\<And>c P R d Q. ri_config_orbit G H T c P d Q \<Longrightarrow> F c P R \<Longrightarrow>
      \<exists>S. F d Q S \<and> ri_config_orbit J L U c R d S"
    and single: "\<And>c P R S. F c P R \<Longrightarrow> F c P S \<Longrightarrow> R = S"
  shows "Y = Z"
proof -
  from h obtain c P R where cp: "ri_config_rep G H T c P" and graph: "F c P R"
    and x: "X = ri_config_class G H T c P" and y: "Y = ri_config_class J L U c R"
    unfolding ri_config_graph_def by (elim exE conjE)
  have ex: "\<exists>S. F c P S \<and> ri_config_rep J L U c S \<and> Z = ri_config_class J L U c S"
  proof (rule ri_config_graph_rep, fact k, fact cp, fact x)
    fix a b :: ri_chart and A B C :: "'d ri_proc"
    assume orb: "ri_config_orbit G H T a A b C" and g: "F a A B"
    show "\<exists>S. F b C S \<and> ri_config_orbit J L U a B b S" by (rule move, fact orb, fact g)
  qed
  from ex obtain S where graph_s: "F c P S" and z: "Z = ri_config_class J L U c S" by (elim exE conjE)
  have eq: "R = S" by (rule single, fact graph, fact graph_s)
  show ?thesis unfolding y z eq by (rule refl)
qed

end
