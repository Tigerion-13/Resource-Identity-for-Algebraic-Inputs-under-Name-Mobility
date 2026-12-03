theory RI_Demand_World_Discharge
  imports RI_Demand_World_Lifting
begin

text \<open>World isomorphisms do not rename value binders or their supplied
expressions. The concrete substitution graph, not merely its endpoint
well-formedness, is transported by the actual realizing permutation.\<close>
lemma ri_iso_supply_ok:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_sem_demand_ok G H T d"
    and pay: "ri_sem_supply_ok G H T d v"
  shows "ri_sem_supply_ok J L T (ri_iso_demand f g d) v"
proof (unfold ri_sem_supply_ok_def, intro allI impI)
  fix z :: ri_vvar and u :: ri_reference
  assume row: "ri_iso_demand f g d z = Some u"
  obtain w where dw: "d z = Some w" and u: "u = ri_iso_ref f g w"
    using row unfolding ri_iso_demand_def by (cases "d z") auto
  have mem: "w \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact dw)
  have kind: "ri_ref_kind J L (ri_iso_ref f g w) = ri_ref_kind G H w"
    by (rule ri_iso_ref_kind, fact iso, fact mem)
  have ex: "\<exists>D. ri_ref_kind G H w = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
    by (rule ri_sem_supply_row, fact pay, fact dw)
  show "\<exists>D. ri_ref_kind J L u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
    unfolding u kind by (fact ex)
qed

lemma ri_iso_supply_ok_iff:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_sem_demand_ok G H T d"
  shows "ri_sem_supply_ok J L T (ri_iso_demand f g d) v \<longleftrightarrow> ri_sem_supply_ok G H T d v"
proof (rule iffI)
  assume pay: "ri_sem_supply_ok J L T (ri_iso_demand f g d) v"
  have inv: "ri_world_iso J L G H (inv_into (dom G) f) (inv_into (dom H) g)"
    by (rule ri_world_iso_inverse, fact iso)
  have moved: "ri_sem_demand_ok J L T (ri_iso_demand f g d)" by (rule ri_iso_demand_ok, fact iso, fact ok)
  have back_eq: "ri_iso_demand (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_demand f g d) = d"
    by (rule ri_iso_demand_inverse, fact iso, fact ok)
  have result: "ri_sem_supply_ok G H T (ri_iso_demand (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_demand f g d)) v"
    by (rule ri_iso_supply_ok, fact inv, fact moved, fact pay)
  show "ri_sem_supply_ok G H T d v" by (fact result[unfolded back_eq])
next
  assume pay: "ri_sem_supply_ok G H T d v"
  show "ri_sem_supply_ok J L T (ri_iso_demand f g d) v"
    by (rule ri_iso_supply_ok, fact iso, fact ok, fact pay)
qed

lemma ri_demand_world_bimap_id:
  "ri_bimap p p (id :: ri_name \<Rightarrow> ri_name) = id"
  unfolding ri_bimap_def id_apply by (rule ext, simp)

lemma ri_demand_world_bimap_supply:
  assumes p: "ri_name_only_perm p"
  shows "ri_bimap p p (v :: ri_supply) = v"
proof (rule ext)
  fix z :: ri_vvar
  have inv: "ri_name_only_perm (-p)" by (rule ri_name_only_inverse, fact p)
  have z: "(-p) \<bullet> z = z" by (rule ri_name_only_var, fact inv)
  show "ri_bimap p p v z = v z" unfolding ri_bimap_def z
    by (rule ri_name_only_expr, fact p)
qed

lemma ri_demand_world_index_map:
  assumes p: "ri_name_only_perm p"
  shows "(\<lambda>z::ri_vvar. p \<bullet> z) = id"
proof (rule ext)
  fix z :: ri_vvar
  show "p \<bullet> z = id z" unfolding id_apply by (rule ri_name_only_var, fact p)
qed

lemma ri_demand_world_bimap_subst:
  assumes p: "ri_name_only_perm p"
  shows "ri_bimap p p (ri_demand_subst A v) = ri_demand_subst A v"
proof -
  have idx: "(\<lambda>z::ri_vvar. p \<bullet> z) = id" by (rule ri_demand_world_index_map, fact p)
  have supply_eq: "ri_bimap p p v = v" by (rule ri_demand_world_bimap_supply, fact p)
  have im: "(\<lambda>z::ri_vvar. p \<bullet> z) ` A = A" unfolding idx by (simp add: id_def)
  show ?thesis by (simp only: ri_demand_subst_move im supply_eq)
qed

lemma ri_sem_discharge_raw_world:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_sem_demand_ok G H T d"
    and c: "ri_chart_ok G H c" and j: "ri_chart_ok J L j"
    and p: "ri_iso_realizes G H f g c j p"
    and graph: "ri_sem_discharge_raw G H T d v c P R"
  shows "ri_sem_discharge_raw J L T (ri_iso_demand f g d) v j (p \<bullet> P) (p \<bullet> R)"
proof -
  let ?C = "ri_chart_env G H c"
  let ?D = "ri_sem_demand_target G H T d"
  let ?s = "ri_demand_subst (dom d) v"
  have only_names: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact p)
  have env: "p \<bullet> ?C = ri_chart_env J L j" by (rule ri_iso_realizes_env, fact iso, fact p, fact c, fact j)
  have vals: "p \<bullet> T = T" by (rule ri_name_only_values, fact only_names)
  have ext_vals: "p \<bullet> ?D = ?D" by (rule ri_name_only_values, fact only_names)
  have tgt: "ri_sem_demand_target J L T (ri_iso_demand f g d) = ?D" by (rule ri_iso_demand_target, fact iso, fact ok)
  have sm: "ri_bimap p p ?s = ?s" by (rule ri_demand_world_bimap_subst, fact only_names)
  have raw: "ri_proc_subst (p \<bullet> ?C) (p \<bullet> ?D) (p \<bullet> ?C) (p \<bullet> T)
      (ri_bimap p p id) (ri_bimap p p ?s) (p \<bullet> P) (p \<bullet> R)"
    by (rule ri_proc_subst_bimap, fact graph[unfolded ri_sem_discharge_raw_def])
  show ?thesis unfolding ri_sem_discharge_raw_def tgt ri_iso_demand_dom
    by (fact raw[unfolded env ext_vals vals ri_demand_world_bimap_id sm])
qed

text \<open>Both output edges are constructed. The realizing permutation
of the input world action is reused for the actual discharge result.\<close>
lemma ri_sem_discharge_world_forward:
  assumes graph: "ri_sem_discharge G H T d v X Y"
    and act: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
  shows "\<exists>V. ri_sem_discharge J L T (ri_iso_demand f g d) v U V \<and>
      ri_world_action G H T J L f g Y V"
proof -
  from graph obtain a P R where world: "ri_world_wf G H T" and pay: "ri_sem_supply_ok G H T d v"
    and rep: "ri_dres_rep G H T d a P"
    and witness_graph: "ri_sem_discharge_raw G H T d v a P R"
    unfolding ri_sem_discharge_def by (elim conjE exE)
  have ok: "ri_sem_demand_ok G H T d" by (rule ri_dres_rep_parts(1), fact rep)
  from act obtain c Q j p where iso: "ri_world_iso G H J L f g"
    and cp: "ri_config_rep G H (ri_sem_demand_target G H T d) c Q"
    and j: "ri_chart_ok J L j" and p: "ri_iso_realizes G H f g c j p"
    and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    and u: "U = ri_config_class J L (ri_sem_demand_target G H T d) j (p \<bullet> Q)"
    unfolding ri_world_action_def by (elim conjE exE)
  have cq: "ri_dres_rep G H T d c Q" unfolding ri_dres_rep_def by (rule conjI, fact ok, fact cp)
  have ex: "\<exists>S. ri_sem_discharge_raw G H T d v c Q S \<and> Y = ri_config_class G H T c S"
    by (rule ri_sem_discharge_rep, fact graph, fact cq, fact x)
  from ex obtain S where raw: "ri_sem_discharge_raw G H T d v c Q S" and y: "Y = ri_config_class G H T c S" by (elim exE conjE)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have out_rep: "ri_config_rep G H T c S" by (rule ri_sem_discharge_raw_endpoint, fact world, fact cq, fact raw)
  let ?e = "ri_iso_demand f g d"
  have tgt: "ri_sem_demand_target J L T ?e = ri_sem_demand_target G H T d" by (rule ri_iso_demand_target, fact iso, fact ok)
  have moved_ok: "ri_sem_demand_ok J L T ?e" by (rule ri_iso_demand_ok, fact iso, fact ok)
  have moved_pay: "ri_sem_supply_ok J L T ?e v" by (rule ri_iso_supply_ok, fact iso, fact ok, fact pay)
  have moved_world: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact world)
  have moved_rep: "ri_config_rep J L (ri_sem_demand_target J L T ?e) j (p \<bullet> Q)"
    unfolding tgt by (rule ri_iso_config_rep, fact iso, fact cp, fact j, fact p)
  have dr: "ri_dres_rep J L T ?e j (p \<bullet> Q)" unfolding ri_dres_rep_def by (rule conjI, fact moved_ok, fact moved_rep)
  have moved_raw: "ri_sem_discharge_raw J L T ?e v j (p \<bullet> Q) (p \<bullet> S)"
    by (rule ri_sem_discharge_raw_world, fact iso, fact ok, fact c, fact j, fact p, fact raw)
  let ?V = "ri_config_class J L T j (p \<bullet> S)"
  have dis: "ri_sem_discharge J L T ?e v U ?V" unfolding u tgt[symmetric]
    by (rule ri_sem_dischargeI, fact moved_world, fact moved_pay, fact dr, fact moved_raw)
  have wa: "ri_world_action G H T J L f g Y ?V" unfolding y
    by (rule ri_world_action_intro, fact iso, fact out_rep, fact j, fact p)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact dis, fact wa)
qed

lemma ri_sem_discharge_world_naturality:
  assumes graph: "ri_sem_discharge G H T d v X Y"
    and act: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    and out: "ri_world_action G H T J L f g Y V"
  shows "ri_sem_discharge J L T (ri_iso_demand f g d) v U V"
proof -
  from ri_sem_discharge_world_forward[OF graph act] obtain Z where dis: "ri_sem_discharge J L T (ri_iso_demand f g d) v U Z"
    and wa: "ri_world_action G H T J L f g Y Z" by (elim exE conjE)
  have eq: "Z = V" by (rule ri_world_action_unique, fact wa, fact out)
  show ?thesis by (fact dis[unfolded eq])
qed

lemma ri_sem_discharge_world_iff:
  assumes ok: "ri_sem_demand_ok G H T d"
    and act: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    and out: "ri_world_action G H T J L f g Y V"
  shows "ri_sem_discharge G H T d v X Y \<longleftrightarrow> ri_sem_discharge J L T (ri_iso_demand f g d) v U V"
proof (rule iffI)
  assume graph: "ri_sem_discharge G H T d v X Y"
  show "ri_sem_discharge J L T (ri_iso_demand f g d) v U V"
    by (rule ri_sem_discharge_world_naturality, fact graph, fact act, fact out)
next
  assume graph: "ri_sem_discharge J L T (ri_iso_demand f g d) v U V"
  have iso: "ri_world_iso G H J L f g" using act unfolding ri_world_action_def by (rule conjunct1)
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  let ?e = "ri_iso_demand f g d"
  have tgt: "ri_sem_demand_target J L T ?e = ri_sem_demand_target G H T d" by (rule ri_iso_demand_target, fact iso, fact ok)
  have rev_act: "ri_world_action J L (ri_sem_demand_target J L T ?e) G H ?f ?g U X"
    unfolding tgt by (rule ri_world_action_inverse, fact act)
  have rev_out: "ri_world_action J L T G H ?f ?g V Y" by (rule ri_world_action_inverse, fact out)
  have moved: "ri_sem_discharge G H T (ri_iso_demand ?f ?g ?e) v X Y"
    by (rule ri_sem_discharge_world_naturality, fact graph, fact rev_act, fact rev_out)
  have eq: "ri_iso_demand ?f ?g ?e = d" by (rule ri_iso_demand_inverse, fact iso, fact ok)
  show "ri_sem_discharge G H T d v X Y" by (fact moved[unfolded eq])
qed

end
