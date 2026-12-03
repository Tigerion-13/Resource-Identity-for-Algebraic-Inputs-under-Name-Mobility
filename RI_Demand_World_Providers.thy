theory RI_Demand_World_Providers
  imports RI_Demand_World_Discharge
begin

text \<open>The supplied indices and their enumeration are unchanged by a
world isomorphism. The provider process is moved by the very same name
permutation realizing the world isomorphism. No multiplicities are lost.\<close>
lemma ri_sem_provider_raw_world:
  fixes G :: "'d::fs ri_nctx"
  assumes p: "ri_iso_realizes G H f g c j p" and ok: "ri_sem_demand_ok G H T d"
    and sub: "set zs \<subseteq> dom d"
  shows "(ri_demand_providers (ri_realize_demand j (ri_iso_demand f g d)) v zs :: 'd ri_proc) =
      p \<bullet> ri_demand_providers (ri_realize_demand c d) v zs"
proof -
  have names_only: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact p)
  have idx: "(\<lambda>z::ri_vvar. p \<bullet> z) = id" by (rule ri_demand_world_index_map, fact names_only)
  have enum: "map (\<lambda>z::ri_vvar. p \<bullet> z) zs = zs" unfolding idx by (simp add: id_def)
  have supply_eq: "ri_bimap p p v = v" by (rule ri_demand_world_bimap_supply, fact names_only)
  have real: "ri_demand_move p (ri_realize_demand c d) = ri_realize_demand j (ri_iso_demand f g d)"
    by (rule ri_iso_realize_demand, fact p, fact ok)
  have dom_sub: "set zs \<subseteq> dom (ri_realize_demand c d)" unfolding ri_realize_demand_dom by (fact sub)
  have raw: "(ri_demand_providers (ri_demand_move p (ri_realize_demand c d)) (ri_bimap p p v)
      (map (\<lambda>z::ri_vvar. p \<bullet> z) zs) :: 'd ri_proc) =
      p \<bullet> ri_demand_providers (ri_realize_demand c d) v zs"
    by (rule ri_demand_providers_move, fact dom_sub)
  show ?thesis by (fact raw[unfolded real supply_eq enum])
qed

lemma ri_sem_provider_world_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes prov: "ri_sem_provider G H T d v X" and act: "ri_world_action G H T J L f g X U"
  shows "ri_sem_provider J L T (ri_iso_demand f g d) v U"
proof -
  from prov obtain a zs where world: "ri_world_wf G H T" and ok: "ri_sem_demand_ok G H T d"
    and pay: "ri_sem_supply_ok G H T d v" and a: "ri_chart_ok G H a"
    and distinct_zs: "distinct zs" and sets: "set zs = dom d"
    unfolding ri_sem_provider_def by (elim conjE exE)
  from act obtain c P j p where iso: "ri_world_iso G H J L f g"
    and cp: "ri_config_rep G H T c P" and j: "ri_chart_ok J L j"
    and p: "ri_iso_realizes G H f g c j p"
    unfolding ri_world_action_def by (elim conjE exE)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  let ?P = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  let ?e = "ri_iso_demand f g d"
  let ?Q = "ri_demand_providers (ri_realize_demand j ?e) v zs :: 'd ri_proc"
  have x: "X = ri_config_class G H T c ?P"
    by (rule ri_sem_provider_rep_eq, fact prov, fact c, fact distinct_zs, fact sets)
  have crep: "ri_config_rep G H T c ?P"
    by (rule ri_sem_provider_rep, fact world, fact c, fact ok, fact pay, fact sets)
  have a_act: "ri_world_action G H T J L f g X (ri_config_class J L T j (p \<bullet> ?P))"
    unfolding x by (rule ri_world_action_intro, fact iso, fact crep, fact j, fact p)
  have out_eq: "U = ri_config_class J L T j (p \<bullet> ?P)"
    by (rule ri_world_action_unique, fact act, fact a_act)
  have sub: "set zs \<subseteq> dom d" unfolding sets by (rule subset_refl)
  have raw: "?Q = p \<bullet> ?P" by (rule ri_sem_provider_raw_world, fact p, fact ok, fact sub)
  have out: "U = ri_config_class J L T j ?Q" by (fact out_eq[unfolded raw[symmetric]])
  have moved_world: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact world)
  have moved_ok: "ri_sem_demand_ok J L T ?e" by (rule ri_iso_demand_ok, fact iso, fact ok)
  have moved_pay: "ri_sem_supply_ok J L T ?e v" by (rule ri_iso_supply_ok, fact iso, fact ok, fact pay)
  have moved_sets: "set zs = dom ?e" unfolding ri_iso_demand_dom by (fact sets)
  show ?thesis unfolding ri_sem_provider_def
    by (rule conjI, fact moved_world, rule conjI, fact moved_ok, rule conjI, fact moved_pay,
        rule exI[where x=j], rule exI[where x=zs], rule conjI, fact j, rule conjI, fact distinct_zs,
        rule conjI, fact moved_sets, fact out)
qed

lemma ri_sem_provider_world_iff:
  assumes ok: "ri_sem_demand_ok G H T d" and act: "ri_world_action G H T J L f g X U"
  shows "ri_sem_provider G H T d v X \<longleftrightarrow> ri_sem_provider J L T (ri_iso_demand f g d) v U"
proof (rule iffI)
  assume prov: "ri_sem_provider G H T d v X"
  show "ri_sem_provider J L T (ri_iso_demand f g d) v U"
    by (rule ri_sem_provider_world_forward, fact prov, fact act)
next
  assume prov: "ri_sem_provider J L T (ri_iso_demand f g d) v U"
  have iso: "ri_world_iso G H J L f g" using act unfolding ri_world_action_def by (rule conjunct1)
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  let ?e = "ri_iso_demand f g d"
  have rev_act: "ri_world_action J L T G H ?f ?g U X" by (rule ri_world_action_inverse, fact act)
  have moved: "ri_sem_provider G H T (ri_iso_demand ?f ?g ?e) v X"
    by (rule ri_sem_provider_world_forward, fact prov, fact rev_act)
  have eq: "ri_iso_demand ?f ?g ?e = d" by (rule ri_iso_demand_inverse, fact iso, fact ok)
  show "ri_sem_provider G H T d v X" by (fact moved[unfolded eq])
qed

text \<open>A simultaneous square with both supplied operations. A single
assignment v is retained, and both output world actions are constructed,
not postulated. This statement concerns a fixed demand representative;
alpha conversion of its binder assignment is the separate RI6b3 result.\<close>
lemma ri_supplied_demand_world_square:
  assumes discharge: "ri_sem_discharge G H T d v X Y"
    and provider: "ri_sem_provider G H T d v A"
    and act: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
  shows "\<exists>V B. ri_sem_discharge J L T (ri_iso_demand f g d) v U V \<and>
      ri_sem_provider J L T (ri_iso_demand f g d) v B \<and>
      ri_world_action G H T J L f g Y V \<and>
      ri_world_action G H T J L f g A B"
proof -
  have iso: "ri_world_iso G H J L f g" using act unfolding ri_world_action_def by (rule conjunct1)
  have ex: "\<exists>V. ri_sem_discharge J L T (ri_iso_demand f g d) v U V \<and> ri_world_action G H T J L f g Y V"
    by (rule ri_sem_discharge_world_forward, fact discharge, fact act)
  from ex obtain V where graph: "ri_sem_discharge J L T (ri_iso_demand f g d) v U V"
    and out: "ri_world_action G H T J L f g Y V" by (elim exE conjE)
  have car: "A \<in> ri_config_carrier G H T" by (rule ri_sem_provider_target, fact provider)
  have bex: "\<exists>B. ri_world_action G H T J L f g A B" by (rule ri_world_action_total, fact iso, fact car)
  from bex obtain B where ba: "ri_world_action G H T J L f g A B" by (elim exE)
  have prov: "ri_sem_provider J L T (ri_iso_demand f g d) v B" by (rule ri_sem_provider_world_forward, fact provider, fact ba)
  show ?thesis by (rule exI[where x=V], rule exI[where x=B], rule conjI, fact graph,
      rule conjI, fact prov, rule conjI, fact out, fact ba)
qed

end
