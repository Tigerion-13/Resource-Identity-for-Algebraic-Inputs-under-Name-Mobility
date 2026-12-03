theory RI_Semantic_Providers
  imports RI_Semantic_Demand_Discharge
begin

text \<open>The provider multiset is realized using a distinct enumeration
of *indices*, not distinct subjects. The two sides of Demand-Alpha-Discharge
are consequently independent of the enumerations and chart choices.\<close>
lemma ri_sem_provider_rep:
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
  assumes world: "ri_world_wf G H T" and c: "ri_chart_ok G H c"
    and d: "ri_sem_demand_ok G H T d" and e: "ri_sem_demand_ok G H T e"
    and pay: "ri_sem_supply_ok G H T d v" and m: "ri_demand_joint_move G H T c d c e p"
    and zs: "distinct zs" "set zs = dom d" and ws: "distinct ws" "set ws = dom e"
  shows "ri_sc (ri_chart_env G H c) T (ri_demand_providers (ri_realize_demand c d) v zs)
    (ri_demand_providers (ri_realize_demand c e) (ri_supply_move p v) ws)"
  by (rule ri_config_orbit_same_chart, rule ri_sem_provider_alpha_orbit, fact world, fact c, fact c, fact d, fact e, fact pay, fact m,
      fact zs(1), fact zs(2), fact ws(1), fact ws(2))

lemma ri_sem_provider_chart_order:
  fixes G :: "'d::fs ri_nctx"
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

definition ri_sem_provider :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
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
  fixes G :: "'d::fs ri_nctx"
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

end
