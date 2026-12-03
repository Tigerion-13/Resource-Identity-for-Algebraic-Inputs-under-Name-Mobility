theory RI_Value_Prefix_Challenge
  imports RI_Value_Head_Residual
begin

text \<open>Full supply after an actual isolated demand. The exact label is
retained, as is the actual attacking discharge endpoint Y. The chosen
resource enumeration is mapped injectively to its actual demand indices.
Only after full discharge do we align the original input binder, so it
may coincide with an actual demand index.\<close>
theorem ri_isolated_vin_receive_match:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_root_nwss k G (T(x := Some D)) P Q"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T"
    and edge: "ri_lts k G T (RIPVIn e x P) (RIADemand d) X"
    and pay: "ri_demand_assignment G T d u"
    and actual: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) X Y"
  shows "\<exists>zs B. distinct zs \<and> set zs = dom d \<and>
    ri_red k G T (RIPPar (ri_demand_providers d u zs) (RIPVIn e x Q)) B \<and>
    ri_root_nwss k G T Y B"
proof -
  have pw: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_root_nwss_typed(1), fact rel)
  note fin = ri_proc_wf_finite[OF pw]
  have ft: "finite (dom T)" using fin[THEN conjunct2] unfolding ri_scope_dom_update by simp
  from ri_isolated_vin_residual[OF edge dim xf pw] obtain A where w: "ri_vin_residual_at k G T (RIPVIn e x P) d A"
    and sc: "ri_sc G (ri_demand_target G T d) X A" by (elim exE conjE)
  from w obtain f y F C z where eq: "RIPVIn e x P = RIPVIn f y C"
    and df: "ri_input_dim G f F" and yf: "y \<notin> dom T"
    and inj: "inj_on z (ri_resources k f)" and fresh: "z ` ri_resources k f \<inter> insert y (dom T) = {}"
    and de: "d = ri_canonical_demand k f z"
    and first: "ri_proc_subst G (T(y := Some F)) G (ri_demand_target G T d) id
      (RI_X(y := ri_aggregate k f (RI_X \<circ> z))) C A"
    unfolding ri_vin_residual_at_def by (elim exE conjE)
  have fe: "f = e" using eq by (simp add: ri_proc.eq_iff)
  have fd: "F = D" by (rule ri_input_dim_unique, fact df[unfolded fe], fact dim)
  have ok: "ri_demand_ok G T d" by (rule ri_lts_demand_ok, fact edge)
  from ri_demand_full_total[OF ok pay ri_sc_target[OF sc] ft] obtain U where full:
    "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A U" by (elim exE)
  have ysc: "ri_sc G T Y U" by (rule ri_sc_subst, fact sc, fact actual, fact full)
  have receive: "ri_proc_subst G (T(y := Some D)) G T id (RI_X(y := ri_aggregate k e (u \<circ> z))) C U"
    by (rule ri_canonical_full_receive, fact ok[unfolded de fe], fact first[unfolded de fe fd], fact full[unfolded de fe])
  have payload: "ri_payload_resources G T k e (u \<circ> z)"
    by (rule ri_canonical_assignment_payload, fact inj[unfolded fe], fact pay[unfolded de fe])
  have adm: "ri_value_adm T (ri_aggregate k e (u \<circ> z)) D" by (rule ri_aggregate_adm, fact dim, fact payload)
  from ri_proc_value_receive[OF pw ft xf adm] obtain A0 where gp: "ri_proc_subst G (T(x := Some D)) G T id
      (RI_X(x := ri_aggregate k e (u \<circ> z))) P A0" and aw: "ri_proc_wf G T A0" by (elim exE conjE)
  have alpha: "RIPVIn e x P = RIPVIn e y ((atom x \<rightleftharpoons> atom y) \<bullet> P)"
    by (rule ri_vin_typed_alpha, fact pw, fact yf)
  have aligned: "RIPVIn e y C = RIPVIn e y ((atom x \<rightleftharpoons> atom y) \<bullet> P)"
    by (rule trans, fact eq[symmetric, unfolded fe], fact alpha)
  have body: "(atom x \<rightleftharpoons> atom y) \<bullet> P = C" using aligned by (simp add: ri_proc.eq_iff Abs1_eq)
  have gp_y: "ri_proc_subst G (T(y := Some D)) G T id (RI_X(y := ri_aggregate k e (u \<circ> z))) C A0"
    by (fact ri_boundary_receive_refresh(2)[OF gp xf yf adm, unfolded body])
  have same: "U = A0" by (rule ri_proc_subst_unique, fact receive, fact gp_y)
  have enum_exists: "\<exists>rs. ri_provider_enum k e rs" by (rule ri_provider_enum_exists)
  from enum_exists obtain rs where en: "ri_provider_enum k e rs" by (elim exE)
  from ri_root_nwss_vsync_continuation[OF rel en payload dim xf gp] obtain B where
    run_at: "ri_red k G T (RIPPar (ri_provider_list e (u \<circ> z) rs) (RIPVIn e x Q)) B"
    and rr: "ri_root_nwss k G T A0 B" by (elim exE conjE)
  have rs: "set rs = ri_resources k e" and dist: "distinct rs" using en unfolding ri_provider_enum_def by blast+
  have sub: "set rs \<subseteq> ri_resources k e" unfolding rs by (rule subset_refl)
  have prov: "ri_demand_providers d u (map z rs) = (ri_provider_list e (u \<circ> z) rs :: 'd ri_proc)"
    unfolding de fe by (rule ri_canonical_provider_exact, fact inj[unfolded fe], fact sub)
  have ids: "set (map z rs) = dom d" unfolding de fe ri_canonical_demand_dom by (simp only: set_map rs)
  have dis: "distinct (map z rs)" by (subst distinct_map, rule conjI, fact dist, unfold rs, fact inj[unfolded fe])
  have terminal: "ri_sc G T Y A0" by (fact ysc[unfolded same])
  have yrel: "ri_root_nwss k G T Y B"
  proof -
    have left: "ri_root_nwss k G T Y A0" unfolding ri_root_nwss_def ri_root_sc_class[OF terminal]
      by (fact ri_root_nwss_refl[OF aw, unfolded ri_root_nwss_def])
    show ?thesis by (rule ri_root_nwss_trans, fact left, fact rr)
  qed
  have run_final: "ri_red k G T (RIPPar (ri_demand_providers d u (map z rs)) (RIPVIn e x Q)) B"
    unfolding prov by (fact run_at)
  show ?thesis by (rule exI[where x="map z rs"], rule exI[where x=B], rule conjI, fact dis,
      rule conjI, fact ids, rule conjI, fact run_final, fact yrel)
qed

text \<open>Universal VIn matching on an arbitrary finite handle world.
The argument uses the actual raw demand and its full discharge graph;
finite Promotion returns the two resulting classes to the original world.
No Pack condition or unproved constructor compatibility is assumed.\<close>
theorem ri_vin_prefix_demand_field:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and st: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) d A"
    and pay: "ri_sem_supply_ok G H T d u"
  shows "\<exists>B C Z. ri_sem_discharge G H T d u A B \<and>
    ri_demand_challenge G H T d u (ri_config_class G H T c (RIPVIn e x Q)) C \<and>
    ri_sem_tau_star k G H T C Z \<and> ri_nwss_equiv k G H T B Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?delta = "ri_realize_demand c d"
  have dem: "ri_sem_demand_ok G H T d" by (fact st[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  from ri_sem_demand_class_step_rep[OF cp dem, THEN iffD1, OF st] obtain X where raw:
    "ri_lts k ?E T (RIPVIn e x P) (RIADemand ?delta) X"
    and ae: "A = ri_config_class G H (ri_sem_demand_target G H T d) c X" by (elim exE conjE)
  have xr: "ri_config_rep G H (ri_sem_demand_target G H T d) c X" by (rule ri_sem_demand_endpoint, fact cp, fact dem, fact raw)
  have dr: "ri_dres_rep G H T d c X" unfolding ri_dres_rep_def by (rule conjI, fact dem, fact xr)
  from ri_sem_discharge_raw_total[OF world dr pay] obtain Y where g: "ri_sem_discharge_raw G H T d u c X Y" by (elim exE)
  have dis: "ri_sem_discharge G H T d u A (ri_config_class G H T c Y)"
    unfolding ae by (rule ri_sem_dischargeI, fact world, fact pay, fact dr, fact g)
  have target: "ri_demand_target ?E T ?delta = ri_sem_demand_target G H T d"
    by (rule ri_sem_demand_target_realize, fact chart, fact dem)
  have raw_pay: "ri_demand_assignment ?E T ?delta u" by (rule ri_sem_supply_realize[THEN iffD1], fact chart, fact dem, fact pay)
  have graph: "ri_proc_subst ?E (ri_demand_target ?E T ?delta) ?E T id (ri_demand_subst (dom ?delta) u) X Y"
    unfolding target ri_realize_demand_dom by (fact g[unfolded ri_sem_discharge_raw_def])
  from ri_isolated_vin_receive_match[OF rel dim xf raw raw_pay graph] obtain zs B where dist: "distinct zs"
    and en: "set zs = dom ?delta" and run_at: "ri_red k ?E T (RIPPar (ri_demand_providers ?delta u zs) (RIPVIn e x Q)) B"
    and rr: "ri_root_nwss k ?E T Y B" by (elim exE conjE)
  have enum_at: "set zs = dom d" by (fact en[unfolded ri_realize_demand_dom])
  let ?S = "RIPPar (ri_demand_providers ?delta u zs) (RIPVIn e x Q)"
  have ch: "ri_demand_challenge G H T d u (ri_config_class G H T c (RIPVIn e x Q)) (ri_config_class G H T c ?S)"
    by (rule ri_demand_challengeI, fact cq, fact dem, fact pay, fact dist, fact enum_at)
  have cs: "ri_config_rep G H T c ?S" by (rule ri_demand_challenge_rep_wf, fact cq, fact dem, fact pay, fact enum_at)
  have sem: "ri_sem_tau k G H T (ri_config_class G H T c ?S) (ri_config_class G H T c B)"
    by (rule ri_sem_tau_rep[THEN iffD2], fact cs, rule exI[where x=B], rule conjI, fact run_at, rule refl)
  have cy: "ri_config_rep G H T c Y" by (rule ri_sem_discharge_raw_endpoint, fact world, fact dr, fact g)
  have cb: "ri_config_rep G H T c B" by (rule ri_cpar_red_rep, fact cs, fact run_at)
  have related: "ri_nwss_equiv k G H T (ri_config_class G H T c Y) (ri_config_class G H T c B)"
    by (rule ri_root_nwss_promote_chart, fact cy, fact cb, fact rr)
  show ?thesis by (rule exI[where x="ri_config_class G H T c Y"], rule exI[where x="ri_config_class G H T c ?S"],
      rule exI[where x="ri_config_class G H T c B"], rule conjI, fact dis, rule conjI, fact ch,
      rule conjI, rule ri_sem_tau_star_one, fact sem, fact related)
qed

end
