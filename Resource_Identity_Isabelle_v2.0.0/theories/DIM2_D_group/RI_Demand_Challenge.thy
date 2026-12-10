theory RI_Demand_Challenge
  imports RI_Fresh_Name_Substitution
begin

section \<open>Name Challenge Providers\<close>

(* Source theory: RI_Name_Challenge_Providers (v1.1.0). Original body follows. *)

text \<open>Known environmental challenge on the defending configuration.
The added output uses semantic references, not fixed concrete names.\<close>
definition ri_known_challenge_raw :: "ri_reference \<Rightarrow> ri_reference \<Rightarrow> ri_chart \<Rightarrow> 'd::fs ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_known_challenge_raw u v c P R \<longleftrightarrow> R = RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c v)) P"

lemma ri_known_challenge_rep_wf:
  assumes cp: "ri_config_rep G H T c P" and chan_at: "ri_ref_kind G H u = Some RINameKind"
    and val_at: "ri_ref_kind G H v = Some K"
  shows "ri_config_rep G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c v)) P)"
proof -
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have um: "u \<in> ri_refs G H" unfolding ri_refs_declared using chan_at by simp
  have vm: "v \<in> ri_refs G H" unfolding ri_refs_declared using val_at by simp
  have u_at: "ri_chart_env G H c (ri_realize_ref c u) = Some RINameKind"
    by (rule trans, rule ri_chart_ref_at, fact chart_at, fact um, fact chan_at)
  have v_at: "ri_chart_env G H c (ri_realize_ref c v) = Some K"
    by (rule trans, rule ri_chart_ref_at, fact chart_at, fact vm, fact val_at)
  have fg: "finite (dom (ri_chart_env G H c))" by (rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world_at, rule ri_world_finite_parts(2), fact world_at)
  have ft: "finite (dom T)" by (rule ri_world_finite_parts(3), fact world_at)
  have out_at: "ri_proc_wf (ri_chart_env G H c) T (RIPNOut (ri_realize_ref c u) (ri_realize_ref c v))"
    by (rule ri_proc_wf.WFNOut, fact fg, fact ft, fact u_at, fact v_at)
  show ?thesis unfolding ri_config_rep_def
    by (rule conjI, fact world_at, rule conjI, fact chart_at, rule ri_proc_wf.WFPar, fact fg, fact ft, fact out_at, rule ri_config_rep_proc, fact cp)
qed

lemma ri_known_challenge_orbit:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes orb: "ri_config_orbit G H T c P d Q" and chan_at: "ri_ref_kind G H u = Some RINameKind"
    and val_at: "ri_ref_kind G H v = Some K"
  shows "ri_config_orbit G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c v)) P)
      d (RIPPar (RIPNOut (ri_realize_ref d u) (ri_realize_ref d v)) Q)"
proof -
  from orb obtain p where cp: "ri_config_rep G H T c P" and dq: "ri_config_rep G H T d Q"
    and refresh_at: "ri_chart_refresh G H T c d p" and sc_at: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  let ?A = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c v) :: 'd ri_proc"
  let ?B = "RIPNOut (ri_realize_ref d u) (ri_realize_ref d v) :: 'd ri_proc"
  have cr: "ri_config_rep G H T c (RIPPar ?A P)" by (rule ri_known_challenge_rep_wf, fact cp, fact chan_at, fact val_at)
  have ds: "ri_config_rep G H T d (RIPPar ?B Q)" by (rule ri_known_challenge_rep_wf, fact dq, fact chan_at, fact val_at)
  have um: "u \<in> ri_refs G H" unfolding ri_refs_declared using chan_at by simp
  have vm: "v \<in> ri_refs G H" unfolding ri_refs_declared using val_at by simp
  have pu: "p \<bullet> ri_realize_ref c u = ri_realize_ref d u" by (rule ri_chart_refresh_ref, fact refresh_at, fact um)
  have pv: "p \<bullet> ri_realize_ref c v = ri_realize_ref d v" by (rule ri_chart_refresh_ref, fact refresh_at, fact vm)
  have chart_at: "ri_chart_ok G H d" by (rule ri_config_rep_chart, fact dq)
  have u_at: "ri_chart_env G H d (ri_realize_ref d u) = Some RINameKind" by (rule trans, rule ri_chart_ref_at, fact chart_at, fact um, fact chan_at)
  have v_at: "ri_chart_env G H d (ri_realize_ref d v) = Some K" by (rule trans, rule ri_chart_ref_at, fact chart_at, fact vm, fact val_at)
  note fin_at = ri_proc_wf_finite[OF ri_config_rep_proc[OF dq]]
  have out_at: "ri_proc_wf (ri_chart_env G H d) T ?B"
    by (rule ri_proc_wf.WFNOut, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact u_at, fact v_at)
  have sc_par: "ri_sc (ri_chart_env G H d) T (RIPPar ?B (p \<bullet> P)) (RIPPar ?B Q)"
    by (rule ri_sc.SCPar, rule ri_sc.SCRef, fact out_at, fact sc_at)
  have sc_moved: "ri_sc (ri_chart_env G H d) T (p \<bullet> RIPPar ?A P) (RIPPar ?B Q)"
    unfolding ri_proc.perm_simps pu pv by (fact sc_par)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, fact cr, rule conjI, fact ds, rule exI[where x=p], rule conjI, fact refresh_at, fact sc_moved)
qed

definition ri_known_challenge :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_reference \<Rightarrow> ri_reference \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_known_challenge G H T u v K X Y \<longleftrightarrow> ri_ref_kind G H u = Some RINameKind \<and>
    ri_ref_kind G H v = Some K \<and> ri_config_graph G H T G H T (ri_known_challenge_raw u v) X Y"

lemma ri_known_challengeI:
  assumes cp: "ri_config_rep G H T c P" and chan_at: "ri_ref_kind G H u = Some RINameKind"
    and val_at: "ri_ref_kind G H v = Some K"
  shows "ri_known_challenge G H T u v K (ri_config_class G H T c P)
    (ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c v)) P))"
proof -
  have raw_at: "ri_known_challenge_raw u v c P (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c v)) P)"
    unfolding ri_known_challenge_raw_def by (rule refl)
  show ?thesis unfolding ri_known_challenge_def
    by (rule conjI, fact chan_at, rule conjI, fact val_at, rule ri_config_graphI, fact cp,
      rule ri_known_challenge_rep_wf, fact cp, fact chan_at, fact val_at, fact raw_at)
qed

lemma ri_known_challenge_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ch_at: "ri_known_challenge G H T u v K X Y" and cp: "ri_config_rep G H T c P"
    and xx: "X = ri_config_class G H T c P"
  shows "Y = ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c v)) P)"
proof -
  note chan_at = ch_at[unfolded ri_known_challenge_def, THEN conjunct1]
  note val_at = ch_at[unfolded ri_known_challenge_def, THEN conjunct2, THEN conjunct1]
  note graph_at = ch_at[unfolded ri_known_challenge_def, THEN conjunct2, THEN conjunct2]
  have ex_at: "\<exists>R. ri_known_challenge_raw u v c P R \<and> ri_config_rep G H T c R \<and> Y = ri_config_class G H T c R"
  proof (rule ri_config_graph_rep, fact graph_at, fact cp, fact xx)
    fix a b :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit G H T a A b B" and raw_at: "ri_known_challenge_raw u v a A R"
    have rr: "R = RIPPar (RIPNOut (ri_realize_ref a u) (ri_realize_ref a v)) A" by (fact raw_at[unfolded ri_known_challenge_raw_def])
    have raw_b: "ri_known_challenge_raw u v b B (RIPPar (RIPNOut (ri_realize_ref b u) (ri_realize_ref b v)) B)"
      unfolding ri_known_challenge_raw_def by (rule refl)
    show "\<exists>S. ri_known_challenge_raw u v b B S \<and> ri_config_orbit G H T a R b S"
      unfolding rr by (rule exI[where x="RIPPar (RIPNOut (ri_realize_ref b u) (ri_realize_ref b v)) B"], rule conjI,
          fact raw_b, rule ri_known_challenge_orbit, fact orb, fact chan_at, fact val_at)
  qed
  from ex_at obtain R where raw_at: "ri_known_challenge_raw u v c P R" and yy: "Y = ri_config_class G H T c R" by (elim exE conjE)
  have eq_at: "R = RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c v)) P" by (fact raw_at[unfolded ri_known_challenge_raw_def])
  show ?thesis by (fact yy[unfolded eq_at])
qed

lemma ri_known_challenge_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes xc: "X \<in> ri_config_carrier G H T" and chan_at: "ri_ref_kind G H u = Some RINameKind"
    and val_at: "ri_ref_kind G H v = Some K"
  shows "\<exists>!Y. ri_known_challenge G H T u v K X Y"
proof -
  from xc obtain c P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  let ?Y = "ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c v)) P)"
  have ch_at: "ri_known_challenge G H T u v K X ?Y" unfolding xx by (rule ri_known_challengeI, fact cp, fact chan_at, fact val_at)
  show ?thesis
  proof (rule ex1I[where a="?Y"], fact ch_at)
    fix Z :: "'d ri_conf_class"
    assume z_at: "ri_known_challenge G H T u v K X Z"
    show "Z = ?Y" by (rule ri_known_challenge_rep, fact z_at, fact cp, fact xx)
  qed
qed


section \<open>Fresh Name Challenge\<close>

(* Source theory: RI_Fresh_Name_Challenge (v1.1.0). Original body follows. *)

text \<open>The fresh challenge has three actual edges: public extension,
addition of the name output, and restriction of that public coordinate.
The representative equation below recovers the paper's chart-relative
Loc operation whenever the prescribed concrete name is fresh in the chart.\<close>
lemma ri_ref_kind_public_fresh_update:
  assumes fresh_at: "d \<notin> dom G" and decl_at: "ri_ref_kind G H u = Some L"
  shows "ri_ref_kind (G(d := Some K)) H u = Some L"
  using decl_at fresh_at by (cases u) (auto simp: dom_def)

definition ri_fresh_challenge :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_reference \<Rightarrow> ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_fresh_challenge G H T u d K X Y \<longleftrightarrow>
    d \<notin> dom G \<and> ri_ref_kind G H u = Some RINameKind \<and>
    (\<exists>A B. ri_public_extension G H T (G(d := Some K)) X A \<and>
      ri_known_challenge (G(d := Some K)) H T u (RIPublic d) K A B \<and> ri_name_close_at G H T d K B Y)"

lemma ri_fresh_challenge_unique:
  assumes ch_y: "ri_fresh_challenge G H T u d K X Y" and ch_z: "ri_fresh_challenge G H T u d K X Z"
  shows "Y = Z"
proof -
  from ch_y obtain A B where ea: "ri_public_extension G H T (G(d := Some K)) X A"
    and ka: "ri_known_challenge (G(d := Some K)) H T u (RIPublic d) K A B"
    and ca: "ri_name_close_at G H T d K B Y" unfolding ri_fresh_challenge_def by (elim conjE exE)
  from ch_z obtain C D where ec: "ri_public_extension G H T (G(d := Some K)) X C"
    and kc: "ri_known_challenge (G(d := Some K)) H T u (RIPublic d) K C D"
    and cc: "ri_name_close_at G H T d K D Z" unfolding ri_fresh_challenge_def by (elim conjE exE)
  have ac: "A = C" by (rule ri_public_extension_unique, fact ea, fact ec)
  have carrier_at: "A \<in> ri_config_carrier (G(d := Some K)) H T" by (rule ri_public_extension_target, fact ea)
  from carrier_at obtain c P where cp: "ri_config_rep (G(d := Some K)) H T c P" and xx: "A = ri_config_class (G(d := Some K)) H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim conjE exE)
  have bb: "B = ri_config_class (G(d := Some K)) H T c (RIPPar (RIPNOut (ri_realize_ref c u) d) P)"
    by (rule ri_known_challenge_rep[where v="RIPublic d", unfolded ri_realize_ref.simps], fact ka, fact cp, fact xx)
  have kc_at: "ri_known_challenge (G(d := Some K)) H T u (RIPublic d) K A D" by (fact kc[unfolded ac[symmetric]])
  have dd: "D = ri_config_class (G(d := Some K)) H T c (RIPPar (RIPNOut (ri_realize_ref c u) d) P)"
    by (rule ri_known_challenge_rep[where v="RIPublic d", unfolded ri_realize_ref.simps], fact kc_at, fact cp, fact xx)
  have bd: "B = D" by (rule trans, fact bb, fact dd[symmetric])
  show ?thesis by (rule ri_name_close_at_unique, fact ca, fact cc[unfolded bd[symmetric]])
qed

lemma ri_fresh_challengeI:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and chan_at: "ri_ref_kind G H u = Some RINameKind"
    and fresh_at: "d \<notin> dom (ri_chart_env G H c)"
  shows "ri_fresh_challenge G H T u d K (ri_config_class G H T c P)
    (ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) P)))"
proof -
  let ?J = "G(d := Some K)"
  let ?A = "ri_config_class ?J H T c P"
  let ?R = "RIPPar (RIPNOut (ri_realize_ref c u) d) P"
  let ?B = "ri_config_class ?J H T c ?R"
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have nf: "d \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact chart_at, fact fresh_at)
  have ext_at: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact nf)
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have new_chart: "ri_chart_ok ?J H c" by (rule ri_chart_public_single, fact chart_at, fact fresh_at)
  have ext_graph: "ri_public_extension G H T ?J (ri_config_class G H T c P) ?A"
    unfolding ri_public_extension_def by (rule conjI, fact ext_at, rule conjI, fact fj,
      rule exI[where x=c], rule exI[where x=P], rule conjI, fact cp, rule conjI, fact new_chart, rule conjI, rule refl, rule refl)
  have cpj: "ri_config_rep ?J H T c P" by (rule ri_config_public_rep, fact cp, fact ext_at, fact fj, fact new_chart)
  have chan_j: "ri_ref_kind ?J H u = Some RINameKind" by (rule ri_ref_kind_public_fresh_update, fact nf, fact chan_at)
  have val_j: "ri_ref_kind ?J H (RIPublic d) = Some K" by simp
  have graph_at: "ri_known_challenge ?J H T u (RIPublic d) K ?A ?B"
    by (rule ri_known_challengeI[where v="RIPublic d", unfolded ri_realize_ref.simps], fact cpj, fact chan_j, fact val_j)
  have rep_b: "ri_config_rep ?J H T c ?R"
    by (rule ri_known_challenge_rep_wf[where v="RIPublic d", unfolded ri_realize_ref.simps], fact cpj, fact chan_j, fact val_j)
  have close_at: "ri_name_close_at G H T d K ?B (ri_config_class G H T c (RIPNew d K ?R))"
    by (rule ri_name_close_atI, fact nf, fact rep_b)
  show ?thesis unfolding ri_fresh_challenge_def
    by (rule conjI, fact nf, rule conjI, fact chan_at, rule exI[where x="?A"], rule exI[where x="?B"],
        rule conjI, fact ext_graph, rule conjI, fact graph_at, fact close_at)
qed

lemma ri_fresh_challenge_rep:
  assumes ch_at: "ri_fresh_challenge G H T u d K X Y" and cp: "ri_config_rep G H T c P"
    and xx: "X = ri_config_class G H T c P" and fresh_at: "d \<notin> dom (ri_chart_env G H c)"
  shows "Y = ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) P))"
proof -
  note chan_at = ch_at[unfolded ri_fresh_challenge_def, THEN conjunct2, THEN conjunct1]
  have built_at: "ri_fresh_challenge G H T u d K X (ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) P)))"
    unfolding xx by (rule ri_fresh_challengeI, fact cp, fact chan_at, fact fresh_at)
  show ?thesis by (rule ri_fresh_challenge_unique, fact ch_at, fact built_at)
qed

lemma ri_fresh_challenge_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes xc: "X \<in> ri_config_carrier G H T" and chan_at: "ri_ref_kind G H u = Some RINameKind"
    and nf: "d \<notin> dom G"
  shows "\<exists>!Y. ri_fresh_challenge G H T u d K X Y"
proof -
  from xc obtain c P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have fj: "finite (dom (G(d := Some K)))" by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have chart_ex: "\<exists>j. ri_chart_ok (G(d := Some K)) H j" by (rule ri_chart_exists, fact fj, fact fh)
  from chart_ex obtain j where jj: "ri_chart_ok (G(d := Some K)) H j" by (elim exE)
  have small_at: "ri_chart_ok G H j" by (rule ri_public_discharge_chart(1)[where n=d and K=K], fact nf, fact jj)
  have fresh_at: "d \<notin> dom (ri_chart_env G H j)" by (rule ri_public_discharge_chart(2)[where K=K], fact nf, fact jj)
  have rep_ex: "\<exists>Q. ri_config_orbit G H T c P j Q" by (rule ri_config_common_chart, fact cp, fact small_at)
  from rep_ex obtain Q where orb: "ri_config_orbit G H T c P j Q" by (elim exE)
  have jq: "ri_config_rep G H T j Q" by (rule ri_config_orbit_rep(2), fact orb)
  have eq_at: "ri_config_class G H T c P = ri_config_class G H T j Q" by (rule ri_config_class_eq[THEN iffD2], fact cp, fact jq, fact orb)
  let ?Y = "ri_config_class G H T j (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref j u) d) Q))"
  have ch_at: "ri_fresh_challenge G H T u d K X ?Y" unfolding xx eq_at by (rule ri_fresh_challengeI, fact jq, fact chan_at, fact fresh_at)
  show ?thesis
  proof (rule ex1I[where a="?Y"], fact ch_at)
    fix Z :: "'d ri_conf_class"
    assume z_at: "ri_fresh_challenge G H T u d K X Z"
    show "Z = ?Y" by (rule ri_fresh_challenge_unique, fact z_at, fact ch_at)
  qed
qed


section \<open>Demand Challenge\<close>

(* Source theory: RI_Demand_Challenge (v1.1.0). Original body follows. *)

text \<open>FV157 ChV: the provider and defender use the SAME concrete chart.
The enumeration is of resource indices, including distinct indices with equal subjects.\<close>
lemma ri_demand_challenge_rep_wf:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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

definition ri_demand_challenge :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
