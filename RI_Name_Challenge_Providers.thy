theory RI_Name_Challenge_Providers
  imports RI_Fresh_Name_Substitution
begin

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
  fixes G :: "'d::fs ri_nctx"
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

definition ri_known_challenge :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
