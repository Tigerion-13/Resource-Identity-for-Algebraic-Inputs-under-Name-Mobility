theory RI_RC_A_Challenge_Replay
  imports RI_RC_A_Beta_Reduction RI_Promotion_Fresh_Challenge RI_Causal_Output_Replay
begin

text \<open>Replay an actual semantic Tau before completing a fixed challenge.
These lemmas do not assume any equivalence or stability under a noninjective
substitution. Fresh challenge indices need not be fresh in a given chart.\<close>

lemma ri_rc_a_tau_representatives:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_sem_tau k G H T X Y"
  obtains c P Q where "ri_config_rep G H T c P" "ri_config_rep G H T c Q"
    "X = ri_config_class G H T c P" "Y = ri_config_class G H T c Q"
    "ri_red k (ri_chart_env G H c) T P Q"
proof -
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nb_class_carriers(1), fact st)
  from xc obtain c P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  from ri_sem_tau_rep[OF cp, THEN iffD1, OF st[unfolded xx]] obtain Q where
    r: "ri_red k (ri_chart_env G H c) T P Q" and yy: "Y = ri_config_class G H T c Q"
    by (elim exE conjE)
  have cq: "ri_config_rep G H T c Q"
    by (rule ri_causal_rep_from_wf, fact cp, rule ri_red_subject, fact r)
  show ?thesis by (rule that, fact cp, fact cq, fact xx, fact yy, fact r)
qed

lemma ri_rc_a_known_challenge_replay:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_sem_tau k G H T X Y" and ch: "ri_known_challenge G H T u w K Y B"
  shows "\<exists>A. ri_known_challenge G H T u w K X A \<and> ri_sem_tau k G H T A B"
proof -
  from ri_rc_a_tau_representatives[OF st] obtain c P Q where cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and xx: "X = ri_config_class G H T c P"
    and yy: "Y = ri_config_class G H T c Q" and r: "ri_red k (ri_chart_env G H c) T P Q" by blast
  let ?F = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)"
  let ?A = "ri_config_class G H T c (RIPPar ?F P)"
  note chan = ch[unfolded ri_known_challenge_def, THEN conjunct1]
  note val = ch[unfolded ri_known_challenge_def, THEN conjunct2, THEN conjunct1]
  have ap: "ri_config_rep G H T c (RIPPar ?F P)" by (rule ri_known_challenge_rep_wf, fact cp, fact chan, fact val)
  have wf: "ri_proc_wf (ri_chart_env G H c) T ?F"
    by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_config_rep_proc, fact ap)
  have aa: "ri_known_challenge G H T u w K X ?A" unfolding xx
    by (rule ri_known_challengeI, fact cp, fact chan, fact val)
  have bb: "B = ri_config_class G H T c (RIPPar ?F Q)"
    by (rule ri_known_challenge_rep, fact ch, fact cq, fact yy)
  have edge: "ri_sem_tau k G H T ?A B" unfolding bb
    by (rule ri_sem_tau_rep[OF ap, THEN iffD2], rule exI[where x="RIPPar ?F Q"],
        rule conjI, rule ri_red.ActRight, fact wf, fact r, rule refl)
  show ?thesis by (rule exI[where x="?A"], rule conjI, fact aa, fact edge)
qed

lemma ri_rc_a_demand_challenge_replay:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_sem_tau k G H T X Y" and ch: "ri_demand_challenge G H T d v Y B"
  shows "\<exists>A. ri_demand_challenge G H T d v X A \<and> ri_sem_tau k G H T A B"
proof -
  from ri_rc_a_tau_representatives[OF st] obtain c P Q where cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and xx: "X = ri_config_class G H T c P"
    and yy: "Y = ri_config_class G H T c Q" and r: "ri_red k (ri_chart_env G H c) T P Q" by blast
  from ch obtain zs where dem: "ri_sem_demand_ok G H T d" and pay: "ri_sem_supply_ok G H T d v"
    and dist: "distinct zs" and sets: "set zs = dom d" unfolding ri_demand_challenge_def by blast
  let ?F = "ri_demand_providers (ri_realize_demand c d) v zs"
  let ?A = "ri_config_class G H T c (RIPPar ?F P)"
  have ap: "ri_config_rep G H T c (RIPPar ?F P)" by (rule ri_demand_challenge_rep_wf, fact cp, fact dem, fact pay, fact sets)
  have wf: "ri_proc_wf (ri_chart_env G H c) T ?F"
    by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_config_rep_proc, fact ap)
  have aa: "ri_demand_challenge G H T d v X ?A" unfolding xx
    by (rule ri_demand_challengeI, fact cp, fact dem, fact pay, fact dist, fact sets)
  have bb: "B = ri_config_class G H T c (RIPPar ?F Q)"
    by (rule ri_demand_challenge_rep, fact ch, fact cq, fact yy, fact dist, fact sets)
  have edge: "ri_sem_tau k G H T ?A B" unfolding bb
    by (rule ri_sem_tau_rep[OF ap, THEN iffD2], rule exI[where x="RIPPar ?F Q"],
        rule conjI, rule ri_red.ActRight, fact wf, fact r, rule refl)
  show ?thesis by (rule exI[where x="?A"], rule conjI, fact aa, fact edge)
qed

lemma ri_rc_a_fresh_challenge_replay:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_sem_tau k G H T X Y" and ch: "ri_fresh_challenge G H T u d K Y B"
  shows "\<exists>A. ri_fresh_challenge G H T u d K X A \<and> ri_sem_tau k G H T A B"
proof -
  from ri_rc_a_tau_representatives[OF st] obtain c P Q where cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and xx: "X = ri_config_class G H T c P"
    and yy: "Y = ri_config_class G H T c Q" and r: "ri_red k (ri_chart_env G H c) T P Q" by blast
  let ?E = "ri_chart_env G H c"
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cp]]
  have fg: "finite (dom ?E)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  from ri_subst_fresh_decl[OF fg] obtain e where ef: "e \<notin> dom ?E" by (elim exE)
  have eg: "e \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact ef)
  note df = ch[unfolded ri_fresh_challenge_def, THEN conjunct1]
  note chan = ch[unfolded ri_fresh_challenge_def, THEN conjunct2, THEN conjunct1]
  let ?F = "RIPNOut (ri_realize_ref c u) e"
  let ?P = "RIPNew e K (RIPPar ?F P)"
  let ?Q = "RIPNew e K (RIPPar ?F Q)"
  let ?A = "ri_config_class G H T c ?P"
  let ?B = "ri_config_class G H T c ?Q"
  have ap: "ri_config_rep G H T c ?P" by (rule ri_fresh_challenge_concrete_wf, fact cp, fact chan, fact ef)
  have body: "ri_proc_wf (?E(e := Some K)) T (RIPPar ?F P)"
    by (rule ri_boundary_wf_new_body, rule ri_config_rep_proc, fact ap, fact ef)
  have wf: "ri_proc_wf (?E(e := Some K)) T ?F" by (rule ri_completion_wf_par_components[THEN conjunct1], fact body)
  have big: "ri_red k (?E(e := Some K)) T P Q" by (rule ri_owner_red_weaken_one, fact r, fact ef)
  have raw: "ri_red k ?E T ?P ?Q"
    by (rule ri_red.ActNew, fact fg, fact ft, fact ef, rule ri_red.ActRight, fact wf, fact big)
  have edge: "ri_sem_tau k G H T ?A ?B"
    by (rule ri_sem_tau_rep[OF ap, THEN iffD2], rule exI[where x="?Q"], rule conjI, fact raw, rule refl)
  have ae: "ri_fresh_challenge G H T u e K X ?A" unfolding xx
    by (rule ri_fresh_challengeI, fact cp, fact chan, fact ef)
  have be: "ri_fresh_challenge G H T u e K Y ?B" unfolding yy
    by (rule ri_fresh_challengeI, fact cq, fact chan, fact ef)
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nb_class_carriers(1), fact st)
  have yc: "Y \<in> ri_config_carrier G H T" unfolding yy by (rule ri_config_class_member, fact cq)
  have bb: "B = ?B" by (rule ri_fresh_challenge_index_equal, fact yc, fact ch, fact be)
  from ri_fresh_challenge_exists_unique[OF xc chan df, where K=K] obtain A where ad: "ri_fresh_challenge G H T u d K X A" by (elim ex1E)
  have aa: "A = ?A" by (rule ri_fresh_challenge_index_equal, fact xc, fact ad, fact ae)
  show ?thesis by (rule exI[where x=A], rule conjI, fact ad, unfold aa bb, fact edge)
qed

end
