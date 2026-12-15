theory RI_Discharge_Delay_NWSS
  imports RI_Discharge_Beta_Reduction
    RI_NWSS_Promotion_Closure
    RI_Causal_Tau_Coverage
begin

section \<open>Challenge Replay\<close>

(* Source theory: RI_RC_A_Challenge_Replay (v1.1.0). Original body follows. *)

text \<open>Replay an actual semantic Tau before completing a fixed challenge.
These lemmas do not assume any equivalence or stability under a noninjective
substitution. Fresh challenge indices need not be fresh in a given chart.\<close>

lemma ri_rc_a_tau_representatives:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Delay NWSS\<close>

(* Source theory: RI_RC_A_Delay_NWSS (v1.1.0). Original body follows. *)

text \<open>A sufficient coinduction principle for deterministic silent administrative
steps, at ALL handle worlds. The delay family need not be an NWSS. Its
four unary closure fields and isolation are the remaining concrete proof
obligations. The other five NWSS fields are derived here, including the
reverse input challenges and arbitrary requested BOut handle.\<close>

definition ri_rc_a_delay_family :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nwss_family" where
  "ri_rc_a_delay_family D G H T X Y \<longleftrightarrow>
    ri_nwss_identity G H T X Y \<or> D G H T X Y \<or> D G H T Y X"

lemma ri_rc_a_delay_identity:
  "ri_nwss_identity G H T X Y \<Longrightarrow> ri_rc_a_delay_family D G H T X Y"
  unfolding ri_rc_a_delay_family_def by blast

lemma ri_rc_a_delay_bout_prepend:
  assumes st: "ri_sem_tau_star k G H T X Y" and w: "ri_weak_bout_res k G H T Y u K C"
  shows "ri_weak_bout_res k G H T X u K C"
  using w unfolding ri_weak_bout_res_def by (blast intro: ri_weak_bout_at_prepend[OF st])

lemma ri_rc_a_delay_reverse_tau:
  assumes st: "ri_sem_tau k G H T X Y"
  shows "ri_nwss_tau_at k ri_nwss_identity G H T Y X"
proof (unfold ri_nwss_tau_at_def, intro allI impI)
  fix A assume r: "ri_sem_tau k G H T Y A"
  have ac: "A \<in> ri_config_carrier G H T" by (fact ri_nb_class_carriers(2)[OF r, unfolded ri_nb_target.simps])
  have path: "ri_sem_tau_star k G H T X A"
    by (rule ri_sem_tau_star_trans, rule ri_sem_tau_star_one, fact st, rule ri_sem_tau_star_one, fact r)
  show "\<exists>B. ri_sem_tau_star k G H T X B \<and> ri_nwss_identity G H T A B"
    by (rule exI[where x=A], rule conjI, fact path, unfold ri_nwss_identity_def, rule conjI, rule refl, fact ac)
qed

lemma ri_rc_a_delay_reverse_nin:
  assumes st: "ri_sem_tau k G H T X Y"
  shows "ri_nwss_nin_at k ri_nwss_identity G H T Y X"
proof (unfold ri_nwss_nin_at_def, intro allI impI conjI)
  fix u K C w
  assume r: "ri_nin_res_step k G H T Y u K C" and wk: "ri_ref_kind G H w = Some K"
  from ri_nwss_identity_nin[of k G H T Y] r wk obtain A B Z where
    recv: "ri_known_receive_res G H T K w C A" and ch: "ri_known_challenge G H T u w K Y B"
    and run: "ri_sem_tau_star k G H T B Z" and id: "ri_nwss_identity G H T A Z"
    unfolding ri_nwss_nin_at_def by blast
  from ri_rc_a_known_challenge_replay[OF st ch] obtain B' where
    ch': "ri_known_challenge G H T u w K X B'" and r': "ri_sem_tau k G H T B' B" by (elim exE conjE)
  have run': "ri_sem_tau_star k G H T B' Z"
    by (rule ri_sem_tau_star_trans, rule ri_sem_tau_star_one, fact r', fact run)
  show "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K X B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_nwss_identity G H T A Z"
    by (rule exI[where x=A], rule exI[where x=B'], rule exI[where x=Z], intro conjI, fact recv, fact ch', fact run', fact id)
next
  fix u K C d
  assume r: "ri_nin_res_step k G H T Y u K C" and df: "d \<notin> dom G"
  from ri_nwss_identity_nin[of k G H T Y] r df obtain A B Z where
    recv: "ri_fresh_receive G H T K C A" and ch: "ri_fresh_challenge G H T u d K Y B"
    and run: "ri_sem_tau_star k G H T B Z" and id: "ri_nwss_identity G H T A Z"
    unfolding ri_nwss_nin_at_def by blast
  from ri_rc_a_fresh_challenge_replay[OF st ch] obtain B' where
    ch': "ri_fresh_challenge G H T u d K X B'" and r': "ri_sem_tau k G H T B' B" by (elim exE conjE)
  have run': "ri_sem_tau_star k G H T B' Z"
    by (rule ri_sem_tau_star_trans, rule ri_sem_tau_star_one, fact r', fact run)
  show "\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K X B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_nwss_identity G H T A Z"
    by (rule exI[where x=A], rule exI[where x=B'], rule exI[where x=Z], intro conjI, fact recv, fact ch', fact run', fact id)
qed

lemma ri_rc_a_delay_reverse_vin:
  assumes st: "ri_sem_tau k G H T X Y"
  shows "ri_nwss_vin_at k ri_nwss_identity G H T Y X"
proof (unfold ri_nwss_vin_at_def, intro allI impI)
  fix d A v
  assume r: "ri_sem_demand_class_step k G H T Y d A" and pay: "ri_sem_supply_ok G H T d v"
  from ri_nwss_identity_vin[of k G H T Y] r pay obtain B C Z where
    dis: "ri_sem_discharge G H T d v A B" and ch: "ri_demand_challenge G H T d v Y C"
    and run: "ri_sem_tau_star k G H T C Z" and id: "ri_nwss_identity G H T B Z"
    unfolding ri_nwss_vin_at_def by blast
  from ri_rc_a_demand_challenge_replay[OF st ch] obtain C' where
    ch': "ri_demand_challenge G H T d v X C'" and r': "ri_sem_tau k G H T C' C" by (elim exE conjE)
  have run': "ri_sem_tau_star k G H T C' Z"
    by (rule ri_sem_tau_star_trans, rule ri_sem_tau_star_one, fact r', fact run)
  show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and> ri_demand_challenge G H T d v X C \<and>
    ri_sem_tau_star k G H T C Z \<and> ri_nwss_identity G H T B Z"
    by (rule exI[where x=B], rule exI[where x=C'], rule exI[where x=Z], intro conjI, fact dis, fact ch', fact run', fact id)
qed

lemma ri_rc_a_delay_reverse_out:
  assumes st: "ri_sem_tau k G H T X Y"
  shows "ri_nwss_out_at k ri_nwss_identity G H T Y X"
  using ri_nwss_identity_out[of k G H T Y] unfolding ri_nwss_out_at_def
  by (blast intro: ri_sem_weak_out_prepend[OF ri_sem_tau_star_one[OF st]])

lemma ri_rc_a_delay_reverse_bout:
  assumes st: "ri_sem_tau k G H T X Y"
  shows "ri_nwss_bout_at k ri_nwss_identity G H T Y X"
  using ri_nwss_identity_bout[of k G H T Y] unfolding ri_nwss_bout_at_def
  by (blast intro: ri_rc_a_delay_bout_prepend[OF ri_sem_tau_star_one[OF st]])

lemma ri_rc_a_delay_forward_tau:
  assumes st: "ri_sem_tau k G H T X Y" and unique: "\<And>A. ri_sem_tau k G H T X A \<Longrightarrow> A = Y"
  shows "ri_nwss_tau_at k ri_nwss_identity G H T X Y"
proof (unfold ri_nwss_tau_at_def, intro allI impI)
  fix A assume r: "ri_sem_tau k G H T X A"
  have yc: "Y \<in> ri_config_carrier G H T" by (fact ri_nb_class_carriers(2)[OF st, unfolded ri_nb_target.simps])
  have eq: "A = Y" by (rule unique, fact r)
  show "\<exists>B. ri_sem_tau_star k G H T Y B \<and> ri_nwss_identity G H T A B"
    unfolding eq by (rule exI[where x=Y], rule conjI, rule ri_sem_tau_star_refl, fact yc,
        unfold ri_nwss_identity_def, rule conjI, rule refl, fact yc)
qed

theorem ri_rc_a_delay_is_nwss:
  fixes D :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes edge: "\<And>G H T X Y. D G H T X Y \<Longrightarrow> ri_sem_tau k G H T X Y"
    and unique: "\<And>G H T X Y A. D G H T X Y \<Longrightarrow> ri_sem_tau k G H T X A \<Longrightarrow> A = Y"
    and nin: "\<And>G H T X Y u K C. D G H T X Y \<Longrightarrow> \<not> ri_nin_res_step k G H T X u K C"
    and vin: "\<And>G H T X Y d A. D G H T X Y \<Longrightarrow> \<not> ri_sem_demand_class_step k G H T X d A"
    and out: "\<And>G H T X Y l A. D G H T X Y \<Longrightarrow> ri_sem_output_label l \<Longrightarrow> \<not> ri_nb_class_step k G H T X l A"
    and bout: "\<And>G H T X Y u K C. D G H T X Y \<Longrightarrow> \<not> ri_bout_res_step k G H T X u K C"
    and pdis: "\<And>G H T X Y. D G H T X Y \<Longrightarrow> ri_nwss_pdis_at D G H T X Y"
    and vdis: "\<And>G H T X Y. D G H T X Y \<Longrightarrow> ri_nwss_vdis_at D G H T X Y"
    and mon: "\<And>G H T X Y. D G H T X Y \<Longrightarrow> ri_nwss_mon_at D G H T X Y"
    and world: "\<And>G H T X Y. D G H T X Y \<Longrightarrow> ri_nwss_world_at D G H T X Y"
  shows "ri_nwss k (ri_rc_a_delay_family D)"
proof -
  let ?R = "ri_rc_a_delay_family D"
  have inc: "\<And>G H T X Y. ri_nwss_identity G H T X Y \<Longrightarrow> ?R G H T X Y" by (rule ri_rc_a_delay_identity)
  have sym: "\<And>G H T X Y. ?R G H T X Y \<Longrightarrow> ?R G H T Y X"
    unfolding ri_rc_a_delay_family_def ri_nwss_identity_def by blast
  have dc: "\<And>G H T X Y. D G H T X Y \<Longrightarrow> X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
  proof -
    fix G H T X Y assume d: "D G H T X Y"
    note st = edge[OF d]
    show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
      by (rule conjI, rule ri_nb_class_carriers(1), fact st,
          fact ri_nb_class_carriers(2)[OF st, unfolded ri_nb_target.simps])
  qed
  show ?thesis
  proof (rule ri_nwssI)
    fix G H T X Y assume r: "?R G H T X Y"
    show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
      using r unfolding ri_rc_a_delay_family_def ri_nwss_identity_def by (blast dest: dc)
  next
    fix G H T X Y assume r: "?R G H T X Y"
    show "?R G H T Y X" by (rule sym, fact r)
  next
    fix G H T X Y assume r: "?R G H T X Y"
    from r consider (Id) "ri_nwss_identity G H T X Y" | (Fwd) "D G H T X Y" | (Rev) "D G H T Y X"
      unfolding ri_rc_a_delay_family_def by blast
    then show "ri_nwss_obligations k ?R G H T X Y"
    proof cases
      case Id
      have eq: "X = Y" using Id unfolding ri_nwss_identity_def by blast
      have id_obs: "ri_nwss_obligations k ri_nwss_identity G H T X X"
        by (rule ri_nwss_identity_obligations)
      have lifted: "ri_nwss_obligations k ?R G H T X X"
        by (rule ri_nwss_obligations_mono[where R=ri_nwss_identity and S="?R"],
            erule inc, fact id_obs)
      show ?thesis unfolding eq[symmetric] by (fact lifted)
    next
      case Fwd
      show ?thesis
      proof (rule ri_nwss_obligationsI)
        have tau_id: "ri_nwss_tau_at k ri_nwss_identity G H T X Y"
          by (rule ri_rc_a_delay_forward_tau, rule edge[OF Fwd], rule unique[OF Fwd], assumption)
        show "ri_nwss_tau_at k ?R G H T X Y"
          by (rule ri_nwss_tau_mono[where R=ri_nwss_identity and S="?R"], erule inc, fact tau_id)
        show "ri_nwss_nin_at k ?R G H T X Y" unfolding ri_nwss_nin_at_def using nin[OF Fwd] by blast
        show "ri_nwss_vin_at k ?R G H T X Y" unfolding ri_nwss_vin_at_def using vin[OF Fwd] by blast
        show "ri_nwss_out_at k ?R G H T X Y" unfolding ri_nwss_out_at_def using out[OF Fwd] by blast
        show "ri_nwss_bout_at k ?R G H T X Y" unfolding ri_nwss_bout_at_def using bout[OF Fwd] by blast
        show "ri_nwss_pdis_at ?R G H T X Y" using pdis[OF Fwd] unfolding ri_nwss_pdis_at_def ri_rc_a_delay_family_def by blast
        show "ri_nwss_vdis_at ?R G H T X Y" using vdis[OF Fwd] unfolding ri_nwss_vdis_at_def ri_rc_a_delay_family_def by blast
        show "ri_nwss_mon_at ?R G H T X Y" using mon[OF Fwd] unfolding ri_nwss_mon_at_def ri_rc_a_delay_family_def by blast
        show "ri_nwss_world_at ?R G H T X Y" using world[OF Fwd] unfolding ri_nwss_world_at_def ri_rc_a_delay_family_def by blast
      qed
    next
      case Rev
      note st = edge[OF Rev]
      show ?thesis
      proof (rule ri_nwss_obligationsI)
        have tau_id: "ri_nwss_tau_at k ri_nwss_identity G H T X Y"
          by (rule ri_rc_a_delay_reverse_tau[OF st])
        show "ri_nwss_tau_at k ?R G H T X Y"
          by (rule ri_nwss_tau_mono[where R=ri_nwss_identity and S="?R"], erule inc, fact tau_id)
        have nin_id: "ri_nwss_nin_at k ri_nwss_identity G H T X Y"
          by (rule ri_rc_a_delay_reverse_nin[OF st])
        show "ri_nwss_nin_at k ?R G H T X Y"
          by (rule ri_nwss_nin_mono[where R=ri_nwss_identity and S="?R"], erule inc, fact nin_id)
        have vin_id: "ri_nwss_vin_at k ri_nwss_identity G H T X Y"
          by (rule ri_rc_a_delay_reverse_vin[OF st])
        show "ri_nwss_vin_at k ?R G H T X Y"
          by (rule ri_nwss_vin_mono[where R=ri_nwss_identity and S="?R"], erule inc, fact vin_id)
        have out_id: "ri_nwss_out_at k ri_nwss_identity G H T X Y"
          by (rule ri_rc_a_delay_reverse_out[OF st])
        show "ri_nwss_out_at k ?R G H T X Y"
          by (rule ri_nwss_out_mono[where R=ri_nwss_identity and S="?R"], erule inc, fact out_id)
        have bout_id: "ri_nwss_bout_at k ri_nwss_identity G H T X Y"
          by (rule ri_rc_a_delay_reverse_bout[OF st])
        show "ri_nwss_bout_at k ?R G H T X Y"
          by (rule ri_nwss_bout_mono[where R=ri_nwss_identity and S="?R"], erule inc, fact bout_id)
        show "ri_nwss_pdis_at ?R G H T X Y" using pdis[OF Rev] unfolding ri_nwss_pdis_at_def ri_rc_a_delay_family_def by blast
        show "ri_nwss_vdis_at ?R G H T X Y" using vdis[OF Rev] unfolding ri_nwss_vdis_at_def ri_rc_a_delay_family_def by blast
        show "ri_nwss_mon_at ?R G H T X Y" using mon[OF Rev] unfolding ri_nwss_mon_at_def ri_rc_a_delay_family_def by blast
        show "ri_nwss_world_at ?R G H T X Y" using world[OF Rev] unfolding ri_nwss_world_at_def ri_rc_a_delay_family_def by blast
      qed
    qed
  qed
qed

end
