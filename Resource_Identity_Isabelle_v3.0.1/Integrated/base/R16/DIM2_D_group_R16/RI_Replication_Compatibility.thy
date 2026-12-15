theory RI_Replication_Compatibility
  imports RI_Replication_Tau
begin

section \<open>Replication Image\<close>

(* Source theory: RI_Replication_Image (v1.1.0). Original body follows. *)

text \<open>Same-chart replication image. The finite fronts and the
retained templates are separately related by the already established E.
No unfolding of replication is a structural congruence rule.\<close>
definition ri_rep_image :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family" where
  "ri_rep_image k G H T X Y \<longleftrightarrow>
    (\<exists>c P Q F L. ri_config_rep G H T c P \<and> ri_config_rep G H T c Q \<and>
      ri_config_rep G H T c F \<and> ri_config_rep G H T c L \<and>
      ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q) \<and>
      ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L) \<and>
      X = ri_config_class G H T c (RIPPar (RIPRep P) F) \<and>
      Y = ri_config_class G H T c (RIPPar (RIPRep Q) L))"

lemma ri_rep_imageI:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_rep_image k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class G H T c (RIPPar (RIPRep Q) L))"
  unfolding ri_rep_image_def
  by (rule exI[where x=c], rule exI[where x=P], rule exI[where x=Q], rule exI[where x=F], rule exI[where x=L],
      rule conjI, fact cp, rule conjI, fact cq, rule conjI, fact cf, rule conjI, fact cl,
      rule conjI, fact bodies, rule conjI, fact fronts, rule conjI, rule refl, rule refl)

lemma ri_rep_image_carriers:
  assumes at: "ri_rep_image k G H T X Y"
  shows "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
proof -
  from at obtain c P Q F L where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and x: "X = ri_config_class G H T c (RIPPar (RIPRep P) F)" and y: "Y = ri_config_class G H T c (RIPPar (RIPRep Q) L)"
    unfolding ri_rep_image_def by (elim exE conjE)
  show ?thesis unfolding x y
    by (rule conjI, rule ri_config_class_member, rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf,
      rule ri_config_class_member, rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
qed

lemma ri_rep_image_sym:
  assumes at: "ri_rep_image k G H T X Y"
  shows "ri_rep_image k G H T Y X"
proof -
  from at obtain c P Q F L where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and xe: "X = ri_config_class G H T c (RIPPar (RIPRep P) F)" and ye: "Y = ri_config_class G H T c (RIPPar (RIPRep Q) L)"
    unfolding ri_rep_image_def by (elim exE conjE)
  show ?thesis unfolding xe ye
    by (rule ri_rep_imageI, fact cq, fact cp, fact cl, fact cf,
      rule ri_nwss_equiv_parts(3), fact bodies, rule ri_nwss_equiv_parts(3), fact fronts)
qed

lemma ri_rep_tau_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_nwss_tau_at k (ri_rep_image k) G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class G H T c (RIPPar (RIPRep Q) L))"
  unfolding ri_nwss_tau_at_def
proof (intro allI impI)
  fix X assume attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) X"
  from ri_rep_tau_match_components[OF cp cq cf cl bodies fronts attack] obtain F' L' where
    cf': "ri_config_rep G H T c F'" and cl': "ri_config_rep G H T c L'"
    and rel: "ri_nwss_equiv k G H T (ri_config_class G H T c F') (ri_config_class G H T c L')"
    and eq: "X = ri_config_class G H T c (RIPPar (RIPRep P) F')"
    and run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) (ri_config_class G H T c (RIPPar (RIPRep Q) L'))"
    by (elim exE conjE)
  show "\<exists>Y. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) Y \<and> ri_rep_image k G H T X Y"
    by (rule exI, rule conjI, fact run, unfold eq, rule ri_rep_imageI, fact cp, fact cq, fact cf', fact cl', fact bodies, fact rel)
qed

lemma ri_rep_supplied_tau:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and cs: "ri_config_rep G H T c S"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar S (RIPPar (RIPRep P) F))) X"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar S (RIPPar (RIPRep Q) L))) Z \<and> ri_rep_image k G H T X Z"
proof -
  note rp = ri_rep_config[OF cp]
  note rq = ri_rep_config[OF cq]
  note sf = ri_cpar_rep[OF cs cf]
  note sl = ri_cpar_rep[OF cs cl]
  have rel: "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPPar S F)) (ri_config_class G H T c (RIPPar S L))"
    by (rule ri_nwss_equiv_common_par, fact cf, fact cl, fact cs, fact fronts)
  have a: "ri_config_class G H T c (RIPPar S (RIPPar (RIPRep P) F)) = ri_config_class G H T c (RIPPar (RIPRep P) (RIPPar S F))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cs, rule ri_cpar_rep, fact rp, fact cf,
      rule ri_sc_par_swap_heads, rule ri_config_rep_proc, fact cs, rule ri_config_rep_proc, fact rp, rule ri_config_rep_proc, fact cf)
  have b: "ri_config_class G H T c (RIPPar S (RIPPar (RIPRep Q) L)) = ri_config_class G H T c (RIPPar (RIPRep Q) (RIPPar S L))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cs, rule ri_cpar_rep, fact rq, fact cl,
      rule ri_sc_par_swap_heads, rule ri_config_rep_proc, fact cs, rule ri_config_rep_proc, fact rq, rule ri_config_rep_proc, fact cl)
  have field: "ri_nwss_tau_at k (ri_rep_image k) G H T (ri_config_class G H T c (RIPPar (RIPRep P) (RIPPar S F))) (ri_config_class G H T c (RIPPar (RIPRep Q) (RIPPar S L)))"
    by (rule ri_rep_tau_field, fact cp, fact cq, fact sf, fact sl, fact bodies, fact rel)
  have attack': "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPRep P) (RIPPar S F))) X"
    by (fact attack[unfolded a])
  have all_at: "\<forall>Z. ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPRep P) (RIPPar S F))) Z \<longrightarrow>
      (\<exists>V. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) (RIPPar S L))) V \<and> ri_rep_image k G H T Z V)"
    by (fact field[unfolded ri_nwss_tau_at_def])
  show ?thesis unfolding b by (rule mp[OF all_at[THEN spec] attack'])
qed


section \<open>Replication Challenges\<close>

(* Source theory: RI_Replication_Challenges (v1.1.0). Original body follows. *)

lemma ri_rep_known_challenge:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) u K C"
    and decl: "ri_ref_kind G H w = Some K"
  shows "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and>
    ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_rep_image k G H T A Z"
proof -
  let ?S = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c w) :: 'd ri_proc"
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have both: "ri_config_rep G H T c (RIPPar (RIPRep P) F)" by (rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf)
  have bothq: "ri_config_rep G H T c (RIPPar (RIPRep Q) L)" by (rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
  have csp: "ri_config_rep G H T c (RIPPar ?S F)" by (rule ri_known_challenge_rep_wf, fact cf, fact chan, fact decl)
  have cs: "ri_config_rep G H T c ?S"
    by (rule ri_causal_rep_from_wf, fact cf, rule ri_completion_wf_par_components[THEN conjunct1], rule ri_config_rep_proc, fact csp)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  from ri_known_receive_res_exists_unique[OF cc decl] obtain A where recv_at: "ri_known_receive_res G H T K w C A" by blast
  have chp: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep P) F))
      (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep P) F)))"
    by (rule ri_known_challengeI, fact both, fact chan, fact decl)
  have chq: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep Q) L))
      (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep Q) L)))"
    by (rule ri_known_challengeI, fact bothq, fact chan, fact decl)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep P) F))) A"
    by (rule ri_known_challenge_completion, fact step_at, fact recv_at, fact chp)
  from ri_rep_supplied_tau[OF cp cq cf cl bodies fronts cs attack] obtain Z where
    run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep Q) L))) Z"
    and end_rel: "ri_rep_image k G H T A Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=A], rule exI[where x="ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep Q) L))"],
    rule exI[where x=Z], rule conjI, fact recv_at, rule conjI, fact chq, rule conjI, fact run, fact end_rel)
qed


theorem ri_rep_demand_challenge:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and step_at: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) d A"
    and pay: "ri_sem_supply_ok G H T d v"
  shows "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
    ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar (RIPRep Q) L)) C \<and>
    ri_sem_tau_star k G H T C Z \<and> ri_rep_image k G H T B Z"
proof -
  have dem: "ri_sem_demand_ok G H T d" by (fact step_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have fd: "finite (dom d)" by (fact dem[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  from ri_sem_provider_enum[OF fd] obtain zs where dist: "distinct zs" and enum_at: "set zs = dom d" by (elim exE conjE)
  let ?S = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  have both: "ri_config_rep G H T c (RIPPar (RIPRep P) F)" by (rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf)
  have bothq: "ri_config_rep G H T c (RIPPar (RIPRep Q) L)" by (rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cf)
  have cs: "ri_config_rep G H T c ?S"
    by (rule ri_sem_provider_rep, fact world, rule ri_config_rep_chart, fact cf, fact dem, fact pay, fact enum_at)
  from ri_sem_demand_class_step_rep[OF both dem, THEN iffD1, OF step_at] obtain W where
    raw: "ri_lts k (ri_chart_env G H c) T (RIPPar (RIPRep P) F) (RIADemand (ri_realize_demand c d)) W"
    and aeq: "A = ri_config_class G H (ri_sem_demand_target G H T d) c W" by (elim exE conjE)
  have cw: "ri_config_rep G H (ri_sem_demand_target G H T d) c W"
    by (rule ri_sem_demand_endpoint, fact both, fact dem, fact raw)
  have ac: "A \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    unfolding aeq by (rule ri_config_class_member, fact cw)
  from ri_sem_discharge_total[OF world dem pay ac] obtain B where dis: "ri_sem_discharge G H T d v A B" by (elim exE)
  have chp: "ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar (RIPRep P) F))
      (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep P) F)))"
    by (rule ri_demand_challengeI, fact both, fact dem, fact pay, fact dist, fact enum_at)
  have chq: "ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar (RIPRep Q) L))
      (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep Q) L)))"
    by (rule ri_demand_challengeI, fact bothq, fact dem, fact pay, fact dist, fact enum_at)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep P) F))) B"
    by (rule ri_demand_challenge_completion, fact step_at, fact dis, fact chp)
  from ri_rep_supplied_tau[OF cp cq cf cl bodies fronts cs attack] obtain Z where
    run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep Q) L))) Z"
    and end_rel: "ri_rep_image k G H T B Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=B], rule exI[where x="ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep Q) L))"],
    rule exI[where x=Z], rule conjI, fact dis, rule conjI, fact chq, rule conjI, fact run, fact end_rel)
qed


theorem ri_rep_fresh_challenge:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) u K C"
    and df: "d \<notin> dom G"
  shows "\<exists>A B Z. ri_fresh_receive G H T K C A \<and>
    ri_fresh_challenge G H T u d K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_unary_closure (ri_rep_image k) G H T A Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?a = "ri_realize_ref c u"
  let ?FP = "RIPPar (RIPRep P) F"
  let ?FQ = "RIPPar (RIPRep Q) L"
  have both: "ri_config_rep G H T c ?FP" by (rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf)
  have bothq: "ri_config_rep G H T c ?FQ" by (rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have um: "u \<in> ri_refs G H" by (fact step_at[unfolded ri_nin_res_step_def, THEN conjunct1])
  from ri_nin_res_step_rep[OF both um, THEN iffD1, OF step_at] obtain n X where
    raw: "ri_lts k ?E T ?FP (RIANIn ?a n K) X"
    and ce: "C = ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c X)" by (elim exE conjE)
  have cx: "ri_config_rep (G(n := Some K)) H T c X" by (rule ri_nin_raw_open_at(1), fact both, fact raw)
  have nf: "n \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact both, fact raw)
  have open_at: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c X)"
    unfolding ce by (rule ri_nin_raw_open_at(3), fact both, fact raw)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  have aux: "\<exists>e. e \<notin> {} \<and> e \<notin> dom ?E \<and> e \<noteq> n \<and> ri_lts k (?E(e := Some K)) T ?FP (RIANIn ?a n K) X"
    by (rule ri_lts_nin_auxiliary_name, fact raw, simp)
  from aux obtain e where ef: "e \<notin> dom ?E" and en: "e \<noteq> n" by (elim exE conjE)
  let ?J = "G(e := Some K)"
  let ?D = "?E(e := Some K)"
  let ?S = "RIPNOut ?a e :: 'd ri_proc"
  have efg: "e \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact ef)
  have env: "ri_chart_env ?J H c = ?D" by (rule ri_chart_public_single_env, fact ef)
  from ri_fresh_receive_subst[OF cx nf ef] obtain W where
    graph: "ri_proc_subst (?E(n := Some K)) T ?D T (id(n := e)) RI_X X W"
    and cw: "ri_config_rep ?J H T c W"
    and closed_eq: "ri_config_class G H T c (RIPNew n K X) = ri_config_class G H T c (RIPNew e K W)"
    by (elim exE conjE)
  have ne: "n \<noteq> e" by (rule not_sym, fact en)
  have raw_big: "ri_lts k ?D T ?FP (RIANIn ?a n K) X"
    by (rule ri_causal_fresh_input_graph_open(1), fact raw, fact ef, fact ne, fact graph)
  have graph_big: "ri_proc_subst (?D(n := Some K)) T ?D T (id(n := e)) RI_X X W"
    by (rule ri_causal_fresh_input_graph_open(2), fact raw, fact ef, fact ne, fact graph)
  have decl: "?D e = Some K" by simp
  have red: "ri_red k ?D T (RIPPar ?S ?FP) W"
    by (rule ri_lts_nin_full_red, fact raw_big, fact decl, fact graph_big)
  have cpj: "ri_config_rep ?J H T c P" by (rule ri_causal_public_open_rep(1), fact cp, fact ef)
  have cqj: "ri_config_rep ?J H T c Q" by (rule ri_causal_public_open_rep(1), fact cq, fact ef)
  have cfj: "ri_config_rep ?J H T c F" by (rule ri_causal_public_open_rep(1), fact cf, fact ef)
  have clj: "ri_config_rep ?J H T c L" by (rule ri_causal_public_open_rep(1), fact cl, fact ef)
  have bodiesj: "ri_nwss_equiv k ?J H T (ri_config_class ?J H T c P) (ri_config_class ?J H T c Q)"
    by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact bodies,
      rule ri_causal_public_open_rep(2), fact cp, fact ef,
      rule ri_causal_public_open_rep(2), fact cq, fact ef)
  have frontsj: "ri_nwss_equiv k ?J H T (ri_config_class ?J H T c F) (ri_config_class ?J H T c L)"
    by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact fronts,
      rule ri_causal_public_open_rep(2), fact cf, fact ef,
      rule ri_causal_public_open_rep(2), fact cl, fact ef)
  have cs: "ri_config_rep ?J H T c ?S"
    by (rule ri_causal_rep_from_wf, fact cpj, unfold env, rule ri_completion_wf_par_components[THEN conjunct1], rule ri_red_source, fact red)
  have srcp: "ri_config_rep ?J H T c (RIPPar ?S ?FP)" by (rule ri_cpar_rep, fact cs, rule ri_cpar_rep, rule ri_rep_config, fact cpj, fact cfj)
  have srcq: "ri_config_rep ?J H T c (RIPPar ?S ?FQ)" by (rule ri_cpar_rep, fact cs, rule ri_cpar_rep, rule ri_rep_config, fact cqj, fact clj)
  have red_sem: "ri_red k (ri_chart_env ?J H c) T (RIPPar ?S ?FP) W" unfolding env by (fact red)
  have attack: "ri_sem_tau k ?J H T (ri_config_class ?J H T c (RIPPar ?S ?FP)) (ri_config_class ?J H T c W)"
    by (rule ri_sem_tau_rep[THEN iffD2], fact srcp, rule exI[where x=W], rule conjI, fact red_sem, rule refl)
  from ri_rep_supplied_tau[OF cpj cqj cfj clj bodiesj frontsj cs attack] obtain Z0 where
    run: "ri_sem_tau_star k ?J H T (ri_config_class ?J H T c (RIPPar ?S ?FQ)) Z0"
    and end_rel: "ri_rep_image k ?J H T (ri_config_class ?J H T c W) Z0" by (elim exE conjE)
  from ri_causal_name_close_star[OF srcq ef run] obtain Z where
    closed_run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPNew e K (RIPPar ?S ?FQ))) Z"
    and close_z: "ri_name_close_at G H T e K Z0 Z" by (elim exE conjE)
  have close_w: "ri_name_close_at G H T e K (ri_config_class ?J H T c W) (ri_config_class G H T c (RIPNew e K W))"
    by (rule ri_name_close_atI, fact efg, fact cw)
  have final_rel: "ri_unary_closure (ri_rep_image k) G H T (ri_config_class G H T c (RIPNew e K W)) Z"
    by (rule ri_cpar_unary_common_close, rule ri_unary_closure_base, fact end_rel, fact close_w, fact close_z)
  have close_x: "ri_name_close_at G H T n K (ri_config_class (G(n := Some K)) H T c X) (ri_config_class G H T c (RIPNew n K X))"
    by (rule ri_name_close_atI, fact nf, fact cx)
  have recv_n: "ri_fresh_receive G H T K C (ri_config_class G H T c (RIPNew n K X))" unfolding ri_fresh_receive_def
    by (rule conjI, fact cc, rule exI[where x=n], rule exI[where x="ri_config_class (G(n := Some K)) H T c X"], rule conjI, fact open_at, fact close_x)
  have recv_e: "ri_fresh_receive G H T K C (ri_config_class G H T c (RIPNew e K W))" by (fact recv_n[unfolded closed_eq])
  have ch_e: "ri_fresh_challenge G H T u e K (ri_config_class G H T c ?FQ) (ri_config_class G H T c (RIPNew e K (RIPPar ?S ?FQ)))"
    by (rule ri_fresh_challengeI, fact bothq, fact chan, fact ef)
  have car_q: "ri_config_class G H T c ?FQ \<in> ri_config_carrier G H T" by (rule ri_config_class_member, fact bothq)
  from ri_fresh_challenge_exists_unique[OF car_q chan df] obtain B where
    ch_d: "ri_fresh_challenge G H T u d K (ri_config_class G H T c ?FQ) B" by blast
  have be: "B = ri_config_class G H T c (RIPNew e K (RIPPar ?S ?FQ))"
    by (rule ri_fresh_challenge_index_equal, fact car_q, fact ch_d, fact ch_e)
  have run_d: "ri_sem_tau_star k G H T B Z" unfolding be by (fact closed_run)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPNew e K W)"], rule exI[where x=B], rule exI[where x=Z],
    rule conjI, fact recv_e, rule conjI, fact ch_d, rule conjI, fact run_d, fact final_rel)
qed


section \<open>Replication Outputs\<close>

(* Source theory: RI_Replication_Outputs (v1.1.0). Original body follows. *)

lemma ri_rep_output_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and lab: "ri_sem_output_label l"
    and step_at: "ri_nb_class_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) l A"
  shows "\<exists>B. ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) l B \<and> ri_rep_image k G H T A B"
proof -
  let ?E = "ri_chart_env G H c"
  have both: "ri_config_rep G H T c (RIPPar (RIPRep P) F)" by (rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf)
  have bothq: "ri_config_rep G H T c (RIPPar (RIPRep Q) L)" by (rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
  have ok: "ri_nb_ok G H T l" by (fact step_at[unfolded ri_nb_class_step_def, THEN conjunct1])
  have target: "ri_nb_target G H T l = T" by (rule ri_sem_output_target, fact lab)
  from ri_nb_class_step_rep[OF both ok, THEN iffD1, OF step_at] obtain V where
    raw: "ri_lts k ?E T (RIPPar (RIPRep P) F) (ri_nb_realize c l) V"
    and ae0: "A = ri_config_class G H (ri_nb_target G H T l) c V" by (elim exE conjE)
  have ae: "A = ri_config_class G H T c V" by (fact ae0[unfolded target])
  from ri_causal_output_split[OF lab raw] show ?thesis
  proof (rule disjE)
    assume left_at: "\<exists>S. ri_lts k ?E T (RIPRep P) (ri_nb_realize c l) S \<and> ri_sc ?E T (RIPPar S F) V"
    from left_at obtain S where edge: "ri_lts k ?E T (RIPRep P) (ri_nb_realize c l) S" by (elim exE conjE)
    have tau: "(ri_nb_realize c l :: 'd ri_action) = RITau"
      by (fact ri_isolated_rep_action[OF edge])
    from lab tau show ?thesis by (cases l) simp_all
  next
    assume right_at: "\<exists>S. ri_lts k ?E T F (ri_nb_realize c l) S \<and> ri_sc ?E T (RIPPar (RIPRep P) S) V"
    from right_at obtain S where edge: "ri_lts k ?E T F (ri_nb_realize c l) S" and sc: "ri_sc ?E T (RIPPar (RIPRep P) S) V" by (elim exE conjE)
    have cs: "ri_config_rep G H T c S" by (fact ri_nb_endpoint[OF cf ok edge, unfolded target])
    have aeq: "A = ri_config_class G H T c (RIPPar (RIPRep P) S)"
      unfolding ae by (rule sym, rule ri_cpar_sc_class, rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cs, fact sc)
    have sem0: "ri_nb_class_step k G H T (ri_config_class G H T c F) l (ri_config_class G H (ri_nb_target G H T l) c S)"
      by (rule ri_nb_class_step_intro, fact cf, fact ok, fact edge)
    have sem: "ri_nb_class_step k G H T (ri_config_class G H T c F) l (ri_config_class G H T c S)" by (fact sem0[unfolded target])
    have field: "ri_nwss_out_at k (ri_nwss_equiv k) G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
      by (rule ri_nwss_obligations_parts(4), rule ri_nwss_equiv_parts(4), fact fronts)
    from field lab sem obtain Z where weak: "ri_sem_weak_out k G H T (ri_config_class G H T c L) l Z"
      and related: "ri_nwss_equiv k G H T (ri_config_class G H T c S) Z" unfolding ri_nwss_out_at_def by blast
    from ri_causal_weak_output_right_lift[OF lab ok ri_rep_config[OF cq] cl weak] obtain L' where cl': "ri_config_rep G H T c L'"
      and ze: "Z = ri_config_class G H T c L'"
      and run: "ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) l (ri_config_class G H T c (RIPPar (RIPRep Q) L'))" by (elim exE conjE)
    have end_rel: "ri_rep_image k G H T A (ri_config_class G H T c (RIPPar (RIPRep Q) L'))"
      unfolding aeq by (rule ri_rep_imageI, fact cp, fact cq, fact cs, fact cl', fact bodies, fact related[unfolded ze])
    show ?thesis by (rule exI, rule conjI, fact run, fact end_rel)
  qed
qed


theorem ri_rep_bout_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and step_at: "ri_bout_res_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) u K C"
    and hf: "h \<notin> dom H"
  shows "\<exists>D A B. ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) u K D \<and>
    ri_handle_res_open G H T K C h A \<and> ri_handle_res_open G H T K D h B \<and>
    ri_rep_image k G (H(h := Some K)) T A B"
proof -
  let ?E = "ri_chart_env G H c"
  let ?a = "ri_realize_ref c u"
  have both: "ri_config_rep G H T c (RIPPar (RIPRep P) F)" by (rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf)
  have bothq: "ri_config_rep G H T c (RIPPar (RIPRep Q) L)" by (rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
  have um: "u \<in> ri_refs G H" using step_at unfolding ri_bout_res_step_def ri_bout_class_step_def by blast
  from ri_bout_res_step_rep[OF both um hf, THEN iffD1, OF step_at] obtain m V where
    raw: "ri_lts k ?E T (RIPPar (RIPRep P) F) (RIABOut ?a m K) V"
    and ce: "C = ri_handle_res_class G H T K h (ri_config_class G (H(h := Some K)) T (c(h := m)) V)" by (elim exE conjE)
  let ?H = "H(h := Some K)"
  let ?c = "c(h := m)"
  let ?J = "?E(m := Some K)"
  let ?V = "ri_config_class G ?H T ?c V"
  have mf: "m \<notin> dom ?E" by (fact ri_lts_label[OF raw, unfolded ri_action_wf.simps, THEN conjunct2])
  have cv: "ri_config_rep G ?H T ?c V" by (rule ri_bout_endpoint, fact both, fact hf, fact raw)
  have env: "ri_chart_env G ?H ?c = ?J" by (rule ri_chart_handle_single_env, rule ri_config_rep_chart, fact cp, fact hf, fact mf)
  have pp: "ri_config_rep G ?H T ?c P" by (rule ri_causal_bout_passive_rep, fact cp, fact cv, fact env, fact mf)
  have qp: "ri_config_rep G ?H T ?c Q" by (rule ri_causal_bout_passive_rep, fact cq, fact cv, fact env, fact mf)
  have bodies_new: "ri_nwss_equiv k G ?H T (ri_config_class G ?H T ?c P) (ri_config_class G ?H T ?c Q)"
    by (rule ri_nwss_equiv_hw_rep, fact cp, fact cq, fact bodies, fact hf, fact mf)
  have open_v: "ri_handle_res_open G H T K C h ?V" unfolding ce ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, fact cv)
  from ri_causal_bout_split[OF raw] show ?thesis
  proof (rule disjE)
    assume left_at: "\<exists>S. ri_lts k ?E T (RIPRep P) (RIABOut ?a m K) S \<and> ri_sc ?J T (RIPPar S F) V"
    from left_at obtain S where edge: "ri_lts k ?E T (RIPRep P) (RIABOut ?a m K) S" by (elim exE conjE)
    have impossible: "RIABOut ?a m K = RITau" by (rule ri_isolated_rep_action, fact edge)
    from impossible show ?thesis by simp
  next
    assume right_at: "\<exists>S. ri_lts k ?E T F (RIABOut ?a m K) S \<and> ri_sc ?J T (RIPPar (RIPRep P) S) V"
    from right_at obtain S where edge: "ri_lts k ?E T F (RIABOut ?a m K) S" and sc: "ri_sc ?J T (RIPPar (RIPRep P) S) V" by (elim exE conjE)
    have cs: "ri_config_rep G ?H T ?c S" by (rule ri_bout_endpoint, fact cf, fact hf, fact edge)
    let ?S = "ri_config_class G ?H T ?c S"
    let ?C = "ri_handle_res_class G H T K h ?S"
    have child_step: "ri_bout_res_step k G H T (ri_config_class G H T c F) u K ?C"
      by (rule ri_bout_res_step_rep[OF cf um hf, THEN iffD2], rule exI[where x=m], rule exI[where x=S], rule conjI, fact edge, rule refl)
    have carrier: "?C \<in> ri_handle_res_carrier G H T K" by (rule ri_handle_res_carrier_intro, fact hf, rule ri_config_class_member, fact cs)
    have open_s: "ri_handle_res_open G H T K ?C h ?S" unfolding ri_handle_res_open_rep
      by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, fact cs)
    from ri_nwss_bout_match[OF ri_nwss_equiv_is_nwss fronts child_step hf] obtain D0 A0 Z where
      weak_at: "ri_weak_bout_res k G H T (ri_config_class G H T c L) u K D0"
      and oa: "ri_handle_res_open G H T K ?C h A0" and oz: "ri_handle_res_open G H T K D0 h Z"
      and related: "ri_nwss_equiv k G ?H T A0 Z" by (elim exE conjE)
    have uniq: "\<exists>!U. ri_handle_res_open G H T K ?C h U" by (rule ri_handle_res_open_total_unique, fact carrier, fact hf)
    have ae: "A0 = ?S" using uniq oa open_s by blast
    have weak_open: "ri_weak_bout_at k G H T (ri_config_class G H T c L) u K h Z"
      by (rule ri_weak_bout_res_open_iff[THEN iffD1], rule ri_weak_bout_res_target, fact weak_at, fact oz, fact weak_at)
    from ri_causal_weak_bout_fixed[OF cl um hf mf weak_open] obtain M N L' where
      pre: "ri_red_star k ?E T L M" and visible: "ri_lts k ?E T M (RIABOut ?a m K) N"
      and post: "ri_red_star k ?J T N L'" and cl': "ri_config_rep G ?H T ?c L'"
      and ze: "Z = ri_config_class G ?H T ?c L'" by (elim exE conjE)
    have pre_new: "ri_red_star k ?E T (RIPPar (RIPRep Q) L) (RIPPar (RIPRep Q) M)"
      by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, rule ri_rep_config, fact cq, fact pre)
    have vis_new: "ri_lts k ?E T (RIPPar (RIPRep Q) M) (RIABOut ?a m K) (RIPPar (RIPRep Q) N)"
      by (rule ri_causal_bout_right_lift, rule ri_config_rep_proc, rule ri_rep_config, fact cq, fact visible)
    have post_new: "ri_red_star k (ri_chart_env G ?H ?c) T (RIPPar (RIPRep Q) N) (RIPPar (RIPRep Q) L')"
      by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, rule ri_rep_config, fact qp, fact post[folded env])
    let ?B = "ri_config_class G ?H T ?c (RIPPar (RIPRep Q) L')"
    let ?D = "ri_handle_res_class G H T K h ?B"
    have weak_new: "ri_weak_bout_at k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) u K h ?B"
      by (rule ri_weak_bout_at_rep[OF bothq um hf, THEN iffD2], rule exI[where x="RIPPar (RIPRep Q) M"], rule exI[where x=m], rule exI[where x="RIPPar (RIPRep Q) N"], rule exI[where x="RIPPar (RIPRep Q) L'"],
        rule conjI, fact pre_new, rule conjI, fact vis_new, rule conjI, fact post_new, rule refl)
    have weakq: "ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) u K ?D" unfolding ri_weak_bout_res_def
      by (rule exI[where x=h], rule exI[where x="?B"], rule conjI, fact weak_new, rule refl)
    have open_q: "ri_handle_res_open G H T K ?D h ?B" unfolding ri_handle_res_open_rep
      by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, rule ri_cpar_rep, rule ri_rep_config, fact qp, fact cl')
    have eq: "ri_config_class G ?H T ?c (RIPPar (RIPRep P) S) = ?V"
      by (rule ri_cpar_sc_class, rule ri_cpar_rep, rule ri_rep_config, fact pp, fact cs, unfold env, fact sc)
    have end_rel: "ri_rep_image k G ?H T ?V ?B" unfolding eq[symmetric]
      by (rule ri_rep_imageI, fact pp, fact qp, fact cs, fact cl', fact bodies_new, fact related[unfolded ae ze])
    show ?thesis by (rule exI[where x="?D"], rule exI[where x="?V"], rule exI[where x="?B"], rule conjI, fact weakq, rule conjI, fact open_v, rule conjI, fact open_q, fact end_rel)
  qed
qed


section \<open>Replication Admin\<close>

(* Source theory: RI_Replication_Admin (v1.1.0). Original body follows. *)

lemma ri_rep_pdis_raw:
  assumes g: "ri_public_discharge_raw J H T n K b c P P'"
  shows "ri_public_discharge_raw J H T n K b c (RIPRep P) (RIPRep P')"
  unfolding ri_public_discharge_raw_def
  by (rule ri_proc_subst.PSRep, rule ri_proc_subst_pair, fact g[unfolded ri_public_discharge_raw_def], fact g[unfolded ri_public_discharge_raw_def])

lemma ri_rep_pdis_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_nwss_pdis_at (ri_rep_image k) G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class G H T c (RIPPar (RIPRep Q) L))"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J n K b A B
  assume env_at: "G = J(n := Some K)"
    and dx: "ri_public_discharge J H T n K b (ri_config_class G H T c (RIPPar (RIPRep P) F)) A"
    and dy: "ri_public_discharge J H T n K b (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B"
  have fr: "n \<notin> dom J" by (fact dx[unfolded ri_public_discharge_def, THEN conjunct1])
  have adm: "J b = Some K" by (fact dx[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1])
  have p0: "ri_config_rep (J(n := Some K)) H T c P" by (fact cp[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm p0] obtain P' where pg: "ri_public_discharge_raw J H T n K b c P P'"
    and p1: "ri_config_rep J H T c P'" by (elim exE conjE)
  have dp: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c P) (ri_config_class J H T c P')"
    by (rule ri_public_dischargeI, fact fr, fact adm, fact p0, fact pg)
  have q0: "ri_config_rep (J(n := Some K)) H T c Q" by (fact cq[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm q0] obtain Q' where qg: "ri_public_discharge_raw J H T n K b c Q Q'"
    and q1: "ri_config_rep J H T c Q'" by (elim exE conjE)
  have dq: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c Q) (ri_config_class J H T c Q')"
    by (rule ri_public_dischargeI, fact fr, fact adm, fact q0, fact qg)
  have f0: "ri_config_rep (J(n := Some K)) H T c F" by (fact cf[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm f0] obtain F' where fg: "ri_public_discharge_raw J H T n K b c F F'"
    and f1: "ri_config_rep J H T c F'" by (elim exE conjE)
  have df: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c F) (ri_config_class J H T c F')"
    by (rule ri_public_dischargeI, fact fr, fact adm, fact f0, fact fg)
  have l0: "ri_config_rep (J(n := Some K)) H T c L" by (fact cl[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm l0] obtain L' where lg: "ri_public_discharge_raw J H T n K b c L L'"
    and l1: "ri_config_rep J H T c L'" by (elim exE conjE)
  have dl: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c L) (ri_config_class J H T c L')"
    by (rule ri_public_dischargeI, fact fr, fact adm, fact l0, fact lg)
  have dpf: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c (RIPPar (RIPRep P) F))
    (ri_config_class J H T c (RIPPar (RIPRep P') F'))"
    by (rule ri_public_dischargeI, fact fr, fact adm, rule ri_cpar_rep, rule ri_rep_config, fact p0, fact f0,
      rule ri_cpar_public_raw, rule ri_rep_pdis_raw, fact pg, fact fg)
  have aeq: "A = ri_config_class J H T c (RIPPar (RIPRep P') F')"
    by (rule ri_public_discharge_unique, fact dx[unfolded env_at], fact dpf)
  have dql: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c (RIPPar (RIPRep Q) L))
    (ri_config_class J H T c (RIPPar (RIPRep Q') L'))"
    by (rule ri_public_dischargeI, fact fr, fact adm, rule ri_cpar_rep, rule ri_rep_config, fact q0, fact l0,
      rule ri_cpar_public_raw, rule ri_rep_pdis_raw, fact qg, fact lg)
  have beq: "B = ri_config_class J H T c (RIPPar (RIPRep Q') L')"
    by (rule ri_public_discharge_unique, fact dy[unfolded env_at], fact dql)
  have bodies_field: "ri_nwss_pdis_at (ri_nwss_equiv k) (J(n := Some K)) H T (ri_config_class (J(n := Some K)) H T c P) (ri_config_class (J(n := Some K)) H T c Q)"
    by (rule ri_nwss_obligations_parts(6), rule ri_nwss_equiv_parts(4), fact bodies[unfolded env_at])
  have bodies_new: "ri_nwss_equiv k J H T (ri_config_class J H T c P') (ri_config_class J H T c Q')"
    using bodies_field dp dq unfolding ri_nwss_pdis_at_def by blast
  have fronts_field: "ri_nwss_pdis_at (ri_nwss_equiv k) (J(n := Some K)) H T (ri_config_class (J(n := Some K)) H T c F) (ri_config_class (J(n := Some K)) H T c L)"
    by (rule ri_nwss_obligations_parts(6), rule ri_nwss_equiv_parts(4), fact fronts[unfolded env_at])
  have fronts_new: "ri_nwss_equiv k J H T (ri_config_class J H T c F') (ri_config_class J H T c L')"
    using fronts_field df dl unfolding ri_nwss_pdis_at_def by blast
  show "ri_rep_image k J H T A B" unfolding aeq beq
    by (rule ri_rep_imageI, fact p1, fact q1, fact f1, fact l1, fact bodies_new, fact fronts_new)
qed


lemma ri_rep_vdis_raw:
  assumes g: "ri_value_discharge_raw G H U x D v c P P'"
  shows "ri_value_discharge_raw G H U x D v c (RIPRep P) (RIPRep P')"
  unfolding ri_value_discharge_raw_def
  by (rule ri_proc_subst.PSRep, rule ri_proc_subst_pair, fact g[unfolded ri_value_discharge_raw_def], fact g[unfolded ri_value_discharge_raw_def])

lemma ri_rep_vdis_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_nwss_vdis_at (ri_rep_image k) G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class G H T c (RIPPar (RIPRep Q) L))"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix U x D v A B
  assume env_at: "T = U(x := Some D)"
    and dx: "ri_value_discharge G H U x D v (ri_config_class G H T c (RIPPar (RIPRep P) F)) A"
    and dy: "ri_value_discharge G H U x D v (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B"
  have fr: "x \<notin> dom U" by (fact dx[unfolded ri_value_discharge_def, THEN conjunct1])
  have adm: "ri_value_adm U v D" by (fact dx[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1])
  have p0: "ri_config_rep G H (U(x := Some D)) c P" by (fact cp[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm p0] obtain P' where pg: "ri_value_discharge_raw G H U x D v c P P'"
    and p1: "ri_config_rep G H U c P'" by (elim exE conjE)
  have dp: "ri_value_discharge G H U x D v (ri_config_class G H (U(x := Some D)) c P) (ri_config_class G H U c P')"
    by (rule ri_value_dischargeI, fact fr, fact adm, fact p0, fact pg)
  have q0: "ri_config_rep G H (U(x := Some D)) c Q" by (fact cq[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm q0] obtain Q' where qg: "ri_value_discharge_raw G H U x D v c Q Q'"
    and q1: "ri_config_rep G H U c Q'" by (elim exE conjE)
  have dq: "ri_value_discharge G H U x D v (ri_config_class G H (U(x := Some D)) c Q) (ri_config_class G H U c Q')"
    by (rule ri_value_dischargeI, fact fr, fact adm, fact q0, fact qg)
  have f0: "ri_config_rep G H (U(x := Some D)) c F" by (fact cf[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm f0] obtain F' where fg: "ri_value_discharge_raw G H U x D v c F F'"
    and f1: "ri_config_rep G H U c F'" by (elim exE conjE)
  have df: "ri_value_discharge G H U x D v (ri_config_class G H (U(x := Some D)) c F) (ri_config_class G H U c F')"
    by (rule ri_value_dischargeI, fact fr, fact adm, fact f0, fact fg)
  have l0: "ri_config_rep G H (U(x := Some D)) c L" by (fact cl[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm l0] obtain L' where lg: "ri_value_discharge_raw G H U x D v c L L'"
    and l1: "ri_config_rep G H U c L'" by (elim exE conjE)
  have dl: "ri_value_discharge G H U x D v (ri_config_class G H (U(x := Some D)) c L) (ri_config_class G H U c L')"
    by (rule ri_value_dischargeI, fact fr, fact adm, fact l0, fact lg)
  have dpf: "ri_value_discharge G H U x D v (ri_config_class G H (U(x := Some D)) c (RIPPar (RIPRep P) F))
    (ri_config_class G H U c (RIPPar (RIPRep P') F'))"
    by (rule ri_value_dischargeI, fact fr, fact adm, rule ri_cpar_rep, rule ri_rep_config, fact p0, fact f0,
      rule ri_cpar_value_raw, rule ri_rep_vdis_raw, fact pg, fact fg)
  have aeq: "A = ri_config_class G H U c (RIPPar (RIPRep P') F')"
    by (rule ri_value_discharge_unique, fact dx[unfolded env_at], fact dpf)
  have dql: "ri_value_discharge G H U x D v (ri_config_class G H (U(x := Some D)) c (RIPPar (RIPRep Q) L))
    (ri_config_class G H U c (RIPPar (RIPRep Q') L'))"
    by (rule ri_value_dischargeI, fact fr, fact adm, rule ri_cpar_rep, rule ri_rep_config, fact q0, fact l0,
      rule ri_cpar_value_raw, rule ri_rep_vdis_raw, fact qg, fact lg)
  have beq: "B = ri_config_class G H U c (RIPPar (RIPRep Q') L')"
    by (rule ri_value_discharge_unique, fact dy[unfolded env_at], fact dql)
  have bodies_field: "ri_nwss_vdis_at (ri_nwss_equiv k) G H (U(x := Some D)) (ri_config_class G H (U(x := Some D)) c P) (ri_config_class G H (U(x := Some D)) c Q)"
    by (rule ri_nwss_obligations_parts(7), rule ri_nwss_equiv_parts(4), fact bodies[unfolded env_at])
  have bodies_new: "ri_nwss_equiv k G H U (ri_config_class G H U c P') (ri_config_class G H U c Q')"
    using bodies_field dp dq unfolding ri_nwss_vdis_at_def by blast
  have fronts_field: "ri_nwss_vdis_at (ri_nwss_equiv k) G H (U(x := Some D)) (ri_config_class G H (U(x := Some D)) c F) (ri_config_class G H (U(x := Some D)) c L)"
    by (rule ri_nwss_obligations_parts(7), rule ri_nwss_equiv_parts(4), fact fronts[unfolded env_at])
  have fronts_new: "ri_nwss_equiv k G H U (ri_config_class G H U c F') (ri_config_class G H U c L')"
    using fronts_field df dl unfolding ri_nwss_vdis_at_def by blast
  show "ri_rep_image k G H U A B" unfolding aeq beq
    by (rule ri_rep_imageI, fact p1, fact q1, fact f1, fact l1, fact bodies_new, fact fronts_new)
qed


lemma ri_rep_mon_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_nwss_mon_at (ri_rep_image k) G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class G H T c (RIPPar (RIPRep Q) L))"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J A B
  assume dx: "ri_public_extension G H T J (ri_config_class G H T c (RIPPar (RIPRep P) F)) A"
    and dy: "ri_public_extension G H T J (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B"
  have ext: "ri_ctx_extends G J" by (fact dx[unfolded ri_public_extension_def, THEN conjunct1])
  have fin: "finite (dom J)" by (fact dx[unfolded ri_public_extension_def, THEN conjunct2, THEN conjunct1])
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  from ri_chart_exists[OF fin fh] obtain d where dj: "ri_chart_ok J H d" by (elim exE)
  have dg: "ri_chart_ok G H d" by (rule ri_chart_public_shrink, fact ext, fact dj)
  have refresh_ex: "\<exists>p. ri_chart_refresh G H T c d p"
    by (rule ri_chart_refresh_exists, fact fh, rule ri_config_rep_chart, fact cp, fact dg)
  from refresh_ex obtain p where pr: "ri_chart_refresh G H T c d p" by (elim exE)
  let ?P = "p \<bullet> P"
  have porb: "ri_config_orbit G H T c P d ?P" by (rule ri_config_refresh_rep, fact cp, fact dg, fact pr)
  have pg: "ri_config_rep G H T d ?P" by (rule ri_config_orbit_rep(2), fact porb)
  have peq: "ri_config_class G H T c P = ri_config_class G H T d ?P"
    by (rule ri_config_class_eq[THEN iffD2], fact cp, fact pg, fact porb)
  have pj: "ri_config_rep J H T d ?P" by (rule ri_config_public_rep, fact pg, fact ext, fact fin, fact dj)
  have dp: "ri_public_extension G H T J (ri_config_class G H T d ?P) (ri_config_class J H T d ?P)"
    by (rule ri_cpar_extension_intro, fact pg, fact ext, fact fin, fact dj)
  let ?Q = "p \<bullet> Q"
  have qorb: "ri_config_orbit G H T c Q d ?Q" by (rule ri_config_refresh_rep, fact cq, fact dg, fact pr)
  have qg: "ri_config_rep G H T d ?Q" by (rule ri_config_orbit_rep(2), fact qorb)
  have qeq: "ri_config_class G H T c Q = ri_config_class G H T d ?Q"
    by (rule ri_config_class_eq[THEN iffD2], fact cq, fact qg, fact qorb)
  have qj: "ri_config_rep J H T d ?Q" by (rule ri_config_public_rep, fact qg, fact ext, fact fin, fact dj)
  have dq: "ri_public_extension G H T J (ri_config_class G H T d ?Q) (ri_config_class J H T d ?Q)"
    by (rule ri_cpar_extension_intro, fact qg, fact ext, fact fin, fact dj)
  let ?F = "p \<bullet> F"
  have forb: "ri_config_orbit G H T c F d ?F" by (rule ri_config_refresh_rep, fact cf, fact dg, fact pr)
  have fg: "ri_config_rep G H T d ?F" by (rule ri_config_orbit_rep(2), fact forb)
  have feq: "ri_config_class G H T c F = ri_config_class G H T d ?F"
    by (rule ri_config_class_eq[THEN iffD2], fact cf, fact fg, fact forb)
  have fj: "ri_config_rep J H T d ?F" by (rule ri_config_public_rep, fact fg, fact ext, fact fin, fact dj)
  have df: "ri_public_extension G H T J (ri_config_class G H T d ?F) (ri_config_class J H T d ?F)"
    by (rule ri_cpar_extension_intro, fact fg, fact ext, fact fin, fact dj)
  let ?L = "p \<bullet> L"
  have lorb: "ri_config_orbit G H T c L d ?L" by (rule ri_config_refresh_rep, fact cl, fact dg, fact pr)
  have lg: "ri_config_rep G H T d ?L" by (rule ri_config_orbit_rep(2), fact lorb)
  have leq: "ri_config_class G H T c L = ri_config_class G H T d ?L"
    by (rule ri_config_class_eq[THEN iffD2], fact cl, fact lg, fact lorb)
  have lj: "ri_config_rep J H T d ?L" by (rule ri_config_public_rep, fact lg, fact ext, fact fin, fact dj)
  have dl: "ri_public_extension G H T J (ri_config_class G H T d ?L) (ri_config_class J H T d ?L)"
    by (rule ri_cpar_extension_intro, fact lg, fact ext, fact fin, fact dj)
  have pfold: "ri_config_rep G H T c (RIPPar (RIPRep P) F)" by (rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf)
  have pfnew: "ri_config_rep G H T d (RIPPar (RIPRep ?P) ?F)" by (rule ri_cpar_rep, rule ri_rep_config, fact pg, fact fg)
  have pforb0: "ri_config_orbit G H T c (RIPPar (RIPRep P) F) d (p \<bullet> RIPPar (RIPRep P) F)"
    by (rule ri_config_refresh_rep, fact pfold, fact dg, fact pr)
  have pforb: "ri_config_orbit G H T c (RIPPar (RIPRep P) F) d (RIPPar (RIPRep ?P) ?F)"
    by (fact pforb0[unfolded ri_proc.perm_simps])
  have pfeq: "ri_config_class G H T c (RIPPar (RIPRep P) F) = ri_config_class G H T d (RIPPar (RIPRep ?P) ?F)"
    by (rule ri_config_class_eq[THEN iffD2], fact pfold, fact pfnew, fact pforb)
  have dpf: "ri_public_extension G H T J (ri_config_class G H T d (RIPPar (RIPRep ?P) ?F)) (ri_config_class J H T d (RIPPar (RIPRep ?P) ?F))"
    by (rule ri_cpar_extension_intro, fact pfnew, fact ext, fact fin, fact dj)
  have aeq: "A = ri_config_class J H T d (RIPPar (RIPRep ?P) ?F)"
    by (rule ri_public_extension_unique, fact dx[unfolded pfeq], fact dpf)
  have qlold: "ri_config_rep G H T c (RIPPar (RIPRep Q) L)" by (rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
  have qlnew: "ri_config_rep G H T d (RIPPar (RIPRep ?Q) ?L)" by (rule ri_cpar_rep, rule ri_rep_config, fact qg, fact lg)
  have qlorb0: "ri_config_orbit G H T c (RIPPar (RIPRep Q) L) d (p \<bullet> RIPPar (RIPRep Q) L)"
    by (rule ri_config_refresh_rep, fact qlold, fact dg, fact pr)
  have qlorb: "ri_config_orbit G H T c (RIPPar (RIPRep Q) L) d (RIPPar (RIPRep ?Q) ?L)"
    by (fact qlorb0[unfolded ri_proc.perm_simps])
  have qleq: "ri_config_class G H T c (RIPPar (RIPRep Q) L) = ri_config_class G H T d (RIPPar (RIPRep ?Q) ?L)"
    by (rule ri_config_class_eq[THEN iffD2], fact qlold, fact qlnew, fact qlorb)
  have dql: "ri_public_extension G H T J (ri_config_class G H T d (RIPPar (RIPRep ?Q) ?L)) (ri_config_class J H T d (RIPPar (RIPRep ?Q) ?L))"
    by (rule ri_cpar_extension_intro, fact qlnew, fact ext, fact fin, fact dj)
  have beq: "B = ri_config_class J H T d (RIPPar (RIPRep ?Q) ?L)"
    by (rule ri_public_extension_unique, fact dy[unfolded qleq], fact dql)
  have bodies_new: "ri_nwss_equiv k J H T (ri_config_class J H T d ?P) (ri_config_class J H T d ?Q)"
    by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact bodies[unfolded peq qeq], fact dp, fact dq)
  have fronts_new: "ri_nwss_equiv k J H T (ri_config_class J H T d ?F) (ri_config_class J H T d ?L)"
    by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact fronts[unfolded feq leq], fact df, fact dl)
  show "ri_rep_image k J H T A B" unfolding aeq beq
    by (rule ri_rep_imageI, fact pj, fact qj, fact fj, fact lj, fact bodies_new, fact fronts_new)
qed


lemma ri_rep_world_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_nwss_world_at (ri_rep_image k) G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class G H T c (RIPPar (RIPRep Q) L))"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J M f g A B
  assume dx: "ri_world_action G H T J M f g (ri_config_class G H T c (RIPPar (RIPRep P) F)) A"
    and dy: "ri_world_action G H T J M f g (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B"
  have iso: "ri_world_iso G H J M f g" by (fact dx[unfolded ri_world_action_def, THEN conjunct1])
  have w: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have wj: "ri_world_wf J M T" by (rule ri_world_iso_world, fact iso, fact w)
  from ri_chart_exists[OF ri_world_finite_parts(1)[OF wj] ri_world_finite_parts(2)[OF wj]]
    obtain d where dj: "ri_chart_ok J M d" by (elim exE)
  from ri_iso_realizes_exists[OF iso w ri_config_rep_chart[OF cp] dj]
    obtain p where pr: "ri_iso_realizes G H f g c d p" by (elim exE)
  let ?P = "p \<bullet> P"
  have pj: "ri_config_rep J M T d ?P" by (rule ri_iso_config_rep, fact iso, fact cp, fact dj, fact pr)
  have dp: "ri_world_action G H T J M f g (ri_config_class G H T c P) (ri_config_class J M T d ?P)"
    by (rule ri_world_action_intro, fact iso, fact cp, fact dj, fact pr)
  let ?Q = "p \<bullet> Q"
  have qj: "ri_config_rep J M T d ?Q" by (rule ri_iso_config_rep, fact iso, fact cq, fact dj, fact pr)
  have dq: "ri_world_action G H T J M f g (ri_config_class G H T c Q) (ri_config_class J M T d ?Q)"
    by (rule ri_world_action_intro, fact iso, fact cq, fact dj, fact pr)
  let ?F = "p \<bullet> F"
  have fj: "ri_config_rep J M T d ?F" by (rule ri_iso_config_rep, fact iso, fact cf, fact dj, fact pr)
  have df: "ri_world_action G H T J M f g (ri_config_class G H T c F) (ri_config_class J M T d ?F)"
    by (rule ri_world_action_intro, fact iso, fact cf, fact dj, fact pr)
  let ?L = "p \<bullet> L"
  have lj: "ri_config_rep J M T d ?L" by (rule ri_iso_config_rep, fact iso, fact cl, fact dj, fact pr)
  have dl: "ri_world_action G H T J M f g (ri_config_class G H T c L) (ri_config_class J M T d ?L)"
    by (rule ri_world_action_intro, fact iso, fact cl, fact dj, fact pr)
  have dpf0: "ri_world_action G H T J M f g (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class J M T d (p \<bullet> RIPPar (RIPRep P) F))"
    by (rule ri_world_action_intro, fact iso, rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf, fact dj, fact pr)
  have dpf: "ri_world_action G H T J M f g (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class J M T d (RIPPar (RIPRep ?P) ?F))"
    by (fact dpf0[unfolded ri_proc.perm_simps])
  have aeq: "A = ri_config_class J M T d (RIPPar (RIPRep ?P) ?F)"
    by (rule ri_world_action_unique, fact dx, fact dpf)
  have dql0: "ri_world_action G H T J M f g (ri_config_class G H T c (RIPPar (RIPRep Q) L)) (ri_config_class J M T d (p \<bullet> RIPPar (RIPRep Q) L))"
    by (rule ri_world_action_intro, fact iso, rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl, fact dj, fact pr)
  have dql: "ri_world_action G H T J M f g (ri_config_class G H T c (RIPPar (RIPRep Q) L)) (ri_config_class J M T d (RIPPar (RIPRep ?Q) ?L))"
    by (fact dql0[unfolded ri_proc.perm_simps])
  have beq: "B = ri_config_class J M T d (RIPPar (RIPRep ?Q) ?L)"
    by (rule ri_world_action_unique, fact dy, fact dql)
  have bodies_new: "ri_nwss_equiv k J M T (ri_config_class J M T d ?P) (ri_config_class J M T d ?Q)"
    by (rule ri_admin_world_apply, rule ri_nwss_admin_closed, rule ri_nwss_equiv_is_nwss, fact bodies, fact dp, fact dq)
  have fronts_new: "ri_nwss_equiv k J M T (ri_config_class J M T d ?F) (ri_config_class J M T d ?L)"
    by (rule ri_admin_world_apply, rule ri_nwss_admin_closed, rule ri_nwss_equiv_is_nwss, fact fronts, fact df, fact dl)
  show "ri_rep_image k J M T A B" unfolding aeq beq
    by (rule ri_rep_imageI, fact pj, fact qj, fact fj, fact lj, fact bodies_new, fact fronts_new)
qed


section \<open>Replication Compatibility\<close>

(* Source theory: RI_Replication_Compatibility (v1.1.0). Original body follows. *)

text \<open>The image itself is administratively closed. A fresh NIn
may require a finite common promotion/sealing word; the endpoint family
is its unary closure. Its action obligations will be proved by strict
word induction, without assuming that the endpoint family is NWSS.\<close>
lemma ri_rep_image_admin:
  "ri_admin_closed (ri_rep_image k :: 'd::{fs,ab_group_add} ri_nwss_family)"
proof (rule ri_admin_closedI)
  fix G H T X Y assume at: "ri_rep_image k G H T X Y"
  from at obtain c P Q F L where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and xe: "X = ri_config_class G H T c (RIPPar (RIPRep P) F)" and ye: "Y = ri_config_class G H T c (RIPPar (RIPRep Q) L)"
    unfolding ri_rep_image_def by (elim exE conjE)
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at (ri_rep_image k) G H T X Y \<and> ri_nwss_vdis_at (ri_rep_image k) G H T X Y \<and>
    ri_nwss_mon_at (ri_rep_image k) G H T X Y \<and> ri_nwss_world_at (ri_rep_image k) G H T X Y"
    unfolding xe ye
    by (rule conjI, rule ri_config_class_member, rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf,
      rule conjI, rule ri_config_class_member, rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl,
      rule conjI, rule ri_rep_pdis_field[OF cp cq cf cl bodies fronts],
      rule conjI, rule ri_rep_vdis_field[OF cp cq cf cl bodies fronts],
      rule conjI, rule ri_rep_mon_field[OF cp cq cf cl bodies fronts],
      rule ri_rep_world_field[OF cp cq cf cl bodies fronts])
qed

lemma ri_rep_unary_word_admin:
  "ri_admin_closed (ri_unary_image (ri_rep_image k :: 'd::{fs,ab_group_add} ri_nwss_family) w)"
proof (induction w)
  case Nil
  show ?case unfolding ri_unary_image.simps by (rule ri_rep_image_admin)
next
  case (Cons a w)
  show ?case
  proof (cases a)
    case RIUProm
    show ?thesis unfolding RIUProm ri_unary_image.simps by (rule ri_admin_prom_image, fact Cons.IH)
  next
    case RIUSeal
    show ?thesis unfolding RIUSeal ri_unary_image.simps by (rule ri_admin_seal_image, fact Cons.IH)
  qed
qed

lemma ri_rep_unary_word_sym:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes at: "ri_unary_image (ri_rep_image k) w G H T X Y"
  shows "ri_unary_image (ri_rep_image k) w G H T Y X"
  using at
proof (induction w arbitrary: G H T X Y)
  case Nil
  show ?case unfolding ri_unary_image.simps by (rule ri_rep_image_sym, fact Nil.prems[unfolded ri_unary_image.simps])
next
  case (Cons a w)
  show ?case
  proof (cases a)
    case RIUProm
    from Cons.prems have cases_at: "ri_unary_image (ri_rep_image k) w G H T X Y \<or>
      (\<exists>J n h K A B. H = J(h := Some K) \<and> ri_unary_image (ri_rep_image k) w (G(n := Some K)) J T A B \<and>
        ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y)"
      unfolding RIUProm ri_unary_image.simps ri_nwss_prom_image_def .
    from cases_at show ?thesis unfolding RIUProm ri_unary_image.simps
    proof (rule disjE)
      assume old: "ri_unary_image (ri_rep_image k) w G H T X Y"
      show "ri_nwss_prom_image (ri_unary_image (ri_rep_image k) w) G H T Y X"
        unfolding ri_nwss_prom_image_def by (rule disjI1, rule Cons.IH, fact old)
    next
      assume ex: "\<exists>J n h K A B. H = J(h := Some K) \<and> ri_unary_image (ri_rep_image k) w (G(n := Some K)) J T A B \<and>
        ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y"
      from ex obtain J n h K A B where he: "H = J(h := Some K)" and old: "ri_unary_image (ri_rep_image k) w (G(n := Some K)) J T A B"
        and px: "ri_promotion G J T n h K A X" and py: "ri_promotion G J T n h K B Y" by (elim exE conjE)
      show "ri_nwss_prom_image (ri_unary_image (ri_rep_image k) w) G H T Y X" unfolding he
        by (rule ri_nwss_prom_imageI, rule Cons.IH, fact old, fact py, fact px)
    qed
  next
    case RIUSeal
    from Cons.prems have cases_at: "ri_unary_image (ri_rep_image k) w G H T X Y \<or>
      (\<exists>h K A B. ri_unary_image (ri_rep_image k) w G (H(h := Some K)) T A B \<and>
        ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y)"
      unfolding RIUSeal ri_unary_image.simps ri_nwss_seal_image_def .
    from cases_at show ?thesis unfolding RIUSeal ri_unary_image.simps
    proof (rule disjE)
      assume old: "ri_unary_image (ri_rep_image k) w G H T X Y"
      show "ri_nwss_seal_image (ri_unary_image (ri_rep_image k) w) G H T Y X"
        unfolding ri_nwss_seal_image_def by (rule disjI1, rule Cons.IH, fact old)
    next
      assume ex: "\<exists>h K A B. ri_unary_image (ri_rep_image k) w G (H(h := Some K)) T A B \<and>
        ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y"
      from ex obtain h K A B where old: "ri_unary_image (ri_rep_image k) w G (H(h := Some K)) T A B"
        and sx: "ri_handle_seal G H T h K A X" and sy: "ri_handle_seal G H T h K B Y" by (elim exE conjE)
      show "ri_nwss_seal_image (ri_unary_image (ri_rep_image k) w) G H T Y X"
        by (rule ri_nwss_seal_imageI, rule Cons.IH, fact old, fact sy, fact sx)
    qed
  qed
qed

lemma ri_rep_unary_admin:
  "ri_admin_closed (ri_unary_closure (ri_rep_image k :: 'd::{fs,ab_group_add} ri_nwss_family))"
proof (rule ri_admin_closedI)
  fix G H T X Y assume at: "ri_unary_closure (ri_rep_image k) G H T X Y"
  from at obtain w where rw: "ri_unary_image (ri_rep_image k) w G H T X Y" by (rule ri_unary_closureE)
  note fields = ri_admin_parts[OF ri_rep_unary_word_admin rw]
  let ?S = "ri_unary_closure (ri_rep_image k)"
  have pd: "ri_nwss_pdis_at ?S G H T X Y"
    by (rule ri_nwss_pdis_mono[where R="ri_unary_image (ri_rep_image k) w"], erule ri_unary_closureI, fact fields(3))
  have vd: "ri_nwss_vdis_at ?S G H T X Y"
    by (rule ri_nwss_vdis_mono[where R="ri_unary_image (ri_rep_image k) w"], erule ri_unary_closureI, fact fields(4))
  have mo: "ri_nwss_mon_at ?S G H T X Y"
    by (rule ri_nwss_mon_mono[where R="ri_unary_image (ri_rep_image k) w"], erule ri_unary_closureI, fact fields(5))
  have wo: "ri_nwss_world_at ?S G H T X Y"
    by (rule ri_nwss_world_mono[where R="ri_unary_image (ri_rep_image k) w"], erule ri_unary_closureI, fact fields(6))
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at ?S G H T X Y \<and> ri_nwss_vdis_at ?S G H T X Y \<and> ri_nwss_mon_at ?S G H T X Y \<and> ri_nwss_world_at ?S G H T X Y"
    by (rule conjI, fact fields(1), rule conjI, fact fields(2), rule conjI, fact pd, rule conjI, fact vd, rule conjI, fact mo, fact wo)
qed

lemma ri_rep_image_obligations:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes at: "ri_rep_image k G H T X Y"
  shows "ri_nwss_obligations k (ri_unary_closure (ri_rep_image k)) G H T X Y"
proof -
  from at obtain c P Q F L where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and xe: "X = ri_config_class G H T c (RIPPar (RIPRep P) F)" and ye: "Y = ri_config_class G H T c (RIPPar (RIPRep Q) L)"
    unfolding ri_rep_image_def by (elim exE conjE)
  let ?S = "ri_unary_closure (ri_rep_image k)"
  have outer: "?S G H T X Y" by (rule ri_unary_closure_base, fact at)
  show ?thesis
  proof (rule ri_nwss_obligationsI)
    show "ri_nwss_tau_at k ?S G H T X Y" unfolding xe ye
      by (rule ri_nwss_tau_mono[where R="ri_rep_image k"], erule ri_unary_closure_base,
        rule ri_rep_tau_field[OF cp cq cf cl bodies fronts])
  next
    show "ri_nwss_nin_at k ?S G H T X Y" unfolding xe ye ri_nwss_nin_at_def
    proof (intro allI impI)
      fix u K C assume st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) u K C"
      show "(\<forall>w. ri_ref_kind G H w = Some K \<longrightarrow>
        (\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
          ri_sem_tau_star k G H T B Z \<and> ?S G H T A Z)) \<and>
        (\<forall>d. d \<notin> dom G \<longrightarrow>
        (\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
          ri_sem_tau_star k G H T B Z \<and> ?S G H T A Z))"
      proof (rule conjI)
        show "\<forall>w. ri_ref_kind G H w = Some K \<longrightarrow>
          (\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
            ri_sem_tau_star k G H T B Z \<and> ?S G H T A Z)"
        proof (intro allI impI)
          fix w assume wk: "ri_ref_kind G H w = Some K"
          from ri_rep_known_challenge[OF cp cq cf cl bodies fronts st wk] obtain A B Z where
            a: "ri_known_receive_res G H T K w C A" and b: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B"
            and run: "ri_sem_tau_star k G H T B Z" and r: "ri_rep_image k G H T A Z" by (elim exE conjE)
          show "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
            ri_sem_tau_star k G H T B Z \<and> ?S G H T A Z"
            by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule conjI, fact a, rule conjI, fact b, rule conjI, fact run, rule ri_unary_closure_base, fact r)
        qed
      next
        show "\<forall>d. d \<notin> dom G \<longrightarrow>
          (\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
            ri_sem_tau_star k G H T B Z \<and> ?S G H T A Z)"
          by (intro allI impI, rule ri_rep_fresh_challenge[OF cp cq cf cl bodies fronts st], assumption)
      qed
    qed
  next
    show "ri_nwss_vin_at k ?S G H T X Y" unfolding xe ye ri_nwss_vin_at_def
    proof (intro allI impI)
      fix d A v assume st: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) d A" and pay: "ri_sem_supply_ok G H T d v"
      from ri_rep_demand_challenge[OF cp cq cf cl bodies fronts st pay] obtain B C Z where
        a: "ri_sem_discharge G H T d v A B" and b: "ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar (RIPRep Q) L)) C"
        and run: "ri_sem_tau_star k G H T C Z" and r: "ri_rep_image k G H T B Z" by (elim exE conjE)
      show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and> ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar (RIPRep Q) L)) C \<and>
        ri_sem_tau_star k G H T C Z \<and> ?S G H T B Z"
        by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=Z], rule conjI, fact a, rule conjI, fact b, rule conjI, fact run, rule ri_unary_closure_base, fact r)
    qed
  next
    show "ri_nwss_out_at k ?S G H T X Y" unfolding xe ye ri_nwss_out_at_def
    proof (intro allI impI)
      fix l A assume lab: "ri_sem_output_label l" and st: "ri_nb_class_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) l A"
      from ri_rep_output_match[OF cp cq cf cl bodies fronts lab st] obtain B where
        run: "ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) l B" and r: "ri_rep_image k G H T A B" by (elim exE conjE)
      show "\<exists>B. ri_sem_weak_out k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) l B \<and> ?S G H T A B"
        by (rule exI[where x=B], rule conjI, fact run, rule ri_unary_closure_base, fact r)
    qed
  next
    show "ri_nwss_bout_at k ?S G H T X Y" unfolding xe ye ri_nwss_bout_at_def
    proof (intro allI impI)
      fix u K C h assume st: "ri_bout_res_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) u K C" and hf: "h \<notin> dom H"
      from ri_rep_bout_match[OF cp cq cf cl bodies fronts st hf] obtain D A B where
        run: "ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) u K D"
        and a: "ri_handle_res_open G H T K C h A" and b: "ri_handle_res_open G H T K D h B" and r: "ri_rep_image k G (H(h := Some K)) T A B" by (elim exE conjE)
      show "\<exists>D A B. ri_weak_bout_res k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) u K D \<and>
        ri_handle_res_open G H T K C h A \<and> ri_handle_res_open G H T K D h B \<and> ?S G (H(h := Some K)) T A B"
        by (rule exI[where x=D], rule exI[where x=A], rule exI[where x=B], rule conjI, fact run, rule conjI, fact a, rule conjI, fact b, rule ri_unary_closure_base, fact r)
    qed
  next
    show "ri_nwss_pdis_at ?S G H T X Y" by (rule ri_admin_parts(3), rule ri_rep_unary_admin, fact outer)
  next
    show "ri_nwss_vdis_at ?S G H T X Y" by (rule ri_admin_parts(4), rule ri_rep_unary_admin, fact outer)
  next
    show "ri_nwss_mon_at ?S G H T X Y" by (rule ri_admin_parts(5), rule ri_rep_unary_admin, fact outer)
  next
    show "ri_nwss_world_at ?S G H T X Y" by (rule ri_admin_parts(6), rule ri_rep_unary_admin, fact outer)
  qed
qed

lemma ri_rep_unary_word_obligations:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes at: "ri_unary_image (ri_rep_image k) w G H T X Y"
  shows "ri_nwss_obligations k (ri_unary_closure (ri_rep_image k)) G H T X Y"
  using at
proof (induction w arbitrary: G H T X Y)
  case Nil
  show ?case by (rule ri_rep_image_obligations, fact Nil.prems[unfolded ri_unary_image.simps])
next
  case (Cons a w)
  let ?S = "ri_unary_closure (ri_rep_image k)"
  have closed: "ri_causal_unary_closed ?S" by (rule ri_causal_unary_closure_closed)
  have adm: "ri_admin_closed ?S" by (rule ri_rep_unary_admin)
  have outer: "?S G H T X Y" by (rule ri_unary_closureI, fact Cons.prems)
  show ?case
  proof (cases a)
    case RIUProm
    from Cons.prems have cases_at: "ri_unary_image (ri_rep_image k) w G H T X Y \<or>
      (\<exists>J n h K A B. H = J(h := Some K) \<and> ri_unary_image (ri_rep_image k) w (G(n := Some K)) J T A B \<and>
        ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y)"
      unfolding RIUProm ri_unary_image.simps ri_nwss_prom_image_def .
    from cases_at show ?thesis
    proof (rule disjE)
      assume old: "ri_unary_image (ri_rep_image k) w G H T X Y"
      show ?thesis by (rule Cons.IH, fact old)
    next
      assume ex: "\<exists>J n h K A B. H = J(h := Some K) \<and> ri_unary_image (ri_rep_image k) w (G(n := Some K)) J T A B \<and>
        ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y"
      from ex obtain J n h K A B where he: "H = J(h := Some K)" and old: "ri_unary_image (ri_rep_image k) w (G(n := Some K)) J T A B"
        and px: "ri_promotion G J T n h K A X" and py: "ri_promotion G J T n h K B Y" by (elim exE conjE)
      have child: "ri_nwss_obligations k ?S (G(n := Some K)) J T A B" by (rule Cons.IH, fact old)
      show ?thesis unfolding he by (rule ri_causal_local_prom_obligations, fact closed, fact adm, fact child, fact px, fact py, fact outer[unfolded he])
    qed
  next
    case RIUSeal
    from Cons.prems have cases_at: "ri_unary_image (ri_rep_image k) w G H T X Y \<or>
      (\<exists>h K A B. ri_unary_image (ri_rep_image k) w G (H(h := Some K)) T A B \<and>
        ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y)"
      unfolding RIUSeal ri_unary_image.simps ri_nwss_seal_image_def .
    from cases_at show ?thesis
    proof (rule disjE)
      assume old: "ri_unary_image (ri_rep_image k) w G H T X Y"
      show ?thesis by (rule Cons.IH, fact old)
    next
      assume ex: "\<exists>h K A B. ri_unary_image (ri_rep_image k) w G (H(h := Some K)) T A B \<and>
        ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y"
      from ex obtain h K A B where old: "ri_unary_image (ri_rep_image k) w G (H(h := Some K)) T A B"
        and sx: "ri_handle_seal G H T h K A X" and sy: "ri_handle_seal G H T h K B Y" by (elim exE conjE)
      have child: "ri_nwss_obligations k ?S G (H(h := Some K)) T A B" by (rule Cons.IH, fact old)
      show ?thesis by (rule ri_causal_local_seal_obligations, fact closed, fact adm, fact child, fact sx, fact sy, fact outer)
    qed
  qed
qed

theorem ri_rep_unary_nwss:
  "ri_nwss k (ri_unary_closure (ri_rep_image k :: 'd::{fs,ab_group_add} ri_nwss_family))"
proof (rule ri_nwssI)
  fix G H T X Y assume at: "ri_unary_closure (ri_rep_image k) G H T X Y"
  note parts = ri_admin_parts[OF ri_rep_unary_admin at]
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T" by (rule conjI, fact parts(1), fact parts(2))
next
  fix G H T X Y assume at: "ri_unary_closure (ri_rep_image k) G H T X Y"
  from at obtain w where rw: "ri_unary_image (ri_rep_image k) w G H T X Y" by (rule ri_unary_closureE)
  show "ri_unary_closure (ri_rep_image k) G H T Y X" by (rule ri_unary_closureI, rule ri_rep_unary_word_sym, fact rw)
next
  fix G H T X Y assume at: "ri_unary_closure (ri_rep_image k) G H T X Y"
  from at obtain w where rw: "ri_unary_image (ri_rep_image k) w G H T X Y" by (rule ri_unary_closureE)
  show "ri_nwss_obligations k (ri_unary_closure (ri_rep_image k)) G H T X Y" by (rule ri_rep_unary_word_obligations, fact rw)
qed

theorem ri_nwss_equiv_replication:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPRep P)) (ri_config_class G H T c (RIPRep Q))"
proof -
  note rp = ri_rep_config[OF cp]
  note rq = ri_rep_config[OF cq]
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cp]]
  have cz: "ri_config_rep G H T c RIPZero" by (rule ri_causal_rep_from_wf, fact cp, rule ri_proc_wf.WFZero, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  have zrel: "ri_nwss_equiv k G H T (ri_config_class G H T c RIPZero) (ri_config_class G H T c RIPZero)"
    by (rule ri_nwss_equiv_refl, rule ri_config_class_member, fact cz)
  have im: "ri_rep_image k G H T (ri_config_class G H T c (RIPPar (RIPRep P) RIPZero)) (ri_config_class G H T c (RIPPar (RIPRep Q) RIPZero))"
    by (rule ri_rep_imageI, fact cp, fact cq, fact cz, fact cz, fact rel, fact zrel)
  have pe: "ri_config_class G H T c (RIPPar (RIPRep P) RIPZero) = ri_config_class G H T c (RIPRep P)"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact rp, fact cz, rule ri_sc_par_unit, rule ri_config_rep_proc, fact rp)
  have qe: "ri_config_class G H T c (RIPPar (RIPRep Q) RIPZero) = ri_config_class G H T c (RIPRep Q)"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact rq, fact cz, rule ri_sc_par_unit, rule ri_config_rep_proc, fact rq)
  show ?thesis by (rule ri_nwss_equiv_greatest[where R="ri_unary_closure (ri_rep_image k)"], rule ri_rep_unary_nwss,
    rule ri_unary_closure_base, fact im[unfolded pe qe])
qed

theorem ri_root_nwss_replication:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_root_nwss k G T P Q"
  shows "ri_root_nwss k G T (RIPRep P) (RIPRep Q)"
proof -
  have cp: "ri_config_rep G Map.empty T ri_root_chart P" by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel)
  have cq: "ri_config_rep G Map.empty T ri_root_chart Q" by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel)
  show ?thesis unfolding ri_root_nwss_def ri_root_class_def
    by (rule ri_nwss_equiv_replication, fact cp, fact cq, fact rel[unfolded ri_root_nwss_def ri_root_class_def])
qed

end
