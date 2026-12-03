theory RI_Pack_Fresh_Public_Inputs
  imports RI_Pack_Public_Inputs
begin

text \<open>A public-fresh challenge is exactly extension, public parallel,
  and name closing. The chosen fresh name is made fresh in the common chart
  rather than assumed fresh there. No handle-world restriction is imposed.\<close>
lemma ri_pack_fresh_public_congruence:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
    and chx: "ri_fresh_challenge G H T (RIPublic a) d K X A"
    and chy: "ri_fresh_challenge G H T (RIPublic a) d K Y B"
  shows "ri_pack_candidate k G H T A B"
proof -
  have df: "d \<notin> dom G" by (fact chx[unfolded ri_fresh_challenge_def, THEN conjunct1])
  have chan: "ri_ref_kind G H (RIPublic a) = Some RINameKind" by (fact chx[unfolded ri_fresh_challenge_def, THEN conjunct2, THEN conjunct1])
  have ca: "G a = Some RINameKind" by (fact chan[unfolded ri_ref_kind.simps])
  note car = ri_pack_candidate_carriers[OF rel]
  from ri_nwss_pair_fresh_chart[OF car df] obtain c P Q where cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and xx: "X = ri_config_class G H T c P"
    and yy: "Y = ri_config_class G H T c Q" and fresh_at: "d \<notin> dom (ri_chart_env G H c)" by (elim exE conjE)
  let ?J = "G(d := Some K)"
  let ?S = "RIPNOut a d :: 'd ri_proc"
  have cpj: "ri_config_rep ?J H T c P" by (rule ri_causal_public_open_rep(1), fact cp, fact fresh_at)
  have cqj: "ri_config_rep ?J H T c Q" by (rule ri_causal_public_open_rep(1), fact cq, fact fresh_at)
  have ex: "ri_public_extension G H T ?J X (ri_config_class ?J H T c P)"
    unfolding xx by (rule ri_causal_public_open_rep(2), fact cp, fact fresh_at)
  have ey: "ri_public_extension G H T ?J Y (ri_config_class ?J H T c Q)"
    unfolding yy by (rule ri_causal_public_open_rep(2), fact cq, fact fresh_at)
  have mon: "ri_nwss_mon_at (ri_pack_candidate k) G H T X Y" by (rule ri_pack_candidate_mon, fact rel)
  have relj: "ri_pack_candidate k ?J H T (ri_config_class ?J H T c P) (ri_config_class ?J H T c Q)"
    using mon ex ey unfolding ri_nwss_mon_at_def by blast
  have decl: "?J a = Some RINameKind" by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, fact df, fact ca)
  note fin = ri_world_finite_parts[OF ri_config_rep_world[OF cpj]]
  have sw: "ri_proc_wf ?J T ?S" by (rule ri_proc_wf.WFNOut, fact fin(1), fact fin(3), fact decl, rule fun_upd_same)
  have cs: "ri_config_rep ?J H T c ?S" by (rule ri_pack_public_rep, fact cpj, fact sw)
  have mid: "ri_pack_candidate k ?J H T (ri_config_class ?J H T c (RIPPar ?S P)) (ri_config_class ?J H T c (RIPPar ?S Q))"
    by (rule ri_pack_candidate_public_par, fact relj, fact cpj, fact cqj, fact sw)
  have aa0: "A = ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c (RIPublic a)) d) P))"
    by (rule ri_fresh_challenge_rep, fact chx, fact cp, fact xx, fact fresh_at)
  have bb0: "B = ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c (RIPublic a)) d) Q))"
    by (rule ri_fresh_challenge_rep, fact chy, fact cq, fact yy, fact fresh_at)
  have aa: "A = ri_config_class G H T c (RIPNew d K (RIPPar ?S P))" by (fact aa0[unfolded ri_realize_ref.simps])
  have bb: "B = ri_config_class G H T c (RIPNew d K (RIPPar ?S Q))" by (fact bb0[unfolded ri_realize_ref.simps])
  have close_p: "ri_name_close_at G H T d K (ri_config_class ?J H T c (RIPPar ?S P)) A"
    unfolding aa by (rule ri_name_close_atI, fact df, rule ri_cpar_rep, fact cs, fact cpj)
  have close_q: "ri_name_close_at G H T d K (ri_config_class ?J H T c (RIPPar ?S Q)) B"
    unfolding bb by (rule ri_name_close_atI, fact df, rule ri_cpar_rep, fact cs, fact cqj)
  show ?thesis by (rule ri_pack_candidate_public_close, fact mid, fact close_p, fact close_q)
qed

theorem ri_pack_fresh_public_match:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y" and step_at: "ri_nin_res_step k G H T X (RIPublic a) K C"
    and df: "d \<notin> dom G"
  shows "\<exists>A B Z. ri_fresh_receive G H T K C A \<and>
    ri_fresh_challenge G H T (RIPublic a) d K Y B \<and> ri_sem_tau_star k G H T B Z \<and> ri_pack_candidate k G H T A Z"
proof -
  have chan: "ri_ref_kind G H (RIPublic a) = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  from ri_fresh_receive_exists_unique[OF cc] obtain A where recv_at: "ri_fresh_receive G H T K C A" by blast
  note car = ri_pack_candidate_carriers[OF rel]
  from ri_fresh_challenge_exists_unique[OF car(1) chan df] obtain U where chx: "ri_fresh_challenge G H T (RIPublic a) d K X U" by blast
  from ri_fresh_challenge_exists_unique[OF car(2) chan df] obtain B where chy: "ri_fresh_challenge G H T (RIPublic a) d K Y B" by blast
  have mid: "ri_pack_candidate k G H T U B" by (rule ri_pack_fresh_public_congruence, fact rel, fact chx, fact chy)
  have attack: "ri_sem_tau k G H T U A" by (rule ri_fresh_challenge_completion, fact step_at, fact recv_at, fact chx)
  have tau_at: "ri_nwss_tau_at k (ri_pack_candidate k) G H T U B" by (rule ri_pack_candidate_tau, fact mid)
  from tau_at attack obtain Z where run_at: "ri_sem_tau_star k G H T B Z" and rr: "ri_pack_candidate k G H T A Z"
    unfolding ri_nwss_tau_at_def by blast
  show ?thesis by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule conjI, fact recv_at, rule conjI, fact chy, rule conjI, fact run_at, fact rr)
qed

text \<open>At the root there are no handle references. Both original input
  clauses follow, with no restriction on the resources, actual residuals,
  values or fresh challenge indices. This is not the nonempty-world clause.\<close>
lemma ri_pack_empty_ref_public:
  assumes decl: "ri_ref_kind G Map.empty u = Some K"
  shows "\<exists>a. u = RIPublic a"
  using decl by (cases u) auto

lemma ri_pack_candidate_root_nin:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G Map.empty T X Y"
  shows "ri_nwss_nin_at k (ri_pack_candidate k) G Map.empty T X Y"
proof -
  from rel obtain c P Q where cp: "ri_config_rep G Map.empty T c P" and cq: "ri_config_rep G Map.empty T c Q"
    and xx: "X = ri_config_class G Map.empty T c P" and yy: "Y = ri_config_class G Map.empty T c Q"
    unfolding ri_pack_candidate_def by blast
  have rel_at: "ri_pack_candidate k G Map.empty T (ri_config_class G Map.empty T c P) (ri_config_class G Map.empty T c Q)"
    by (fact rel[unfolded xx yy])
  show ?thesis unfolding ri_nwss_nin_at_def
  proof (intro allI impI conjI)
    fix u K C w
    assume step_at: "ri_nin_res_step k G Map.empty T X u K C" and decl: "ri_ref_kind G Map.empty w = Some K"
    have chan: "ri_ref_kind G Map.empty u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
    from ri_pack_empty_ref_public[OF chan] obtain a where ua: "u = RIPublic a" by (elim exE)
    from ri_pack_empty_ref_public[OF decl] obtain b where wb: "w = RIPublic b" by (elim exE)
    have dec: "G b = Some K" by (fact decl[unfolded wb ri_ref_kind.simps])
    show "\<exists>A B Z. ri_known_receive_res G Map.empty T K w C A \<and> ri_known_challenge G Map.empty T u w K Y B \<and>
      ri_sem_tau_star k G Map.empty T B Z \<and> ri_pack_candidate k G Map.empty T A Z"
      unfolding ua wb yy by (rule ri_pack_known_public_match, fact rel_at, fact cp, fact cq, fact step_at[unfolded xx ua], fact dec)
  next
    fix u K C d
    assume step_at: "ri_nin_res_step k G Map.empty T X u K C" and df: "d \<notin> dom G"
    have chan: "ri_ref_kind G Map.empty u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
    from ri_pack_empty_ref_public[OF chan] obtain a where ua: "u = RIPublic a" by (elim exE)
    show "\<exists>A B Z. ri_fresh_receive G Map.empty T K C A \<and> ri_fresh_challenge G Map.empty T u d K Y B \<and>
      ri_sem_tau_star k G Map.empty T B Z \<and> ri_pack_candidate k G Map.empty T A Z"
      unfolding ua by (rule ri_pack_fresh_public_match, fact rel, fact step_at[unfolded ua], fact df)
  qed
qed

lemma ri_pack_candidate_root_vin:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G Map.empty T X Y"
  shows "ri_nwss_vin_at k (ri_pack_candidate k) G Map.empty T X Y"
proof -
  from rel obtain c P Q where cp: "ri_config_rep G Map.empty T c P" and cq: "ri_config_rep G Map.empty T c Q"
    and xx: "X = ri_config_class G Map.empty T c P" and yy: "Y = ri_config_class G Map.empty T c Q"
    unfolding ri_pack_candidate_def by blast
  have rel_at: "ri_pack_candidate k G Map.empty T (ri_config_class G Map.empty T c P) (ri_config_class G Map.empty T c Q)" by (fact rel[unfolded xx yy])
  show ?thesis unfolding ri_nwss_vin_at_def
  proof (intro allI impI)
    fix d A v
    assume step_at: "ri_sem_demand_class_step k G Map.empty T X d A" and pay: "ri_sem_supply_ok G Map.empty T d v"
    have pub: "\<And>z u. d z = Some u \<Longrightarrow> \<exists>a. u = RIPublic a"
    proof -
      fix z u assume row: "d z = Some u"
      from ri_sem_supply_row[OF pay row] obtain D where kind: "ri_ref_kind G Map.empty u = Some (RIValueKind D)" by (elim exE conjE)
      show "\<exists>a. u = RIPublic a" by (rule ri_pack_empty_ref_public, fact kind)
    qed
    show "\<exists>B C Z. ri_sem_discharge G Map.empty T d v A B \<and> ri_demand_challenge G Map.empty T d v Y C \<and>
      ri_sem_tau_star k G Map.empty T C Z \<and> ri_pack_candidate k G Map.empty T B Z"
      unfolding yy by (rule ri_pack_demand_public_match, fact rel_at, fact cp, fact cq, fact step_at[unfolded xx], fact pay, rule pub, assumption)
  qed
qed

end
