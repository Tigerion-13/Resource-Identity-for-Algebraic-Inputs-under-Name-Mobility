theory RI_IF10_Factors
  imports "IF9C_R16.RI_IF9C_R16_Paper_Interface"
begin

section \<open>One-sided carrier tests\<close>

text \<open>Only a single zero test on R and the family of self-carrier tests
  on S are required. This strictly restricts the test quantification, not
  the presentation carrier. The family is not asserted to be finite.\<close>
lemma ri_if10_pres_iso_self_tests:
  fixes p :: "('r,int) ri_expr" and q :: "('s,int) ri_expr"
  assumes fr: "finite R" and fs: "finite S" and pv: "ri_expr_vars p \<subseteq> R"
  shows "ri_pres_iso R rho p S sig q \<longleftrightarrow>
    (ri_pres_models S sig q R rho (\<lambda>_::'r. 0) (ri_eval (\<lambda>_::'r. 0) p) \<and>
      (\<forall>u::'s \<Rightarrow> int. ri_pres_models R rho p S sig u (ri_eval u q)))"
proof
  assume iso: "ri_pres_iso R rho p S sig q"
  show "ri_pres_models S sig q R rho (\<lambda>_::'r. 0) (ri_eval (\<lambda>_::'r. 0) p) \<and>
      (\<forall>u::'s \<Rightarrow> int. ri_pres_models R rho p S sig u (ri_eval u q))"
  proof (rule conjI)
    have eq: "ri_pres_models R rho p R rho (\<lambda>_::'r. 0) (ri_eval (\<lambda>_::'r. 0) p) \<longleftrightarrow>
        ri_pres_models S sig q R rho (\<lambda>_::'r. 0) (ri_eval (\<lambda>_::'r. 0) p)"
      by (rule ri_pres_iso_models_iff, fact iso, fact pv)
    show "ri_pres_models S sig q R rho (\<lambda>_::'r. 0) (ri_eval (\<lambda>_::'r. 0) p)"
      by (rule iffD1[OF eq], rule ri_pres_models_self)
  next
    show "\<forall>u::'s \<Rightarrow> int. ri_pres_models R rho p S sig u (ri_eval u q)"
    proof (rule allI)
      fix u :: "'s \<Rightarrow> int"
      have eq: "ri_pres_models R rho p S sig u (ri_eval u q) \<longleftrightarrow> ri_pres_models S sig q S sig u (ri_eval u q)"
        by (rule ri_pres_iso_models_iff, fact iso, fact pv)
      show "ri_pres_models R rho p S sig u (ri_eval u q)"
        by (rule iffD2[OF eq], rule ri_pres_models_self)
    qed
  qed
next
  assume test: "ri_pres_models S sig q R rho (\<lambda>_::'r. 0) (ri_eval (\<lambda>_::'r. 0) p) \<and>
      (\<forall>u::'s \<Rightarrow> int. ri_pres_models R rho p S sig u (ri_eval u q))"
  note l = test[THEN conjunct1]
  note a = test[THEN conjunct2]
  have r: "ri_pres_models R rho p S sig (\<lambda>_::'s. 0) (ri_eval (\<lambda>_::'s. 0) q)"
    by (rule a[THEN spec, where x="\<lambda>_::'s. 0"])
  have le: "card R \<le> card S" by (rule ri_pres_models_card[OF fs r])
  have ge: "card S \<le> card R" by (rule ri_pres_models_card[OF fr l])
  have card: "card R = card S" by (rule antisym[OF le ge])
  show "ri_pres_iso R rho p S sig q"
  proof (rule ccontr)
    assume no: "\<not> ri_pres_iso R rho p S sig q"
    from ri_pres_noniso_equal_card_test[OF fr fs card pv no]
    obtain u :: "'s \<Rightarrow> int" where self: "ri_pres_models S sig q S sig u (ri_eval u q)"
      and fail: "\<not> ri_pres_models R rho p S sig u (ri_eval u q)"
      by (elim exE conjE)
    have hit: "ri_pres_models R rho p S sig u (ri_eval u q)" by (rule a[THEN spec, where x=u])
    show False by (rule notE[OF fail hit])
  qed
qed

section \<open>Witness transport, with an unchanged response path\<close>

lemma ri_if10_supply_matching_transport:
  fixes pull_supply :: "'w \<Rightarrow> 'v"
    and ok :: "'v \<Rightarrow> bool" and ok' :: "'w \<Rightarrow> bool"
    and D :: "'v \<Rightarrow> 'b \<Rightarrow> bool" and D' :: "'w \<Rightarrow> 'b \<Rightarrow> bool"
    and C :: "'v \<Rightarrow> 'c \<Rightarrow> bool" and C' :: "'w \<Rightarrow> 'c \<Rightarrow> bool"
    and response_path :: "'c \<Rightarrow> 'z \<Rightarrow> bool" and rel :: "'b \<Rightarrow> 'z \<Rightarrow> bool"
  assumes cover: "\<And>w. ok' w \<Longrightarrow> ok (pull_supply w)"
    and discharge: "\<And>w b. ok' w \<Longrightarrow> D (pull_supply w) b \<Longrightarrow> D' w b"
    and challenge: "\<And>w c. ok' w \<Longrightarrow> C (pull_supply w) c \<Longrightarrow> C' w c"
    and old_match: "\<forall>v. ok v \<longrightarrow> (\<exists>b c z. D v b \<and> C v c \<and> response_path c z \<and> rel b z)"
  shows "\<forall>w. ok' w \<longrightarrow> (\<exists>b c z. D' w b \<and> C' w c \<and> response_path c z \<and> rel b z)"
proof (rule allI, rule impI)
  fix w assume w: "ok' w"
  have old_ok: "ok (pull_supply w)" by (rule cover[OF w])
  from old_match old_ok obtain b c z where d: "D (pull_supply w) b" and ch: "C (pull_supply w) c"
    and s: "response_path c z" and r: "rel b z" by blast
  have d': "D' w b" by (rule discharge[OF w d])
  have c': "C' w c" by (rule challenge[OF w ch])
  show "\<exists>b c z. D' w b \<and> C' w c \<and> response_path c z \<and> rel b z"
    by (rule exI[where x=b], rule exI[where x=c], rule exI[where x=z],
      rule conjI, fact d', rule conjI, fact c', rule conjI, fact s, fact r)
qed

text \<open>The generic lemma is instantiated by the joint residual move.
  The same B, C, Z are kept, rather than choosing a new response path.\<close>
lemma ri_if10_vin_match_alpha_factored:
  assumes alpha: "ri_demand_res_alpha G H T d A e E"
    and old: "ri_if9c_vin_match k R G H T Y d A"
  shows "ri_if9c_vin_match k R G H T Y e E"
proof -
  from alpha obtain c P j Q p where a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e j Q"
    and m: "ri_demand_joint_move G H T c d j e p"
    and sc: "ri_sc (ri_chart_env G H j) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
    and aa: "A = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    and ee: "E = ri_config_class G H (ri_sem_demand_target G H T e) j Q"
    unfolding ri_demand_res_alpha_def ri_dres_orbit_def by blast
  have cov: "\<And>w. ri_sem_supply_ok G H T e w \<Longrightarrow> ri_sem_supply_ok G H T d (ri_supply_move (-p) w)"
  proof -
    fix w assume w: "ri_sem_supply_ok G H T e w"
    show "ri_sem_supply_ok G H T d (ri_supply_move (-p) w)"
      by (rule ri_sem_supply_transport[OF w ri_demand_joint_inverse[OF m]])
  qed
  have ds: "\<And>w B. ri_sem_supply_ok G H T e w \<Longrightarrow>
      ri_sem_discharge G H T d (ri_supply_move (-p) w) A B \<Longrightarrow> ri_sem_discharge G H T e w E B"
  proof -
    fix w B assume w: "ri_sem_supply_ok G H T e w"
      and dis: "ri_sem_discharge G H T d (ri_supply_move (-p) w) A B"
    have h: "ri_sem_discharge G H T e (ri_supply_move p (ri_supply_move (-p) w)) E B"
      unfolding ee by (rule ri_sem_discharge_alpha[OF dis[unfolded aa] a b m sc])
    show "ri_sem_discharge G H T e w E B" by (fact h[unfolded ri_if9c_supply_move_inverse])
  qed
  have ch: "\<And>w C. ri_sem_supply_ok G H T e w \<Longrightarrow>
      ri_demand_challenge G H T d (ri_supply_move (-p) w) Y C \<Longrightarrow> ri_demand_challenge G H T e w Y C"
  proof -
    fix w C assume w: "ri_sem_supply_ok G H T e w"
      and ch: "ri_demand_challenge G H T d (ri_supply_move (-p) w) Y C"
    have h: "ri_demand_challenge G H T e (ri_supply_move p (ri_supply_move (-p) w)) Y C"
      by (rule ri_if9c_demand_challenge_alpha[OF ch m ri_dres_rep_parts(1)[OF b]])
    show "ri_demand_challenge G H T e w Y C" by (fact h[unfolded ri_if9c_supply_move_inverse])
  qed
  show ?thesis
  proof (rule ri_if10_supply_matching_transport[where pull_supply="ri_supply_move (-p)"
      and ok="ri_sem_supply_ok G H T d" and ok'="ri_sem_supply_ok G H T e"
      and D="\<lambda>v B. ri_sem_discharge G H T d v A B" and D'="\<lambda>w B. ri_sem_discharge G H T e w E B"
      and C="\<lambda>v C. ri_demand_challenge G H T d v Y C" and C'="\<lambda>w C. ri_demand_challenge G H T e w Y C"
      and response_path="ri_sem_tau_star k G H T" and rel="R G H T"])
    show "\<And>w. ri_sem_supply_ok G H T e w \<Longrightarrow>
      ri_sem_supply_ok G H T d (ri_supply_move (-p) w)"
      by (fact cov)
    show "\<And>w B. ri_sem_supply_ok G H T e w \<Longrightarrow>
      ri_sem_discharge G H T d (ri_supply_move (-p) w) A B \<Longrightarrow>
      ri_sem_discharge G H T e w E B"
      by (fact ds)
    show "\<And>w C. ri_sem_supply_ok G H T e w \<Longrightarrow>
      ri_demand_challenge G H T d (ri_supply_move (-p) w) Y C \<Longrightarrow>
      ri_demand_challenge G H T e w Y C"
      by (fact ch)
    show "ri_if9c_vin_match k R G H T Y d A"
      by (fact old)
  qed
qed

section \<open>Supplied matching from a single path-reflection contract\<close>

text \<open>The old single-step proof repeats the lock protocol. Here the
  stronger trace theorem is used once. This is a downstream alternative,
  not an in-place replacement of the earlier theorem; no claim of a
  cycle-free upstream refactoring is made until dependencies are checked.\<close>
lemma ri_if10_supplied_star_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and aw: "ri_proc_wf (ri_chart_env G H c) T A"
    and attack: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar A P)) X"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar A Q)) Z \<and> ri_pack_candidate k G H T X Z"
proof -
  let ?E = "ri_chart_env G H c"
  from ri_pack_trigger_exists[OF cp, where Q=Q] obtain t where tok: "ri_pack_trigger_ok G H c P Q t" by (elim exE)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  from ri_pack_handle_enum[OF fh] obtain hs where dc: "distinct hs" and sets: "set hs = dom H" by (elim exE conjE)
  let ?J = "ri_pack_env G H t"
  let ?Pack = "ri_pack_process H c t hs"
  have tc: "ri_chart_ok ?E H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  have ew: "ri_ewbc k ?J T (?Pack P) (?Pack Q)"
    by (rule ri_pack_candidate_at, fact rel, fact cp, fact cq, rule refl, rule refl, fact tok, fact dc, fact sets)
  have ca: "ri_config_rep G H T c A" by (rule ri_causal_rep_from_wf, fact cp, fact aw)
  have cap: "ri_config_rep G H T c (RIPPar A P)" by (rule ri_cpar_rep, fact ca, fact cp)
  have caq: "ri_config_rep G H T c (RIPPar A Q)" by (rule ri_cpar_rep, fact ca, fact cq)
  from ri_sem_tau_star_rep[OF cap, THEN iffD1, OF attack] obtain P1 where body_attack: "ri_red_star k ?E T (RIPPar A P) P1"
    and xx: "X = ri_config_class G H T c P1" by (elim exE conjE)
  have cp1: "ri_config_rep G H T c P1" by (rule ri_cpar_star_rep, fact cap, fact body_attack)
  have trace: "\<exists>Q1 rs. ri_rc_b_record_path k ?E T (RIPPar A Q) rs Q1 \<and>
      ri_config_rep G H T c Q1 \<and> ri_ewbc k ?J T (?Pack P1) (?Pack Q1)"
    by (rule ri_rc_b_supplied_trace_match, fact cp, fact cq, fact aw, fact tok, fact dc, fact sets, fact ew, fact body_attack)
  from trace obtain Q1 rs where cert_path: "ri_rc_b_record_path k ?E T (RIPPar A Q) rs Q1"
    and cq1: "ri_config_rep G H T c Q1" and final: "ri_ewbc k ?J T (?Pack P1) (?Pack Q1)" by (elim exE conjE)
  have raw: "ri_red_star k ?E T (RIPPar A Q) Q1" by (rule ri_rc_b_record_path_forget[OF cert_path])
  have tok1: "ri_pack_trigger_ok G H c P1 Q1 t" by (rule ri_pack_trigger_chart[OF cp1 cq1, THEN iffD2], fact tc)
  have sem: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar A Q)) (ri_config_class G H T c Q1)"
    by (rule ri_sem_tau_star_rep[OF caq, THEN iffD2], rule exI[where x=Q1], rule conjI, fact raw, rule refl)
  have pack: "ri_pack_candidate k G H T X (ri_config_class G H T c Q1)" unfolding ri_pack_candidate_def
    by (rule exI[where x=c], rule exI[where x=P1], rule exI[where x=Q1], rule exI[where x=t], rule exI[where x=hs],
        rule conjI, fact cp1, rule conjI, fact cq1, rule conjI, fact xx, rule conjI, rule refl,
        rule conjI, fact tok1, rule conjI, fact dc, rule conjI, fact sets, fact final)
  show ?thesis by (rule exI[where x="ri_config_class G H T c Q1"], rule conjI, fact sem, fact pack)
qed


ML \<open>
  val ts = @{thms ri_if10_pres_iso_self_tests ri_if10_supply_matching_transport
    ri_if10_vin_match_alpha_factored ri_if10_supplied_star_match};
  val os = Thm_Deps.all_oracles ts;
  val _ = if length ts = 4 andalso null os then writeln "IF10_FOUR_FACT_ORACLE_PASS"
    else error "IF10 candidate count or oracle dependency";
\<close>

end
