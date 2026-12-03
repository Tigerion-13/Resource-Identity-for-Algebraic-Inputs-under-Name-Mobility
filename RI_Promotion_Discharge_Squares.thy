theory RI_Promotion_Discharge_Squares
  imports RI_NWSS_Promotion_Mon
begin

text \<open>Discharge after promotion uses the very same concrete substitution
witness on a normalized chart. Public discharge is still restricted to
public coordinates; the promoted handle cannot be discharged by PDis.\<close>
lemma ri_prom_public_discharge_pull:
  fixes G J :: "'d::fs ri_nctx"
  assumes prom_at: "ri_promotion G H T n h K X U"
    and env_at: "G = J(a := Some L)"
    and dis_at: "ri_public_discharge J (H(h := Some K)) T a L b U V"
  shows "\<exists>Y. ri_public_discharge (J(n := Some K)) H T a L b X Y \<and>
    ri_promotion J H T n h K Y V"
proof -
  from prom_at obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and norm_at: "c h = n" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have aj: "a \<notin> dom J" by (fact dis_at[unfolded ri_public_discharge_def, THEN conjunct1])
  have decl_at: "J b = Some L" by (fact dis_at[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1])
  have nf_at: "n \<notin> insert a (dom J)" by (fact nf[unfolded env_at ri_scope_dom_update])
  have nj: "n \<notin> dom J" using nf_at by auto
  have na: "n \<noteq> a" using nf_at by auto
  have an: "a \<noteq> n" using na by auto
  have bm: "b \<in> dom J" by (rule domI, fact decl_at)
  have bn: "b \<noteq> n" using bm nj by auto
  have old_decl: "(J(n := Some K)) b = Some L" using bn decl_at by simp
  have old_fresh: "a \<notin> dom (J(n := Some K))" unfolding ri_scope_dom_update using aj an by simp
  have comm_at: "G(n := Some K) = (J(n := Some K))(a := Some L)"
    unfolding env_at by (rule ri_prom_distinct_updates, fact an)
  have up: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact cp)
  have ex_at: "\<exists>S. ri_public_discharge_raw J (H(h := Some K)) T a L b c P S \<and>
    ri_config_rep J (H(h := Some K)) T c S \<and> V = ri_config_class J (H(h := Some K)) T c S"
    by (rule ri_public_discharge_rep, fact dis_at, fact up[unfolded env_at], fact uu[unfolded env_at])
  from ex_at obtain S where raw_at: "ri_public_discharge_raw J (H(h := Some K)) T a L b c P S"
    and sp: "ri_config_rep J (H(h := Some K)) T c S"
    and vv: "V = ri_config_class J (H(h := Some K)) T c S" by (elim exE conjE)
  have old_sp: "ri_config_rep (J(n := Some K)) H T c S"
    by (rule ri_prom_rep_iff[THEN iffD2], fact nj, fact hf, fact norm_at, fact sp)
  have env_eq: "ri_chart_env J (H(h := Some K)) c = ri_chart_env (J(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact nj, fact hf, fact norm_at, rule ri_config_rep_chart, fact old_sp)
  have old_raw: "ri_public_discharge_raw (J(n := Some K)) H T a L b c P S"
    using raw_at unfolding ri_public_discharge_raw_def env_eq by assumption
  let ?Y = "ri_config_class (J(n := Some K)) H T c S"
  have old_dis: "ri_public_discharge (J(n := Some K)) H T a L b X ?Y"
    unfolding xx comm_at by (rule ri_public_dischargeI, fact old_fresh, fact old_decl, fact cp[unfolded comm_at], fact old_raw)
  have end_prom: "ri_promotion J H T n h K ?Y V"
    unfolding vv by (rule ri_promotionI, fact nj, fact hf, fact norm_at, fact old_sp)
  show ?thesis by (rule exI[where x="?Y"], rule conjI, fact old_dis, fact end_prom)
qed

lemma ri_prom_value_discharge_pull:
  fixes G :: "'d::fs ri_nctx"
  assumes prom_at: "ri_promotion G H T n h K X U"
    and env_at: "T = E(x := Some D)"
    and dis_at: "ri_value_discharge G (H(h := Some K)) E x D v U V"
  shows "\<exists>Y. ri_value_discharge (G(n := Some K)) H E x D v X Y \<and>
    ri_promotion G H E n h K Y V"
proof -
  from prom_at obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and norm_at: "c h = n" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have xf: "x \<notin> dom E" by (fact dis_at[unfolded ri_value_discharge_def, THEN conjunct1])
  have adm_at: "ri_value_adm E v D" by (fact dis_at[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1])
  have up: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact cp)
  have ex_at: "\<exists>S. ri_value_discharge_raw G (H(h := Some K)) E x D v c P S \<and>
    ri_config_rep G (H(h := Some K)) E c S \<and> V = ri_config_class G (H(h := Some K)) E c S"
    by (rule ri_value_discharge_rep, fact dis_at, fact up[unfolded env_at], fact uu[unfolded env_at])
  from ex_at obtain S where raw_at: "ri_value_discharge_raw G (H(h := Some K)) E x D v c P S"
    and sp: "ri_config_rep G (H(h := Some K)) E c S"
    and vv: "V = ri_config_class G (H(h := Some K)) E c S" by (elim exE conjE)
  have env_eq: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact nf, fact hf, fact norm_at, rule ri_config_rep_chart, fact cp)
  have old_raw: "ri_value_discharge_raw (G(n := Some K)) H E x D v c P S"
    using raw_at unfolding ri_value_discharge_raw_def env_eq by assumption
  have old_sp: "ri_config_rep (G(n := Some K)) H E c S"
    by (rule ri_prom_rep_iff[THEN iffD2], fact nf, fact hf, fact norm_at, fact sp)
  let ?Y = "ri_config_class (G(n := Some K)) H E c S"
  have old_dis: "ri_value_discharge (G(n := Some K)) H E x D v X ?Y"
    unfolding xx env_at by (rule ri_value_dischargeI, fact xf, fact adm_at, fact cp[unfolded env_at], fact old_raw)
  have end_prom: "ri_promotion G H E n h K ?Y V"
    unfolding vv by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact old_sp)
  show ?thesis by (rule exI[where x="?Y"], rule conjI, fact old_dis, fact end_prom)
qed

end
