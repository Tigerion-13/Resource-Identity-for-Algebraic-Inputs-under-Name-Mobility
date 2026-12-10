theory RI_Discharge_Complete
  imports RI_Discharge_Beta_Admin
    RI_Discharge_Beta_Value_Residual
    RI_Pack_Discharge_Proof
begin

text \<open>All five administrative contracts are discharged at the same
fixed dimension type. No completeness or Pack NWSS hypothesis is used.\<close>
theorem ri_rc_a_beta_nwss:
  fixes k :: ri_discipline
  shows "ri_nwss k (ri_rc_a_delay_family (ri_rc_a_beta_pair :: 'd::{fs,ab_group_add} ri_nwss_family))"
proof (rule ri_rc_a_beta_nwss_if)
  fix G :: "'d ri_nctx" and T U A V
  assume w: "ri_rc_a_value_witness G T U A" and red: "ri_red k G T U V"
  show "ri_sc G T V A" by (rule ri_rc_a_value_witness_residual[OF w red])
next
  fix G :: "'d ri_nctx" and H T X Y
  assume r: "ri_rc_a_beta_pair G H T X Y"
  show "ri_nwss_pdis_at ri_rc_a_beta_pair G H T X Y" by (rule ri_rc_a_beta_pair_pdis[OF r])
next
  fix G :: "'d ri_nctx" and H T X Y
  assume r: "ri_rc_a_beta_pair G H T X Y"
  show "ri_nwss_vdis_at ri_rc_a_beta_pair G H T X Y" by (rule ri_rc_a_beta_pair_vdis[OF r])
next
  fix G :: "'d ri_nctx" and H T X Y
  assume r: "ri_rc_a_beta_pair G H T X Y"
  show "ri_nwss_mon_at ri_rc_a_beta_pair G H T X Y" by (rule ri_rc_a_beta_pair_mon[OF r])
next
  fix G :: "'d ri_nctx" and H T X Y
  assume r: "ri_rc_a_beta_pair G H T X Y"
  show "ri_nwss_world_at ri_rc_a_beta_pair G H T X Y" by (rule ri_rc_a_beta_pair_world[OF r])
qed

theorem ri_rc_a_nbeta_contract_proved:
  fixes k :: ri_discipline
  shows "ri_rc_a_nbeta_contract k TYPE('d::{fs,ab_group_add})"
  by (rule ri_rc_a_nbeta_contract_from_candidate, rule ri_rc_a_beta_nwss)

theorem ri_rc_a_vbeta_contract_proved:
  fixes k :: ri_discipline
  shows "ri_rc_a_vbeta_contract k TYPE('d::{fs,ab_group_add})"
  by (rule ri_rc_a_vbeta_contract_from_candidate, rule ri_rc_a_beta_nwss)

lemma ri_rc_a_nbeta_root:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and df: "d \<notin> dom G" and dn: "d \<noteq> n"
    and dec: "G b = Some K"
    and graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
  shows "ri_root_nwss k G T (ri_rc_a_nbeta d b n K P) A"
proof -
  have c: "ri_rc_a_nbeta_contract k TYPE('d)" by (rule ri_rc_a_nbeta_contract_proved)
  from c nf df dn dec graph show ?thesis unfolding ri_rc_a_nbeta_contract_def by blast
qed

lemma ri_rc_a_vbeta_root:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes xf: "x \<notin> dom T" and df: "d \<notin> dom G" and adm: "ri_value_adm T v D"
    and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
  shows "ri_root_nwss k G T (ri_rc_a_vbeta d D v x P) A"
proof -
  have c: "ri_rc_a_vbeta_contract k TYPE('d)" by (rule ri_rc_a_vbeta_contract_proved)
  from c xf df adm graph show ?thesis unfolding ri_rc_a_vbeta_contract_def by blast
qed

lemma ri_rc_a_nbeta_ewbc:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and df: "d \<notin> dom G" and dn: "d \<noteq> n"
    and dec: "G b = Some K"
    and graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
  shows "ri_ewbc k G T (ri_rc_a_nbeta d b n K P) A"
  by (rule ri_root_soundness_complete, rule ri_rc_a_nbeta_root[OF nf df dn dec graph])

lemma ri_rc_a_vbeta_ewbc:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes xf: "x \<notin> dom T" and df: "d \<notin> dom G" and adm: "ri_value_adm T v D"
    and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
  shows "ri_ewbc k G T (ri_rc_a_vbeta d D v x P) A"
  by (rule ri_root_soundness_complete, rule ri_rc_a_vbeta_root[OF xf df adm graph])

theorem ri_rc_a_ewbc_pdis:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ew: "ri_ewbc k (G(n := Some K)) T P Q"
    and nf: "n \<notin> dom G" and dec: "G b = Some K"
    and gp: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
    and gq: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B"
  shows "ri_ewbc k G T A B"
proof -
  have c: "ri_rc_a_nbeta_contract k TYPE('d)" by (rule ri_rc_a_nbeta_contract_proved)
  show ?thesis by (rule ri_rc_a_ewbc_pdis_if_beta[OF c ew nf dec gp gq])
qed

theorem ri_rc_a_ewbc_vdis:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ew: "ri_ewbc k G (T(x := Some D)) P Q"
    and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and gp: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
    and gq: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) Q B"
  shows "ri_ewbc k G T A B"
proof -
  have c: "ri_rc_a_vbeta_contract k TYPE('d)" by (rule ri_rc_a_vbeta_contract_proved)
  show ?thesis by (rule ri_rc_a_ewbc_vdis_if_beta[OF c ew xf adm gp gq])
qed

theorem ri_pack_candidate_pdis:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_pdis_at (ri_pack_candidate k) G H T X Y"
proof -
  have c: "ri_rc_a_nbeta_contract k TYPE('d)" by (rule ri_rc_a_nbeta_contract_proved)
  show ?thesis by (rule ri_rc_a_pack_candidate_pdis_if_beta[OF c rel])
qed

theorem ri_pack_candidate_vdis:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_vdis_at (ri_pack_candidate k) G H T X Y"
proof -
  have c: "ri_rc_a_vbeta_contract k TYPE('d)" by (rule ri_rc_a_vbeta_contract_proved)
  show ?thesis by (rule ri_rc_a_pack_candidate_vdis_if_beta[OF c rel])
qed

end
