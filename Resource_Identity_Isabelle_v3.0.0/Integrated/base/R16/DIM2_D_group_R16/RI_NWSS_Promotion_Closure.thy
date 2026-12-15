theory RI_NWSS_Promotion_Closure
  imports RI_NWSS_Promotion_Seven_Fields
begin

section \<open>Promotion Demand Challenge\<close>

(* Source theory: RI_Promotion_Demand_Challenge (v1.1.0). Original body follows. *)

text \<open>Promotion changes the semantic subject of each row, not the
resource index or the supply. Discharge and challenge are transported on
one normalized chart with the original concrete witnesses.\<close>
lemma ri_prom_supply_forward:
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and pay_at: "ri_sem_supply_ok (G(n := Some K)) H T d v"
  shows "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h d) v"
  unfolding ri_sem_supply_ok_def
proof (intro allI impI)
  fix z u assume row_at: "ri_prom_demand n h d z = Some u"
  have old_row: "d z = Some (ri_prom_ref n h u)"
  proof (cases "d z")
    case None
    then show ?thesis using row_at unfolding ri_prom_demand_def by simp
  next
    case (Some w)
    have eq_at: "ri_prom_ref n h w = u" using row_at unfolding ri_prom_demand_def Some by simp
    have eq_move: "ri_prom_ref n h (ri_prom_ref n h w) = ri_prom_ref n h u"
      by (rule arg_cong, fact eq_at)
    have ww: "w = ri_prom_ref n h u" by (fact eq_move[unfolded ri_prom_ref_invol])
    show ?thesis unfolding Some ww by (rule refl)
  qed
  obtain D where kind_at: "ri_ref_kind (G(n := Some K)) H (ri_prom_ref n h u) = Some (RIValueKind D)"
    and adm_at: "ri_value_adm T (v z) D" using ri_sem_supply_row[OF pay_at old_row] by (elim exE conjE)
  have eq_at: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h (ri_prom_ref n h u)) = ri_ref_kind (G(n := Some K)) H (ri_prom_ref n h u)"
    by (rule ri_prom_ref_kind, fact nf, fact hf)
  have new_kind: "ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D)"
    by (rule trans, fact eq_at[unfolded ri_prom_ref_invol], fact kind_at)
  show "\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
    by (rule exI[where x=D], rule conjI, fact new_kind, fact adm_at)
qed

lemma ri_prom_supply_iff:
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
  shows "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h d) v \<longleftrightarrow> ri_sem_supply_ok (G(n := Some K)) H T d v"
proof (rule iffI)
  assume new_at: "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h d) v"
  show "ri_sem_supply_ok (G(n := Some K)) H T d v"
    unfolding ri_sem_supply_ok_def
  proof (intro allI impI)
    fix z u assume row_at: "d z = Some u"
    have new_row: "ri_prom_demand n h d z = Some (ri_prom_ref n h u)" unfolding ri_prom_demand_def row_at by simp
    obtain D where kind_at: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h u) = Some (RIValueKind D)"
      and adm_at: "ri_value_adm T (v z) D" using ri_sem_supply_row[OF new_at new_row] by (elim exE conjE)
    have eq_at: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h u) = ri_ref_kind (G(n := Some K)) H u"
      by (rule ri_prom_ref_kind, fact nf, fact hf)
    show "\<exists>D. ri_ref_kind (G(n := Some K)) H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      by (rule exI[where x=D], rule conjI, fact kind_at[unfolded eq_at], fact adm_at)
  qed
next
  assume old_at: "ri_sem_supply_ok (G(n := Some K)) H T d v"
  show "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h d) v"
    by (rule ri_prom_supply_forward, fact nf, fact hf, fact old_at)
qed

lemma ri_prom_demand_discharge_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prom_at: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U"
    and dis_at: "ri_sem_discharge (G(n := Some K)) H T d v X Y"
  shows "\<exists>V. ri_sem_discharge G (H(h := Some K)) T (ri_prom_demand n h d) v U V \<and>
    ri_promotion G H T n h K Y V"
proof -
  from prom_at obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and norm_at: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H (ri_sem_demand_target (G(n := Some K)) H T d) c P"
    and xx: "X = ri_config_class (G(n := Some K)) H (ri_sem_demand_target (G(n := Some K)) H T d) c P"
    and uu: "U = ri_config_class G (H(h := Some K)) (ri_sem_demand_target (G(n := Some K)) H T d) c P"
    unfolding ri_promotion_def by (elim conjE exE)
  from dis_at obtain j Q where old_world: "ri_world_wf (G(n := Some K)) H T"
    and old_pay: "ri_sem_supply_ok (G(n := Some K)) H T d v"
    and old_rep: "ri_dres_rep (G(n := Some K)) H T d j Q"
    unfolding ri_sem_discharge_def by (elim exE conjE)
  have old_ok: "ri_sem_demand_ok (G(n := Some K)) H T d" by (rule ri_dres_rep_parts(1), fact old_rep)
  have rp: "ri_dres_rep (G(n := Some K)) H T d c P" unfolding ri_dres_rep_def by (rule conjI, fact old_ok, fact cp)
  have ex_at: "\<exists>S. ri_sem_discharge_raw (G(n := Some K)) H T d v c P S \<and> Y = ri_config_class (G(n := Some K)) H T c S"
    by (rule ri_sem_discharge_rep, fact dis_at, fact rp, fact xx)
  from ex_at obtain S where raw_at: "ri_sem_discharge_raw (G(n := Some K)) H T d v c P S"
    and yy: "Y = ri_config_class (G(n := Some K)) H T c S" by (elim exE conjE)
  have sp: "ri_config_rep (G(n := Some K)) H T c S"
    by (rule ri_sem_discharge_raw_endpoint, fact old_world, fact rp, fact raw_at)
  have new_sp: "ri_config_rep G (H(h := Some K)) T c S"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact sp)
  have new_world: "ri_world_wf G (H(h := Some K)) T" by (rule ri_config_rep_world, fact new_sp)
  have new_pay: "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h d) v"
    by (rule ri_prom_supply_forward, fact nf, fact hf, fact old_pay)
  have new_rp: "ri_dres_rep G (H(h := Some K)) T (ri_prom_demand n h d) c P"
    by (rule ri_prom_dres_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact rp)
  have env_eq: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact nf, fact hf, fact norm_at, rule ri_config_rep_chart, fact cp)
  have tgt_eq: "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d) = ri_sem_demand_target (G(n := Some K)) H T d"
    by (rule ri_prom_demand_target, fact nf, fact hf)
  have new_raw: "ri_sem_discharge_raw G (H(h := Some K)) T (ri_prom_demand n h d) v c P S"
    unfolding ri_sem_discharge_raw_def env_eq tgt_eq ri_prom_demand_dom by (fact raw_at[unfolded ri_sem_discharge_raw_def])
  let ?V = "ri_config_class G (H(h := Some K)) T c S"
  have new_dis: "ri_sem_discharge G (H(h := Some K)) T (ri_prom_demand n h d) v U ?V"
  proof -
    have dis_mid: "ri_sem_discharge G (H(h := Some K)) T (ri_prom_demand n h d) v
      (ri_config_class G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d)) c P) ?V"
      by (rule ri_sem_dischargeI, fact new_world, fact new_pay, fact new_rp, fact new_raw)
    show ?thesis unfolding uu by (fact dis_mid[unfolded tgt_eq])
  qed
  have end_prom: "ri_promotion G H T n h K Y ?V" unfolding yy
    by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact sp)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_dis, fact end_prom)
qed

lemma ri_prom_demand_challenge_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prom_at: "ri_promotion G H T n h K X U"
    and ch_at: "ri_demand_challenge (G(n := Some K)) H T d v X Y"
  shows "\<exists>V. ri_demand_challenge G (H(h := Some K)) T (ri_prom_demand n h d) v U V \<and>
    ri_promotion G H T n h K Y V"
proof -
  from prom_at obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and norm_at: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P" unfolding ri_promotion_def by (elim conjE exE)
  from ch_at obtain zs where old_ok: "ri_sem_demand_ok (G(n := Some K)) H T d"
    and old_pay: "ri_sem_supply_ok (G(n := Some K)) H T d v" and enum_at: "distinct zs" "set zs = dom d"
    unfolding ri_demand_challenge_def by (elim exE conjE)
  let ?Q = "RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P"
  have yy: "Y = ri_config_class (G(n := Some K)) H T c ?Q"
    by (rule ri_demand_challenge_rep, fact ch_at, fact cp, fact xx, fact enum_at(1), fact enum_at(2))
  have cq: "ri_config_rep (G(n := Some K)) H T c ?Q"
    by (rule ri_demand_challenge_rep_wf, fact cp, fact old_ok, fact old_pay, fact enum_at(2))
  have new_cp: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact cp)
  have new_ok: "ri_sem_demand_ok G (H(h := Some K)) T (ri_prom_demand n h d)"
    by (rule ri_prom_demand_ok_iff[THEN iffD2], fact nf, fact hf, fact old_ok)
  have new_pay: "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h d) v"
    by (rule ri_prom_supply_forward, fact nf, fact hf, fact old_pay)
  have new_enum: "set zs = dom (ri_prom_demand n h d)" unfolding ri_prom_demand_dom by (fact enum_at(2))
  have real_eq: "ri_realize_demand c (ri_prom_demand n h d) = ri_realize_demand c d"
    by (rule ri_prom_demand_realize, fact norm_at)
  let ?V = "ri_config_class G (H(h := Some K)) T c ?Q"
  have new_ch: "ri_demand_challenge G (H(h := Some K)) T (ri_prom_demand n h d) v U ?V"
  proof -
    have ch_mid: "ri_demand_challenge G (H(h := Some K)) T (ri_prom_demand n h d) v
      (ri_config_class G (H(h := Some K)) T c P)
      (ri_config_class G (H(h := Some K)) T c (RIPPar (ri_demand_providers (ri_realize_demand c (ri_prom_demand n h d)) v zs) P))"
      by (rule ri_demand_challengeI, fact new_cp, fact new_ok, fact new_pay, fact enum_at(1), fact new_enum)
    show ?thesis unfolding uu by (fact ch_mid[unfolded real_eq])
  qed
  have end_prom: "ri_promotion G H T n h K Y ?V" unfolding yy
    by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_ch, fact end_prom)
qed


section \<open>NWSS Promotion VIn\<close>

(* Source theory: RI_NWSS_Promotion_VIn (v1.1.0). Original body follows. *)

lemma ri_nwss_prom_vin_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_vin_at k (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_vin_at_def, intro allI impI)
  fix d A v
  assume edge_at: "ri_sem_demand_class_step k G (H(h := Some K)) T U d A"
    and pay_at: "ri_sem_supply_ok G (H(h := Some K)) T d v"
  let ?e = "ri_prom_demand n h d"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have dem_new: "ri_sem_demand_ok G (H(h := Some K)) T d"
    by (fact edge_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have ok_iff: "ri_sem_demand_ok G (H(h := Some K)) T (ri_prom_demand n h ?e) \<longleftrightarrow>
      ri_sem_demand_ok (G(n := Some K)) H T ?e"
    by (rule ri_prom_demand_ok_iff, fact nf, fact hf)
  have dem_old: "ri_sem_demand_ok (G(n := Some K)) H T ?e"
    by (rule ok_iff[unfolded ri_prom_demand_invol, THEN iffD1], fact dem_new)
  have pay_iff: "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h ?e) v \<longleftrightarrow>
      ri_sem_supply_ok (G(n := Some K)) H T ?e v"
    by (rule ri_prom_supply_iff, fact nf, fact hf)
  have pay_old: "ri_sem_supply_ok (G(n := Some K)) H T ?e v"
    by (rule pay_iff[unfolded ri_prom_demand_invol, THEN iffD1], fact pay_at)
  have tgt_eq: "ri_sem_demand_target G (H(h := Some K)) T d = ri_sem_demand_target (G(n := Some K)) H T ?e"
  proof -
    have eq_at: "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h ?e) = ri_sem_demand_target (G(n := Some K)) H T ?e"
      by (rule ri_prom_demand_target, fact nf, fact hf)
    show ?thesis by (fact eq_at[unfolded ri_prom_demand_invol])
  qed
  have nb_at: "ri_nb_class_step k G (H(h := Some K)) T U (RISNDemand d) A"
    by (rule ri_nb_class_demand_agrees[THEN iffD2], fact edge_at)
  have ac: "A \<in> ri_config_carrier G (H(h := Some K)) (ri_sem_demand_target (G(n := Some K)) H T ?e)"
    by (fact ri_nb_class_carriers(2)[OF nb_at, unfolded ri_nb_target.simps tgt_eq])
  obtain A0 where pa: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T ?e) n h K A0 A"
    using ri_promotion_surjective[OF nf hf ac] by (elim exE)
  have step_iff: "ri_sem_demand_class_step k (G(n := Some K)) H T X ?e A0 \<longleftrightarrow>
      ri_sem_demand_class_step k G (H(h := Some K)) T U (ri_prom_demand n h ?e) A"
    by (rule ri_prom_fixed_demand_step_iff, fact px, fact pa, fact dem_old)
  have old_step: "ri_sem_demand_class_step k (G(n := Some K)) H T X ?e A0"
    by (rule step_iff[unfolded ri_prom_demand_invol, THEN iffD2], fact edge_at)
  have obs_at: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have vin_at: "ri_nwss_vin_at k R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_obligations_parts(3), fact obs_at)
  have ex_at: "\<exists>B C Z. ri_sem_discharge (G(n := Some K)) H T ?e v A0 B \<and>
      ri_demand_challenge (G(n := Some K)) H T ?e v Y C \<and>
      ri_sem_tau_star k (G(n := Some K)) H T C Z \<and> R (G(n := Some K)) H T B Z"
    using vin_at old_step pay_old unfolding ri_nwss_vin_at_def by blast
  from ex_at obtain B0 C0 Z0 where dis_at: "ri_sem_discharge (G(n := Some K)) H T ?e v A0 B0"
    and ch_at: "ri_demand_challenge (G(n := Some K)) H T ?e v Y C0"
    and path_at: "ri_sem_tau_star k (G(n := Some K)) H T C0 Z0"
    and rel_end: "R (G(n := Some K)) H T B0 Z0" by (elim exE conjE)
  have dis_ex: "\<exists>B. ri_sem_discharge G (H(h := Some K)) T (ri_prom_demand n h ?e) v A B \<and>
      ri_promotion G H T n h K B0 B"
    by (rule ri_prom_demand_discharge_forward, fact pa, fact dis_at)
  from dis_ex obtain B where new_dis: "ri_sem_discharge G (H(h := Some K)) T d v A B"
    and pb: "ri_promotion G H T n h K B0 B" unfolding ri_prom_demand_invol by (elim exE conjE)
  have ch_ex: "\<exists>C. ri_demand_challenge G (H(h := Some K)) T (ri_prom_demand n h ?e) v V C \<and>
      ri_promotion G H T n h K C0 C"
    by (rule ri_prom_demand_challenge_forward, fact py, fact ch_at)
  from ch_ex obtain C where new_ch: "ri_demand_challenge G (H(h := Some K)) T d v V C"
    and pc: "ri_promotion G H T n h K C0 C" unfolding ri_prom_demand_invol by (elim exE conjE)
  have zc: "Z0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
  obtain Z where pz: "ri_promotion G H T n h K Z0 Z" using ri_promotion_total[OF nf hf zc] by (elim exE)
  have new_path: "ri_sem_tau_star k G (H(h := Some K)) T C Z"
    by (rule ri_prom_tau_star_iff[THEN iffD1], fact pc, fact pz, fact path_at)
  show "\<exists>B C Z. ri_sem_discharge G (H(h := Some K)) T d v A B \<and>
      ri_demand_challenge G (H(h := Some K)) T d v V C \<and>
      ri_sem_tau_star k G (H(h := Some K)) T C Z \<and> ri_nwss_prom_image R G (H(h := Some K)) T B Z"
    by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=Z], rule conjI, fact new_dis,
        rule conjI, fact new_ch, rule conjI, fact new_path, rule ri_nwss_prom_imageI, fact rel_end, fact pb, fact pz)
qed

lemma ri_nwss_prom_image_vin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_prom_image R G J T U V"
  shows "ri_nwss_vin_at k (ri_nwss_prom_image R) G J T U V"
proof (cases "R G J T U V")
  case True
  have obs_at: "ri_nwss_obligations k R G J T U V" by (rule ri_nwss_parts(4), fact family_at, fact True)
  show ?thesis by (rule ri_nwss_vin_mono, rule ri_nwss_prom_image_includes, assumption,
      rule ri_nwss_obligations_parts(3), fact obs_at)
next
  case False
  have ex_at: "\<exists>H n h K X Y. J = H(h := Some K) \<and> R (G(n := Some K)) H T X Y \<and>
      ri_promotion G H T n h K X U \<and> ri_promotion G H T n h K Y V"
    using pair_at False unfolding ri_nwss_prom_image_def by blast
  from ex_at obtain H n h K X Y where jeq: "J = H(h := Some K)" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V" by (elim exE conjE)
  show ?thesis unfolding jeq by (rule ri_nwss_prom_vin_field, fact family_at, fact rel_at, fact px, fact py)
qed


section \<open>Promotion Name Challenge\<close>

(* Source theory: RI_Promotion_Name_Challenge (v1.1.0). Original body follows. *)

text \<open>Known supplies include handles. The same concrete noninjective
substitution is used on a normalized representative of the residual.\<close>
lemma ri_prom_known_receive_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prom_at: "ri_name_res_promote G H T n h K L C D"
    and recv_at: "ri_known_receive_res (G(n := Some K)) H T L w C Y"
  shows "\<exists>Z. ri_known_receive_res G (H(h := Some K)) T L (ri_prom_ref n h w) D Z \<and>
    ri_promotion G H T n h K Y Z"
proof -
  from prom_at obtain a X U where af: "a \<notin> dom (G(n := Some K))"
    and pu: "ri_promotion (G(a := Some L)) H T n h K X U"
    and cc: "C = ri_name_res_class (G(n := Some K)) H T L a X"
    and dd: "D = ri_name_res_class G (H(h := Some K)) T L a U"
    unfolding ri_name_res_promote_def by (elim exE conjE)
  have af_small: "a \<notin> dom G" by (rule ri_name_res_promote_common_fresh(2), fact af)
  have an: "a \<noteq> n" by (rule ri_name_res_promote_common_fresh(3), fact af)
  have comm_at: "(G(a := Some L))(n := Some K) = (G(n := Some K))(a := Some L)"
    by (rule ri_prom_distinct_updates, fact an)
  have xc: "X \<in> ri_config_carrier ((G(n := Some K))(a := Some L)) H T"
    by (rule ri_name_res_promote_body_carriers(1), fact af, fact pu)
  have uc: "U \<in> ri_config_carrier (G(a := Some L)) (H(h := Some K)) T"
    by (rule ri_name_res_promote_body_carriers(2), fact af, fact pu)
  have ox: "ri_name_res_open (G(n := Some K)) H T L C a X" unfolding cc ri_name_res_open_rep
    by (rule ri_name_res_alpha_refl, fact af, fact xc)
  have ou: "ri_name_res_open G (H(h := Some K)) T L D a U" unfolding dd ri_name_res_open_rep
    by (rule ri_name_res_alpha_refl, fact af_small, fact uc)
  have recv_body: "ri_known_receive (G(n := Some K)) H T a L w X Y"
    by (rule ri_known_receive_res_open, fact recv_at, fact ox)
  from pu obtain c P where nf_big: "n \<notin> dom (G(a := Some L))" and hf: "h \<notin> dom H"
    and norm_at: "c h = n" and cp_big: "ri_config_rep ((G(a := Some L))(n := Some K)) H T c P"
    and xx: "X = ri_config_class ((G(a := Some L))(n := Some K)) H T c P"
    and uu: "U = ri_config_class (G(a := Some L)) (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have nf: "n \<notin> dom G" using nf_big unfolding ri_scope_dom_update by simp
  have cp: "ri_config_rep ((G(n := Some K))(a := Some L)) H T c P" by (fact cp_big[unfolded comm_at])
  have up: "ri_config_rep (G(a := Some L)) (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf_big, fact hf, fact norm_at, fact cp_big)
  have ex_at: "\<exists>S. ri_known_receive_raw (G(n := Some K)) H T a L w c P S \<and>
      ri_config_rep (G(n := Some K)) H T c S \<and> Y = ri_config_class (G(n := Some K)) H T c S"
    by (rule ri_known_receive_rep, fact recv_body, fact cp, fact xx[unfolded comm_at])
  from ex_at obtain S where raw_at: "ri_known_receive_raw (G(n := Some K)) H T a L w c P S"
    and sp: "ri_config_rep (G(n := Some K)) H T c S" and yy: "Y = ri_config_class (G(n := Some K)) H T c S"
    by (elim exE conjE)
  have env_eq: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact nf, fact hf, fact norm_at, rule ri_config_rep_chart, fact sp)
  have real_eq: "ri_realize_ref c (ri_prom_ref n h w) = ri_realize_ref c w"
    by (rule ri_prom_ref_realize, fact norm_at)
  have new_raw: "ri_known_receive_raw G (H(h := Some K)) T a L (ri_prom_ref n h w) c P S"
    unfolding ri_known_receive_raw_def env_eq real_eq by (fact raw_at[unfolded ri_known_receive_raw_def])
  have old_kind: "ri_ref_kind (G(n := Some K)) H w = Some L"
    by (fact recv_body[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct1])
  have new_kind: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h w) = Some L"
    by (rule trans, rule ri_prom_ref_kind, fact nf, fact hf, fact old_kind)
  let ?Z = "ri_config_class G (H(h := Some K)) T c S"
  have new_body: "ri_known_receive G (H(h := Some K)) T a L (ri_prom_ref n h w) U ?Z"
    unfolding uu by (rule ri_known_receiveI, fact af_small, fact new_kind, fact up, fact new_raw)
  have dc: "D \<in> ri_name_res_carrier G (H(h := Some K)) T L" by (rule ri_name_res_promote_carriers(2), fact prom_at)
  have new_recv: "ri_known_receive_res G (H(h := Some K)) T L (ri_prom_ref n h w) D ?Z"
    unfolding ri_known_receive_res_def by (rule conjI, fact dc, rule exI[where x=a], rule exI[where x=U], rule conjI, fact ou, fact new_body)
  have end_prom: "ri_promotion G H T n h K Y ?Z" unfolding yy
    by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact sp)
  show ?thesis by (rule exI[where x="?Z"], rule conjI, fact new_recv, fact end_prom)
qed

lemma ri_prom_known_challenge_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prom_at: "ri_promotion G H T n h K X U"
    and ch_at: "ri_known_challenge (G(n := Some K)) H T u w L X Y"
  shows "\<exists>V. ri_known_challenge G (H(h := Some K)) T (ri_prom_ref n h u) (ri_prom_ref n h w) L U V \<and>
    ri_promotion G H T n h K Y V"
proof -
  from prom_at obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and norm_at: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P" unfolding ri_promotion_def by (elim conjE exE)
  have old_chan: "ri_ref_kind (G(n := Some K)) H u = Some RINameKind" by (fact ch_at[unfolded ri_known_challenge_def, THEN conjunct1])
  have old_kind: "ri_ref_kind (G(n := Some K)) H w = Some L" by (fact ch_at[unfolded ri_known_challenge_def, THEN conjunct2, THEN conjunct1])
  have new_chan: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h u) = Some RINameKind"
    by (rule trans, rule ri_prom_ref_kind, fact nf, fact hf, fact old_chan)
  have new_kind: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h w) = Some L"
    by (rule trans, rule ri_prom_ref_kind, fact nf, fact hf, fact old_kind)
  let ?Q = "RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) P"
  have yy: "Y = ri_config_class (G(n := Some K)) H T c ?Q" by (rule ri_known_challenge_rep, fact ch_at, fact cp, fact xx)
  have cq: "ri_config_rep (G(n := Some K)) H T c ?Q"
    by (rule ri_known_challenge_rep_wf, fact cp, fact old_chan, fact old_kind)
  have up: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact cp)
  have real_u: "ri_realize_ref c (ri_prom_ref n h u) = ri_realize_ref c u" by (rule ri_prom_ref_realize, fact norm_at)
  have real_w: "ri_realize_ref c (ri_prom_ref n h w) = ri_realize_ref c w" by (rule ri_prom_ref_realize, fact norm_at)
  let ?V = "ri_config_class G (H(h := Some K)) T c ?Q"
  have new_ch: "ri_known_challenge G (H(h := Some K)) T (ri_prom_ref n h u) (ri_prom_ref n h w) L U ?V"
  proof -
    have ch_mid: "ri_known_challenge G (H(h := Some K)) T (ri_prom_ref n h u) (ri_prom_ref n h w) L
      (ri_config_class G (H(h := Some K)) T c P)
      (ri_config_class G (H(h := Some K)) T c
        (RIPPar (RIPNOut (ri_realize_ref c (ri_prom_ref n h u))
          (ri_realize_ref c (ri_prom_ref n h w))) P))"
      by (rule ri_known_challengeI, fact up, fact new_chan, fact new_kind)
    show ?thesis unfolding uu by (fact ch_mid[unfolded real_u real_w])
  qed
  have end_prom: "ri_promotion G H T n h K Y ?V" unfolding yy
    by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_ch, fact end_prom)
qed

lemma ri_prom_fresh_receive_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prom_at: "ri_name_res_promote G H T n h K L C D"
    and recv_at: "ri_fresh_receive (G(n := Some K)) H T L C Y"
  shows "\<exists>Z. ri_fresh_receive G (H(h := Some K)) T L D Z \<and> ri_promotion G H T n h K Y Z"
proof -
  from prom_at obtain a X U where af: "a \<notin> dom (G(n := Some K))"
    and pu: "ri_promotion (G(a := Some L)) H T n h K X U"
    and cc: "C = ri_name_res_class (G(n := Some K)) H T L a X"
    and dd: "D = ri_name_res_class G (H(h := Some K)) T L a U"
    unfolding ri_name_res_promote_def by (elim exE conjE)
  have af_small: "a \<notin> dom G" by (rule ri_name_res_promote_common_fresh(2), fact af)
  have an: "a \<noteq> n" by (rule ri_name_res_promote_common_fresh(3), fact af)
  have comm_at: "(G(a := Some L))(n := Some K) = (G(n := Some K))(a := Some L)"
    by (rule ri_prom_distinct_updates, fact an)
  have xc: "X \<in> ri_config_carrier ((G(n := Some K))(a := Some L)) H T"
    by (rule ri_name_res_promote_body_carriers(1), fact af, fact pu)
  have uc: "U \<in> ri_config_carrier (G(a := Some L)) (H(h := Some K)) T"
    by (rule ri_name_res_promote_body_carriers(2), fact af, fact pu)
  have ox: "ri_name_res_open (G(n := Some K)) H T L C a X" unfolding cc ri_name_res_open_rep
    by (rule ri_name_res_alpha_refl, fact af, fact xc)
  have ou: "ri_name_res_open G (H(h := Some K)) T L D a U" unfolding dd ri_name_res_open_rep
    by (rule ri_name_res_alpha_refl, fact af_small, fact uc)
  have close_at: "ri_name_close_at (G(n := Some K)) H T a L X Y" by (rule ri_fresh_receive_open, fact recv_at, fact ox)
  from pu obtain c P where nf_big: "n \<notin> dom (G(a := Some L))" and hf: "h \<notin> dom H"
    and norm_at: "c h = n" and cp_big: "ri_config_rep ((G(a := Some L))(n := Some K)) H T c P"
    and xx: "X = ri_config_class ((G(a := Some L))(n := Some K)) H T c P"
    and uu: "U = ri_config_class (G(a := Some L)) (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have nf: "n \<notin> dom G" using nf_big unfolding ri_scope_dom_update by simp
  have cp: "ri_config_rep ((G(n := Some K))(a := Some L)) H T c P" by (fact cp_big[unfolded comm_at])
  have up: "ri_config_rep (G(a := Some L)) (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf_big, fact hf, fact norm_at, fact cp_big)
  have yy: "Y = ri_config_class (G(n := Some K)) H T c (RIPNew a L P)"
    by (rule ri_name_close_at_rep, fact close_at, fact cp, fact xx[unfolded comm_at])
  have closed_rep: "ri_config_rep (G(n := Some K)) H T c (RIPNew a L P)"
    by (rule ri_name_close_rep_wf, fact af, fact cp)
  let ?Z = "ri_config_class G (H(h := Some K)) T c (RIPNew a L P)"
  have new_close: "ri_name_close_at G (H(h := Some K)) T a L U ?Z" unfolding uu
    by (rule ri_name_close_atI, fact af_small, fact up)
  have dc: "D \<in> ri_name_res_carrier G (H(h := Some K)) T L" by (rule ri_name_res_promote_carriers(2), fact prom_at)
  have new_recv: "ri_fresh_receive G (H(h := Some K)) T L D ?Z"
    unfolding ri_fresh_receive_def by (rule conjI, fact dc, rule exI[where x=a], rule exI[where x=U], rule conjI, fact ou, fact new_close)
  have end_prom: "ri_promotion G H T n h K Y ?Z" unfolding yy
    by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact closed_rep)
  show ?thesis by (rule exI[where x="?Z"], rule conjI, fact new_recv, fact end_prom)
qed


section \<open>Promotion Fresh Challenge\<close>

(* Source theory: RI_Promotion_Fresh_Challenge (v1.1.0). Original body follows. *)

lemma ri_fresh_challenge_concrete_wf:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and chan_at: "ri_ref_kind G H u = Some RINameKind"
    and fresh_at: "d \<notin> dom (ri_chart_env G H c)"
  shows "ri_config_rep G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) P))"
proof -
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have df: "d \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact chart_at, fact fresh_at)
  have ext_at: "ri_ctx_extends G (G(d := Some K))" by (rule ri_ctx_fresh_extend, fact df)
  have fg: "finite (dom (G(d := Some K)))"
    by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have chart_big: "ri_chart_ok (G(d := Some K)) H c" by (rule ri_chart_public_single, fact chart_at, fact fresh_at)
  have cp_big: "ri_config_rep (G(d := Some K)) H T c P"
    by (rule ri_config_public_rep, fact cp, fact ext_at, fact fg, fact chart_big)
  have chan_big: "ri_ref_kind (G(d := Some K)) H u = Some RINameKind"
    by (rule ri_ref_kind_public_fresh_update, fact df, fact chan_at)
  have val_big: "ri_ref_kind (G(d := Some K)) H (RIPublic d) = Some K" by simp
  have body_at: "ri_config_rep (G(d := Some K)) H T c (RIPPar (RIPNOut (ri_realize_ref c u) d) P)"
    by (rule ri_known_challenge_rep_wf[where v="RIPublic d", unfolded ri_realize_ref.simps], fact cp_big, fact chan_big, fact val_big)
  show ?thesis by (rule ri_name_close_rep_wf, fact df, fact body_at)
qed

text \<open>Two public-fresh indices define the same closed challenger.
Choose a single chart avoiding both names, then use a finite swap fixing
all declarations of its concrete base environment.\<close>
lemma ri_fresh_challenge_index_equal:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes xc: "X \<in> ri_config_carrier G H T"
    and ch_d: "ri_fresh_challenge G H T u d K X Y"
    and ch_e: "ri_fresh_challenge G H T u e K X Z"
  shows "Y = Z"
proof -
  have df: "d \<notin> dom G" by (fact ch_d[unfolded ri_fresh_challenge_def, THEN conjunct1])
  have ef: "e \<notin> dom G" by (fact ch_e[unfolded ri_fresh_challenge_def, THEN conjunct1])
  have chan_at: "ri_ref_kind G H u = Some RINameKind" by (fact ch_d[unfolded ri_fresh_challenge_def, THEN conjunct2, THEN conjunct1])
  have world_at: "ri_world_wf G H T" by (rule ri_config_carrier_world, fact xc)
  have fg: "finite (dom G)" by (rule ri_world_finite_parts(1), fact world_at)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), fact world_at)
  have ff: "finite (dom G \<union> {d,e})" using fg by simp
  have ex_at: "\<exists>c::ri_chart. inj_on c (dom H) \<and> c ` dom H \<inter> (dom G \<union> {d,e}) = {}"
    by (rule ri_finite_fresh_chart_names, fact fh, fact ff)
  from ex_at obtain c where inj_at: "inj_on c (dom H)" and dis_at: "c ` dom H \<inter> (dom G \<union> {d,e}) = {}" by (elim exE conjE)
  have chart_at: "ri_chart_ok G H c" unfolding ri_chart_ok_def using inj_at dis_at by blast
  have dc: "d \<notin> dom (ri_chart_env G H c)" using df dis_at unfolding ri_chart_env_dom by blast
  have ec: "e \<notin> dom (ri_chart_env G H c)" using ef dis_at unfolding ri_chart_env_dom by blast
  have rep_ex: "\<exists>P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P"
    by (rule ri_nwss_config_at_chart, fact xc, fact chart_at)
  from rep_ex obtain P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P" by (elim exE conjE)
  let ?a = "ri_realize_ref c u"
  let ?D = "RIPNew d K (RIPPar (RIPNOut ?a d) P)"
  let ?E = "RIPNew e K (RIPPar (RIPNOut ?a e) P)"
  let ?p = "(atom d \<rightleftharpoons> atom e)"
  have yy: "Y = ri_config_class G H T c ?D" by (rule ri_fresh_challenge_rep, fact ch_d, fact cp, fact xx, fact dc)
  have zz: "Z = ri_config_class G H T c ?E" by (rule ri_fresh_challenge_rep, fact ch_e, fact cp, fact xx, fact ec)
  have dp: "ri_config_rep G H T c ?D" by (rule ri_fresh_challenge_concrete_wf, fact cp, fact chan_at, fact dc)
  have um: "u \<in> ri_refs G H" unfolding ri_refs_declared using chan_at by simp
  have am: "?a \<in> dom (ri_chart_env G H c)" unfolding ri_chart_ref_image[symmetric] by (rule imageI, fact um)
  have da: "atom d \<noteq> atom ?a" using dc am by auto
  have ea: "atom e \<noteq> atom ?a" using ec am by auto
  have pa: "?p \<bullet> ?a = ?a" by (rule ri_swap_fix_atom, fact da, fact ea)
  have pd: "?p \<bullet> d = e" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have pp: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact cp, fact dc, fact ec)
  have fix_at: "?p \<bullet> ?D = ?D" by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact dp, fact dc, fact ec)
  have move_at: "?p \<bullet> ?D = ?E" unfolding ri_proc.perm_simps permute_pure pa pd pp by (rule refl)
  have eq_at: "?D = ?E" by (rule trans, fact fix_at[symmetric], fact move_at)
  show ?thesis unfolding yy zz eq_at by (rule refl)
qed

lemma ri_prom_fresh_challenge_forward_at:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prom_at: "ri_promotion G H T n h K X U"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and norm_at: "c h = n"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and fresh_at: "e \<notin> dom (ri_chart_env (G(n := Some K)) H c)"
    and ch_at: "ri_fresh_challenge (G(n := Some K)) H T u e L X Y"
  shows "\<exists>V. ri_fresh_challenge G (H(h := Some K)) T (ri_prom_ref n h u) e L U V \<and>
    ri_promotion G H T n h K Y V"
proof -
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact prom_at)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact prom_at)
  have uu: "U = ri_config_class G (H(h := Some K)) T c P"
    by (rule ri_promotion_rep, fact prom_at, fact cp, fact norm_at, fact xx)
  have up: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact cp)
  have chan_old: "ri_ref_kind (G(n := Some K)) H u = Some RINameKind"
    by (fact ch_at[unfolded ri_fresh_challenge_def, THEN conjunct2, THEN conjunct1])
  have chan_new: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h u) = Some RINameKind"
    by (rule trans, rule ri_prom_ref_kind, fact nf, fact hf, fact chan_old)
  have env_eq: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact nf, fact hf, fact norm_at, rule ri_config_rep_chart, fact cp)
  have fresh_new: "e \<notin> dom (ri_chart_env G (H(h := Some K)) c)" unfolding env_eq by (fact fresh_at)
  have real_eq: "ri_realize_ref c (ri_prom_ref n h u) = ri_realize_ref c u" by (rule ri_prom_ref_realize, fact norm_at)
  let ?Q = "RIPNew e L (RIPPar (RIPNOut (ri_realize_ref c u) e) P)"
  have yy: "Y = ri_config_class (G(n := Some K)) H T c ?Q"
    by (rule ri_fresh_challenge_rep, fact ch_at, fact cp, fact xx, fact fresh_at)
  have cq: "ri_config_rep (G(n := Some K)) H T c ?Q"
    by (rule ri_fresh_challenge_concrete_wf, fact cp, fact chan_old, fact fresh_at)
  let ?V = "ri_config_class G (H(h := Some K)) T c ?Q"
  have new_ch: "ri_fresh_challenge G (H(h := Some K)) T (ri_prom_ref n h u) e L U ?V"
  proof -
    have ch_mid: "ri_fresh_challenge G (H(h := Some K)) T (ri_prom_ref n h u) e L
      (ri_config_class G (H(h := Some K)) T c P)
      (ri_config_class G (H(h := Some K)) T c
        (RIPNew e L (RIPPar (RIPNOut (ri_realize_ref c (ri_prom_ref n h u)) e) P)))"
      by (rule ri_fresh_challengeI, fact up, fact chan_new, fact fresh_new)
    show ?thesis unfolding uu by (fact ch_mid[unfolded real_eq])
  qed
  have end_prom: "ri_promotion G H T n h K Y ?V" unfolding yy
    by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_ch, fact end_prom)
qed


section \<open>NWSS Promotion NIn\<close>

(* Source theory: RI_NWSS_Promotion_NIn (v1.1.0). Original body follows. *)

lemma ri_nwss_prom_nin_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_nin_at k (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_nin_at_def, intro allI impI)
  fix u L D assume edge_at: "ri_nin_res_step k G (H(h := Some K)) T U u L D"
  let ?s = "ri_prom_ref n h u"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have dc: "D \<in> ri_name_res_carrier G (H(h := Some K)) T L" by (rule ri_nin_res_step_target, fact edge_at)
  obtain C where pc: "ri_name_res_promote G H T n h K L C D"
    using ri_name_res_promote_surjective[OF nf hf dc] by (elim exE)
  have um: "u \<in> ri_refs G (H(h := Some K))" by (fact edge_at[unfolded ri_nin_res_step_def, THEN conjunct1])
  have ref_eq: "(ri_prom_ref n h ?s \<in> ri_refs G (H(h := Some K))) = (?s \<in> ri_refs (G(n := Some K)) H)"
    by (rule ri_prom_ref_mem, fact nf, fact hf)
  have sm: "?s \<in> ri_refs (G(n := Some K)) H" by (rule ref_eq[unfolded ri_prom_ref_invol, THEN iffD1], fact um)
  have step_iff: "ri_nin_res_step k (G(n := Some K)) H T X ?s L C \<longleftrightarrow>
      ri_nin_res_step k G (H(h := Some K)) T U (ri_prom_ref n h ?s) L D"
    by (rule ri_prom_nin_res_step_iff, fact px, fact pc, fact sm)
  have old_step: "ri_nin_res_step k (G(n := Some K)) H T X ?s L C"
    by (rule step_iff[unfolded ri_prom_ref_invol, THEN iffD2], fact edge_at)
  have obs_at: "ri_nwss_obligations k R (G(n := Some K)) H T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have nin_at: "ri_nwss_nin_at k R (G(n := Some K)) H T X Y" by (rule ri_nwss_obligations_parts(2), fact obs_at)
  have matches_at: "(\<forall>w. ri_ref_kind (G(n := Some K)) H w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res (G(n := Some K)) H T L w C A \<and>
        ri_known_challenge (G(n := Some K)) H T ?s w L Y B \<and> ri_sem_tau_star k (G(n := Some K)) H T B Z \<and> R (G(n := Some K)) H T A Z)) \<and>
      (\<forall>d. d \<notin> dom (G(n := Some K)) \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive (G(n := Some K)) H T L C A \<and>
        ri_fresh_challenge (G(n := Some K)) H T ?s d L Y B \<and> ri_sem_tau_star k (G(n := Some K)) H T B Z \<and> R (G(n := Some K)) H T A Z))"
    using nin_at old_step unfolding ri_nwss_nin_at_def by blast
  show "(\<forall>w. ri_ref_kind G (H(h := Some K)) w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G (H(h := Some K)) T L w D A \<and>
        ri_known_challenge G (H(h := Some K)) T u w L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        ri_nwss_prom_image R G (H(h := Some K)) T A Z)) \<and>
      (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G (H(h := Some K)) T L D A \<and>
        ri_fresh_challenge G (H(h := Some K)) T u d L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        ri_nwss_prom_image R G (H(h := Some K)) T A Z))"
  proof (rule conjI)
    show "\<forall>w. ri_ref_kind G (H(h := Some K)) w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G (H(h := Some K)) T L w D A \<and>
        ri_known_challenge G (H(h := Some K)) T u w L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        ri_nwss_prom_image R G (H(h := Some K)) T A Z)"
    proof (intro allI impI)
      fix w assume kind_at: "ri_ref_kind G (H(h := Some K)) w = Some L"
      let ?t = "ri_prom_ref n h w"
      have kind_eq: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h ?t) = ri_ref_kind (G(n := Some K)) H ?t"
        by (rule ri_prom_ref_kind, fact nf, fact hf)
      have kind_old: "ri_ref_kind (G(n := Some K)) H ?t = Some L"
        by (rule trans, fact kind_eq[unfolded ri_prom_ref_invol, symmetric], fact kind_at)
      have ex_at: "\<exists>A B Z. ri_known_receive_res (G(n := Some K)) H T L ?t C A \<and>
        ri_known_challenge (G(n := Some K)) H T ?s ?t L Y B \<and> ri_sem_tau_star k (G(n := Some K)) H T B Z \<and> R (G(n := Some K)) H T A Z"
        using matches_at kind_old by blast
      from ex_at obtain A0 B0 Z0 where recv_at: "ri_known_receive_res (G(n := Some K)) H T L ?t C A0"
        and ch_at: "ri_known_challenge (G(n := Some K)) H T ?s ?t L Y B0"
        and path_at: "ri_sem_tau_star k (G(n := Some K)) H T B0 Z0" and rel_end: "R (G(n := Some K)) H T A0 Z0"
        by (elim exE conjE)
      have recv_ex: "\<exists>A. ri_known_receive_res G (H(h := Some K)) T L (ri_prom_ref n h ?t) D A \<and> ri_promotion G H T n h K A0 A"
        by (rule ri_prom_known_receive_forward, fact pc, fact recv_at)
      from recv_ex obtain A where new_recv: "ri_known_receive_res G (H(h := Some K)) T L w D A" and pa: "ri_promotion G H T n h K A0 A"
        unfolding ri_prom_ref_invol by (elim exE conjE)
      have ch_ex: "\<exists>B. ri_known_challenge G (H(h := Some K)) T (ri_prom_ref n h ?s) (ri_prom_ref n h ?t) L V B \<and> ri_promotion G H T n h K B0 B"
        by (rule ri_prom_known_challenge_forward, fact py, fact ch_at)
      from ch_ex obtain B where new_ch: "ri_known_challenge G (H(h := Some K)) T u w L V B" and pb: "ri_promotion G H T n h K B0 B"
        unfolding ri_prom_ref_invol by (elim exE conjE)
      have zc: "Z0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
      obtain Z where pz: "ri_promotion G H T n h K Z0 Z" using ri_promotion_total[OF nf hf zc] by (elim exE)
      have new_path: "ri_sem_tau_star k G (H(h := Some K)) T B Z"
        by (rule ri_prom_tau_star_iff[THEN iffD1], fact pb, fact pz, fact path_at)
      show "\<exists>A B Z. ri_known_receive_res G (H(h := Some K)) T L w D A \<and>
        ri_known_challenge G (H(h := Some K)) T u w L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        ri_nwss_prom_image R G (H(h := Some K)) T A Z"
        by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule conjI, fact new_recv, rule conjI, fact new_ch,
            rule conjI, fact new_path, rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pz)
    qed
  next
    show "\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G (H(h := Some K)) T L D A \<and>
        ri_fresh_challenge G (H(h := Some K)) T u d L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        ri_nwss_prom_image R G (H(h := Some K)) T A Z)"
    proof (intro allI impI)
      fix d assume df: "d \<notin> dom G"
      from py obtain c P where cp: "ri_config_rep (G(n := Some K)) H T c P" and norm_at: "c h = n"
        and yy: "Y = ri_config_class (G(n := Some K)) H T c P" unfolding ri_promotion_def by (elim exE conjE)
      have fin_at: "finite (dom (ri_chart_env (G(n := Some K)) H c))"
        by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_config_rep_proc, fact cp)
      have atoms_at: "finite (atom ` dom (ri_chart_env (G(n := Some K)) H c))" by (rule finite_imageI, fact fin_at)
      obtain e :: ri_name where atom_at: "atom e \<notin> atom ` dom (ri_chart_env (G(n := Some K)) H c)"
        by (rule obtain_at_base[OF atoms_at])
      have ef: "e \<notin> dom (ri_chart_env (G(n := Some K)) H c)" using atom_at by auto
      have ef_pub: "e \<notin> dom (G(n := Some K))" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact ef)
      have ex_at: "\<exists>A B Z. ri_fresh_receive (G(n := Some K)) H T L C A \<and>
        ri_fresh_challenge (G(n := Some K)) H T ?s e L Y B \<and> ri_sem_tau_star k (G(n := Some K)) H T B Z \<and> R (G(n := Some K)) H T A Z"
        using matches_at ef_pub by blast
      from ex_at obtain A0 B0 Z0 where recv_at: "ri_fresh_receive (G(n := Some K)) H T L C A0"
        and ch_at: "ri_fresh_challenge (G(n := Some K)) H T ?s e L Y B0"
        and path_at: "ri_sem_tau_star k (G(n := Some K)) H T B0 Z0" and rel_end: "R (G(n := Some K)) H T A0 Z0"
        by (elim exE conjE)
      have recv_ex: "\<exists>A. ri_fresh_receive G (H(h := Some K)) T L D A \<and> ri_promotion G H T n h K A0 A"
        by (rule ri_prom_fresh_receive_forward, fact pc, fact recv_at)
      from recv_ex obtain A where new_recv: "ri_fresh_receive G (H(h := Some K)) T L D A" and pa: "ri_promotion G H T n h K A0 A"
        by (elim exE conjE)
      have ch_ex: "\<exists>B. ri_fresh_challenge G (H(h := Some K)) T (ri_prom_ref n h ?s) e L V B \<and> ri_promotion G H T n h K B0 B"
        by (rule ri_prom_fresh_challenge_forward_at, fact py, fact cp, fact norm_at, fact yy, fact ef, fact ch_at)
      from ch_ex obtain B where new_ch: "ri_fresh_challenge G (H(h := Some K)) T u e L V B" and pb: "ri_promotion G H T n h K B0 B"
        unfolding ri_prom_ref_invol by (elim exE conjE)
      have vc: "V \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_promotion_carriers(2), fact py)
      have chan_at: "ri_ref_kind G (H(h := Some K)) u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact edge_at)
      have d_ex: "\<exists>!B'. ri_fresh_challenge G (H(h := Some K)) T u d L V B'"
        by (rule ri_fresh_challenge_exists_unique, fact vc, fact chan_at, fact df)
      from d_ex obtain B' where d_ch: "ri_fresh_challenge G (H(h := Some K)) T u d L V B'" by (elim ex1E)
      have eq_at: "B' = B" by (rule ri_fresh_challenge_index_equal, fact vc, fact d_ch, fact new_ch)
      have new_d: "ri_fresh_challenge G (H(h := Some K)) T u d L V B" by (fact d_ch[unfolded eq_at])
      have zc: "Z0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
      obtain Z where pz: "ri_promotion G H T n h K Z0 Z" using ri_promotion_total[OF nf hf zc] by (elim exE)
      have new_path: "ri_sem_tau_star k G (H(h := Some K)) T B Z"
        by (rule ri_prom_tau_star_iff[THEN iffD1], fact pb, fact pz, fact path_at)
      show "\<exists>A B Z. ri_fresh_receive G (H(h := Some K)) T L D A \<and>
        ri_fresh_challenge G (H(h := Some K)) T u d L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        ri_nwss_prom_image R G (H(h := Some K)) T A Z"
        by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule conjI, fact new_recv, rule conjI, fact new_d,
            rule conjI, fact new_path, rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pz)
    qed
  qed
qed

lemma ri_nwss_prom_image_nin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_prom_image R G J T U V"
  shows "ri_nwss_nin_at k (ri_nwss_prom_image R) G J T U V"
proof (cases "R G J T U V")
  case True
  have obs_at: "ri_nwss_obligations k R G J T U V" by (rule ri_nwss_parts(4), fact family_at, fact True)
  show ?thesis by (rule ri_nwss_nin_mono, rule ri_nwss_prom_image_includes, assumption,
      rule ri_nwss_obligations_parts(2), fact obs_at)
next
  case False
  have ex_at: "\<exists>H n h K X Y. J = H(h := Some K) \<and> R (G(n := Some K)) H T X Y \<and>
      ri_promotion G H T n h K X U \<and> ri_promotion G H T n h K Y V"
    using pair_at False unfolding ri_nwss_prom_image_def by blast
  from ex_at obtain H n h K X Y where jeq: "J = H(h := Some K)" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V" by (elim exE conjE)
  show ?thesis unfolding jeq by (rule ri_nwss_prom_nin_field, fact family_at, fact rel_at, fact px, fact py)
qed


section \<open>NWSS Promotion Closure\<close>

(* Source theory: RI_NWSS_Promotion_Closure (v1.1.0). Original body follows. *)

text \<open>The unchanged one-promotion image satisfies all nine original
NWSS clauses. No sealing, common parallel, or transitivity assumption
is used. Greatestness therefore closes the maximal NWSS under promotion.\<close>
lemma ri_nwss_prom_image_obligations:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_prom_image R G J T U V"
  shows "ri_nwss_obligations k (ri_nwss_prom_image R) G J T U V"
proof -
  have seven_at: "ri_nwss_tau_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_out_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_bout_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_pdis_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_vdis_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_mon_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_world_at (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_prom_image_seven_fields, fact family_at, fact pair_at)
  have nin_at: "ri_nwss_nin_at k (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_prom_image_nin, fact family_at, fact pair_at)
  have vin_at: "ri_nwss_vin_at k (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_prom_image_vin, fact family_at, fact pair_at)
  show ?thesis
    by (rule ri_nwss_obligationsI,
        fact seven_at[THEN conjunct1], fact nin_at, fact vin_at,
        fact seven_at[THEN conjunct2, THEN conjunct1],
        fact seven_at[THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact seven_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact seven_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact seven_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact seven_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2])
qed

lemma ri_nwss_prom_image_is_nwss:
  fixes R :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes family_at: "ri_nwss k R"
  shows "ri_nwss k (ri_nwss_prom_image R)"
proof (rule ri_nwssI)
  fix G H T X Y assume pair_at: "ri_nwss_prom_image R G H T X Y"
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    by (rule conjI, rule ri_nwss_prom_image_carriers(1), fact family_at, fact pair_at,
        rule ri_nwss_prom_image_carriers(2), fact family_at, fact pair_at)
next
  fix G H T X Y assume pair_at: "ri_nwss_prom_image R G H T X Y"
  show "ri_nwss_prom_image R G H T Y X" by (rule ri_nwss_prom_image_sym, fact family_at, fact pair_at)
next
  fix G H T X Y assume pair_at: "ri_nwss_prom_image R G H T X Y"
  show "ri_nwss_obligations k (ri_nwss_prom_image R) G H T X Y"
    by (rule ri_nwss_prom_image_obligations, fact family_at, fact pair_at)
qed

lemma ri_nwss_equiv_promotion:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel_at: "ri_nwss_equiv k (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_equiv k G (H(h := Some K)) T U V"
proof -
  have nwss_at: "ri_nwss k (ri_nwss_prom_image (ri_nwss_equiv k :: 'd ri_nwss_family))"
    by (rule ri_nwss_prom_image_is_nwss, rule ri_nwss_equiv_is_nwss)
  have pair_at: "ri_nwss_prom_image (ri_nwss_equiv k) G (H(h := Some K)) T U V"
    by (rule ri_nwss_prom_imageI, fact rel_at, fact px, fact py)
  show ?thesis by (rule ri_nwss_equiv_greatest, fact nwss_at, fact pair_at)
qed

end
