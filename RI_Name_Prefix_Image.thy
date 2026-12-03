theory RI_Name_Prefix_Image
  imports RI_Name_Prefix_Fresh
begin

text \<open>A one-prefix image of the greatest root relation, interpreted on
an arbitrary finite chart. No closure is asserted by its definition.\<close>
definition ri_nin_image :: "ri_discipline \<Rightarrow> 'd::fs ri_nwss_family" where
  "ri_nin_image k G H T X Y \<longleftrightarrow>
    (\<exists>c a b K P Q. ri_config_rep G H T c (RIPNIn a b K P) \<and>
      ri_config_rep G H T c (RIPNIn a b K Q) \<and>
      ri_chart_env G H c a = Some RINameKind \<and>
      b \<notin> dom (ri_chart_env G H c) \<and>
      ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q \<and>
      X = ri_config_class G H T c (RIPNIn a b K P) \<and>
      Y = ri_config_class G H T c (RIPNIn a b K Q))"

lemma ri_nin_imageI:
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
    and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
  shows "ri_nin_image k G H T (ri_config_class G H T c (RIPNIn a b K P)) (ri_config_class G H T c (RIPNIn a b K Q))"
  unfolding ri_nin_image_def
  by (rule exI[where x=c], rule exI[where x=a], rule exI[where x=b], rule exI[where x=K], rule exI[where x=P], rule exI[where x=Q],
      rule conjI, fact cp, rule conjI, fact cq, rule conjI, fact ch, rule conjI, fact bf, rule conjI, fact rel, rule conjI, rule refl, rule refl)

lemma ri_nin_image_carriers:
  assumes r: "ri_nin_image k G H T X Y"
  shows "X \<in> ri_config_carrier G H T" "Y \<in> ri_config_carrier G H T"
  using r unfolding ri_nin_image_def by (blast intro: ri_config_class_member)+

lemma ri_nin_image_sym:
  assumes r: "ri_nin_image k G H T X Y"
  shows "ri_nin_image k G H T Y X"
proof -
  from r obtain c a b K P Q where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and xx: "X = ri_config_class G H T c (RIPNIn a b K P)" and yy: "Y = ri_config_class G H T c (RIPNIn a b K Q)"
    unfolding ri_nin_image_def by (elim exE conjE)
  show ?thesis unfolding xx yy by (rule ri_nin_imageI, fact cq, fact cp, fact ch, fact bf, rule ri_root_nwss_sym, fact rel)
qed

lemma ri_nin_image_nin:
  assumes r: "ri_nin_image k G H T X Y"
  shows "ri_nwss_nin_at k (ri_nwss_equiv k) G H T X Y"
proof -
  from r obtain c a b K P Q where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and bf: "b \<notin> dom (ri_chart_env G H c)" and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and xx: "X = ri_config_class G H T c (RIPNIn a b K P)" and yy: "Y = ri_config_class G H T c (RIPNIn a b K Q)"
    unfolding ri_nin_image_def by (elim exE conjE)
  show ?thesis unfolding ri_nwss_nin_at_def xx yy
  proof (intro allI impI conjI)
    fix u L C w
    assume st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L C" and decl: "ri_ref_kind G H w = Some L"
    show "\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
      ri_known_challenge G H T u w L (ri_config_class G H T c (RIPNIn a b K Q)) B \<and>
      ri_sem_tau_star k G H T B Z \<and> ri_nwss_equiv k G H T A Z"
      by (rule ri_nin_prefix_known_field, fact cp, fact cq, fact bf, fact rel, fact st, fact decl)
  next
    fix u L C d
    assume st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L C" and df: "d \<notin> dom G"
    show "\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
      ri_fresh_challenge G H T u d L (ri_config_class G H T c (RIPNIn a b K Q)) B \<and>
      ri_sem_tau_star k G H T B Z \<and> ri_nwss_equiv k G H T A Z"
      by (rule ri_nin_prefix_fresh_field, fact cp, fact cq, fact bf, fact rel, fact st, fact df)
  qed
qed

lemma ri_nin_prefix_no_nb:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
  shows "\<not> ri_nb_class_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) l A"
proof
  assume st: "ri_nb_class_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) l A"
  have ok: "ri_nb_ok G H T l" by (fact st[unfolded ri_nb_class_step_def, THEN conjunct1])
  from ri_nb_class_step_rep[OF cp ok, THEN iffD1, OF st] obtain Q where edge: "ri_lts k (ri_chart_env G H c) T (RIPNIn a b K P) (ri_nb_realize c l) Q" by (elim exE conjE)
  have only_nin: "\<exists>v m L. (ri_nb_realize c l :: 'd ri_action) = RIANIn v m L"
    by (fact ri_isolated_nin_action[OF edge])
  have impossible: "\<not> (\<exists>v m L. (ri_nb_realize c l :: 'd ri_action) = RIANIn v m L)"
    by (cases l) (simp_all add: ri_nb_realize.simps)
  show False by (rule notE, fact impossible, fact only_nin)
qed

lemma ri_nin_prefix_no_demand:
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
  shows "\<not> ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) d A"
proof
  assume st: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) d A"
  have ok: "ri_sem_demand_ok G H T d" by (fact st[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  from ri_sem_demand_class_step_rep[OF cp ok, THEN iffD1, OF st] obtain Q where edge: "ri_lts k (ri_chart_env G H c) T (RIPNIn a b K P) (RIADemand (ri_realize_demand c d)) Q" by (elim exE conjE)
  from ri_isolated_nin_action[OF edge] show False by simp
qed

lemma ri_nin_prefix_no_bout:
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
  shows "\<not> ri_bout_res_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L C"
proof
  assume st: "ri_bout_res_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L C"
  from st obtain h A where edge: "ri_bout_class_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L h A"
    unfolding ri_bout_res_step_def by (elim exE conjE)
  have um: "u \<in> ri_refs G H" by (fact edge[unfolded ri_bout_class_step_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (fact edge[unfolded ri_bout_class_step_def, THEN conjunct2, THEN conjunct1])
  from ri_bout_res_step_rep[OF cp um hf, THEN iffD1, OF st] obtain m Q where raw: "ri_lts k (ri_chart_env G H c) T (RIPNIn a b K P) (RIABOut (ri_realize_ref c u) m L) Q" by (elim exE conjE)
  from ri_isolated_nin_action[OF raw] show False by simp
qed

lemma ri_nin_image_other_actions:
  assumes r: "ri_nin_image k G H T X Y"
  shows "ri_nwss_tau_at k R G H T X Y" "ri_nwss_vin_at k R G H T X Y"
    "ri_nwss_out_at k R G H T X Y" "ri_nwss_bout_at k R G H T X Y"
proof -
  from r obtain c a b K P where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and xx: "X = ri_config_class G H T c (RIPNIn a b K P)"
    unfolding ri_nin_image_def by blast
  show "ri_nwss_tau_at k R G H T X Y" unfolding ri_nwss_tau_at_def xx using ri_nin_prefix_no_nb[OF cp] by blast
  show "ri_nwss_vin_at k R G H T X Y" unfolding ri_nwss_vin_at_def xx using ri_nin_prefix_no_demand[OF cp] by blast
  show "ri_nwss_out_at k R G H T X Y" unfolding ri_nwss_out_at_def xx using ri_nin_prefix_no_nb[OF cp] by blast
  show "ri_nwss_bout_at k R G H T X Y" unfolding ri_nwss_bout_at_def xx using ri_nin_prefix_no_bout[OF cp] by blast
qed

end
