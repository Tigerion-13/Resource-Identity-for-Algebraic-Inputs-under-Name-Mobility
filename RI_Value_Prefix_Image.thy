theory RI_Value_Prefix_Image
  imports RI_Value_Prefix_Challenge
begin

text \<open>A one-prefix image of the greatest root relation, interpreted on
an arbitrary finite chart. No closure is asserted by its definition.\<close>
definition ri_vin_image :: "ri_discipline \<Rightarrow> 'd::fs ri_nwss_family" where
  "ri_vin_image k G H T X Y \<longleftrightarrow>
    (\<exists>c e x D P Q. ri_config_rep G H T c (RIPVIn e x P) \<and>
      ri_config_rep G H T c (RIPVIn e x Q) \<and>
      ri_input_dim (ri_chart_env G H c) e D \<and>
      x \<notin> dom T \<and>
      ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q \<and>
      X = ri_config_class G H T c (RIPVIn e x P) \<and>
      Y = ri_config_class G H T c (RIPVIn e x Q))"

lemma ri_vin_prefix_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes world: "ri_world_wf G H T" and chart: "ri_chart_ok G H c"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and wf: "ri_proc_wf (ri_chart_env G H c) (T(x := Some D)) P"
  shows "ri_config_rep G H T c (RIPVIn e x P)"
  unfolding ri_config_rep_def
  by (rule conjI, fact world, rule conjI, fact chart, rule ri_proc_wf.WFVIn,
      rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world, rule ri_world_finite_parts(2), fact world,
      rule ri_world_finite_parts(3), fact world, fact dim, fact xf, fact wf)

lemma ri_vin_imageI:
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)"
    and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
  shows "ri_vin_image k G H T (ri_config_class G H T c (RIPVIn e x P)) (ri_config_class G H T c (RIPVIn e x Q))"
  unfolding ri_vin_image_def
  by (rule exI[where x=c], rule exI[where x=e], rule exI[where x=x], rule exI[where x=D], rule exI[where x=P], rule exI[where x=Q],
      rule conjI, fact cp, rule conjI, fact cq, rule conjI, fact dim, rule conjI, fact xf, rule conjI, fact rel, rule conjI, rule refl, rule refl)

lemma ri_vin_image_carriers:
  assumes r: "ri_vin_image k G H T X Y"
  shows "X \<in> ri_config_carrier G H T" "Y \<in> ri_config_carrier G H T"
  using r unfolding ri_vin_image_def by (blast intro: ri_config_class_member)+

lemma ri_vin_image_sym:
  assumes r: "ri_vin_image k G H T X Y"
  shows "ri_vin_image k G H T Y X"
proof -
  from r obtain c e x D P Q where cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and xx: "X = ri_config_class G H T c (RIPVIn e x P)" and yy: "Y = ri_config_class G H T c (RIPVIn e x Q)"
    unfolding ri_vin_image_def by (elim exE conjE)
  show ?thesis unfolding xx yy by (rule ri_vin_imageI, fact cq, fact cp, fact dim, fact xf, rule ri_root_nwss_sym, fact rel)
qed

lemma ri_vin_image_vin:
  assumes r: "ri_vin_image k G H T X Y"
  shows "ri_nwss_vin_at k (ri_nwss_equiv k) G H T X Y"
proof -
  from r obtain c e x D P Q where cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and xx: "X = ri_config_class G H T c (RIPVIn e x P)" and yy: "Y = ri_config_class G H T c (RIPVIn e x Q)"
    unfolding ri_vin_image_def by (elim exE conjE)
  show ?thesis unfolding ri_nwss_vin_at_def xx yy
  proof (intro allI impI)
    fix d A u
    assume st: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) d A"
      and pay: "ri_sem_supply_ok G H T d u"
    show "\<exists>B C Z. ri_sem_discharge G H T d u A B \<and>
      ri_demand_challenge G H T d u (ri_config_class G H T c (RIPVIn e x Q)) C \<and>
      ri_sem_tau_star k G H T C Z \<and> ri_nwss_equiv k G H T B Z"
      by (rule ri_vin_prefix_demand_field, fact cp, fact cq, fact dim, fact xf, fact rel, fact st, fact pay)
  qed
qed

lemma ri_vin_prefix_no_nb:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)" and nd: "\<And>d. l \<noteq> RISNDemand d"
  shows "\<not> ri_nb_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) l A"
proof
  assume st: "ri_nb_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) l A"
  have ok: "ri_nb_ok G H T l" by (fact st[unfolded ri_nb_class_step_def, THEN conjunct1])
  from ri_nb_class_step_rep[OF cp ok, THEN iffD1, OF st] obtain Q where edge: "ri_lts k (ri_chart_env G H c) T (RIPVIn e x P) (ri_nb_realize c l) Q" by (elim exE conjE)
  have only: "\<exists>d. (ri_nb_realize c l :: 'd ri_action) = RIADemand d" by (fact ri_isolated_vin_action[OF edge])
  have no: "\<not> (\<exists>d. (ri_nb_realize c l :: 'd ri_action) = RIADemand d)"
  proof (cases l)
    case RISNTau
    show ?thesis unfolding RISNTau by simp
  next
    case (RISNVOut u v)
    show ?thesis unfolding RISNVOut by simp
  next
    case (RISNNOut u w)
    show ?thesis unfolding RISNNOut by simp
  next
    case (RISNDemand delta)
    have neq: "l \<noteq> RISNDemand delta" by (rule nd)
    show ?thesis by (rule FalseE, rule notE, fact neq, fact RISNDemand)
  qed
  show False by (rule notE, fact no, fact only)
qed

lemma ri_vin_prefix_no_nin:
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)"
  shows "\<not> ri_nin_res_step k G H T (ri_config_class G H T c (RIPVIn e x P)) u K C"
proof
  assume st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPVIn e x P)) u K C"
  have um: "u \<in> ri_refs G H" by (fact st[unfolded ri_nin_res_step_def, THEN conjunct1])
  from ri_nin_res_step_rep[OF cp um, THEN iffD1, OF st] obtain m Q where edge:
    "ri_lts k (ri_chart_env G H c) T (RIPVIn e x P) (RIANIn (ri_realize_ref c u) m K) Q" by (elim exE conjE)
  from ri_isolated_vin_action[OF edge] show False by simp
qed

lemma ri_vin_prefix_no_bout:
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)"
  shows "\<not> ri_bout_res_step k G H T (ri_config_class G H T c (RIPVIn e x P)) u L C"
proof
  assume st: "ri_bout_res_step k G H T (ri_config_class G H T c (RIPVIn e x P)) u L C"
  from st obtain h A where edge: "ri_bout_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) u L h A"
    unfolding ri_bout_res_step_def by (elim exE conjE)
  have um: "u \<in> ri_refs G H" by (fact edge[unfolded ri_bout_class_step_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (fact edge[unfolded ri_bout_class_step_def, THEN conjunct2, THEN conjunct1])
  from ri_bout_res_step_rep[OF cp um hf, THEN iffD1, OF st] obtain m Q where raw: "ri_lts k (ri_chart_env G H c) T (RIPVIn e x P) (RIABOut (ri_realize_ref c u) m L) Q" by (elim exE conjE)
  from ri_isolated_vin_action[OF raw] show False by simp
qed

lemma ri_vin_prefix_no_tau:
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)"
  shows "\<not> ri_nb_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) RISNTau A"
  by (rule ri_vin_prefix_no_nb, fact cp, simp)

lemma ri_vin_prefix_no_out:
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)" and out: "ri_sem_output_label l"
  shows "\<not> ri_nb_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) l A"
proof (rule ri_vin_prefix_no_nb, fact cp)
  fix d
  show "l \<noteq> RISNDemand d" using out by (cases l) simp_all
qed

lemma ri_vin_image_other_actions:
  assumes r: "ri_vin_image k G H T X Y"
  shows "ri_nwss_tau_at k R G H T X Y" "ri_nwss_nin_at k R G H T X Y"
    "ri_nwss_out_at k R G H T X Y" "ri_nwss_bout_at k R G H T X Y"
proof -
  from r obtain c e x P where cp: "ri_config_rep G H T c (RIPVIn e x P)" and xx: "X = ri_config_class G H T c (RIPVIn e x P)"
    unfolding ri_vin_image_def by blast
  show "ri_nwss_tau_at k R G H T X Y" unfolding ri_nwss_tau_at_def xx using ri_vin_prefix_no_tau[OF cp] by blast
  show "ri_nwss_nin_at k R G H T X Y" unfolding ri_nwss_nin_at_def xx using ri_vin_prefix_no_nin[OF cp] by blast
  show "ri_nwss_out_at k R G H T X Y" unfolding ri_nwss_out_at_def xx using ri_vin_prefix_no_out[OF cp] by blast
  show "ri_nwss_bout_at k R G H T X Y" unfolding ri_nwss_bout_at_def xx using ri_vin_prefix_no_bout[OF cp] by blast
qed

end
