theory RI_Discharge_Beta_Candidate
  imports RI_Discharge_Beta_Name_Residual
    RI_Discharge_Delay_NWSS
begin

text \<open>A directed, all-world beta relation. Witnesses use the full
chart environment, not just its public component. Both endpoints denote
configuration classes. The predicates do not assume NWSS or EWBC.\<close>

definition ri_rc_a_name_witness where
  "ri_rc_a_name_witness G T U A \<longleftrightarrow>
    (\<exists>d b n K P. U = ri_rc_a_nbeta d b n K P \<and>
      n \<notin> dom G \<and> d \<notin> dom G \<and> d \<noteq> n \<and> G b = Some K \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A)"

definition ri_rc_a_value_witness where
  "ri_rc_a_value_witness G T U A \<longleftrightarrow>
    (\<exists>d D v x P. U = ri_rc_a_vbeta d D v x P \<and>
      x \<notin> dom T \<and> d \<notin> dom G \<and> ri_value_adm T v D \<and>
      ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A)"

definition ri_rc_a_beta_pair :: "'d::{fs,ab_group_add} ri_nwss_family" where
  "ri_rc_a_beta_pair G H T X Y \<longleftrightarrow>
    (\<exists>c U A. ri_config_rep G H T c U \<and> ri_config_rep G H T c A \<and>
      X = ri_config_class G H T c U \<and> Y = ri_config_class G H T c A \<and>
      (ri_rc_a_name_witness (ri_chart_env G H c) T U A \<or>
       ri_rc_a_value_witness (ri_chart_env G H c) T U A))"

lemma ri_rc_a_witness_red:
  assumes w: "ri_rc_a_name_witness G T U A \<or> ri_rc_a_value_witness G T U A"
  shows "ri_red k G T U A"
  using w unfolding ri_rc_a_name_witness_def ri_rc_a_value_witness_def
  by (blast intro: ri_rc_a_nbeta_red ri_rc_a_vbeta_red)

lemma ri_rc_a_witness_only_tau:
  assumes w: "ri_rc_a_name_witness G T U A \<or> ri_rc_a_value_witness G T U A"
    and edge: "ri_lts k G T U l V"
  shows "l = RITau"
  using w edge unfolding ri_rc_a_name_witness_def ri_rc_a_value_witness_def
  by (blast intro: ri_rc_a_nbeta_only_tau ri_rc_a_vbeta_only_tau)

lemma ri_rc_a_beta_pair_data:
  assumes r: "ri_rc_a_beta_pair G H T X Y"
  obtains c U A where "ri_config_rep G H T c U" "ri_config_rep G H T c A"
    "X = ri_config_class G H T c U" "Y = ri_config_class G H T c A"
    "ri_red k (ri_chart_env G H c) T U A"
    "\<And>l V. ri_lts k (ri_chart_env G H c) T U l V \<Longrightarrow> l = RITau"
proof -
  from r obtain c U A where u: "ri_config_rep G H T c U" and a: "ri_config_rep G H T c A"
    and x: "X = ri_config_class G H T c U" and y: "Y = ri_config_class G H T c A"
    and w: "ri_rc_a_name_witness (ri_chart_env G H c) T U A \<or> ri_rc_a_value_witness (ri_chart_env G H c) T U A"
    unfolding ri_rc_a_beta_pair_def by (elim exE conjE)
  show ?thesis by (rule that[OF u a x y ri_rc_a_witness_red[OF w]], rule ri_rc_a_witness_only_tau[OF w], assumption)
qed

lemma ri_rc_a_beta_pair_tau:
  assumes r: "ri_rc_a_beta_pair G H T X Y"
  shows "ri_sem_tau k G H T X Y"
proof -
  from ri_rc_a_beta_pair_data[OF r, where k=k] obtain c U A where u: "ri_config_rep G H T c U"
    and x: "X = ri_config_class G H T c U" and y: "Y = ri_config_class G H T c A"
    and red: "ri_red k (ri_chart_env G H c) T U A" by blast
  show ?thesis unfolding x y by (rule ri_sem_tau_rep[OF u, THEN iffD2], rule exI[where x=A], rule conjI, fact red, rule refl)
qed

lemma ri_rc_a_beta_pair_no_nin:
  assumes r: "ri_rc_a_beta_pair G H T X Y"
  shows "\<not> ri_nin_res_step k G H T X u K C"
proof
  assume st: "ri_nin_res_step k G H T X u K C"
  from ri_rc_a_beta_pair_data[OF r, where k=k] obtain c U A where rep: "ri_config_rep G H T c U"
    and x: "X = ri_config_class G H T c U"
    and tau: "\<And>l V. ri_lts k (ri_chart_env G H c) T U l V \<Longrightarrow> l = RITau" by blast
  have ref: "u \<in> ri_refs G H" using st unfolding ri_nin_res_step_def by blast
  from ri_nin_res_step_rep[OF rep ref, THEN iffD1, OF st[unfolded x]] obtain m Q where edge:
    "ri_lts k (ri_chart_env G H c) T U (RIANIn (ri_realize_ref c u) m K) Q" by blast
  show False using tau[OF edge] by simp
qed

lemma ri_rc_a_beta_pair_no_vin:
  assumes r: "ri_rc_a_beta_pair G H T X Y"
  shows "\<not> ri_sem_demand_class_step k G H T X d B"
proof
  assume st: "ri_sem_demand_class_step k G H T X d B"
  from ri_rc_a_beta_pair_data[OF r, where k=k] obtain c U A where rep: "ri_config_rep G H T c U"
    and x: "X = ri_config_class G H T c U"
    and tau: "\<And>l V. ri_lts k (ri_chart_env G H c) T U l V \<Longrightarrow> l = RITau" by blast
  have ok: "ri_sem_demand_ok G H T d" using st unfolding ri_sem_demand_class_step_def by blast
  from ri_sem_demand_class_step_rep[OF rep ok, THEN iffD1, OF st[unfolded x]] obtain Q where edge:
    "ri_lts k (ri_chart_env G H c) T U (RIADemand (ri_realize_demand c d)) Q" by blast
  show False using tau[OF edge] by simp
qed

lemma ri_rc_a_beta_pair_no_out:
  assumes r: "ri_rc_a_beta_pair G H T X Y" and out: "ri_sem_output_label l"
  shows "\<not> ri_nb_class_step k G H T X l B"
proof
  assume st: "ri_nb_class_step k G H T X l B"
  from ri_rc_a_beta_pair_data[OF r, where k=k] obtain c U A where rep: "ri_config_rep G H T c U"
    and x: "X = ri_config_class G H T c U"
    and tau: "\<And>l V. ri_lts k (ri_chart_env G H c) T U l V \<Longrightarrow> l = RITau" by blast
  have ok: "ri_nb_ok G H T l" using st unfolding ri_nb_class_step_def by blast
  from ri_nb_class_step_rep[OF rep ok, THEN iffD1, OF st[unfolded x]] obtain Q where edge:
    "ri_lts k (ri_chart_env G H c) T U (ri_nb_realize c l) Q" by blast
  show False using out tau[OF edge] by (cases l) simp_all
qed

lemma ri_rc_a_beta_pair_no_bout:
  assumes r: "ri_rc_a_beta_pair G H T X Y"
  shows "\<not> ri_bout_res_step k G H T X u K C"
proof
  assume st: "ri_bout_res_step k G H T X u K C"
  from ri_rc_a_beta_pair_data[OF r, where k=k] obtain c U A where rep: "ri_config_rep G H T c U"
    and x: "X = ri_config_class G H T c U"
    and tau: "\<And>l V. ri_lts k (ri_chart_env G H c) T U l V \<Longrightarrow> l = RITau" by blast
  from st obtain h B where raw: "ri_bout_class_step k G H T X u K h B" unfolding ri_bout_res_step_def by blast
  have ref: "u \<in> ri_refs G H" and hf: "h \<notin> dom H" using raw unfolding ri_bout_class_step_def by blast+
  from ri_bout_class_step_rep[OF rep ref hf, THEN iffD1, OF raw[unfolded x]] obtain m Q where edge:
    "ri_lts k (ri_chart_env G H c) T U (RIABOut (ri_realize_ref c u) m K) Q" by blast
  show False using tau[OF edge] by simp
qed

lemma ri_rc_a_name_witness_residual:
  assumes w: "ri_rc_a_name_witness G T U A" and step: "ri_red k G T U V"
  shows "ri_sc G T V A"
  using w step unfolding ri_rc_a_name_witness_def by (blast intro: ri_rc_a_nbeta_residual)

theorem ri_rc_a_beta_nwss_if:
  assumes value_residual: "\<And>(G :: 'd::{fs,ab_group_add} ri_nctx) T U A V. ri_rc_a_value_witness G T U A \<Longrightarrow> ri_red k G T U V \<Longrightarrow> ri_sc G T V A"
    and pd: "\<And>(G :: 'd ri_nctx) H T X Y. ri_rc_a_beta_pair G H T X Y \<Longrightarrow> ri_nwss_pdis_at ri_rc_a_beta_pair G H T X Y"
    and vd: "\<And>(G :: 'd ri_nctx) H T X Y. ri_rc_a_beta_pair G H T X Y \<Longrightarrow> ri_nwss_vdis_at ri_rc_a_beta_pair G H T X Y"
    and mon: "\<And>(G :: 'd ri_nctx) H T X Y. ri_rc_a_beta_pair G H T X Y \<Longrightarrow> ri_nwss_mon_at ri_rc_a_beta_pair G H T X Y"
    and world: "\<And>(G :: 'd ri_nctx) H T X Y. ri_rc_a_beta_pair G H T X Y \<Longrightarrow> ri_nwss_world_at ri_rc_a_beta_pair G H T X Y"
  shows "ri_nwss k (ri_rc_a_delay_family (ri_rc_a_beta_pair :: 'd ri_nwss_family))"
proof (rule ri_rc_a_delay_is_nwss[where D="ri_rc_a_beta_pair :: 'd ri_nwss_family" and k=k])
  fix G :: "'d ri_nctx" and H T X Y assume "ri_rc_a_beta_pair G H T X Y"
  thus "ri_sem_tau k G H T X Y" by (rule ri_rc_a_beta_pair_tau)
next
  fix G :: "'d ri_nctx" and H T X Y B assume r: "ri_rc_a_beta_pair G H T X Y" and step: "ri_sem_tau k G H T X B"
  from r obtain c U A where u: "ri_config_rep G H T c U" and a: "ri_config_rep G H T c A"
    and x: "X = ri_config_class G H T c U" and y: "Y = ri_config_class G H T c A"
    and w: "ri_rc_a_name_witness (ri_chart_env G H c) T U A \<or> ri_rc_a_value_witness (ri_chart_env G H c) T U A"
    unfolding ri_rc_a_beta_pair_def by (elim exE conjE)
  from ri_sem_tau_rep[OF u, THEN iffD1, OF step[unfolded x]] obtain V where red: "ri_red k (ri_chart_env G H c) T U V"
    and b: "B = ri_config_class G H T c V" by blast
  have sc: "ri_sc (ri_chart_env G H c) T V A"
  proof (rule disjE[OF w])
    assume nw: "ri_rc_a_name_witness (ri_chart_env G H c) T U A"
    show ?thesis by (rule ri_rc_a_name_witness_residual[OF nw red])
  next
    assume vw: "ri_rc_a_value_witness (ri_chart_env G H c) T U A"
    show ?thesis
      by (rule value_residual, fact vw, fact red)
  qed
  show "B = Y" unfolding b y by (rule sym, rule ri_cpar_sc_class, fact a, rule ri_sc.SCSym, fact sc)
next
  fix G :: "'d ri_nctx" and H T X Y u K C
  assume r: "ri_rc_a_beta_pair G H T X Y"
  show "\<not> ri_nin_res_step k G H T X u K C"
    by (rule ri_rc_a_beta_pair_no_nin[OF r])
next
  fix G :: "'d ri_nctx" and H T X Y d A
  assume r: "ri_rc_a_beta_pair G H T X Y"
  show "\<not> ri_sem_demand_class_step k G H T X d A"
    by (rule ri_rc_a_beta_pair_no_vin[OF r])
next
  fix G :: "'d ri_nctx" and H T X Y l A
  assume r: "ri_rc_a_beta_pair G H T X Y"
    and out: "ri_sem_output_label l"
  show "\<not> ri_nb_class_step k G H T X l A"
    by (rule ri_rc_a_beta_pair_no_out[OF r out])
next
  fix G :: "'d ri_nctx" and H T X Y u K C
  assume r: "ri_rc_a_beta_pair G H T X Y"
  show "\<not> ri_bout_res_step k G H T X u K C"
    by (rule ri_rc_a_beta_pair_no_bout[OF r])
next
  fix G :: "'d ri_nctx" and H T X Y
  assume r: "ri_rc_a_beta_pair G H T X Y"
  show "ri_nwss_pdis_at ri_rc_a_beta_pair G H T X Y"
    by (rule pd, fact r)
next
  fix G :: "'d ri_nctx" and H T X Y
  assume r: "ri_rc_a_beta_pair G H T X Y"
  show "ri_nwss_vdis_at ri_rc_a_beta_pair G H T X Y"
    by (rule vd, fact r)
next
  fix G :: "'d ri_nctx" and H T X Y
  assume r: "ri_rc_a_beta_pair G H T X Y"
  show "ri_nwss_mon_at ri_rc_a_beta_pair G H T X Y"
    by (rule mon, fact r)
next
  fix G :: "'d ri_nctx" and H T X Y
  assume r: "ri_rc_a_beta_pair G H T X Y"
  show "ri_nwss_world_at ri_rc_a_beta_pair G H T X Y"
    by (rule world, fact r)
qed

end
