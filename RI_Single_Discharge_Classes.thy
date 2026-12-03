theory RI_Single_Discharge_Classes
  imports RI_Value_Discharge
begin

text \<open>Both signatures are total and single-valued on their typed
carriers. No new substitution rule is introduced.\<close>

definition ri_public_discharge :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> ri_name \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_public_discharge G H T n K b X Y \<longleftrightarrow>
    n \<notin> dom G \<and> G b = Some K \<and> ri_config_graph (G(n := Some K)) H T G H T (ri_public_discharge_raw G H T n K b) X Y"

lemma ri_public_dischargeI:
  assumes fr: "n \<notin> dom G" and decl: "G b = Some K"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and g: "ri_public_discharge_raw G H T n K b c P R"
  shows "ri_public_discharge G H T n K b (ri_config_class (G(n := Some K)) H T c P) (ri_config_class G H T c R)"
proof -
  have cr: "ri_config_rep G H T c R" by (rule ri_public_discharge_raw_endpoint, fact fr, fact cp, fact g)
  have out: "ri_config_graph (G(n := Some K)) H T G H T (ri_public_discharge_raw G H T n K b) (ri_config_class (G(n := Some K)) H T c P) (ri_config_class G H T c R)"
    by (rule ri_config_graphI, fact cp, fact cr, fact g)
  show ?thesis unfolding ri_public_discharge_def by (rule conjI, fact fr, rule conjI, fact decl, fact out)
qed

lemma ri_public_discharge_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes h: "ri_public_discharge G H T n K b X Y" and dq: "ri_config_rep (G(n := Some K)) H T d Q"
    and xx: "X = ri_config_class (G(n := Some K)) H T d Q"
  shows "\<exists>S. ri_public_discharge_raw G H T n K b d Q S \<and> ri_config_rep G H T d S \<and> Y = ri_config_class G H T d S"
proof -
  note fr = h[unfolded ri_public_discharge_def, THEN conjunct1]
  note decl = h[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1]
  note gr = h[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_rep, fact gr, fact dq, fact xx)
    fix a j :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit (G(n := Some K)) H T a A j B" and graph: "ri_public_discharge_raw G H T n K b a A R"
    show "\<exists>S. ri_public_discharge_raw G H T n K b j B S \<and> ri_config_orbit G H T a R j S"
      by (rule ri_public_discharge_raw_orbit, fact fr, fact decl, fact orb, fact graph)
  qed
qed

lemma ri_public_discharge_target:
  assumes h: "ri_public_discharge G H T n K b X Y"
  shows "Y \<in> ri_config_carrier G H T"
  by (rule ri_config_graph_target, fact h[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct2])

lemma ri_public_discharge_total:
  fixes G :: "'d::fs ri_nctx"
  assumes fr: "n \<notin> dom G" and decl: "G b = Some K"
    and X: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>Y. ri_public_discharge G H T n K b X Y"
proof -
  have ex: "\<exists>Y. ri_config_graph (G(n := Some K)) H T G H T (ri_public_discharge_raw G H T n K b) X Y"
  proof (rule ri_config_graph_total, fact X)
    fix c :: ri_chart and P :: "'d ri_proc"
    assume cp: "ri_config_rep (G(n := Some K)) H T c P"
    show "\<exists>R. ri_public_discharge_raw G H T n K b c P R \<and> ri_config_rep G H T c R"
      by (rule ri_public_discharge_raw_total, fact fr, fact decl, fact cp)
  qed
  from ex obtain Y where out: "ri_config_graph (G(n := Some K)) H T G H T (ri_public_discharge_raw G H T n K b) X Y" by (elim exE)
  show ?thesis unfolding ri_public_discharge_def by (rule exI[where x=Y], rule conjI, fact fr, rule conjI, fact decl, fact out)
qed

lemma ri_public_discharge_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes h: "ri_public_discharge G H T n K b X Y" and k: "ri_public_discharge G H T n K b X Z"
  shows "Y = Z"
proof -
  note fr = h[unfolded ri_public_discharge_def, THEN conjunct1]
  note decl = h[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1]
  note g = h[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct2]
  note j = k[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_unique, fact g, fact j)
    fix a l :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit (G(n := Some K)) H T a A l B" and graph: "ri_public_discharge_raw G H T n K b a A R"
    show "\<exists>S. ri_public_discharge_raw G H T n K b l B S \<and> ri_config_orbit G H T a R l S"
      by (rule ri_public_discharge_raw_orbit, fact fr, fact decl, fact orb, fact graph)
  next
    fix a :: ri_chart and A R S :: "'d ri_proc"
    assume r: "ri_public_discharge_raw G H T n K b a A R" and t: "ri_public_discharge_raw G H T n K b a A S"
    show "R = S" by (rule ri_public_discharge_raw_unique, fact r, fact t)
  qed
qed

lemma ri_public_discharge_exists_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes fr: "n \<notin> dom G" and decl: "G b = Some K"
    and X: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>!Y. ri_public_discharge G H T n K b X Y"
proof -
  have ex: "\<exists>Y. ri_public_discharge G H T n K b X Y" by (rule ri_public_discharge_total, fact fr, fact decl, fact X)
  from ex obtain Y where y: "ri_public_discharge G H T n K b X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y], fact y)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_public_discharge G H T n K b X Z"
    show "Z = Y" by (rule ri_public_discharge_unique, fact z, fact y)
  qed
qed

definition ri_value_discharge :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    ri_vvar \<Rightarrow> 'd ri_dim \<Rightarrow> ri_value_expression \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_value_discharge G H T x D v X Y \<longleftrightarrow>
    x \<notin> dom T \<and> ri_value_adm T v D \<and> ri_config_graph G H (T(x := Some D)) G H T (ri_value_discharge_raw G H T x D v) X Y"

lemma ri_value_dischargeI:
  assumes fr: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and cp: "ri_config_rep G H (T(x := Some D)) c P" and g: "ri_value_discharge_raw G H T x D v c P R"
  shows "ri_value_discharge G H T x D v (ri_config_class G H (T(x := Some D)) c P) (ri_config_class G H T c R)"
proof -
  have cr: "ri_config_rep G H T c R" by (rule ri_value_discharge_raw_endpoint, fact fr, fact cp, fact g)
  have out: "ri_config_graph G H (T(x := Some D)) G H T (ri_value_discharge_raw G H T x D v) (ri_config_class G H (T(x := Some D)) c P) (ri_config_class G H T c R)"
    by (rule ri_config_graphI, fact cp, fact cr, fact g)
  show ?thesis unfolding ri_value_discharge_def by (rule conjI, fact fr, rule conjI, fact adm, fact out)
qed

lemma ri_value_discharge_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes h: "ri_value_discharge G H T x D v X Y" and dq: "ri_config_rep G H (T(x := Some D)) d Q"
    and xx: "X = ri_config_class G H (T(x := Some D)) d Q"
  shows "\<exists>S. ri_value_discharge_raw G H T x D v d Q S \<and> ri_config_rep G H T d S \<and> Y = ri_config_class G H T d S"
proof -
  note fr = h[unfolded ri_value_discharge_def, THEN conjunct1]
  note adm = h[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1]
  note gr = h[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_rep, fact gr, fact dq, fact xx)
    fix a j :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit G H (T(x := Some D)) a A j B" and graph: "ri_value_discharge_raw G H T x D v a A R"
    show "\<exists>S. ri_value_discharge_raw G H T x D v j B S \<and> ri_config_orbit G H T a R j S"
      by (rule ri_value_discharge_raw_orbit, fact fr, fact adm, fact orb, fact graph)
  qed
qed

lemma ri_value_discharge_target:
  assumes h: "ri_value_discharge G H T x D v X Y"
  shows "Y \<in> ri_config_carrier G H T"
  by (rule ri_config_graph_target, fact h[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct2])

lemma ri_value_discharge_total:
  fixes G :: "'d::fs ri_nctx"
  assumes fr: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and X: "X \<in> ri_config_carrier G H (T(x := Some D))"
  shows "\<exists>Y. ri_value_discharge G H T x D v X Y"
proof -
  have ex: "\<exists>Y. ri_config_graph G H (T(x := Some D)) G H T (ri_value_discharge_raw G H T x D v) X Y"
  proof (rule ri_config_graph_total, fact X)
    fix c :: ri_chart and P :: "'d ri_proc"
    assume cp: "ri_config_rep G H (T(x := Some D)) c P"
    show "\<exists>R. ri_value_discharge_raw G H T x D v c P R \<and> ri_config_rep G H T c R"
      by (rule ri_value_discharge_raw_total, fact fr, fact adm, fact cp)
  qed
  from ex obtain Y where out: "ri_config_graph G H (T(x := Some D)) G H T (ri_value_discharge_raw G H T x D v) X Y" by (elim exE)
  show ?thesis unfolding ri_value_discharge_def by (rule exI[where x=Y], rule conjI, fact fr, rule conjI, fact adm, fact out)
qed

lemma ri_value_discharge_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes h: "ri_value_discharge G H T x D v X Y" and k: "ri_value_discharge G H T x D v X Z"
  shows "Y = Z"
proof -
  note fr = h[unfolded ri_value_discharge_def, THEN conjunct1]
  note adm = h[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1]
  note g = h[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct2]
  note j = k[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_unique, fact g, fact j)
    fix a b :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit G H (T(x := Some D)) a A b B" and graph: "ri_value_discharge_raw G H T x D v a A R"
    show "\<exists>S. ri_value_discharge_raw G H T x D v b B S \<and> ri_config_orbit G H T a R b S"
      by (rule ri_value_discharge_raw_orbit, fact fr, fact adm, fact orb, fact graph)
  next
    fix a :: ri_chart and A R S :: "'d ri_proc"
    assume r: "ri_value_discharge_raw G H T x D v a A R" and t: "ri_value_discharge_raw G H T x D v a A S"
    show "R = S" by (rule ri_value_discharge_raw_unique, fact r, fact t)
  qed
qed

lemma ri_value_discharge_exists_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes fr: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and X: "X \<in> ri_config_carrier G H (T(x := Some D))"
  shows "\<exists>!Y. ri_value_discharge G H T x D v X Y"
proof -
  have ex: "\<exists>Y. ri_value_discharge G H T x D v X Y" by (rule ri_value_discharge_total, fact fr, fact adm, fact X)
  from ex obtain Y where y: "ri_value_discharge G H T x D v X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y], fact y)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_value_discharge G H T x D v X Z"
    show "Z = Y" by (rule ri_value_discharge_unique, fact z, fact y)
  qed
qed

end
