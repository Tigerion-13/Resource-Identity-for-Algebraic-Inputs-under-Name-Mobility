theory RI_Handle_Seal_Class
  imports RI_Public_Discharge_Alpha
begin

text \<open>Single-handle Seal on configuration classes. The actual
restriction uses the very same chart coordinate, rather than allocating
another concrete name. The existing restriction orbit theorem discharges
the transport obligation of ri_config_graph.\<close>
definition ri_handle_seal_raw :: "ri_handle \<Rightarrow> 'd::fs ri_kind \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_handle_seal_raw h K c P R \<longleftrightarrow> R = RIPNew (c h) K P"

lemma ri_handle_seal_raw_total:
  assumes fr: "h \<notin> dom H" and cp: "ri_config_rep G (H(h := Some K)) T c P"
  shows "\<exists>R. ri_handle_seal_raw h K c P R \<and> ri_config_rep G H T c R"
proof -
  have graph: "ri_handle_seal_raw h K c P (RIPNew (c h) K P)" unfolding ri_handle_seal_raw_def by (rule refl)
  have cr: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact fr)
  show ?thesis by (rule exI[where x="RIPNew (c h) K P"], rule conjI, fact graph, fact cr)
qed

lemma ri_handle_seal_raw_orbit:
  assumes fr: "h \<notin> dom H" and orb: "ri_config_orbit G (H(h := Some K)) T c P d Q"
    and graph: "ri_handle_seal_raw h K c P R"
  shows "\<exists>S. ri_handle_seal_raw h K d Q S \<and> ri_config_orbit G H T c R d S"
proof -
  have r: "R = RIPNew (c h) K P" by (fact graph[unfolded ri_handle_seal_raw_def])
  have out: "ri_config_orbit G H T c (RIPNew (c h) K P) d (RIPNew (d h) K Q)"
    by (rule ri_config_seal_orbit, fact orb, fact fr)
  have graph_s: "ri_handle_seal_raw h K d Q (RIPNew (d h) K Q)" unfolding ri_handle_seal_raw_def by (rule refl)
  show ?thesis unfolding r by (rule exI[where x="RIPNew (d h) K Q"], rule conjI, fact graph_s, fact out)
qed

lemma ri_handle_seal_raw_unique:
  assumes r: "ri_handle_seal_raw h K c P R" and s: "ri_handle_seal_raw h K c P S"
  shows "R = S"
  by (rule trans, fact r[unfolded ri_handle_seal_raw_def], fact s[unfolded ri_handle_seal_raw_def, symmetric])

definition ri_handle_seal :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_handle \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_handle_seal G H T h K X Y \<longleftrightarrow> h \<notin> dom H \<and>
    ri_config_graph G (H(h := Some K)) T G H T (ri_handle_seal_raw h K) X Y"

lemma ri_handle_sealI:
  assumes fr: "h \<notin> dom H" and cp: "ri_config_rep G (H(h := Some K)) T c P"
  shows "ri_handle_seal G H T h K (ri_config_class G (H(h := Some K)) T c P) (ri_config_class G H T c (RIPNew (c h) K P))"
proof -
  have cr: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact fr)
  have graph: "ri_handle_seal_raw h K c P (RIPNew (c h) K P)" unfolding ri_handle_seal_raw_def by (rule refl)
  show ?thesis unfolding ri_handle_seal_def by (rule conjI, fact fr, rule ri_config_graphI, fact cp, fact cr, fact graph)
qed

lemma ri_handle_seal_target:
  assumes h: "ri_handle_seal G H T a K X Y"
  shows "Y \<in> ri_config_carrier G H T"
  by (rule ri_config_graph_target, fact h[unfolded ri_handle_seal_def, THEN conjunct2])

lemma ri_handle_seal_total:
  fixes G :: "'d::fs ri_nctx"
  assumes fr: "h \<notin> dom H" and x: "X \<in> ri_config_carrier G (H(h := Some K)) T"
  shows "\<exists>Y. ri_handle_seal G H T h K X Y"
proof -
  have ex: "\<exists>Y. ri_config_graph G (H(h := Some K)) T G H T (ri_handle_seal_raw h K) X Y"
  proof (rule ri_config_graph_total, fact x)
    fix c :: ri_chart and P :: "'d ri_proc"
    assume cp: "ri_config_rep G (H(h := Some K)) T c P"
    show "\<exists>R. ri_handle_seal_raw h K c P R \<and> ri_config_rep G H T c R" by (rule ri_handle_seal_raw_total, fact fr, fact cp)
  qed
  from ex obtain Y where out: "ri_config_graph G (H(h := Some K)) T G H T (ri_handle_seal_raw h K) X Y" by (elim exE)
  show ?thesis unfolding ri_handle_seal_def by (rule exI[where x=Y], rule conjI, fact fr, fact out)
qed

lemma ri_handle_seal_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes y: "ri_handle_seal G H T h K X Y" and z: "ri_handle_seal G H T h K X Z"
  shows "Y = Z"
proof -
  note fr = y[unfolded ri_handle_seal_def, THEN conjunct1]
  note g = y[unfolded ri_handle_seal_def, THEN conjunct2]
  note j = z[unfolded ri_handle_seal_def, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_unique, fact g, fact j)
    fix c d :: ri_chart and P R Q :: "'d ri_proc"
    assume orb: "ri_config_orbit G (H(h := Some K)) T c P d Q" and graph: "ri_handle_seal_raw h K c P R"
    show "\<exists>S. ri_handle_seal_raw h K d Q S \<and> ri_config_orbit G H T c R d S"
      by (rule ri_handle_seal_raw_orbit, fact fr, fact orb, fact graph)
  next
    fix c :: ri_chart and P R S :: "'d ri_proc"
    assume r: "ri_handle_seal_raw h K c P R" and s: "ri_handle_seal_raw h K c P S"
    show "R = S" by (rule ri_handle_seal_raw_unique, fact r, fact s)
  qed
qed

lemma ri_handle_seal_exists_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes fr: "h \<notin> dom H" and x: "X \<in> ri_config_carrier G (H(h := Some K)) T"
  shows "\<exists>!Y. ri_handle_seal G H T h K X Y"
proof -
  have ex: "\<exists>Y. ri_handle_seal G H T h K X Y" by (rule ri_handle_seal_total, fact fr, fact x)
  from ex obtain Y where y: "ri_handle_seal G H T h K X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y], fact y)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_handle_seal G H T h K X Z"
    show "Z = Y" by (rule ri_handle_seal_unique, fact z, fact y)
  qed
qed

lemma ri_handle_seal_rep:
  assumes h: "ri_handle_seal G H T a K X Y" and cp: "ri_config_rep G (H(a := Some K)) T c P"
    and x: "X = ri_config_class G (H(a := Some K)) T c P"
  shows "Y = ri_config_class G H T c (RIPNew (c a) K P)"
proof -
  have fr: "a \<notin> dom H" by (fact h[unfolded ri_handle_seal_def, THEN conjunct1])
  have g: "ri_handle_seal G H T a K X (ri_config_class G H T c (RIPNew (c a) K P))"
    unfolding x by (rule ri_handle_sealI, fact fr, fact cp)
  show ?thesis by (rule ri_handle_seal_unique, fact h, fact g)
qed

end
