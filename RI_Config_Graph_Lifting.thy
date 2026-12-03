theory RI_Config_Graph_Lifting
  imports RI_Supplied_Demand_Alpha
begin

text \<open>Lift an actual graph on representatives. Source and target worlds
may differ. The orbit premise is a proved transport obligation, not an
axiom about substitution. The graph itself requires typed endpoints.\<close>
definition ri_config_graph :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    (ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool) \<Rightarrow>
    'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_config_graph G H T J L U F X Y \<longleftrightarrow>
    (\<exists>c P R. ri_config_rep G H T c P \<and> ri_config_rep J L U c R \<and>
      F c P R \<and> X = ri_config_class G H T c P \<and> Y = ri_config_class J L U c R)"

lemma ri_config_graphI:
  assumes cp: "ri_config_rep G H T c P" and cr: "ri_config_rep J L U c R" and graph: "F c P R"
  shows "ri_config_graph G H T J L U F (ri_config_class G H T c P) (ri_config_class J L U c R)"
  unfolding ri_config_graph_def
  by (rule exI[where x=c], rule exI[where x=P], rule exI[where x=R], rule conjI, fact cp,
      rule conjI, fact cr, rule conjI, fact graph, rule conjI, rule refl, rule refl)

lemma ri_config_graph_target:
  assumes h: "ri_config_graph G H T J L U F X Y"
  shows "Y \<in> ri_config_carrier J L U"
proof -
  from h obtain c P R where cr: "ri_config_rep J L U c R" and y: "Y = ri_config_class J L U c R"
    unfolding ri_config_graph_def by (elim exE conjE)
  show ?thesis unfolding y by (rule ri_config_class_member, fact cr)
qed

lemma ri_config_graph_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes h: "ri_config_graph G H T J L U F X Y"
    and dq: "ri_config_rep G H T d Q" and x: "X = ri_config_class G H T d Q"
    and move: "\<And>c P R d Q. ri_config_orbit G H T c P d Q \<Longrightarrow> F c P R \<Longrightarrow>
      \<exists>S. F d Q S \<and> ri_config_orbit J L U c R d S"
  shows "\<exists>S. F d Q S \<and> ri_config_rep J L U d S \<and> Y = ri_config_class J L U d S"
proof -
  from h obtain c P R where cp: "ri_config_rep G H T c P" and cr: "ri_config_rep J L U c R"
    and graph: "F c P R" and xx: "X = ri_config_class G H T c P" and y: "Y = ri_config_class J L U c R"
    unfolding ri_config_graph_def by (elim exE conjE)
  have eq: "ri_config_class G H T c P = ri_config_class G H T d Q"
    by (rule trans, fact xx[symmetric], fact x)
  have orb: "ri_config_orbit G H T c P d Q"
    by (rule ri_config_class_eq[THEN iffD1], fact cp, fact dq, fact eq)
  have ex: "\<exists>S. F d Q S \<and> ri_config_orbit J L U c R d S"
    by (rule move, fact orb, fact graph)
  from ex obtain S where graph_s: "F d Q S" and out_orbit: "ri_config_orbit J L U c R d S"
    by (elim exE conjE)
  have ds: "ri_config_rep J L U d S" by (rule ri_config_orbit_rep(2), fact out_orbit)
  have same: "ri_config_class J L U c R = ri_config_class J L U d S"
    by (rule ri_config_class_eq[THEN iffD2], fact cr, fact ds, fact out_orbit)
  show ?thesis by (rule exI[where x=S], rule conjI, fact graph_s, rule conjI, fact ds,
      rule trans, fact y, fact same)
qed

lemma ri_config_graph_total:
  assumes x: "X \<in> ri_config_carrier G H T"
    and raw: "\<And>c P. ri_config_rep G H T c P \<Longrightarrow> \<exists>R. F c P R \<and> ri_config_rep J L U c R"
  shows "\<exists>Y. ri_config_graph G H T J L U F X Y"
proof -
  from x obtain c P where cp: "ri_config_rep G H T c P" and x: "X = ri_config_class G H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have ex: "\<exists>R. F c P R \<and> ri_config_rep J L U c R" by (rule raw, fact cp)
  from ex obtain R where graph: "F c P R" and cr: "ri_config_rep J L U c R" by (elim exE conjE)
  show ?thesis unfolding x by (rule exI[where x="ri_config_class J L U c R"], rule ri_config_graphI, fact cp, fact cr, fact graph)
qed

lemma ri_config_graph_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes h: "ri_config_graph G H T J L U F X Y" and k: "ri_config_graph G H T J L U F X Z"
    and move: "\<And>c P R d Q. ri_config_orbit G H T c P d Q \<Longrightarrow> F c P R \<Longrightarrow>
      \<exists>S. F d Q S \<and> ri_config_orbit J L U c R d S"
    and single: "\<And>c P R S. F c P R \<Longrightarrow> F c P S \<Longrightarrow> R = S"
  shows "Y = Z"
proof -
  from h obtain c P R where cp: "ri_config_rep G H T c P" and graph: "F c P R"
    and x: "X = ri_config_class G H T c P" and y: "Y = ri_config_class J L U c R"
    unfolding ri_config_graph_def by (elim exE conjE)
  have ex: "\<exists>S. F c P S \<and> ri_config_rep J L U c S \<and> Z = ri_config_class J L U c S"
  proof (rule ri_config_graph_rep, fact k, fact cp, fact x)
    fix a b :: ri_chart and A B C :: "'d ri_proc"
    assume orb: "ri_config_orbit G H T a A b C" and g: "F a A B"
    show "\<exists>S. F b C S \<and> ri_config_orbit J L U a B b S" by (rule move, fact orb, fact g)
  qed
  from ex obtain S where graph_s: "F c P S" and z: "Z = ri_config_class J L U c S" by (elim exE conjE)
  have eq: "R = S" by (rule single, fact graph, fact graph_s)
  show ?thesis unfolding y z eq by (rule refl)
qed

end
