theory RI_Known_Name_Receive_Class
  imports RI_Known_Name_Receive
begin

definition ri_known_receive :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> ri_reference \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_known_receive G H T n K b X Y \<longleftrightarrow>
    n \<notin> dom G \<and> ri_ref_kind G H b = Some K \<and> ri_config_graph (G(n := Some K)) H T G H T (ri_known_receive_raw G H T n K b) X Y"

lemma ri_known_receiveI:
  assumes fr: "n \<notin> dom G" and decl: "ri_ref_kind G H b = Some K"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and g: "ri_known_receive_raw G H T n K b c P R"
  shows "ri_known_receive G H T n K b (ri_config_class (G(n := Some K)) H T c P) (ri_config_class G H T c R)"
proof -
  have cr: "ri_config_rep G H T c R" by (rule ri_known_receive_raw_endpoint, fact fr, fact cp, fact g)
  have out: "ri_config_graph (G(n := Some K)) H T G H T (ri_known_receive_raw G H T n K b) (ri_config_class (G(n := Some K)) H T c P) (ri_config_class G H T c R)"
    by (rule ri_config_graphI, fact cp, fact cr, fact g)
  show ?thesis unfolding ri_known_receive_def by (rule conjI, fact fr, rule conjI, fact decl, fact out)
qed

lemma ri_known_receive_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes h: "ri_known_receive G H T n K b X Y" and dq: "ri_config_rep (G(n := Some K)) H T d Q"
    and xx: "X = ri_config_class (G(n := Some K)) H T d Q"
  shows "\<exists>S. ri_known_receive_raw G H T n K b d Q S \<and> ri_config_rep G H T d S \<and> Y = ri_config_class G H T d S"
proof -
  note fr = h[unfolded ri_known_receive_def, THEN conjunct1]
  note decl = h[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct1]
  note gr = h[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_rep, fact gr, fact dq, fact xx)
    fix a j :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit (G(n := Some K)) H T a A j B" and graph: "ri_known_receive_raw G H T n K b a A R"
    show "\<exists>S. ri_known_receive_raw G H T n K b j B S \<and> ri_config_orbit G H T a R j S"
      by (rule ri_known_receive_raw_orbit, fact fr, fact decl, fact orb, fact graph)
  qed
qed

lemma ri_known_receive_target:
  assumes h: "ri_known_receive G H T n K b X Y"
  shows "Y \<in> ri_config_carrier G H T"
  by (rule ri_config_graph_target, fact h[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct2])

lemma ri_known_receive_total:
  fixes G :: "'d::fs ri_nctx"
  assumes fr: "n \<notin> dom G" and decl: "ri_ref_kind G H b = Some K"
    and X: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>Y. ri_known_receive G H T n K b X Y"
proof -
  have ex: "\<exists>Y. ri_config_graph (G(n := Some K)) H T G H T (ri_known_receive_raw G H T n K b) X Y"
  proof (rule ri_config_graph_total, fact X)
    fix c :: ri_chart and P :: "'d ri_proc"
    assume cp: "ri_config_rep (G(n := Some K)) H T c P"
    show "\<exists>R. ri_known_receive_raw G H T n K b c P R \<and> ri_config_rep G H T c R"
      by (rule ri_known_receive_raw_total, fact fr, fact decl, fact cp)
  qed
  from ex obtain Y where out: "ri_config_graph (G(n := Some K)) H T G H T (ri_known_receive_raw G H T n K b) X Y" by (elim exE)
  show ?thesis unfolding ri_known_receive_def by (rule exI[where x=Y], rule conjI, fact fr, rule conjI, fact decl, fact out)
qed

lemma ri_known_receive_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes h: "ri_known_receive G H T n K b X Y" and k: "ri_known_receive G H T n K b X Z"
  shows "Y = Z"
proof -
  note fr = h[unfolded ri_known_receive_def, THEN conjunct1]
  note decl = h[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct1]
  note g = h[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct2]
  note j = k[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_unique, fact g, fact j)
    fix a l :: ri_chart and A R B :: "'d ri_proc"
    assume orb: "ri_config_orbit (G(n := Some K)) H T a A l B" and graph: "ri_known_receive_raw G H T n K b a A R"
    show "\<exists>S. ri_known_receive_raw G H T n K b l B S \<and> ri_config_orbit G H T a R l S"
      by (rule ri_known_receive_raw_orbit, fact fr, fact decl, fact orb, fact graph)
  next
    fix a :: ri_chart and A R S :: "'d ri_proc"
    assume r: "ri_known_receive_raw G H T n K b a A R" and t: "ri_known_receive_raw G H T n K b a A S"
    show "R = S" by (rule ri_known_receive_raw_unique, fact r, fact t)
  qed
qed

lemma ri_known_receive_exists_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes fr: "n \<notin> dom G" and decl: "ri_ref_kind G H b = Some K"
    and X: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>!Y. ri_known_receive G H T n K b X Y"
proof -
  have ex: "\<exists>Y. ri_known_receive G H T n K b X Y" by (rule ri_known_receive_total, fact fr, fact decl, fact X)
  from ex obtain Y where y: "ri_known_receive G H T n K b X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y], fact y)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_known_receive G H T n K b X Z"
    show "Z = Y" by (rule ri_known_receive_unique, fact z, fact y)
  qed
qed

lemma ri_known_receive_alpha:
  assumes alpha: "ri_name_res_alpha G H T K n X m U"
    and dis: "ri_known_receive G H T n K b X Y"
  shows "ri_known_receive G H T m K b U Y"
proof -
  note fr = ri_name_res_alpha_parts(1)[OF alpha]
  note fm = ri_name_res_alpha_parts(2)[OF alpha]
  note act = ri_name_res_alpha_parts(3)[OF alpha]
  note decl = dis[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct1]
  from act obtain c P d p where iso: "ri_world_iso (G(n := Some K)) H (G(m := Some K)) H (ri_single_move n m) id"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and d: "ri_chart_ok (G(m := Some K)) H d"
    and real: "ri_iso_realizes (G(n := Some K)) H (ri_single_move n m) id c d p"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class (G(m := Some K)) H T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have dq: "ri_config_rep (G(m := Some K)) H T d (p \<bullet> P)"
    by (rule ri_iso_config_rep, fact iso, fact cp, fact d, fact real)
  have ex: "\<exists>R. ri_known_receive_raw G H T n K b c P R \<and> ri_config_rep G H T c R \<and> Y = ri_config_class G H T c R"
    by (rule ri_known_receive_rep, fact dis, fact cp, fact xx)
  from ex obtain R where graph: "ri_known_receive_raw G H T n K b c P R"
    and cr: "ri_config_rep G H T c R" and yy: "Y = ri_config_class G H T c R" by (elim exE conjE)
  have refresh: "ri_chart_refresh G H T c d p" by (rule ri_name_res_realization_base_refresh(1), fact fr, fact real)
  have pn: "p \<bullet> n = m" by (rule ri_name_res_realization_base_refresh(2), fact fr, fact real)
  have sc: "ri_sc (ri_chart_env (G(m := Some K)) H d) T (p \<bullet> P) (p \<bullet> P)"
    by (rule ri_sc.SCRef, rule ri_config_rep_proc, fact dq)
  have ex2: "\<exists>S. ri_known_receive_raw G H T m K b d (p \<bullet> P) S \<and> ri_config_orbit G H T c R d S"
    by (rule ri_known_receive_raw_move, fact fr, fact fm, fact decl, fact cp, fact dq, fact refresh, fact pn, fact sc, fact graph)
  from ex2 obtain S where gs: "ri_known_receive_raw G H T m K b d (p \<bullet> P) S"
    and orb: "ri_config_orbit G H T c R d S" by (elim exE conjE)
  have same: "ri_config_class G H T c R = ri_config_class G H T d S"
    by (rule ri_config_class_eq[THEN iffD2], fact cr, rule ri_config_orbit_rep(2), fact orb, fact orb)
  have y: "Y = ri_config_class G H T d S" by (rule trans, fact yy, fact same)
  show ?thesis unfolding uu y by (rule ri_known_receiveI, fact fm, fact decl, fact dq, fact gs)
qed

lemma ri_known_receive_alpha_iff:
  assumes alpha: "ri_name_res_alpha G H T K n X m U"
  shows "ri_known_receive G H T n K b X Y \<longleftrightarrow> ri_known_receive G H T m K b U Y"
proof (rule iffI)
  assume h: "ri_known_receive G H T n K b X Y"
  show "ri_known_receive G H T m K b U Y" by (rule ri_known_receive_alpha, fact alpha, fact h)
next
  assume h: "ri_known_receive G H T m K b U Y"
  have rev_alpha: "ri_name_res_alpha G H T K m U n X" by (rule ri_name_res_alpha_sym, fact alpha)
  show "ri_known_receive G H T n K b X Y" by (rule ri_known_receive_alpha, fact rev_alpha, fact h)
qed

end
