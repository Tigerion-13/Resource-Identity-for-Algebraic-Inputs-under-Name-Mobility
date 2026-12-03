theory RI_Promotion_Class
  imports RI_Promotion_Charts
begin

text \<open>Promotion uses a shared normalized chart. This is a graph
between dependent carriers; its totality, functionality and converse
are proved, not assumed. The concrete process is unchanged.\<close>
definition ri_promotion :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_name \<Rightarrow> ri_handle \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_promotion G H T n h K X Y \<longleftrightarrow>
    n \<notin> dom G \<and> h \<notin> dom H \<and>
    (\<exists>c P. c h = n \<and> ri_config_rep (G(n := Some K)) H T c P \<and>
      X = ri_config_class (G(n := Some K)) H T c P \<and>
      Y = ri_config_class G (H(h := Some K)) T c P)"

lemma ri_promotionI:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
  shows "ri_promotion G H T n h K (ri_config_class (G(n := Some K)) H T c P) (ri_config_class G (H(h := Some K)) T c P)"
  unfolding ri_promotion_def
  by (rule conjI, fact n, rule conjI, fact h, rule exI[where x=c], rule exI[where x=P],
      rule conjI, fact at, rule conjI, fact cp, rule conjI, rule refl, rule refl)

lemma ri_promotion_carriers:
  assumes g: "ri_promotion G H T n h K X Y"
  shows "X \<in> ri_config_carrier (G(n := Some K)) H T" "Y \<in> ri_config_carrier G (H(h := Some K)) T"
proof -
  from g obtain c P where n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and x: "X = ri_config_class (G(n := Some K)) H T c P"
    and y: "Y = ri_config_class G (H(h := Some K)) T c P" unfolding ri_promotion_def by (elim conjE exE)
  have target: "ri_config_rep G (H(h := Some K)) T c P" by (rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact at, fact cp)
  show "X \<in> ri_config_carrier (G(n := Some K)) H T" unfolding x by (rule ri_config_class_member, fact cp)
  show "Y \<in> ri_config_carrier G (H(h := Some K)) T" unfolding y by (rule ri_config_class_member, fact target)
qed

lemma ri_promotion_total:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and x: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>Y. ri_promotion G H T n h K X Y"
proof -
  from x obtain c P where cp: "ri_config_rep (G(n := Some K)) H T c P" and x: "X = ri_config_class (G(n := Some K)) H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  let ?d = "c(h := n)"
  have orb: "ri_config_orbit (G(n := Some K)) H T c P ?d P" by (rule ri_prom_normalize, fact cp, fact h)
  have dp: "ri_config_rep (G(n := Some K)) H T ?d P" by (rule ri_config_orbit_rep(2), fact orb)
  have eq: "ri_config_class (G(n := Some K)) H T c P = ri_config_class (G(n := Some K)) H T ?d P"
    by (rule ri_config_class_eq[THEN iffD2], fact cp, fact dp, fact orb)
  have at: "?d h = n" by (rule fun_upd_same)
  show ?thesis unfolding x eq
    by (rule exI[where x="ri_config_class G (H(h := Some K)) T ?d P"], rule ri_promotionI, fact n, fact h, fact at, fact dp)
qed

lemma ri_promotion_unique:
  assumes a: "ri_promotion G H T n h K X Y" and b: "ri_promotion G H T n h K X Z"
  shows "Y = Z"
proof -
  from a obtain c P where n: "n \<notin> dom G" and h: "h \<notin> dom H" and c: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and x: "X = ri_config_class (G(n := Some K)) H T c P"
    and y: "Y = ri_config_class G (H(h := Some K)) T c P" unfolding ri_promotion_def by (elim conjE exE)
  from b obtain d Q where d: "d h = n" and dq: "ri_config_rep (G(n := Some K)) H T d Q"
    and x': "X = ri_config_class (G(n := Some K)) H T d Q" and z: "Z = ri_config_class G (H(h := Some K)) T d Q"
    unfolding ri_promotion_def by (elim conjE exE)
  have eq: "ri_config_class (G(n := Some K)) H T c P = ri_config_class (G(n := Some K)) H T d Q" by (rule trans, fact x[symmetric], fact x')
  have orb: "ri_config_orbit (G(n := Some K)) H T c P d Q" by (rule ri_config_class_eq[THEN iffD1], fact cp, fact dq, fact eq)
  have out: "ri_config_orbit G (H(h := Some K)) T c P d Q" by (rule ri_prom_orbit_iff[THEN iffD1], fact n, fact h, fact c, fact d, fact orb)
  show ?thesis unfolding y z
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), fact out, rule ri_config_orbit_rep(2), fact out, fact out)
qed

lemma ri_promotion_rep:
  assumes g: "ri_promotion G H T n h K X Y" and cp: "ri_config_rep (G(n := Some K)) H T c P" and at: "c h = n"
    and x: "X = ri_config_class (G(n := Some K)) H T c P"
  shows "Y = ri_config_class G (H(h := Some K)) T c P"
proof -
  have n: "n \<notin> dom G" by (fact g[unfolded ri_promotion_def, THEN conjunct1])
  have h: "h \<notin> dom H" by (fact g[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have out: "ri_promotion G H T n h K X (ri_config_class G (H(h := Some K)) T c P)"
    unfolding x by (rule ri_promotionI, fact n, fact h, fact at, fact cp)
  show ?thesis by (rule ri_promotion_unique, fact g, fact out)
qed

lemma ri_promotion_exists_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and x: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>!Y. ri_promotion G H T n h K X Y"
proof -
  have ex: "\<exists>Y. ri_promotion G H T n h K X Y" by (rule ri_promotion_total, fact n, fact h, fact x)
  from ex obtain Y where y: "ri_promotion G H T n h K X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y], fact y)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_promotion G H T n h K X Z"
    show "Z = Y" by (rule ri_promotion_unique, fact z, fact y)
  qed
qed

lemma ri_promotion_injective:
  assumes a: "ri_promotion G H T n h K X Y" and b: "ri_promotion G H T n h K Z Y"
  shows "X = Z"
proof -
  from a obtain c P where n: "n \<notin> dom G" and h: "h \<notin> dom H" and c: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and x: "X = ri_config_class (G(n := Some K)) H T c P"
    and y: "Y = ri_config_class G (H(h := Some K)) T c P" unfolding ri_promotion_def by (elim conjE exE)
  from b obtain d Q where d: "d h = n" and dq: "ri_config_rep (G(n := Some K)) H T d Q"
    and z: "Z = ri_config_class (G(n := Some K)) H T d Q" and y': "Y = ri_config_class G (H(h := Some K)) T d Q"
    unfolding ri_promotion_def by (elim conjE exE)
  have cp': "ri_config_rep G (H(h := Some K)) T c P" by (rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact c, fact cp)
  have dq': "ri_config_rep G (H(h := Some K)) T d Q" by (rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact d, fact dq)
  have eq: "ri_config_class G (H(h := Some K)) T c P = ri_config_class G (H(h := Some K)) T d Q" by (rule trans, fact y[symmetric], fact y')
  have orb: "ri_config_orbit G (H(h := Some K)) T c P d Q" by (rule ri_config_class_eq[THEN iffD1], fact cp', fact dq', fact eq)
  have out: "ri_config_orbit (G(n := Some K)) H T c P d Q" by (rule ri_prom_orbit_iff[THEN iffD2], fact n, fact h, fact c, fact d, fact orb)
  show ?thesis unfolding x z by (rule ri_config_class_eq[THEN iffD2], fact cp, fact dq, fact out)
qed

lemma ri_promotion_surjective:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and y: "Y \<in> ri_config_carrier G (H(h := Some K)) T"
  shows "\<exists>X. ri_promotion G H T n h K X Y"
proof -
  from y obtain c P where cp: "ri_config_rep G (H(h := Some K)) T c P" and y: "Y = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have w: "ri_world_wf G (H(h := Some K)) T" by (rule ri_config_rep_world, fact cp)
  have fg: "finite (dom (G(n := Some K)))" by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), fact w)
  have fh: "finite (dom H)" using ri_world_finite_parts(2)[OF w] unfolding ri_scope_dom_update by simp
  have ex: "\<exists>d. ri_chart_ok (G(n := Some K)) H d" by (rule ri_chart_exists, fact fg, fact fh)
  from ex obtain d where d: "ri_chart_ok (G(n := Some K)) H d" by (elim exE)
  let ?e = "d(h := n)"
  have old: "ri_chart_ok (G(n := Some K)) H ?e" by (rule ri_prom_chart_update, fact d, fact h)
  have at: "?e h = n" by (rule fun_upd_same)
  have new: "ri_chart_ok G (H(h := Some K)) ?e" by (rule ri_prom_chart_iff[THEN iffD1], fact n, fact h, fact at, fact old)
  have exq: "\<exists>Q. ri_config_orbit G (H(h := Some K)) T c P ?e Q" by (rule ri_config_common_chart, fact cp, fact new)
  from exq obtain Q where orb: "ri_config_orbit G (H(h := Some K)) T c P ?e Q" by (elim exE)
  have eqp: "ri_config_rep G (H(h := Some K)) T ?e Q" by (rule ri_config_orbit_rep(2), fact orb)
  have source: "ri_config_rep (G(n := Some K)) H T ?e Q" by (rule ri_prom_rep_iff[THEN iffD2], fact n, fact h, fact at, fact eqp)
  have eq: "ri_config_class G (H(h := Some K)) T c P = ri_config_class G (H(h := Some K)) T ?e Q" by (rule ri_config_class_eq[THEN iffD2], fact cp, fact eqp, fact orb)
  show ?thesis unfolding y eq
    by (rule exI[where x="ri_config_class (G(n := Some K)) H T ?e Q"], rule ri_promotionI, fact n, fact h, fact at, fact source)
qed

end
