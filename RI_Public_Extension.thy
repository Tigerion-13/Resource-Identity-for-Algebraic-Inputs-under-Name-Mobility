theory RI_Public_Extension
  imports RI_Chart_Extension
begin

text \<open>Public-Extension-Signature: refresh away from the entire enlarged
public domain before weakening. The two choices need not use the same
permutation outside the old declared coordinates.\<close>

lemma ri_chart_refresh_public_shrink:
  assumes e: "ri_ctx_extends G J" and r: "ri_chart_refresh J H T c d p"
  shows "ri_chart_refresh G H T c d p"
proof -
  have sub: "dom G \<subseteq> dom J" by (rule ri_ctx_extension_domain, rule e)
  note b = r[unfolded ri_chart_refresh_def, THEN conjunct1]
  have names: "\<forall>a\<in>dom G. p \<bullet> a = a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom G"
    have aj: "a \<in> dom J" by (rule subsetD, rule sub, rule a)
    show "p \<bullet> a = a" by (rule bspec, fact b[unfolded ri_base_fixes_def, THEN conjunct1], rule aj)
  qed
  have base: "ri_base_fixes p G T" unfolding ri_base_fixes_def
    by (rule conjI, rule names, fact b[unfolded ri_base_fixes_def, THEN conjunct2])
  show ?thesis unfolding ri_chart_refresh_def
    by (rule conjI, rule base, fact r[unfolded ri_chart_refresh_def, THEN conjunct2])
qed

lemma ri_config_public_rep:
  assumes rep: "ri_config_rep G H T c P" and ext: "ri_ctx_extends G J"
    and fj: "finite (dom J)" and chart: "ri_chart_ok J H c"
  shows "ri_config_rep J H T c P"
proof -
  have world: "ri_world_wf J H T"
    by (rule ri_world_ext_public, rule ri_config_rep_world, rule rep, rule fj)
  have fe: "finite (dom (ri_chart_env J H c))"
    by (rule ri_chart_env_finite, rule fj, rule ri_world_finite_parts(2), rule world)
  have ft: "finite (dom T)" by (rule ri_world_finite_parts(3), rule world)
  have ge: "ri_ctx_extends (ri_chart_env G H c) (ri_chart_env J H c)"
    by (rule ri_chart_public_env_extends, rule ext, rule chart)
  have te: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have wf: "ri_proc_wf (ri_chart_env J H c) T P"
    by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, rule rep,
        rule fe, rule ft, rule ge, rule te)
  show ?thesis unfolding ri_config_rep_def
    by (rule conjI, rule world, rule conjI, rule chart, rule wf)
qed

lemma ri_config_public_orbit:
  fixes G J :: "'d::fs ri_nctx"
  assumes orb: "ri_config_orbit G H T c P d Q" and ext: "ri_ctx_extends G J"
    and fj: "finite (dom J)" and c: "ri_chart_ok J H c" and d: "ri_chart_ok J H d"
  shows "ri_config_orbit J H T c P d Q"
proof -
  have cp: "ri_config_rep G H T c P" by (rule ri_config_orbit_rep(1), rule orb)
  have dq: "ri_config_rep G H T d Q" by (rule ri_config_orbit_rep(2), rule orb)
  have cpj: "ri_config_rep J H T c P" by (rule ri_config_public_rep, rule cp, rule ext, rule fj, rule c)
  have dqj: "ri_config_rep J H T d Q" by (rule ri_config_public_rep, rule dq, rule ext, rule fj, rule d)
  have world: "ri_world_wf J H T" by (rule ri_config_rep_world, rule cpj)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule world)
  have ex: "\<exists>p. ri_chart_refresh J H T c d p"
    by (rule ri_chart_refresh_exists, rule fh, rule c, rule d)
  from ex obtain p where p: "ri_chart_refresh J H T c d p" by (elim exE)
  have small: "ri_chart_refresh G H T c d p"
    by (rule ri_chart_refresh_public_shrink, rule ext, rule p)
  have dc: "ri_chart_ok G H d" by (rule ri_config_rep_chart, rule dq)
  have pp: "ri_config_orbit G H T c P d (p \<bullet> P)"
    by (rule ri_config_refresh_rep, rule cp, rule dc, rule small)
  have same: "ri_config_orbit G H T d (p \<bullet> P) d Q"
    by (rule ri_config_orbit_trans, rule ri_config_orbit_sym, rule pp, rule orb)
  have sc: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) Q"
    by (rule ri_config_orbit_same_chart, rule same)
  have fe: "finite (dom (ri_chart_env J H d))" by (rule ri_chart_env_finite, rule fj, rule fh)
  have ft: "finite (dom T)" by (rule ri_world_finite_parts(3), rule world)
  have ge: "ri_ctx_extends (ri_chart_env G H d) (ri_chart_env J H d)"
    by (rule ri_chart_public_env_extends, rule ext, rule d)
  have te: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have scj: "ri_sc (ri_chart_env J H d) T (p \<bullet> P) Q"
    by (rule ri_sc_weaken, rule sc, rule fe, rule ft, rule ge, rule te)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule cpj, rule conjI, rule dqj, rule exI[where x=p], rule conjI, rule p, rule scj)
qed

text \<open>Graph of extension on configuration classes. A graph rather than
an arbitrary total choice exposes the carrier and finiteness conditions.
Totality and single-valuedness below certify the intended map.\<close>

type_synonym 'd ri_conf_class = "(ri_chart \<times> 'd ri_proc) set"

definition ri_public_extension :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_nctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_public_extension G H T J X Y \<longleftrightarrow>
    ri_ctx_extends G J \<and> finite (dom J) \<and>
    (\<exists>c P. ri_config_rep G H T c P \<and> ri_chart_ok J H c \<and>
      X = ri_config_class G H T c P \<and> Y = ri_config_class J H T c P)"

lemma ri_public_extension_total:
  fixes G J :: "'d::fs ri_nctx"
  assumes x: "X \<in> ri_config_carrier G H T" and ext: "ri_ctx_extends G J" and fj: "finite (dom J)"
  shows "\<exists>Y. ri_public_extension G H T J X Y"
proof -
  have ex: "\<exists>c P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P"
    using x unfolding ri_config_carrier_def by simp
  from ex obtain c P where cp: "ri_config_rep G H T c P" and X: "X = ri_config_class G H T c P"
    by (elim exE conjE)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, rule cp)
  have charts: "\<exists>d. ri_chart_ok J H d" by (rule ri_chart_exists, rule fj, rule fh)
  from charts obtain d where d: "ri_chart_ok J H d" by (elim exE)
  have old: "ri_chart_ok G H d" by (rule ri_chart_public_shrink, rule ext, rule d)
  have exq: "\<exists>Q. ri_config_orbit G H T c P d Q" by (rule ri_config_common_chart, rule cp, rule old)
  from exq obtain Q where orb: "ri_config_orbit G H T c P d Q" by (elim exE)
  have dq: "ri_config_rep G H T d Q" by (rule ri_config_orbit_rep(2), rule orb)
  have eq: "ri_config_class G H T c P = ri_config_class G H T d Q"
    by (rule ri_config_class_eq[THEN iffD2], rule cp, rule dq, rule orb)
  have X': "X = ri_config_class G H T d Q" by (rule trans, rule X, rule eq)
  show ?thesis unfolding ri_public_extension_def
    by (rule exI[where x="ri_config_class J H T d Q"], rule conjI, rule ext,
        rule conjI, rule fj, rule exI[where x=d], rule exI[where x=Q], rule conjI, rule dq,
        rule conjI, rule d, rule conjI, rule X', rule refl)
qed

lemma ri_public_extension_unique:
  assumes y: "ri_public_extension G H T J X Y" and z: "ri_public_extension G H T J X Z"
  shows "Y = Z"
proof -
  from y obtain c P where ext: "ri_ctx_extends G J" and fj: "finite (dom J)"
    and cp: "ri_config_rep G H T c P" and c: "ri_chart_ok J H c"
    and x: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class J H T c P"
    unfolding ri_public_extension_def by (elim conjE exE)
  from z obtain d Q where dq: "ri_config_rep G H T d Q" and d: "ri_chart_ok J H d"
    and x': "X = ri_config_class G H T d Q" and zz: "Z = ri_config_class J H T d Q"
    unfolding ri_public_extension_def by (elim conjE exE)
  have eq: "ri_config_class G H T c P = ri_config_class G H T d Q"
    by (rule trans, rule x[symmetric], rule x')
  have orb: "ri_config_orbit G H T c P d Q"
    by (rule ri_config_class_eq[THEN iffD1], rule cp, rule dq, rule eq)
  have new: "ri_config_orbit J H T c P d Q"
    by (rule ri_config_public_orbit, rule orb, rule ext, rule fj, rule c, rule d)
  have same: "ri_config_class J H T c P = ri_config_class J H T d Q"
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), rule new,
        rule ri_config_orbit_rep(2), rule new, rule new)
  show ?thesis by (rule trans, rule yy, rule trans, rule same, rule zz[symmetric])
qed

lemma ri_public_extension_target:
  assumes y: "ri_public_extension G H T J X Y"
  shows "Y \<in> ri_config_carrier J H T"
proof -
  from y obtain c P where ext: "ri_ctx_extends G J" and fj: "finite (dom J)"
    and cp: "ri_config_rep G H T c P" and c: "ri_chart_ok J H c"
    and yy: "Y = ri_config_class J H T c P"
    unfolding ri_public_extension_def by (elim conjE exE)
  have rep: "ri_config_rep J H T c P" by (rule ri_config_public_rep, rule cp, rule ext, rule fj, rule c)
  show ?thesis unfolding yy by (rule ri_config_class_member, rule rep)
qed

lemma ri_public_extension_exists_unique:
  assumes x: "X \<in> ri_config_carrier G H T" and ext: "ri_ctx_extends G J" and fj: "finite (dom J)"
  shows "\<exists>!Y. ri_public_extension G H T J X Y"
proof -
  have ex: "\<exists>Y. ri_public_extension G H T J X Y"
    by (rule ri_public_extension_total, rule x, rule ext, rule fj)
  from ex obtain Y where y: "ri_public_extension G H T J X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y])
    show "ri_public_extension G H T J X Y" by (rule y)
  next
    fix Z assume z: "ri_public_extension G H T J X Z"
    show "Z = Y" by (rule ri_public_extension_unique, rule z, rule y)
  qed
qed

end
