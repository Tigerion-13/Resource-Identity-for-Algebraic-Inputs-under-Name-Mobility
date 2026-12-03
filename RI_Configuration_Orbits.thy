theory RI_Configuration_Orbits
  imports RI_Chart_Refresh
begin

text \<open>FV157 Configuration-Orbit. The equivalence is on well-typed
representatives, not on all HOL pairs. Quotient classes are represented
by sets of equivalent well-formed pairs (with the world as a parameter).
No canonical chart is selected.\<close>
definition ri_config_rep where
  "ri_config_rep G H T c P \<longleftrightarrow>
    ri_world_wf G H T \<and> ri_chart_ok G H c \<and> ri_proc_wf (ri_chart_env G H c) T P"

definition ri_config_orbit where
  "ri_config_orbit G H T c P d Q \<longleftrightarrow>
    ri_config_rep G H T c P \<and> ri_config_rep G H T d Q \<and>
    (\<exists>p. ri_chart_refresh G H T c d p \<and> ri_sc (ri_chart_env G H d) T (p \<bullet> P) Q)"

lemma ri_config_rep_chart:
  "ri_config_rep G H T c P \<Longrightarrow> ri_chart_ok G H c"
  unfolding ri_config_rep_def by (rule conjunct2[THEN conjunct1])
lemma ri_config_rep_proc:
  "ri_config_rep G H T c P \<Longrightarrow> ri_proc_wf (ri_chart_env G H c) T P"
  unfolding ri_config_rep_def by (rule conjunct2[THEN conjunct2])
lemma ri_config_rep_world:
  "ri_config_rep G H T c P \<Longrightarrow> ri_world_wf G H T"
  unfolding ri_config_rep_def by (rule conjunct1)

lemma ri_config_orbit_rep:
  assumes h: "ri_config_orbit G H T c P d Q"
  shows "ri_config_rep G H T c P" and "ri_config_rep G H T d Q"
proof -
  show "ri_config_rep G H T c P" by (fact h[unfolded ri_config_orbit_def, THEN conjunct1])
  show "ri_config_rep G H T d Q" by (fact h[unfolded ri_config_orbit_def, THEN conjunct2, THEN conjunct1])
qed

lemma ri_config_orbit_refl:
  assumes h: "ri_config_rep G H T c P"
  shows "ri_config_orbit G H T c P c P"
proof -
  have sc: "ri_sc (ri_chart_env G H c) T (0 \<bullet> P) P"
    unfolding permute_zero by (rule ri_sc.SCRef, rule ri_config_rep_proc, rule h)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule h, rule conjI, rule h, rule exI[where x=0],
        rule conjI, rule ri_chart_refresh_zero, rule sc)
qed

lemma ri_config_refresh_sc:
  assumes r: "ri_chart_refresh G H T c d p" and c: "ri_chart_ok G H c" and d: "ri_chart_ok G H d"
    and sc: "ri_sc (ri_chart_env G H c) T P Q"
  shows "ri_sc (ri_chart_env G H d) T (p \<bullet> P) (p \<bullet> Q)"
proof -
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d" by (rule ri_chart_refresh_env, rule r, rule c, rule d)
  have t: "p \<bullet> T = T" by (rule ri_base_contexts_fixed(2), fact r[unfolded ri_chart_refresh_def, THEN conjunct1])
  have moved: "ri_sc (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_sc_perm_forward, rule sc)
  show ?thesis by (fact moved[unfolded env t])
qed

lemma ri_config_orbit_sym:
  assumes h: "ri_config_orbit G H T c P d Q"
  shows "ri_config_orbit G H T d Q c P"
proof -
  from h obtain p where cp: "ri_config_rep G H T c P" and dq: "ri_config_rep G H T d Q"
    and r: "ri_chart_refresh G H T c d p" and s: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have inv: "ri_chart_refresh G H T d c (-p)" by (rule ri_chart_refresh_inverse, rule r)
  have moved: "ri_sc (ri_chart_env G H c) T ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> Q)"
    by (rule ri_config_refresh_sc, rule inv, rule ri_config_rep_chart, rule dq,
        rule ri_config_rep_chart, rule cp, rule s)
  have sc: "ri_sc (ri_chart_env G H c) T ((-p) \<bullet> Q) P"
    by (rule ri_sc.SCSym, fact moved[unfolded permute_minus_cancel])
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule dq, rule conjI, rule cp, rule exI[where x="-p"], rule conjI, rule inv, rule sc)
qed

lemma ri_config_orbit_trans:
  assumes h: "ri_config_orbit G H T c P d Q" and j: "ri_config_orbit G H T d Q e R"
  shows "ri_config_orbit G H T c P e R"
proof -
  from h obtain p where cp: "ri_config_rep G H T c P" and dq: "ri_config_rep G H T d Q"
    and r: "ri_chart_refresh G H T c d p" and s: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  from j obtain q where er: "ri_config_rep G H T e R" and r': "ri_chart_refresh G H T d e q"
    and s': "ri_sc (ri_chart_env G H e) T (q \<bullet> Q) R"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have rr: "ri_chart_refresh G H T c e (q + p)" by (rule ri_chart_refresh_plus, rule r, rule r')
  have move: "ri_sc (ri_chart_env G H e) T (q \<bullet> (p \<bullet> P)) (q \<bullet> Q)"
    by (rule ri_config_refresh_sc, rule r', rule ri_config_rep_chart, rule dq,
        rule ri_config_rep_chart, rule er, rule s)
  have comp: "ri_sc (ri_chart_env G H e) T ((q + p) \<bullet> P) R"
    unfolding permute_plus by (rule ri_sc.SCTrans, rule move, rule s')
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule cp, rule conjI, rule er, rule exI[where x="q + p"], rule conjI, rule rr, rule comp)
qed

lemma ri_config_orbit_same_chart:
  assumes h: "ri_config_orbit G H T c P c Q"
  shows "ri_sc (ri_chart_env G H c) T P Q"
proof -
  from h obtain p where cp: "ri_config_rep G H T c P" and r: "ri_chart_refresh G H T c c p"
    and sc: "ri_sc (ri_chart_env G H c) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have names: "\<forall>a\<in>dom (ri_chart_env G H c). p \<bullet> a = a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom (ri_chart_env G H c)"
    have im: "a \<in> ri_realize_ref c ` ri_refs G H" by (fact a[unfolded ri_chart_ref_image[symmetric]])
    from im obtain u where u: "u \<in> ri_refs G H" and eq: "a = ri_realize_ref c u" by (elim imageE)
    show "p \<bullet> a = a" unfolding eq by (rule ri_chart_refresh_ref, rule r, rule u)
  qed
  have vars: "\<forall>x\<in>dom T. p \<bullet> x = x"
    by (fact r[unfolded ri_chart_refresh_def, THEN conjunct1, unfolded ri_base_fixes_def, THEN conjunct2])
  have fixed: "ri_base_fixes p (ri_chart_env G H c) T" unfolding ri_base_fixes_def
    by (rule conjI, rule names, rule vars)
  have pp: "p \<bullet> P = P" by (rule ri_base_proc_fixed, rule fixed, rule ri_config_rep_proc, rule cp)
  show ?thesis by (fact sc[unfolded pp])
qed

lemma ri_config_orbit_sc:
  assumes h: "ri_config_rep G H T c P" and sc: "ri_sc (ri_chart_env G H c) T P Q"
  shows "ri_config_orbit G H T c P c Q"
proof -
  have cq: "ri_config_rep G H T c Q" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, rule h, rule conjI, rule ri_config_rep_chart, rule h,
        rule ri_sc_target, rule sc)
  have ss: "ri_sc (ri_chart_env G H c) T (0 \<bullet> P) Q" unfolding permute_zero by (rule sc)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule h, rule conjI, rule cq, rule exI[where x=0], rule conjI, rule ri_chart_refresh_zero, rule ss)
qed

lemma ri_config_refresh_rep:
  assumes h: "ri_config_rep G H T c P" and d: "ri_chart_ok G H d"
    and r: "ri_chart_refresh G H T c d p"
  shows "ri_config_orbit G H T c P d (p \<bullet> P)"
proof -
  have sc: "ri_sc (ri_chart_env G H c) T P P" by (rule ri_sc.SCRef, rule ri_config_rep_proc, rule h)
  have moved: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) (p \<bullet> P)"
    by (rule ri_config_refresh_sc, rule r, rule ri_config_rep_chart, rule h, rule d, rule sc)
  have dp: "ri_config_rep G H T d (p \<bullet> P)" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, rule h, rule conjI, rule d, rule ri_sc_target, rule moved)
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule h, rule conjI, rule dp, rule exI[where x=p], rule conjI, rule r, rule moved)
qed

lemma ri_config_common_chart:
  assumes h: "ri_config_rep G H T c P" and d: "ri_chart_ok G H d"
  shows "\<exists>Q. ri_config_orbit G H T c P d Q"
proof -
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, rule h)
  have fh: "finite (dom H)" by (fact world[unfolded ri_world_wf_def, THEN conjunct2, THEN conjunct1])
  have ex: "\<exists>p. ri_chart_refresh G H T c d p"
    by (rule ri_chart_refresh_exists, rule fh, rule ri_config_rep_chart, rule h, rule d)
  from ex obtain p where p: "ri_chart_refresh G H T c d p" by (elim exE)
  show ?thesis by (rule exI[where x="p \<bullet> P"], rule ri_config_refresh_rep, rule h, rule d, rule p)
qed

definition ri_config_class where
  "ri_config_class G H T c P = {(d,Q). ri_config_orbit G H T c P d Q}"

definition ri_config_carrier where
  "ri_config_carrier G H T = {X. \<exists>c P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P}"

lemma ri_config_class_eq:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and dq: "ri_config_rep G H T d Q"
  shows "ri_config_class G H T c P = ri_config_class G H T d Q \<longleftrightarrow> ri_config_orbit G H T c P d Q"
proof (rule iffI)
  assume eq: "ri_config_class G H T c P = ri_config_class G H T d Q"
  have rr: "ri_config_orbit G H T d Q d Q" by (rule ri_config_orbit_refl, rule dq)
  have mem: "(d,Q) \<in> ri_config_class G H T d Q" unfolding ri_config_class_def using rr by simp
  have mem': "(d,Q) \<in> ri_config_class G H T c P" unfolding eq by (fact mem)
  show "ri_config_orbit G H T c P d Q" using mem' unfolding ri_config_class_def by simp
next
  assume r: "ri_config_orbit G H T c P d Q"
  show "ri_config_class G H T c P = ri_config_class G H T d Q"
  proof (rule set_eqI)
    fix z :: "ri_chart \<times> 'd ri_proc"
    obtain e R where z: "z = (e,R)" by (cases z) auto
    have eq: "ri_config_orbit G H T c P e R \<longleftrightarrow> ri_config_orbit G H T d Q e R"
    proof (rule iffI)
      assume s: "ri_config_orbit G H T c P e R"
      show "ri_config_orbit G H T d Q e R"
        by (rule ri_config_orbit_trans, rule ri_config_orbit_sym, rule r, rule s)
    next
      assume s: "ri_config_orbit G H T d Q e R"
      show "ri_config_orbit G H T c P e R" by (rule ri_config_orbit_trans, rule r, rule s)
    qed
    show "(z \<in> ri_config_class G H T c P) = (z \<in> ri_config_class G H T d Q)"
      unfolding z ri_config_class_def by (simp only: mem_Collect_eq split_conv eq)
  qed
qed

lemma ri_config_class_member:
  assumes h: "ri_config_rep G H T c P"
  shows "ri_config_class G H T c P \<in> ri_config_carrier G H T"
  unfolding ri_config_carrier_def using h by auto

end
