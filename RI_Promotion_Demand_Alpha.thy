theory RI_Promotion_Demand_Alpha
  imports RI_Supplied_Demand_World_Completion RI_Promotion_Extension_Naturality RI_Demand_World_Lifting
begin

text \<open>Promotion preserves the actual joint witness on shared normalized
charts. Unlike a world isomorphism it changes the reference tag, but
not the concrete name, process, or value-binder permutation.\<close>
lemma ri_prom_option_invol:
  "map_option (ri_prom_ref n h) (map_option (ri_prom_ref n h) a) = a"
  by (cases a) simp_all

lemma ri_prom_option_eq_iff:
  "(map_option (ri_prom_ref n h) a = map_option (ri_prom_ref n h) b) \<longleftrightarrow> a = b"
proof (rule iffI)
  assume eq_at: "map_option (ri_prom_ref n h) a = map_option (ri_prom_ref n h) b"
  have twice: "map_option (ri_prom_ref n h) (map_option (ri_prom_ref n h) a) =
    map_option (ri_prom_ref n h) (map_option (ri_prom_ref n h) b)"
    by (rule arg_cong[where f="map_option (ri_prom_ref n h)"], fact eq_at)
  show "a = b" by (fact twice[unfolded ri_prom_option_invol])
next
  assume eq_at: "a = b"
  show "map_option (ri_prom_ref n h) a = map_option (ri_prom_ref n h) b"
    unfolding eq_at by (rule refl)
qed

lemma ri_prom_joint_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and ca: "c h = n" and ba: "b h = n"
    and co: "ri_chart_ok (G(n := Some K)) H c" and bo: "ri_chart_ok (G(n := Some K)) H b"
  shows "ri_demand_joint_move (G(n := Some K)) H T c d b e p \<longleftrightarrow>
    ri_demand_joint_move G (H(h := Some K)) T c (ri_prom_demand n h d) b (ri_prom_demand n h e) p"
proof -
  have ce: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact nf, fact hf, fact ca, fact co)
  have be: "ri_chart_env G (H(h := Some K)) b = ri_chart_env (G(n := Some K)) H b"
    by (rule ri_prom_chart_env, fact nf, fact hf, fact ba, fact bo)
  have refs_eq: "(\<forall>u\<in>ri_refs (G(n := Some K)) H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u) \<longleftrightarrow>
      (\<forall>u\<in>ri_refs G (H(h := Some K)). p \<bullet> ri_realize_ref c u = ri_realize_ref b u)"
  proof (rule iffI)
    assume old_refs: "\<forall>u\<in>ri_refs (G(n := Some K)) H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u"
    show "\<forall>u\<in>ri_refs G (H(h := Some K)). p \<bullet> ri_realize_ref c u = ri_realize_ref b u"
    proof (rule ballI)
      fix u :: ri_reference
      assume u_mem: "u \<in> ri_refs G (H(h := Some K))"
      have old_mem: "ri_prom_ref n h u \<in> ri_refs (G(n := Some K)) H"
        using u_mem ri_prom_ref_mem[OF nf hf, where u="ri_prom_ref n h u" and K=K] by simp
      have eq_at: "p \<bullet> ri_realize_ref c (ri_prom_ref n h u) = ri_realize_ref b (ri_prom_ref n h u)"
        by (rule bspec, fact old_refs, fact old_mem)
      show "p \<bullet> ri_realize_ref c u = ri_realize_ref b u"
        by (fact eq_at[unfolded ri_prom_ref_realize[where c=c and h=h and n=n, OF ca]
          ri_prom_ref_realize[where c=b and h=h and n=n, OF ba]])
    qed
  next
    assume new_refs: "\<forall>u\<in>ri_refs G (H(h := Some K)). p \<bullet> ri_realize_ref c u = ri_realize_ref b u"
    show "\<forall>u\<in>ri_refs (G(n := Some K)) H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u"
    proof (rule ballI)
      fix u :: ri_reference
      assume u_mem: "u \<in> ri_refs (G(n := Some K)) H"
      have new_mem: "ri_prom_ref n h u \<in> ri_refs G (H(h := Some K))"
        by (rule ri_prom_ref_mem[OF nf hf, THEN iffD2], fact u_mem)
      have eq_at: "p \<bullet> ri_realize_ref c (ri_prom_ref n h u) = ri_realize_ref b (ri_prom_ref n h u)"
        by (rule bspec, fact new_refs, fact new_mem)
      show "p \<bullet> ri_realize_ref c u = ri_realize_ref b u"
        by (fact eq_at[unfolded ri_prom_ref_realize[where c=c and h=h and n=n, OF ca]
          ri_prom_ref_realize[where c=b and h=h and n=n, OF ba]])
    qed
  qed
  have rows_eq: "(\<forall>z. ri_prom_demand n h e (p \<bullet> z) = ri_prom_demand n h d z) = (\<forall>z. e (p \<bullet> z) = d z)"
    unfolding ri_prom_demand_def by (simp only: ri_prom_option_eq_iff)
  show ?thesis unfolding ri_demand_joint_move_def ce be rows_eq refs_eq by (rule refl)
qed

lemma ri_prom_dres_rep_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and ca: "c h = n"
  shows "ri_dres_rep (G(n := Some K)) H T d c P \<longleftrightarrow>
    ri_dres_rep G (H(h := Some K)) T (ri_prom_demand n h d) c P"
  unfolding ri_dres_rep_def ri_prom_demand_ok_iff[OF nf hf] ri_prom_demand_target[OF nf hf]
  by (simp only: ri_prom_rep_iff[where G=G and H=H and K=K and c=c and n=n and h=h, OF nf hf ca])

lemma ri_prom_dres_orbit_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and ca: "c h = n" and ba: "b h = n"
    and aa: "ri_dres_rep (G(n := Some K)) H T d c P" and bb: "ri_dres_rep (G(n := Some K)) H T e b Q"
  shows "ri_dres_orbit (G(n := Some K)) H T d c P e b Q \<longleftrightarrow>
    ri_dres_orbit G (H(h := Some K)) T (ri_prom_demand n h d) c P (ri_prom_demand n h e) b Q"
proof -
  have co: "ri_chart_ok (G(n := Some K)) H c" by (rule ri_config_rep_chart, rule ri_dres_rep_parts(2), fact aa)
  have bo: "ri_chart_ok (G(n := Some K)) H b" by (rule ri_config_rep_chart, rule ri_dres_rep_parts(2), fact bb)
  have be: "ri_chart_env G (H(h := Some K)) b = ri_chart_env (G(n := Some K)) H b"
    by (rule ri_prom_chart_env, fact nf, fact hf, fact ba, fact bo)
  have joint_eq: "\<And>p. ri_demand_joint_move (G(n := Some K)) H T c d b e p \<longleftrightarrow>
    ri_demand_joint_move G (H(h := Some K)) T c (ri_prom_demand n h d) b (ri_prom_demand n h e) p"
    by (rule ri_prom_joint_iff, fact nf, fact hf, fact ca, fact ba, fact co, fact bo)
  have ar: "ri_dres_rep G (H(h := Some K)) T (ri_prom_demand n h d) c P"
    by (rule ri_prom_dres_rep_iff[THEN iffD1], fact nf, fact hf, fact ca, fact aa)
  have br: "ri_dres_rep G (H(h := Some K)) T (ri_prom_demand n h e) b Q"
    by (rule ri_prom_dres_rep_iff[THEN iffD1], fact nf, fact hf, fact ba, fact bb)
  show ?thesis unfolding ri_dres_orbit_def be ri_prom_demand_target[OF nf hf]
    by (simp only: aa bb ar br joint_eq)
qed

lemma ri_prom_demand_alpha_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes dd: "ri_sem_demand_ok (G(n := Some K)) H T d"
    and ee: "ri_sem_demand_ok (G(n := Some K)) H T e"
    and ax: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U"
    and ay: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T e) n h K Y V"
  shows "ri_demand_res_alpha (G(n := Some K)) H T d X e Y \<longleftrightarrow>
    ri_demand_res_alpha G (H(h := Some K)) T (ri_prom_demand n h d) U (ri_prom_demand n h e) V"
proof -
  from ax obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and ca: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H (ri_sem_demand_target (G(n := Some K)) H T d) c P"
    and xx: "X = ri_config_class (G(n := Some K)) H (ri_sem_demand_target (G(n := Some K)) H T d) c P"
    and uu: "U = ri_config_class G (H(h := Some K)) (ri_sem_demand_target (G(n := Some K)) H T d) c P"
    unfolding ri_promotion_def by (elim conjE exE)
  from ay obtain b Q where ba: "b h = n"
    and bq: "ri_config_rep (G(n := Some K)) H (ri_sem_demand_target (G(n := Some K)) H T e) b Q"
    and yy: "Y = ri_config_class (G(n := Some K)) H (ri_sem_demand_target (G(n := Some K)) H T e) b Q"
    and vv: "V = ri_config_class G (H(h := Some K)) (ri_sem_demand_target (G(n := Some K)) H T e) b Q"
    unfolding ri_promotion_def by (elim conjE exE)
  have aa: "ri_dres_rep (G(n := Some K)) H T d c P" unfolding ri_dres_rep_def by (rule conjI, fact dd, fact cp)
  have bb: "ri_dres_rep (G(n := Some K)) H T e b Q" unfolding ri_dres_rep_def by (rule conjI, fact ee, fact bq)
  have ar: "ri_dres_rep G (H(h := Some K)) T (ri_prom_demand n h d) c P"
    by (rule ri_prom_dres_rep_iff[THEN iffD1], fact nf, fact hf, fact ca, fact aa)
  have br: "ri_dres_rep G (H(h := Some K)) T (ri_prom_demand n h e) b Q"
    by (rule ri_prom_dres_rep_iff[THEN iffD1], fact nf, fact hf, fact ba, fact bb)
  have left_eq: "ri_demand_res_alpha (G(n := Some K)) H T d X e Y \<longleftrightarrow> ri_dres_orbit (G(n := Some K)) H T d c P e b Q"
    unfolding xx yy by (rule ri_demand_res_alpha_rep, fact aa, fact bb)
  have right_eq0: "ri_demand_res_alpha G (H(h := Some K)) T (ri_prom_demand n h d)
    (ri_config_class G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d)) c P)
    (ri_prom_demand n h e) (ri_config_class G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h e)) b Q)
    \<longleftrightarrow> ri_dres_orbit G (H(h := Some K)) T (ri_prom_demand n h d) c P (ri_prom_demand n h e) b Q"
    by (rule ri_demand_res_alpha_rep, fact ar, fact br)
  have right_eq: "ri_demand_res_alpha G (H(h := Some K)) T (ri_prom_demand n h d) U (ri_prom_demand n h e) V
    \<longleftrightarrow> ri_dres_orbit G (H(h := Some K)) T (ri_prom_demand n h d) c P (ri_prom_demand n h e) b Q"
    unfolding uu vv by (fact right_eq0[unfolded ri_prom_demand_target[OF nf hf]])
  show ?thesis unfolding left_eq right_eq by (rule ri_prom_dres_orbit_iff, fact nf, fact hf, fact ca, fact ba, fact aa, fact bb)
qed

end
