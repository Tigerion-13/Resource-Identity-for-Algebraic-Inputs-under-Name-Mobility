theory RI_Promotion_Binding_Square
  imports RI_Supplied_Demand_World_Completion
    RI_Residual_World_Extension
begin

section \<open>Promotion Demand Alpha\<close>

(* Source theory: RI_Promotion_Demand_Alpha (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and ca: "c h = n"
  shows "ri_dres_rep (G(n := Some K)) H T d c P \<longleftrightarrow>
    ri_dres_rep G (H(h := Some K)) T (ri_prom_demand n h d) c P"
  unfolding ri_dres_rep_def ri_prom_demand_ok_iff[OF nf hf] ri_prom_demand_target[OF nf hf]
  by (simp only: ri_prom_rep_iff[where G=G and H=H and K=K and c=c and n=n and h=h, OF nf hf ca])

lemma ri_prom_dres_orbit_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Promotion Demand Residual\<close>

(* Source theory: RI_Promotion_Demand_Residual (v1.1.0). Original body follows. *)

text \<open>The dependent carrier map is induced by promotion of the body
and reclassification of subjects. No binder ordering is chosen.\<close>
definition ri_demand_res_promote :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_name \<Rightarrow> ri_handle \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_demand_res_class_type \<Rightarrow> 'd ri_demand_res_class_type \<Rightarrow> bool" where
  "ri_demand_res_promote G H T n h K C D \<longleftrightarrow>
    (\<exists>d X U. ri_sem_demand_ok (G(n := Some K)) H T d \<and>
      ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U \<and>
      C = ri_demand_res_class (G(n := Some K)) H T d X \<and>
      D = ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h d) U)"

lemma ri_demand_res_promoteI:
  assumes dd: "ri_sem_demand_ok (G(n := Some K)) H T d"
    and ax: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U"
  shows "ri_demand_res_promote G H T n h K (ri_demand_res_class (G(n := Some K)) H T d X)
    (ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h d) U)"
  unfolding ri_demand_res_promote_def
  by (rule exI[where x=d], rule exI[where x=X], rule exI[where x=U], rule conjI, fact dd,
      rule conjI, fact ax, rule conjI, rule refl, rule refl)

lemma ri_demand_res_promote_carriers:
  assumes aa: "ri_demand_res_promote G H T n h K C D"
  shows "C \<in> ri_demand_res_carrier (G(n := Some K)) H T" and "D \<in> ri_demand_res_carrier G (H(h := Some K)) T"
proof -
  from aa obtain d X U where dd: "ri_sem_demand_ok (G(n := Some K)) H T d"
    and ax: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U"
    and cc: "C = ri_demand_res_class (G(n := Some K)) H T d X"
    and deq: "D = ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h d) U"
    unfolding ri_demand_res_promote_def by (elim exE conjE)
  have nf: "n \<notin> dom G" by (fact ax[unfolded ri_promotion_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (fact ax[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have dt: "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d) = ri_sem_demand_target (G(n := Some K)) H T d"
    by (rule ri_prom_demand_target, fact nf, fact hf)
  show "C \<in> ri_demand_res_carrier (G(n := Some K)) H T" unfolding cc
    by (rule ri_demand_res_carrier_intro, fact dd, rule ri_promotion_carriers(1), fact ax)
  have uu: "U \<in> ri_config_carrier G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d))"
    unfolding dt by (rule ri_promotion_carriers(2), fact ax)
  show "D \<in> ri_demand_res_carrier G (H(h := Some K)) T" unfolding deq
    by (rule ri_demand_res_carrier_intro, rule ri_prom_demand_ok_iff[THEN iffD2], fact nf, fact hf, fact dd, fact uu)
qed

lemma ri_demand_res_promote_total:
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and cc: "C \<in> ri_demand_res_carrier (G(n := Some K)) H T"
  shows "\<exists>D. ri_demand_res_promote G H T n h K C D"
proof -
  from cc obtain d X where dd: "ri_sem_demand_ok (G(n := Some K)) H T d"
    and xx: "X \<in> ri_config_carrier (G(n := Some K)) H (ri_sem_demand_target (G(n := Some K)) H T d)"
    and ceq: "C = ri_demand_res_class (G(n := Some K)) H T d X"
    unfolding ri_demand_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ex_at: "\<exists>U. ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U"
    by (rule ri_promotion_total, fact nf, fact hf, fact xx)
  from ex_at obtain U where ax: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U" by (elim exE)
  show ?thesis unfolding ceq
    by (rule exI[where x="ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h d) U"], rule ri_demand_res_promoteI, fact dd, fact ax)
qed

lemma ri_demand_res_promote_class_eq_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dd: "ri_sem_demand_ok (G(n := Some K)) H T d" and ee: "ri_sem_demand_ok (G(n := Some K)) H T e"
    and ax: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U"
    and ay: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T e) n h K Y V"
  shows "(ri_demand_res_class (G(n := Some K)) H T d X = ri_demand_res_class (G(n := Some K)) H T e Y) \<longleftrightarrow>
    (ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h d) U =
     ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h e) V)"
proof -
  have nf: "n \<notin> dom G" by (fact ax[unfolded ri_promotion_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (fact ax[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have dt: "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d) = ri_sem_demand_target (G(n := Some K)) H T d"
    by (rule ri_prom_demand_target, fact nf, fact hf)
  have et: "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h e) = ri_sem_demand_target (G(n := Some K)) H T e"
    by (rule ri_prom_demand_target, fact nf, fact hf)
  have d_new: "ri_sem_demand_ok G (H(h := Some K)) T (ri_prom_demand n h d)"
    by (rule ri_prom_demand_ok_iff[THEN iffD2], fact nf, fact hf, fact dd)
  have e_new: "ri_sem_demand_ok G (H(h := Some K)) T (ri_prom_demand n h e)"
    by (rule ri_prom_demand_ok_iff[THEN iffD2], fact nf, fact hf, fact ee)
  have uu: "U \<in> ri_config_carrier G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d))"
    unfolding dt by (rule ri_promotion_carriers(2), fact ax)
  have vv: "V \<in> ri_config_carrier G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h e))"
    unfolding et by (rule ri_promotion_carriers(2), fact ay)
  have eq_old: "ri_demand_res_class (G(n := Some K)) H T d X = ri_demand_res_class (G(n := Some K)) H T e Y \<longleftrightarrow>
      ri_demand_res_alpha (G(n := Some K)) H T d X e Y"
    by (rule ri_demand_res_class_eq, fact dd, rule ri_promotion_carriers(1), fact ax, fact ee, rule ri_promotion_carriers(1), fact ay)
  have eq_new: "ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h d) U =
    ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h e) V \<longleftrightarrow>
    ri_demand_res_alpha G (H(h := Some K)) T (ri_prom_demand n h d) U (ri_prom_demand n h e) V"
    by (rule ri_demand_res_class_eq, fact d_new, fact uu, fact e_new, fact vv)
  show ?thesis unfolding eq_old eq_new by (rule ri_prom_demand_alpha_iff, fact dd, fact ee, fact ax, fact ay)
qed

lemma ri_demand_res_promote_unique:
  assumes aa: "ri_demand_res_promote G H T n h K C D" and bb: "ri_demand_res_promote G H T n h K C E"
  shows "D = E"
proof -
  from aa obtain d X U where dd: "ri_sem_demand_ok (G(n := Some K)) H T d"
    and ax: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U"
    and c1: "C = ri_demand_res_class (G(n := Some K)) H T d X"
    and d1: "D = ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h d) U"
    unfolding ri_demand_res_promote_def by (elim exE conjE)
  from bb obtain e Y V where ee: "ri_sem_demand_ok (G(n := Some K)) H T e"
    and ay: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T e) n h K Y V"
    and c2: "C = ri_demand_res_class (G(n := Some K)) H T e Y"
    and e1: "E = ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h e) V"
    unfolding ri_demand_res_promote_def by (elim exE conjE)
  have eq_at: "ri_demand_res_class (G(n := Some K)) H T d X = ri_demand_res_class (G(n := Some K)) H T e Y"
    by (rule trans, fact c1[symmetric], fact c2)
  show ?thesis unfolding d1 e1 by (rule ri_demand_res_promote_class_eq_iff[THEN iffD1], fact dd, fact ee, fact ax, fact ay, fact eq_at)
qed

lemma ri_demand_res_promote_injective:
  assumes aa: "ri_demand_res_promote G H T n h K C D" and bb: "ri_demand_res_promote G H T n h K E D"
  shows "C = E"
proof -
  from aa obtain d X U where dd: "ri_sem_demand_ok (G(n := Some K)) H T d"
    and ax: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U"
    and c1: "C = ri_demand_res_class (G(n := Some K)) H T d X"
    and d1: "D = ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h d) U"
    unfolding ri_demand_res_promote_def by (elim exE conjE)
  from bb obtain e Y V where ee: "ri_sem_demand_ok (G(n := Some K)) H T e"
    and ay: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T e) n h K Y V"
    and e1: "E = ri_demand_res_class (G(n := Some K)) H T e Y"
    and d2: "D = ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h e) V"
    unfolding ri_demand_res_promote_def by (elim exE conjE)
  have eq_at: "ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h d) U = ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h e) V"
    by (rule trans, fact d1[symmetric], fact d2)
  show ?thesis unfolding c1 e1 by (rule ri_demand_res_promote_class_eq_iff[THEN iffD2], fact dd, fact ee, fact ax, fact ay, fact eq_at)
qed

lemma ri_demand_res_promote_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and cc: "C \<in> ri_demand_res_carrier (G(n := Some K)) H T"
  shows "\<exists>!D. ri_demand_res_promote G H T n h K C D"
proof -
  have ex_at: "\<exists>D. ri_demand_res_promote G H T n h K C D" by (rule ri_demand_res_promote_total, fact nf, fact hf, fact cc)
  from ex_at obtain D where dd: "ri_demand_res_promote G H T n h K C D" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=D], fact dd)
    fix E :: "'d ri_demand_res_class_type"
    assume ee: "ri_demand_res_promote G H T n h K C E"
    show "E = D" by (rule ri_demand_res_promote_unique, fact ee, fact dd)
  qed
qed

lemma ri_demand_res_promote_surjective:
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and dd: "D \<in> ri_demand_res_carrier G (H(h := Some K)) T"
  shows "\<exists>C. ri_demand_res_promote G H T n h K C D"
proof -
  from dd obtain e U where ee: "ri_sem_demand_ok G (H(h := Some K)) T e"
    and uu: "U \<in> ri_config_carrier G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T e)"
    and deq: "D = ri_demand_res_class G (H(h := Some K)) T e U"
    unfolding ri_demand_res_carrier_def mem_Collect_eq by (elim exE conjE)
  let ?d = "ri_prom_demand n h e"
  have inv_at: "ri_prom_demand n h ?d = e" by (rule ri_prom_demand_invol)
  have e_ok: "ri_sem_demand_ok G (H(h := Some K)) T (ri_prom_demand n h ?d)"
    unfolding inv_at by (fact ee)
  have d_ok: "ri_sem_demand_ok (G(n := Some K)) H T ?d"
    by (rule ri_prom_demand_ok_iff[THEN iffD1], fact nf, fact hf, fact e_ok)
  have dt0: "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h ?d) = ri_sem_demand_target (G(n := Some K)) H T ?d"
    by (rule ri_prom_demand_target, fact nf, fact hf)
  have dt: "ri_sem_demand_target G (H(h := Some K)) T e = ri_sem_demand_target (G(n := Some K)) H T ?d"
    by (fact dt0[unfolded inv_at])
  have ex_at: "\<exists>X. ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T ?d) n h K X U"
    by (rule ri_promotion_surjective, fact nf, fact hf, fact uu[unfolded dt])
  from ex_at obtain X where ax: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T ?d) n h K X U" by (elim exE)
  have move_at: "ri_demand_res_promote G H T n h K (ri_demand_res_class (G(n := Some K)) H T ?d X)
    (ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h ?d) U)"
    by (rule ri_demand_res_promoteI, fact d_ok, fact ax)
  show ?thesis unfolding deq by (rule exI[where x="ri_demand_res_class (G(n := Some K)) H T ?d X"], fact move_at[unfolded inv_at])
qed


section \<open>Promotion Demand Lifting\<close>

(* Source theory: RI_Promotion_Demand_Lifting (v1.1.0). Original body follows. *)

text \<open>Every representative of the residual can be used to recover
its fixed-demand transition. Thus the graph witness chosen by promotion
can be used on both sides of the actual A-Demand lifting rule.\<close>
lemma ri_prom_fixed_demand_step_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ax: "ri_promotion G H T n h K X U"
    and ay: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K Y V"
    and dd: "ri_sem_demand_ok (G(n := Some K)) H T d"
  shows "ri_sem_demand_class_step k (G(n := Some K)) H T X d Y \<longleftrightarrow>
    ri_sem_demand_class_step k G (H(h := Some K)) T U (ri_prom_demand n h d) V"
proof -
  have lab_at: "ri_nb_ok (G(n := Some K)) H T (RISNDemand d)"
    unfolding ri_nb_ok.simps by (fact dd)
  have tgt_at: "ri_promotion G H (ri_nb_target (G(n := Some K)) H T (RISNDemand d)) n h K Y V"
    unfolding ri_nb_target.simps by (fact ay)
  have eq_at: "ri_nb_class_step k (G(n := Some K)) H T X (RISNDemand d) Y \<longleftrightarrow>
    ri_nb_class_step k G (H(h := Some K)) T U (ri_prom_nb n h (RISNDemand d)) V"
    by (rule ri_prom_nb_step_iff, fact ax, fact tgt_at, fact lab_at)
  show ?thesis by (fact eq_at[unfolded ri_prom_nb.simps ri_nb_class_demand_agrees])
qed

lemma ri_demand_res_promote_member:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes act_at: "ri_demand_res_promote G H T n h K C D" and mem_at: "(d,X) \<in> C"
  shows "\<exists>U. ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U \<and>
    (ri_prom_demand n h d,U) \<in> D"
proof -
  have cc: "C \<in> ri_demand_res_carrier (G(n := Some K)) H T"
    by (rule ri_demand_res_promote_carriers(1), fact act_at)
  note parts = ri_demand_res_member_parts[OF cc mem_at]
  from act_at obtain e Y V where ay: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T e) n h K Y V"
    unfolding ri_demand_res_promote_def by (elim exE conjE)
  have nf: "n \<notin> dom G" by (fact ay[unfolded ri_promotion_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (fact ay[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have ex_at: "\<exists>U. ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U"
    by (rule ri_promotion_total, fact nf, fact hf, fact parts(2))
  from ex_at obtain U where ax: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K X U" by (elim exE)
  let ?D = "ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h d) U"
  have act_new: "ri_demand_res_promote G H T n h K C ?D" unfolding parts(3)
    by (rule ri_demand_res_promoteI, fact parts(1), fact ax)
  have eq_at: "?D = D" by (rule ri_demand_res_promote_unique, fact act_new, fact act_at)
  have d_new: "ri_sem_demand_ok G (H(h := Some K)) T (ri_prom_demand n h d)"
    by (rule ri_prom_demand_ok_iff[THEN iffD2], fact nf, fact hf, fact parts(1))
  have dt: "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d) = ri_sem_demand_target (G(n := Some K)) H T d"
    by (rule ri_prom_demand_target, fact nf, fact hf)
  have uu: "U \<in> ri_config_carrier G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d))"
    unfolding dt by (rule ri_promotion_carriers(2), fact ax)
  have mem_new: "(ri_prom_demand n h d,U) \<in> ?D" by (rule ri_demand_res_class_self, fact d_new, fact uu)
  show ?thesis by (rule exI[where x=U], rule conjI, fact ax, fact mem_new[unfolded eq_at])
qed

lemma ri_prom_demand_res_step_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes src_at: "ri_promotion G H T n h K X U"
    and tgt_at: "ri_demand_res_promote G H T n h K C D"
  shows "ri_demand_res_step k (G(n := Some K)) H T X C \<longleftrightarrow>
    ri_demand_res_step k G (H(h := Some K)) T U D"
proof -
  from tgt_at obtain d Y V where dd: "ri_sem_demand_ok (G(n := Some K)) H T d"
    and ay: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T d) n h K Y V"
    and ceq: "C = ri_demand_res_class (G(n := Some K)) H T d Y"
    and deq: "D = ri_demand_res_class G (H(h := Some K)) T (ri_prom_demand n h d) V"
    unfolding ri_demand_res_promote_def by (elim exE conjE)
  have nf: "n \<notin> dom G" by (fact ay[unfolded ri_promotion_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (fact ay[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have dt: "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d) = ri_sem_demand_target (G(n := Some K)) H T d"
    by (rule ri_prom_demand_target, fact nf, fact hf)
  have d_new: "ri_sem_demand_ok G (H(h := Some K)) T (ri_prom_demand n h d)"
    by (rule ri_prom_demand_ok_iff[THEN iffD2], fact nf, fact hf, fact dd)
  have vv: "V \<in> ri_config_carrier G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d))"
    unfolding dt by (rule ri_promotion_carriers(2), fact ay)
  have old_mem: "(d,Y) \<in> C" unfolding ceq
    by (rule ri_demand_res_class_self, fact dd, rule ri_promotion_carriers(1), fact ay)
  have new_mem: "(ri_prom_demand n h d,V) \<in> D" unfolding deq
    by (rule ri_demand_res_class_self, fact d_new, fact vv)
  have eq_at: "ri_sem_demand_class_step k (G(n := Some K)) H T X d Y \<longleftrightarrow>
    ri_sem_demand_class_step k G (H(h := Some K)) T U (ri_prom_demand n h d) V"
    by (rule ri_prom_fixed_demand_step_iff, fact src_at, fact ay, fact dd)
  show ?thesis
  proof (rule iffI)
    assume old_step: "ri_demand_res_step k (G(n := Some K)) H T X C"
    have step_at: "ri_sem_demand_class_step k (G(n := Some K)) H T X d Y"
      by (rule ri_demand_res_step_member, fact old_step, fact old_mem)
    have step_new: "ri_sem_demand_class_step k G (H(h := Some K)) T U (ri_prom_demand n h d) V"
      by (rule eq_at[THEN iffD1], fact step_at)
    show "ri_demand_res_step k G (H(h := Some K)) T U D"
      unfolding ri_demand_res_step_def deq
      by (rule exI[where x="ri_prom_demand n h d"], rule exI[where x=V], rule conjI, fact step_new, rule refl)
  next
    assume new_step: "ri_demand_res_step k G (H(h := Some K)) T U D"
    have step_at: "ri_sem_demand_class_step k G (H(h := Some K)) T U (ri_prom_demand n h d) V"
      by (rule ri_demand_res_step_member, fact new_step, fact new_mem)
    have step_old: "ri_sem_demand_class_step k (G(n := Some K)) H T X d Y"
      by (rule eq_at[THEN iffD2], fact step_at)
    show "ri_demand_res_step k (G(n := Some K)) H T X C"
      unfolding ri_demand_res_step_def ceq
      by (rule exI[where x=d], rule exI[where x=Y], rule conjI, fact step_old, rule refl)
  qed
qed


section \<open>Promotion Binding Square\<close>

(* Source theory: RI_Promotion_Binding_Square (v1.1.0). Original body follows. *)

lemma ri_prom_distinct_updates:
  assumes distinct_at: "a \<noteq> b"
  shows "(F(a := v))(b := w) = (F(b := w))(a := v)"
  by (rule ext) (auto simp: fun_upd_def distinct_at)

lemma ri_prom_move_fixed:
  assumes distinct_at: "n \<noteq> a"
  shows "(ri_single_move a b)(n := n) = ri_single_move a b"
  by (rule ext) (auto simp: fun_upd_def ri_single_move_def distinct_at)

lemma ri_prom_identity_update:
  "(id(a := a)) = id"
  by (rule ext) (auto simp: fun_upd_def)

text \<open>Both extended actions are constructed from the same base
isomorphism. Naturality then identifies the prescribed promoted body,
in either direction. No global injectivity of coordinate maps is used.\<close>
lemma ri_prom_extended_action_iff:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes iso_at: "ri_world_iso G H J L f g"
    and left_at: "ri_promotion G H T n h K X U"
    and right_at: "ri_promotion J L T n h K Y V"
  shows "ri_world_action (G(n := Some K)) H T (J(n := Some K)) L (f(n := n)) g X Y \<longleftrightarrow>
    ri_world_action G (H(h := Some K)) T J (L(h := Some K)) f (g(h := h)) U V"
proof -
  have ng: "n \<notin> dom G" by (fact left_at[unfolded ri_promotion_def, THEN conjunct1])
  have nj: "n \<notin> dom J" by (fact right_at[unfolded ri_promotion_def, THEN conjunct1])
  have hh: "h \<notin> dom H" by (fact left_at[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have hl: "h \<notin> dom L" by (fact right_at[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have pub_iso: "ri_world_iso (G(n := Some K)) H (J(n := Some K)) L (f(n := n)) g"
    by (rule ri_world_iso_public_update, fact iso_at, fact ng, fact nj)
  have han_iso: "ri_world_iso G (H(h := Some K)) J (L(h := Some K)) f (g(h := h))"
    by (rule ri_world_iso_handle_update, fact iso_at, fact hh, fact hl)
  show ?thesis
  proof (rule iffI)
    assume pub_act: "ri_world_action (G(n := Some K)) H T (J(n := Some K)) L (f(n := n)) g X Y"
    have ex_at: "\<exists>Z. ri_world_action G (H(h := Some K)) T J (L(h := Some K)) f (g(h := h)) U Z"
      by (rule ri_world_action_total, fact han_iso, rule ri_promotion_carriers(2), fact left_at)
    from ex_at obtain Z where han_act: "ri_world_action G (H(h := Some K)) T J (L(h := Some K)) f (g(h := h)) U Z" by (elim exE)
    have eq_at: "Z = V" by (rule ri_promotion_world_naturality, fact left_at, fact pub_act, fact han_act, fact right_at)
    show "ri_world_action G (H(h := Some K)) T J (L(h := Some K)) f (g(h := h)) U V" by (fact han_act[unfolded eq_at])
  next
    assume han_act: "ri_world_action G (H(h := Some K)) T J (L(h := Some K)) f (g(h := h)) U V"
    have ex_at: "\<exists>Z. ri_world_action (G(n := Some K)) H T (J(n := Some K)) L (f(n := n)) g X Z"
      by (rule ri_world_action_total, fact pub_iso, rule ri_promotion_carriers(1), fact left_at)
    from ex_at obtain Z where pub_act: "ri_world_action (G(n := Some K)) H T (J(n := Some K)) L (f(n := n)) g X Z" by (elim exE)
    have ex_prom: "\<exists>W. ri_promotion J L T n h K Z W"
      by (rule ri_promotion_total, fact nj, fact hl, rule ri_world_action_target, fact pub_act)
    from ex_prom obtain W where z_prom: "ri_promotion J L T n h K Z W" by (elim exE)
    have eq_at: "V = W" by (rule ri_promotion_world_naturality, fact left_at, fact pub_act, fact han_act, fact z_prom)
    have z_at: "ri_promotion J L T n h K Z V" by (fact z_prom[unfolded eq_at[symmetric]])
    have body_eq: "Z = Y" by (rule ri_promotion_injective, fact z_at, fact right_at)
    show "ri_world_action (G(n := Some K)) H T (J(n := Some K)) L (f(n := n)) g X Y" by (fact pub_act[unfolded body_eq])
  qed
qed

end
