theory RI_Promotion_Demand_Residual
  imports RI_Promotion_Demand_Alpha
begin

text \<open>The dependent carrier map is induced by promotion of the body
and reclassification of subjects. No binder ordering is chosen.\<close>
definition ri_demand_res_promote :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
