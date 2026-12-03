theory RI_Promotion_Demand_Lifting
  imports RI_Promotion_Demand_Residual
begin

text \<open>Every representative of the residual can be used to recover
its fixed-demand transition. Thus the graph witness chosen by promotion
can be used on both sides of the actual A-Demand lifting rule.\<close>
lemma ri_prom_fixed_demand_step_iff:
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
