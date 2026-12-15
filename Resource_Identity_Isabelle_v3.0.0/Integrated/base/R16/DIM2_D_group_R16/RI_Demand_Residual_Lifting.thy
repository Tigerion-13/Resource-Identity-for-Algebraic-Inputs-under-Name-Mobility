theory RI_Demand_Residual_Lifting
  imports RI_Demand_Alpha_Discharge
begin

text \<open>The joint witness factors into a prescribed value-only
renaming and a chart refresh on well-typed derivatives. This identifies
the joint orbit with the base-fixing alpha transport of FV157.\<close>
lemma ri_demand_joint_factor:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e j Q"
    and m: "ri_demand_joint_move G H T c d j e p"
  shows "\<exists>s q. ri_value_only_perm s \<and> ri_demand_joint_move G H T c d c e s \<and>
    (\<forall>z\<in>dom d. s \<bullet> z = p \<bullet> z) \<and> ri_chart_refresh G H T c j q \<and> p \<bullet> P = q \<bullet> (s \<bullet> P)"
proof -
  note cp = ri_dres_rep_parts(2)[OF a]
  note jq = ri_dres_rep_parts(2)[OF b]
  note d = ri_dres_rep_parts(1)[OF a]
  note e = ri_dres_rep_parts(1)[OF b]
  have rows: "\<And>z. z \<in> dom d \<Longrightarrow> e (p \<bullet> z) = d z"
  proof -
    fix z :: ri_vvar assume "z \<in> dom d"
    show "e (p \<bullet> z) = d z" by (rule spec, rule ri_demand_joint_parts(4), fact m)
  qed
  have ex: "\<exists>s. ri_demand_joint_move G H T c d c e s \<and> ri_value_only_perm s \<and> (\<forall>z\<in>dom d. s \<bullet> z = p \<bullet> z)"
    by (rule ri_demand_joint_prescribed[where r="\<lambda>z::ri_vvar. p \<bullet> z"], fact d, fact e, rule ri_demand_joint_bijection, fact m, rule rows, assumption)
  from ex obtain s where sm: "ri_demand_joint_move G H T c d c e s" and so: "ri_value_only_perm s"
    and at: "\<forall>z\<in>dom d. s \<bullet> z = p \<bullet> z" by (elim exE conjE)
  have fh: "finite (dom H)" by (fact ri_config_rep_world[OF cp, unfolded ri_world_wf_def, THEN conjunct2, THEN conjunct1])
  have ex: "\<exists>q. ri_chart_refresh G H T c j q"
    by (rule ri_chart_refresh_exists, fact fh, rule ri_config_rep_chart, fact cp, rule ri_config_rep_chart, fact jq)
  from ex obtain q where qr: "ri_chart_refresh G H T c j q" by (elim exE)
  have eq: "p \<bullet> P = (q + s) \<bullet> P"
  proof (rule ri_perm_agree_typed_proc)
    show "ri_proc_wf (ri_chart_env G H c) (ri_sem_demand_target G H T d) P" by (rule ri_config_rep_proc, fact cp)
  next
    fix x :: ri_name assume x: "x \<in> dom (ri_chart_env G H c)"
    have sx: "s \<bullet> x = x" by (rule spec[where x=x], fact so[unfolded ri_value_only_perm_def, THEN conjunct1])
    have px: "p \<bullet> x = q \<bullet> x" by (rule ri_demand_joint_names_agree, fact m, fact qr, fact x)
    show "p \<bullet> x = (q + s) \<bullet> x" by (simp only: permute_plus sx px)
  next
    fix x :: ri_vvar assume x: "x \<in> dom (ri_sem_demand_target G H T d)"
    have dd: "dom (ri_sem_demand_target G H T d) = dom T \<union> dom d"
      by (rule ri_sem_demand_target_dom, rule ri_config_rep_chart, fact cp, fact d)
    have sx: "s \<bullet> x = p \<bullet> x"
    proof (rule UnE[OF x[unfolded dd]])
      assume old: "x \<in> dom T"
      have ss: "s \<bullet> x = x" by (rule bspec, rule ri_demand_joint_parts(2), fact sm, fact old)
      have pp: "p \<bullet> x = x" by (rule bspec, rule ri_demand_joint_parts(2), fact m, fact old)
      show ?thesis by (rule trans, fact ss, fact pp[symmetric])
    next
      assume binder_mem: "x \<in> dom d"
      show ?thesis by (rule bspec, fact at, fact binder_mem)
    qed
    have qq: "q \<bullet> (s \<bullet> x) = s \<bullet> x" by (rule ri_chart_refresh_value_fixed, fact qr)
    show "p \<bullet> x = (q + s) \<bullet> x" unfolding permute_plus qq by (fact sx[symmetric])
  qed
  have eq': "p \<bullet> P = q \<bullet> (s \<bullet> P)" by (fact eq[unfolded permute_plus])
  show ?thesis by (rule exI[where x=s], rule exI[where x=q], rule conjI, fact so, rule conjI, fact sm, rule conjI, fact at, rule conjI, fact qr, fact eq')
qed

lemma ri_demand_alpha_providers:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes m: "ri_demand_joint_move G H T c d j e p" and r: "ri_chart_refresh G H T c j q"
    and d: "ri_sem_demand_ok G H T d" and sub: "set zs \<subseteq> dom d"
  shows "(ri_demand_providers (ri_realize_demand j e) (ri_supply_move p u) (map (\<lambda>z. p \<bullet> z) zs) :: 'd ri_proc) =
    q \<bullet> ri_demand_providers (ri_realize_demand c d) u zs"
  using sub
proof (induction zs)
  case Nil show ?case by (simp only: ri_demand_providers_def list.map ri_test_list.simps ri_proc.perm_simps)
next
  case (Cons z zs)
  have mem: "z \<in> dom d" using Cons.prems by simp
  have tl: "set zs \<subseteq> dom d" using Cons.prems by simp
  obtain v where dv: "d z = Some v" using mem unfolding dom_def by (cases "d z") auto
  have ev: "e (p \<bullet> z) = Some v"
  proof -
    have at: "e (p \<bullet> z) = d z" by (rule spec, rule ri_demand_joint_parts(4), fact m)
    show ?thesis by (fact at[unfolded dv])
  qed
  have ref_mem: "v \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact d, fact dv)
  have coord: "q \<bullet> ri_realize_ref c v = ri_realize_ref j v" by (rule ri_chart_refresh_ref, fact r, fact ref_mem)
  have payload: "q \<bullet> u z = u z" by (rule ri_name_only_expr, fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  have ih: "(ri_demand_providers (ri_realize_demand j e) (ri_supply_move p u) (map (\<lambda>z. p \<bullet> z) zs) :: 'd ri_proc) = q \<bullet> ri_demand_providers (ri_realize_demand c d) u zs"
    by (rule Cons.IH, fact tl)
  have hd: "(RIPVOut (the (ri_realize_demand j e (p \<bullet> z))) (ri_supply_move p u (p \<bullet> z)) :: 'd ri_proc) = q \<bullet> RIPVOut (the (ri_realize_demand c d z)) (u z)"
    unfolding ri_realize_demand_def dv ev ri_supply_move_at by (simp add: ri_proc.perm_simps coord payload)
  show ?case unfolding list.map ri_demand_providers_def ri_test_list.simps ri_proc.perm_simps
    by (rule arg_cong2[where f=RIPPar], fact hd[unfolded ri_proc.perm_simps], fact ih[unfolded ri_demand_providers_def])
qed

text \<open>Transport of the actual process LTS and the dependent residual.
No transition is inferred merely from equality of demand subjects.\<close>
lemma ri_demand_joint_lts:
  assumes m: "ri_demand_joint_move G H T c d j e p" and d: "ri_sem_demand_ok G H T d"
    and st: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
  shows "ri_lts k (ri_chart_env G H j) T (p \<bullet> P) (RIADemand (ri_realize_demand j e)) (p \<bullet> Q)"
proof -
  have raw: "ri_lts k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P) (ri_action_move p (RIADemand (ri_realize_demand c d))) (p \<bullet> Q)"
    by (rule ri_lts_move_forward, fact st)
  show ?thesis by (fact raw[unfolded ri_demand_joint_parts(1)[OF m] ri_demand_joint_base_values[OF m] ri_action_move.simps ri_demand_joint_realize[OF m d]])
qed

lemma ri_sem_demand_step_alpha:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes st: "ri_sem_demand_class_step k G H T X d Y" and a: "ri_demand_res_alpha G H T d Y e Z"
  shows "ri_sem_demand_class_step k G H T X e Z"
proof -
  from st obtain c P Q where d: "ri_sem_demand_ok G H T d" and cp: "ri_config_rep G H T c P"
    and x: "X = ri_config_class G H T c P" and step: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    unfolding ri_sem_demand_class_step_def by (elim conjE exE)
  from a obtain b A j B where orb: "ri_dres_orbit G H T d b A e j B"
    and yy: "Y = ri_config_class G H (ri_sem_demand_target G H T d) b A"
    and z: "Z = ri_config_class G H (ri_sem_demand_target G H T e) j B"
    unfolding ri_demand_res_alpha_def by (elim exE conjE)
  have cq: "ri_config_rep G H (ri_sem_demand_target G H T d) c Q" by (rule ri_sem_demand_endpoint, fact cp, fact d, fact step)
  have eq: "ri_config_class G H (ri_sem_demand_target G H T d) c Q = ri_config_class G H (ri_sem_demand_target G H T d) b A"
    by (rule trans, fact y[symmetric], fact yy)
  have co: "ri_config_orbit G H (ri_sem_demand_target G H T d) c Q b A"
    by (rule ri_config_class_eq[THEN iffD1], fact cq, rule ri_dres_rep_parts(2), rule ri_dres_orbit_parts(1), fact orb, fact eq)
  have jo: "ri_dres_orbit G H T d c Q e j B"
    by (rule ri_dres_orbit_trans, rule ri_dres_orbit_config, fact d, fact co, fact orb)
  from jo obtain p where jb: "ri_dres_rep G H T e j B" and m: "ri_demand_joint_move G H T c d j e p"
    and sc: "ri_sc (ri_chart_env G H j) (ri_sem_demand_target G H T e) (p \<bullet> Q) B"
    unfolding ri_dres_orbit_def by (elim conjE exE)
  have cj: "ri_chart_ok G H j" by (rule ri_config_rep_chart, rule ri_dres_rep_parts(2), fact jb)
  have e: "ri_sem_demand_ok G H T e" by (rule ri_dres_rep_parts(1), fact jb)
  have fh: "finite (dom H)" by (fact ri_config_rep_world[OF cp, unfolded ri_world_wf_def, THEN conjunct2, THEN conjunct1])
  have ex: "\<exists>q. ri_chart_refresh G H T c j q"
    by (rule ri_chart_refresh_exists, fact fh, rule ri_config_rep_chart, fact cp, fact cj)
  from ex obtain q where r: "ri_chart_refresh G H T c j q" by (elim exE)
  have eqp: "p \<bullet> P = q \<bullet> P" by (rule ri_demand_joint_base_proc, fact m, fact r, rule ri_config_rep_proc, fact cp)
  have source: "ri_config_orbit G H T c P j (p \<bullet> P)" unfolding eqp
    by (rule ri_config_refresh_rep, fact cp, fact cj, fact r)
  have xeq: "X = ri_config_class G H T j (p \<bullet> P)" unfolding x
    by (rule ri_config_class_eq[THEN iffD2], fact cp, rule ri_config_orbit_rep(2), fact source, fact source)
  have moved: "ri_lts k (ri_chart_env G H j) T (p \<bullet> P) (RIADemand (ri_realize_demand j e)) (p \<bullet> Q)"
    by (rule ri_demand_joint_lts, fact m, fact d, fact step)
  have post: "ri_sc (ri_action_nctx (ri_chart_env G H j) (RIADemand (ri_realize_demand j e)))
       (ri_action_vctx (ri_chart_env G H j) T (RIADemand (ri_realize_demand j e))) (p \<bullet> Q) B"
    unfolding ri_action_nctx.simps ri_action_vctx.simps ri_sem_demand_target_realize[OF cj e] by (fact sc)
  have last_step: "ri_lts k (ri_chart_env G H j) T (p \<bullet> P) (RIADemand (ri_realize_demand j e)) B"
    by (rule ri_boundary_lts_cong, fact moved, rule ri_sc.SCRef, rule ri_lts_source, fact moved, fact post)
  show ?thesis unfolding ri_sem_demand_class_step_def
    by (rule conjI, fact e, rule exI[where x=j], rule exI[where x="p \<bullet> P"], rule exI[where x=B], rule conjI,
        rule ri_config_orbit_rep(2), fact source, rule conjI, fact xeq, rule conjI, fact last_step, fact z)
qed

definition ri_demand_res_step :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_demand_res_class_type \<Rightarrow> bool" where
  "ri_demand_res_step k G H T X C \<longleftrightarrow> (\<exists>d Y. ri_sem_demand_class_step k G H T X d Y \<and> C = ri_demand_res_class G H T d Y)"

lemma ri_demand_res_step_target:
  assumes st: "ri_demand_res_step k G H T X C"
  shows "C \<in> ri_demand_res_carrier G H T"
proof -
  from st obtain d Y where st: "ri_sem_demand_class_step k G H T X d Y" and eq: "C = ri_demand_res_class G H T d Y"
    unfolding ri_demand_res_step_def by (elim exE conjE)
  from st obtain c P Q where d: "ri_sem_demand_ok G H T d" and cp: "ri_config_rep G H T c P"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    unfolding ri_sem_demand_class_step_def by (elim exE conjE)
  have yy: "Y \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)" unfolding y
    by (rule ri_config_class_member, rule ri_sem_demand_endpoint, fact cp, fact d, fact step)
  show ?thesis unfolding ri_demand_res_carrier_def mem_Collect_eq
    by (rule exI[where x=d], rule exI[where x=Y], rule conjI, fact d, rule conjI, fact yy, fact eq)
qed

lemma ri_demand_res_step_member:
  assumes st: "ri_demand_res_step k G H T X C" and mem: "(e,Z) \<in> C"
  shows "ri_sem_demand_class_step k G H T X e Z"
proof -
  from st obtain d Y where st: "ri_sem_demand_class_step k G H T X d Y" and eq: "C = ri_demand_res_class G H T d Y"
    unfolding ri_demand_res_step_def by (elim exE conjE)
  have a: "ri_demand_res_alpha G H T d Y e Z" by (fact mem[unfolded eq ri_demand_res_class_def mem_Collect_eq split_conv])
  show ?thesis by (rule ri_sem_demand_step_alpha, fact st, fact a)
qed

end
