theory RI_Demand_Residual_World
  imports RI_Demand_World_Alpha
begin

lemma ri_demand_res_carrier_intro:
  assumes d: "ri_sem_demand_ok G H T d"
    and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
  shows "ri_demand_res_class G H T d X \<in> ri_demand_res_carrier G H T"
  unfolding ri_demand_res_carrier_def mem_Collect_eq
  by (rule exI[where x=d], rule exI[where x=X], rule conjI, fact d, rule conjI, fact x, rule refl)

lemma ri_demand_res_member_parts:
  assumes c: "C \<in> ri_demand_res_carrier G H T" and m: "(d,X) \<in> C"
  shows "ri_sem_demand_ok G H T d"
    and "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    and "C = ri_demand_res_class G H T d X"
proof -
  from c obtain e Y where e: "ri_sem_demand_ok G H T e"
    and y: "Y \<in> ri_config_carrier G H (ri_sem_demand_target G H T e)"
    and eq: "C = ri_demand_res_class G H T e Y"
    unfolding ri_demand_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have alpha: "ri_demand_res_alpha G H T e Y d X"
    by (fact m[unfolded eq ri_demand_res_class_def mem_Collect_eq split_conv])
  from alpha obtain a A b B where orb: "ri_dres_orbit G H T e a A d b B"
    and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) b B"
    unfolding ri_demand_res_alpha_def by (elim exE conjE)
  have rep: "ri_dres_rep G H T d b B" by (rule ri_dres_orbit_parts(2), fact orb)
  show d: "ri_sem_demand_ok G H T d" by (rule ri_dres_rep_parts(1), fact rep)
  show X: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    unfolding x by (rule ri_config_class_member, rule ri_dres_rep_parts(2), fact rep)
  show "C = ri_demand_res_class G H T d X" unfolding eq
    by (rule ri_demand_res_class_eq[THEN iffD2], fact e, fact y, fact d, fact X, fact alpha)
qed

lemma ri_demand_res_class_self:
  assumes d: "ri_sem_demand_ok G H T d" and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
  shows "(d,X) \<in> ri_demand_res_class G H T d X"
proof -
  have a: "ri_demand_res_alpha G H T d X d X" by (rule ri_demand_res_alpha_refl, fact d, fact x)
  show ?thesis unfolding ri_demand_res_class_def by (simp only: mem_Collect_eq split_conv a)
qed

text \<open>Transport is a graph on the dependent quotient, not a choice of
binder matching. The value environment in the configuration action is
that of the source demand (literally equal to the transported one).\<close>
definition ri_demand_res_world :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow>
  (ri_handle \<Rightarrow> ri_handle) \<Rightarrow> 'd ri_demand_res_class_type \<Rightarrow> 'd ri_demand_res_class_type \<Rightarrow> bool" where
  "ri_demand_res_world G H T J L f g C D \<longleftrightarrow>
    (\<exists>d X U. ri_sem_demand_ok G H T d \<and>
      ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U \<and>
      C = ri_demand_res_class G H T d X \<and>
      D = ri_demand_res_class J L T (ri_iso_demand f g d) U)"

lemma ri_demand_res_worldI:
  assumes d: "ri_sem_demand_ok G H T d"
    and act: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
  shows "ri_demand_res_world G H T J L f g (ri_demand_res_class G H T d X)
    (ri_demand_res_class J L T (ri_iso_demand f g d) U)"
  unfolding ri_demand_res_world_def
  by (rule exI[where x=d], rule exI[where x=X], rule exI[where x=U], rule conjI, fact d,
      rule conjI, fact act, rule conjI, rule refl, rule refl)

lemma ri_demand_res_world_carriers:
  assumes act: "ri_demand_res_world G H T J L f g C D"
  shows "C \<in> ri_demand_res_carrier G H T" and "D \<in> ri_demand_res_carrier J L T"
proof -
  from act obtain d X U where d: "ri_sem_demand_ok G H T d"
    and a: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    and c: "C = ri_demand_res_class G H T d X"
    and e: "D = ri_demand_res_class J L T (ri_iso_demand f g d) U"
    unfolding ri_demand_res_world_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" by (fact a[unfolded ri_world_action_def, THEN conjunct1])
  have dt: "ri_sem_demand_target J L T (ri_iso_demand f g d) = ri_sem_demand_target G H T d"
    by (rule ri_iso_demand_target, fact iso, fact d)
  show "C \<in> ri_demand_res_carrier G H T" unfolding c
    by (rule ri_demand_res_carrier_intro, fact d, rule ri_world_action_source, fact a)
  have u: "U \<in> ri_config_carrier J L (ri_sem_demand_target J L T (ri_iso_demand f g d))"
    unfolding dt by (rule ri_world_action_target, fact a)
  show "D \<in> ri_demand_res_carrier J L T" unfolding e
    by (rule ri_demand_res_carrier_intro, rule ri_iso_demand_ok, fact iso, fact d, fact u)
qed

lemma ri_demand_res_world_total:
  assumes iso: "ri_world_iso G H J L f g" and c: "C \<in> ri_demand_res_carrier G H T"
  shows "\<exists>D. ri_demand_res_world G H T J L f g C D"
proof -
  from c obtain d X where d: "ri_sem_demand_ok G H T d"
    and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    and eq: "C = ri_demand_res_class G H T d X"
    unfolding ri_demand_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ex: "\<exists>U. ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    by (rule ri_world_action_total, fact iso, fact x)
  from ex obtain U where a: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U" by (elim exE)
  show ?thesis unfolding eq by (rule exI[where x="ri_demand_res_class J L T (ri_iso_demand f g d) U"],
      rule ri_demand_res_worldI, fact d, fact a)
qed

lemma ri_demand_res_world_unique:
  assumes a: "ri_demand_res_world G H T J L f g C D" and b: "ri_demand_res_world G H T J L f g C E"
  shows "D = E"
proof -
  from a obtain d X U where d: "ri_sem_demand_ok G H T d"
    and ax: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    and c: "C = ri_demand_res_class G H T d X" and deq: "D = ri_demand_res_class J L T (ri_iso_demand f g d) U"
    unfolding ri_demand_res_world_def by (elim exE conjE)
  from b obtain e Y V where e: "ri_sem_demand_ok G H T e"
    and ay: "ri_world_action G H (ri_sem_demand_target G H T e) J L f g Y V"
    and c': "C = ri_demand_res_class G H T e Y" and eeq: "E = ri_demand_res_class J L T (ri_iso_demand f g e) V"
    unfolding ri_demand_res_world_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" by (fact ax[unfolded ri_world_action_def, THEN conjunct1])
  have eq: "ri_demand_res_class G H T d X = ri_demand_res_class G H T e Y"
    by (rule trans, fact c[symmetric], fact c')
  have alpha: "ri_demand_res_alpha G H T d X e Y"
    by (rule ri_demand_res_class_eq[THEN iffD1], fact d, rule ri_world_action_source, fact ax,
        fact e, rule ri_world_action_source, fact ay, fact eq)
  have moved: "ri_demand_res_alpha J L T (ri_iso_demand f g d) U (ri_iso_demand f g e) V"
    by (rule ri_demand_res_alpha_world, fact alpha, fact ax, fact ay)
  have dt: "ri_sem_demand_target J L T (ri_iso_demand f g d) = ri_sem_demand_target G H T d"
    by (rule ri_iso_demand_target, fact iso, fact d)
  have et: "ri_sem_demand_target J L T (ri_iso_demand f g e) = ri_sem_demand_target G H T e"
    by (rule ri_iso_demand_target, fact iso, fact e)
  have u: "U \<in> ri_config_carrier J L (ri_sem_demand_target J L T (ri_iso_demand f g d))"
    unfolding dt by (rule ri_world_action_target, fact ax)
  have v: "V \<in> ri_config_carrier J L (ri_sem_demand_target J L T (ri_iso_demand f g e))"
    unfolding et by (rule ri_world_action_target, fact ay)
  show ?thesis unfolding deq eeq
    by (rule ri_demand_res_class_eq[THEN iffD2], rule ri_iso_demand_ok, fact iso, fact d, fact u,
        rule ri_iso_demand_ok, fact iso, fact e, fact v, fact moved)
qed

lemma ri_demand_res_world_exists_unique:
  assumes iso: "ri_world_iso G H J L f g" and c: "C \<in> ri_demand_res_carrier G H T"
  shows "\<exists>!D. ri_demand_res_world G H T J L f g C D"
proof -
  from ri_demand_res_world_total[OF iso c] obtain D where d: "ri_demand_res_world G H T J L f g C D" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=D], fact d)
    fix E assume e: "ri_demand_res_world G H T J L f g C E"
    show "E = D" by (rule ri_demand_res_world_unique, fact e, fact d)
  qed
qed

lemma ri_demand_res_world_member:
  assumes act: "ri_demand_res_world G H T J L f g C D" and mem: "(d,X) \<in> C"
  shows "\<exists>U. ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U \<and>
    (ri_iso_demand f g d,U) \<in> D"
proof -
  from act obtain e Y V where a0: "ri_world_action G H (ri_sem_demand_target G H T e) J L f g Y V"
    unfolding ri_demand_res_world_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" by (fact a0[unfolded ri_world_action_def, THEN conjunct1])
  have c: "C \<in> ri_demand_res_carrier G H T" by (rule ri_demand_res_world_carriers(1), fact act)
  note parts = ri_demand_res_member_parts[OF c mem]
  have ex: "\<exists>U. ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    by (rule ri_world_action_total, fact iso, fact parts(2))
  from ex obtain U where a: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U" by (elim exE)
  have moved: "ri_demand_res_world G H T J L f g C (ri_demand_res_class J L T (ri_iso_demand f g d) U)"
    unfolding parts(3) by (rule ri_demand_res_worldI, fact parts(1), fact a)
  have eq: "D = ri_demand_res_class J L T (ri_iso_demand f g d) U"
    by (rule ri_demand_res_world_unique, fact act, fact moved)
  have dt: "ri_sem_demand_target J L T (ri_iso_demand f g d) = ri_sem_demand_target G H T d"
    by (rule ri_iso_demand_target, fact iso, fact parts(1))
  have u: "U \<in> ri_config_carrier J L (ri_sem_demand_target J L T (ri_iso_demand f g d))"
    unfolding dt by (rule ri_world_action_target, fact a)
  have m: "(ri_iso_demand f g d,U) \<in> D" unfolding eq
    by (rule ri_demand_res_class_self, rule ri_iso_demand_ok, fact iso, fact parts(1), fact u)
  show ?thesis by (rule exI[where x=U], rule conjI, fact a, fact m)
qed

lemma ri_demand_res_world_inverse:
  assumes act: "ri_demand_res_world G H T J L f g C D"
  shows "ri_demand_res_world J L T G H (inv_into (dom G) f) (inv_into (dom H) g) D C"
proof -
  from act obtain d X U where d: "ri_sem_demand_ok G H T d"
    and a: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    and c: "C = ri_demand_res_class G H T d X"
    and e: "D = ri_demand_res_class J L T (ri_iso_demand f g d) U"
    unfolding ri_demand_res_world_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" by (fact a[unfolded ri_world_action_def, THEN conjunct1])
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  have dt: "ri_sem_demand_target J L T (ri_iso_demand f g d) = ri_sem_demand_target G H T d"
    by (rule ri_iso_demand_target, fact iso, fact d)
  have rev_act: "ri_world_action J L (ri_sem_demand_target J L T (ri_iso_demand f g d)) G H ?f ?g U X"
    unfolding dt by (rule ri_world_action_inverse, fact a)
  have inv: "ri_iso_demand ?f ?g (ri_iso_demand f g d) = d"
    by (rule ri_iso_demand_inverse, fact iso, fact d)
  have rev_res: "ri_demand_res_world J L T G H ?f ?g (ri_demand_res_class J L T (ri_iso_demand f g d) U)
    (ri_demand_res_class G H T (ri_iso_demand ?f ?g (ri_iso_demand f g d)) X)"
    by (rule ri_demand_res_worldI, rule ri_iso_demand_ok, fact iso, fact d, fact rev_act)
  show ?thesis unfolding c e by (fact rev_res[unfolded inv])
qed

lemma ri_demand_res_world_injective:
  assumes a: "ri_demand_res_world G H T J L f g C D" and b: "ri_demand_res_world G H T J L f g E D"
  shows "C = E"
proof -
  have ac: "ri_demand_res_world J L T G H (inv_into (dom G) f) (inv_into (dom H) g) D C"
    by (rule ri_demand_res_world_inverse, fact a)
  have ae: "ri_demand_res_world J L T G H (inv_into (dom G) f) (inv_into (dom H) g) D E"
    by (rule ri_demand_res_world_inverse, fact b)
  show ?thesis by (rule ri_demand_res_world_unique, fact ac, fact ae)
qed

end
