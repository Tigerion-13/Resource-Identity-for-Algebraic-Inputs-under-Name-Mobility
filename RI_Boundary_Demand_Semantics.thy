theory RI_Boundary_Demand_Semantics
  imports RI_Boundary_SC_Residual RI_Value_Substitution_Congruence
begin

text \<open>Change the external assignment at its declared demand coordinates,
without changing the primitive, the demand label, or its derivative.
The original full substitution graph is retained as the comparison graph.\<close>
lemma ri_boundary_demand_maps_equiv:
  assumes ok: "ri_demand_ok G T d"
    and sem: "\<And>z a D. d z = Some a \<Longrightarrow> G a = Some (RIValueKind D) \<Longrightarrow> ri_value_eq T D (u z) (v z)"
  shows "ri_vmaps_equiv (ri_demand_target G T d) T
    (ri_demand_subst (dom d) u) (ri_demand_subst (dom d) v)"
proof (unfold ri_vmaps_equiv_def, intro allI impI)
  fix z D assume dec: "ri_demand_target G T d z = Some D"
  show "ri_value_eq T D (ri_demand_subst (dom d) u z) (ri_demand_subst (dom d) v z)"
  proof (cases "d z")
    case None
    have no: "z \<notin> dom d" using None by (simp add: dom_def)
    have at: "ri_demand_target G T d z = T z" by (rule ri_demand_target_old[OF no])
    have old: "T z = Some D" by (fact dec[unfolded at])
    have adm: "ri_value_adm T (RI_X z) D" by (rule ri_value_adm.Var, rule old)
    show ?thesis unfolding ri_demand_subst_def by (simp only: no if_False, rule ri_value_eq_self, rule adm)
  next
    case (Some a)
    have mem: "z \<in> dom d" using Some by (simp add: dom_def)
    obtain E where a: "G a = Some (RIValueKind E)" using ok Some unfolding ri_demand_ok_def by blast
    have target: "ri_demand_target G T d z = Some E" by (rule ri_demand_target_new[where G=G and T=T and d=d and z=z and a=a and D=E], rule Some, rule a)
    have eq: "E = D" using target dec by simp
    have a': "G a = Some (RIValueKind D)" by (fact a[unfolded eq])
    have ev: "ri_value_eq T D (u z) (v z)" by (rule sem, rule Some, rule a')
    show ?thesis unfolding ri_demand_subst_def by (simp only: mem if_True, rule ev)
  qed
qed

lemma ri_boundary_demand_replace:
  assumes ok: "ri_demand_ok G T d"
    and pay: "ri_demand_assignment G T d v"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    and sem: "\<And>z a D. d z = Some a \<Longrightarrow> G a = Some (RIValueKind D) \<Longrightarrow> ri_value_eq T D (v z) (u z)"
  shows "\<exists>W. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) v) A W \<and> ri_sc G T W R"
proof -
  have wf: "ri_proc_wf G (ri_demand_target G T d) A" by (rule ri_proc_subst_source[OF graph])
  have dst: "ri_proc_wf G T R" by (rule ri_proc_subst_target[OF graph])
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[OF dst, THEN conjunct2])
  obtain W where w: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) v) A W"
    using ri_demand_full_total[OF ok pay wf ft] by (elim exE)
  have eq: "ri_vmaps_equiv (ri_demand_target G T d) T (ri_demand_subst (dom d) v) (ri_demand_subst (dom d) u)"
  proof (rule ri_boundary_demand_maps_equiv[OF ok])
    fix z a D assume at: "d z = Some a" and dec: "G a = Some (RIValueKind D)"
    show "ri_value_eq T D (v z) (u z)" by (rule sem[OF at dec])
  qed
  have sc: "ri_sc G T W R" by (rule ri_proc_subst_value_cong[OF w graph eq])
  show ?thesis by (rule exI[where x=W], rule conjI, rule w, rule sc)
qed

end
