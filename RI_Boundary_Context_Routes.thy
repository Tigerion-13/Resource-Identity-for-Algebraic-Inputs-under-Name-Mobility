theory RI_Boundary_Context_Routes
  imports RI_Boundary_Primitive_Record
begin

text \<open>Lift the given route, not an arbitrary route between the
plugged endpoints. Each side component uses its actual identity route.\<close>
fun ri_context_route :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow> ri_boundary_route \<Rightarrow> ri_boundary_route" where
  "ri_context_route [] M = M"
| "ri_context_route (RIAParL R # C) M =
    ri_route_prefix [RIBLeft] [RIBLeft] (ri_context_route C M) \<union>
    ri_route_prefix [RIBRight] [RIBRight] (ri_route_id (ri_output_positions R))"
| "ri_context_route (RIAParR R # C) M =
    ri_route_prefix [RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions R)) \<union>
    ri_route_prefix [RIBRight] [RIBRight] (ri_context_route C M)"
| "ri_context_route (RIANew n K # C) M =
    ri_route_prefix [RIBBody] [RIBBody] (ri_context_route C M)"

lemma ri_act_plug_route:
  assumes ctx: "ri_act_wf G T C H U" and h: "ri_sc_route H U P Q c M"
  shows "\<exists>d. ri_sc_route G T (ri_act_plug C P) (ri_act_plug C Q) d (ri_context_route C M)"
  using ctx h
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps ri_context_route.simps
    by (rule exI, rule AHole.prems)
next
  case (ALeft G T C H U R)
  obtain d where d: "ri_sc_route G T (ri_act_plug C P) (ri_act_plug C Q) d (ri_context_route C M)"
    using ALeft.IH[OF ALeft.prems] by (elim exE)
  show ?case unfolding ri_act_plug.simps ri_context_route.simps
    by (rule exI, rule ri_sc_route.SCPar, rule d, rule ri_sc_route.SCRef, rule ALeft.hyps(2))
next
  case (ARight G T R C H U)
  obtain d where d: "ri_sc_route G T (ri_act_plug C P) (ri_act_plug C Q) d (ri_context_route C M)"
    using ARight.IH[OF ARight.prems] by (elim exE)
  show ?case unfolding ri_act_plug.simps ri_context_route.simps
    by (rule exI, rule ri_sc_route.SCPar, rule ri_sc_route.SCRef, rule ARight.hyps(1), rule d)
next
  case (ANew G T n K C H U)
  obtain d where d: "ri_sc_route (G(n := Some K)) T (ri_act_plug C P) (ri_act_plug C Q) d (ri_context_route C M)"
    using ANew.IH[OF ANew.prems] by (elim exE)
  show ?case unfolding ri_act_plug.simps ri_context_route.simps
    by (rule exI, rule ri_sc_route.SCNew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule d)
qed

end
