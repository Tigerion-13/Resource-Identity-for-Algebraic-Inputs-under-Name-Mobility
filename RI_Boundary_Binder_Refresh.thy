theory RI_Boundary_Binder_Refresh
  imports RI_Boundary_Reduction_Normalization
begin

text \<open>Refresh only the local V-In representative. The original value
expression and receive endpoint are fixed by the swap because both
coordinates are outside the outer value context. Thus the route's source
and the actual primitive target do not change, even though a new binder
presentation is used for constructing the demand.\<close>
lemma ri_boundary_receive_refresh:
  fixes G :: "'d::fs ri_nctx" and x y :: ri_vvar
  assumes recv: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) P R"
    and fr: "x \<notin> dom T" and fresh_y: "y \<notin> dom T" and adm: "ri_value_adm T w D"
  shows "RIPVIn e x P = RIPVIn e y ((atom x \<rightleftharpoons> atom y) \<bullet> P)"
    and "ri_proc_subst G (T(y := Some D)) G T id (RI_X(y := w)) ((atom x \<rightleftharpoons> atom y) \<bullet> P) R"
proof -
  let ?p = "(atom x \<rightleftharpoons> atom y)"
  have wf_src: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_proc_subst_source, rule recv)
  have wf_dst: "ri_proc_wf G T R" by (rule ri_proc_subst_target, rule recv)
  show "RIPVIn e x P = RIPVIn e y (?p \<bullet> P)"
    by (rule ri_vin_typed_alpha, rule wf_src, fact fresh_y)
  note fin = ri_proc_wf_finite[OF wf_dst]
  note outer = ri_value_swap_outer[OF fin[THEN conjunct1] fin[THEN conjunct2] fr fresh_y]
  have py: "?p \<bullet> x = y" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have vars: "ri_expr_vars w \<subseteq> dom T" by (rule ri_value_vars_declared, rule adm)
  have wx: "atom x \<sharp> w" unfolding ri_value_fresh using vars fr by auto
  have wy: "atom y \<sharp> w" unfolding ri_value_fresh using vars fresh_y by auto
  have w_fixed: "?p \<bullet> w = w" by (rule swap_fresh_fresh, rule wx, rule wy)
  have R_fixed: "?p \<bullet> R = R" by (rule ri_value_swap_proc_fixed, rule wf_dst, fact fr, fact fresh_y)
  have moved: "ri_proc_subst (?p \<bullet> G) ((?p \<bullet> T)(?p \<bullet> x := Some D))
    (?p \<bullet> G) (?p \<bullet> T) id (RI_X(?p \<bullet> x := ?p \<bullet> w)) (?p \<bullet> P) (?p \<bullet> R)"
    by (rule ri_value_receive_perm, rule recv)
  show "ri_proc_subst G (T(y := Some D)) G T id (RI_X(y := w)) (?p \<bullet> P) R"
    by (fact moved[unfolded outer py w_fixed R_fixed])
qed

lemma ri_boundary_fresh_for_demand:
  fixes G :: "'d::fs ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and ok: "ri_demand_ok G T delta"
  shows "\<exists>y. y \<notin> dom U \<and> dom delta \<inter> insert y (dom U) = {}"
proof -
  have fu: "finite (dom U)" by (rule ri_act_hole_finite[OF ctx, THEN conjunct2])
  have fd: "finite (dom delta)" by (fact ok[unfolded ri_demand_ok_def, THEN conjunct1])
  have vals: "T = U" by (rule ri_act_same_values, rule ctx)
  have dis: "dom delta \<inter> dom U = {}"
    by (fact ok[unfolded ri_demand_ok_def vals, THEN conjunct2, THEN conjunct1])
  have fin: "finite (dom U \<union> dom delta)" using fu fd by simp
  have atoms: "finite (atom ` (dom U \<union> dom delta))" by (rule finite_imageI, rule fin)
  obtain y :: ri_vvar where ay: "atom y \<notin> atom ` (dom U \<union> dom delta)"
    by (rule obtain_at_base[OF atoms])
  have yu: "y \<notin> dom U" and yd: "y \<notin> dom delta" using ay by auto
  have fresh: "dom delta \<inter> insert y (dom U) = {}"
  proof (rule equals0I)
    fix z assume z: "z \<in> dom delta \<inter> insert y (dom U)"
    have left: "z \<in> dom delta" by (rule IntD1, rule z)
    have right: "z \<in> insert y (dom U)" by (rule IntD2, rule z)
    from right show False
    proof (rule insertE)
      assume eq: "z = y"
      have mem_y: "y \<in> dom delta" by (fact left[unfolded eq])
      show False using yd mem_y by contradiction
    next
      assume mem_u: "z \<in> dom U"
      have mem: "z \<in> dom delta \<inter> dom U" by (rule IntI, rule left, rule mem_u)
      have empty: "z \<in> {}" by (fact mem[unfolded dis])
      show False by (rule emptyE, rule empty)
    qed
  qed
  show ?thesis by (rule exI[where x=y], rule conjI, fact yu, rule fresh)
qed

text \<open>The freshness premise of RI5b5 is now discharged on the same
routed source and actual receive target. The proof does not replace the
record, provider enumeration, assignment or route.\<close>
theorem ri_boundary_routed_vsync_fresh_free:
  fixes G :: "'d::fs ri_nctx"
  assumes ctx: "ri_act_wf G T C H U"
    and ok: "ri_demand_ok G T delta" and pay: "ri_demand_assignment G T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta" and ne: "dom delta \<noteq> {}"
    and en: "ri_provider_enum k e rs" and vp: "ri_payload_resources H U k e v"
    and dim: "ri_input_dim H e D" and x: "x \<notin> dom U"
    and recv: "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P R"
    and route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
      (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) c M"
    and cover: "\<And>i. i < length zs \<Longrightarrow>
      ri_route_at M (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}"
    and post: "ri_sc G T (ri_act_plug C R) V"
  shows "\<exists>A W. ri_lts k G T S (RIADemand delta) A \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A W \<and>
    ri_sc G T W V"
proof -
  obtain y where y: "y \<notin> dom U" and fresh: "dom delta \<inter> insert y (dom U) = {}"
    using ri_boundary_fresh_for_demand[OF ctx ok] by (elim exE conjE)
  let ?P = "(atom x \<rightleftharpoons> atom y) \<bullet> P"
  have adm: "ri_value_adm U (ri_aggregate k e v) D" by (rule ri_aggregate_adm, rule dim, rule vp)
  have alpha: "RIPVIn e x P = RIPVIn e y ?P"
    by (rule ri_boundary_receive_refresh(1)[where G=H and T=U and D=D and w="ri_aggregate k e v" and R=R],
      rule recv, fact x, fact y, rule adm)
  have new_recv: "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k e v)) ?P R"
    by (rule ri_boundary_receive_refresh(2), rule recv, fact x, fact y, rule adm)
  have new_route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
      (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e y ?P))) c M"
    by (fact route[unfolded alpha])
  show ?thesis
  proof (rule ri_boundary_routed_vsync[where H=H and U=U and C=C and zs=zs and rs=rs and e=e and v=v
        and D=D and x=y and P="?P" and R=R and c=c and M=M])
    show "ri_act_wf G T C H U" by (rule ctx)
    show "ri_demand_ok G T delta" by (rule ok)
    show "ri_demand_assignment G T delta nu" by (rule pay)
    show "distinct zs" by (rule dz)
    show "set zs = dom delta" by (rule sz)
    show "dom delta \<noteq> {}" by (fact ne)
    show "ri_provider_enum k e rs" by (rule en)
    show "ri_payload_resources H U k e v" by (rule vp)
    show "ri_input_dim H e D" by (rule dim)
    show "y \<notin> dom U" by (fact y)
    show "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k e v)) ?P R" by (rule new_recv)
    show "dom delta \<inter> insert y (dom U) = {}" by (rule fresh)
    show "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
      (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e y ?P))) c M" by (rule new_route)
    fix i assume i: "i < length zs"
    show "ri_route_at M (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}" by (rule cover, rule i)
  next
    show "ri_sc G T (ri_act_plug C R) V" by (rule post)
  qed
qed

end
