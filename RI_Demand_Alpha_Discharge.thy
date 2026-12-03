theory RI_Demand_Alpha_Discharge
  imports RI_Demand_Residual
begin

text \<open>Assignment transport is indexed by the actual alpha witness.
In particular it is not determined by equality of residual classes alone
when several demand occurrences have the same subject.\<close>
definition ri_supply_move :: "perm \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vvar \<Rightarrow> ri_value_expression" where
  "ri_supply_move p u z = u ((-p) \<bullet> z)"

lemma ri_supply_move_at:
  "ri_supply_move p u (p \<bullet> z) = u z"
  unfolding ri_supply_move_def by (simp only: permute_minus_cancel)

lemma ri_demand_joint_dom:
  assumes m: "ri_demand_joint_move G H T c d b e p"
  shows "(\<lambda>z::ri_vvar. p \<bullet> z) ` dom d = dom e"
  by (fact ri_demand_joint_bijection[OF m, unfolded bij_betw_def, THEN conjunct2])

lemma ri_demand_joint_names_agree:
  assumes m: "ri_demand_joint_move G H T c d b e p" and r: "ri_chart_refresh G H T c b q"
    and a: "a \<in> dom (ri_chart_env G H c)"
  shows "p \<bullet> a = q \<bullet> a"
proof -
  have im: "a \<in> ri_realize_ref c ` ri_refs G H" by (fact a[unfolded ri_chart_ref_image[symmetric]])
  from im obtain u where u: "u \<in> ri_refs G H" and eq: "a = ri_realize_ref c u" by (elim imageE)
  have p: "p \<bullet> ri_realize_ref c u = ri_realize_ref b u" by (rule bspec, rule ri_demand_joint_parts(3), fact m, fact u)
  have q: "q \<bullet> ri_realize_ref c u = ri_realize_ref b u" by (rule ri_chart_refresh_ref, fact r, fact u)
  show ?thesis unfolding eq by (rule trans, fact p, fact q[symmetric])
qed

lemma ri_perm_agree_typed_proc:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T P" and names: "\<And>a. a \<in> dom G \<Longrightarrow> p \<bullet> a = q \<bullet> a"
    and vars: "\<And>x. x \<in> dom T \<Longrightarrow> p \<bullet> x = q \<bullet> x"
  shows "p \<bullet> P = q \<bullet> P"
proof -
  have f: "ri_base_fixes ((-q) + p) G T"
  proof (unfold ri_base_fixes_def, rule conjI)
    show "\<forall>a\<in>dom G. ((-q) + p) \<bullet> a = a"
    proof (rule ballI)
      fix a :: ri_name assume a: "a \<in> dom G"
      have eq: "p \<bullet> a = q \<bullet> a" by (rule names, fact a)
      show "((-q) + p) \<bullet> a = a" by (simp only: permute_plus eq permute_minus_cancel)
    qed
    show "\<forall>x\<in>dom T. ((-q) + p) \<bullet> x = x"
    proof (rule ballI)
      fix x :: ri_vvar assume x: "x \<in> dom T"
      have eq: "p \<bullet> x = q \<bullet> x" by (rule vars, fact x)
      show "((-q) + p) \<bullet> x = x" by (simp only: permute_plus eq permute_minus_cancel)
    qed
  qed
  have eq: "((-q) + p) \<bullet> P = P" by (rule ri_base_proc_fixed, fact f, fact wf)
  have eq2: "(-q) \<bullet> (p \<bullet> P) = (-q) \<bullet> (q \<bullet> P)"
    by (simp only: permute_minus_cancel eq[unfolded permute_plus])
  show ?thesis by (rule ri_boundary_perm_eq[THEN iffD1], fact eq2)
qed

lemma ri_demand_joint_base_proc:
  assumes m: "ri_demand_joint_move G H T c d b e p" and r: "ri_chart_refresh G H T c b q"
    and wf: "ri_proc_wf (ri_chart_env G H c) T P"
  shows "p \<bullet> P = q \<bullet> P"
proof (rule ri_perm_agree_typed_proc)
  show "ri_proc_wf (ri_chart_env G H c) T P" by (fact wf)
next
  fix a :: ri_name assume a: "a \<in> dom (ri_chart_env G H c)"
  show "p \<bullet> a = q \<bullet> a" by (rule ri_demand_joint_names_agree, fact m, fact r, fact a)
next
  fix x :: ri_vvar assume x: "x \<in> dom T"
  have px: "p \<bullet> x = x" by (rule bspec, rule ri_demand_joint_parts(2), fact m, fact x)
  have qx: "q \<bullet> x = x" by (rule ri_chart_refresh_value_fixed, fact r)
  show "p \<bullet> x = q \<bullet> x" by (rule trans, fact px, fact qx[symmetric])
qed

text \<open>Independent source and target permutation transport is used
here, not diagonal equivariance: the derivative is moved by p, but the
fully discharged process by the chart-only refresh q.\<close>
lemma ri_demand_joint_discharge_graph:
  fixes G :: "'d::fs ri_nctx"
  assumes m: "ri_demand_joint_move G H T c d b e p" and r: "ri_chart_refresh G H T c b q"
    and c: "ri_chart_ok G H c" and b: "ri_chart_ok G H b"
    and d: "ri_sem_demand_ok G H T d" and e: "ri_sem_demand_ok G H T e"
    and g: "ri_proc_subst (ri_chart_env G H c) (ri_sem_demand_target G H T d) (ri_chart_env G H c) T id (ri_demand_subst (dom d) u) P R"
  shows "ri_proc_subst (ri_chart_env G H b) (ri_sem_demand_target G H T e) (ri_chart_env G H b) T id (ri_demand_subst (dom e) (ri_supply_move p u)) (p \<bullet> P) (q \<bullet> R)"
proof -
  let ?C = "ri_chart_env G H c"
  let ?B = "ri_chart_env G H b"
  let ?D = "ri_sem_demand_target G H T d"
  let ?E = "ri_sem_demand_target G H T e"
  let ?s = "ri_demand_subst (dom d) u"
  let ?t = "ri_demand_subst (dom e) (ri_supply_move p u)"
  have pn: "p \<bullet> ?C = ?B" by (rule ri_demand_joint_parts(1), fact m)
  have pt: "p \<bullet> ?D = ?E" by (rule ri_demand_joint_target, fact m, fact c, fact b, fact d, fact e)
  have qn: "q \<bullet> ?C = ?B" by (rule ri_chart_refresh_env, fact r, fact c, fact b)
  have qt: "q \<bullet> T = T" by (rule ri_base_contexts_fixed(2), fact r[unfolded ri_chart_refresh_def, THEN conjunct1])
  have qonly: "ri_name_only_perm q" by (fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  have raw: "ri_proc_subst (p \<bullet> ?C) (p \<bullet> ?D) (q \<bullet> ?C) (q \<bullet> T) (ri_bimap p q id) (ri_bimap p q ?s) (p \<bullet> P) (q \<bullet> R)"
    by (rule ri_proc_subst_bimap, fact g)
  have moved: "ri_proc_subst ?B ?E ?B T (ri_bimap p q id) (ri_bimap p q ?s) (p \<bullet> P) (q \<bullet> R)"
    by (fact raw[unfolded pn pt qn qt])
  have ndom: "dom ?B = (\<lambda>a::ri_name. p \<bullet> a) ` dom ?C"
    by (fact ri_ctx_perm_dom[where p=p and C="?C", unfolded pn])
  have vdom: "dom ?E = (\<lambda>x::ri_vvar. p \<bullet> x) ` dom ?D"
    by (fact ri_ctx_perm_dom[where p=p and C="?D", unfolded pt])
  have ddom: "dom ?D = dom T \<union> dom d" by (rule ri_sem_demand_target_dom, fact c, fact d)
  have edom: "(\<lambda>x::ri_vvar. p \<bullet> x) ` dom d = dom e" by (rule ri_demand_joint_dom, fact m)
  have ag: "ri_maps_agree ?B ?E (ri_bimap p q id) (ri_bimap p q ?s) id ?t"
  proof (unfold ri_maps_agree_def, rule conjI)
    show "\<forall>a\<in>dom ?B. ri_bimap p q id a = id a"
    proof (rule ballI)
      fix a :: ri_name assume a: "a \<in> dom ?B"
      have im: "a \<in> (\<lambda>a::ri_name. p \<bullet> a) ` dom ?C" by (fact a[unfolded ndom])
      from im obtain x where x: "x \<in> dom ?C" and eq: "a = p \<bullet> x" by (elim imageE)
      have pq: "p \<bullet> x = q \<bullet> x" by (rule ri_demand_joint_names_agree, fact m, fact r, fact x)
      have eval_name: "ri_bimap p q id (p \<bullet> x) = q \<bullet> x"
        by (simp only: ri_bimap_at id_apply)
      have same_name: "q \<bullet> x = id (p \<bullet> x)"
        unfolding id_apply by (fact pq[symmetric])
      show "ri_bimap p q id a = id a"
        unfolding eq by (rule trans, fact eval_name, fact same_name)
    qed
    show "\<forall>y\<in>dom ?E. ri_bimap p q ?s y = ?t y"
    proof (rule ballI)
      fix y :: ri_vvar assume y: "y \<in> dom ?E"
      have im: "y \<in> (\<lambda>x::ri_vvar. p \<bullet> x) ` dom ?D" by (fact y[unfolded vdom])
      from im obtain x where x: "x \<in> dom ?D" and eq: "y = p \<bullet> x" by (elim imageE)
      have mem: "(p \<bullet> x \<in> dom e) \<longleftrightarrow> x \<in> dom d" unfolding edom[symmetric] by (rule ri_boundary_perm_mem)
      show "ri_bimap p q ?s y = ?t y"
      proof (cases "x \<in> dom d")
        case True
        have ee: "p \<bullet> x \<in> dom e" by (rule mem[THEN iffD2], fact True)
        have left: "ri_bimap p q ?s (p \<bullet> x) = u x"
          by (simp only: ri_bimap_at ri_demand_subst_def True if_True ri_name_only_expr[OF qonly])
        have right: "?t (p \<bullet> x) = u x"
          by (simp only: ri_demand_subst_def ee if_True ri_supply_move_at)
        show ?thesis unfolding eq by (rule trans, fact left, fact right[symmetric])
      next
        case False
        have old: "x \<in> dom T"
        proof (rule UnE[OF x[unfolded ddom]])
          assume h: "x \<in> dom T" show ?thesis by (fact h)
        next
          assume h: "x \<in> dom d"
          have bad: False using h False by contradiction
          show ?thesis by (rule FalseE, fact bad)
        qed
        have px: "p \<bullet> x = x" by (rule bspec, rule ri_demand_joint_parts(2), fact m, fact old)
        have ee: "p \<bullet> x \<notin> dom e" unfolding mem by (fact False)
        have left: "ri_bimap p q ?s (p \<bullet> x) = RI_X x"
          by (simp only: ri_bimap_at ri_demand_subst_def False if_False ri_name_only_expr[OF qonly])
        have eval_old: "?t (p \<bullet> x) = RI_X (p \<bullet> x)"
          by (simp only: ri_demand_subst_def ee if_False)
        have old_coord: "RI_X (p \<bullet> x) = RI_X x"
          by (rule arg_cong, fact px)
        have right: "?t (p \<bullet> x) = RI_X x"
          by (rule trans, fact eval_old, fact old_coord)
        show ?thesis unfolding eq by (rule trans, fact left, fact right[symmetric])
      qed
    qed
  qed
  show ?thesis by (rule ri_proc_subst_agree, fact moved, fact ag)
qed

lemma ri_demand_alpha_discharge_square:
  fixes G :: "'d::fs ri_nctx"
  assumes a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e j Q"
    and m: "ri_demand_joint_move G H T c d j e p"
    and sc: "ri_sc (ri_chart_env G H j) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
    and g: "ri_proc_subst (ri_chart_env G H c) (ri_sem_demand_target G H T d) (ri_chart_env G H c) T id (ri_demand_subst (dom d) u) P R"
  shows "\<exists>S. ri_proc_subst (ri_chart_env G H j) (ri_sem_demand_target G H T e) (ri_chart_env G H j) T id (ri_demand_subst (dom e) (ri_supply_move p u)) Q S \<and>
    ri_config_orbit G H T c R j S"
proof -
  note cp = ri_dres_rep_parts(2)[OF a]
  note jq = ri_dres_rep_parts(2)[OF b]
  note c = ri_config_rep_chart[OF cp]
  note j = ri_config_rep_chart[OF jq]
  note world = ri_config_rep_world[OF cp]
  have fh: "finite (dom H)" by (fact world[unfolded ri_world_wf_def, THEN conjunct2, THEN conjunct1])
  have ft: "finite (dom T)" by (fact ri_proc_wf_finite[OF ri_proc_subst_target[OF g], THEN conjunct2])
  have bw: "ri_world_wf G H T" unfolding ri_world_wf_def
    by (rule conjI, fact world[unfolded ri_world_wf_def, THEN conjunct1], rule conjI, fact fh, fact ft)
  have ex: "\<exists>q. ri_chart_refresh G H T c j q" by (rule ri_chart_refresh_exists, fact fh, fact c, fact j)
  from ex obtain q where q: "ri_chart_refresh G H T c j q" by (elim exE)
  have graph: "ri_proc_subst (ri_chart_env G H j) (ri_sem_demand_target G H T e) (ri_chart_env G H j) T id (ri_demand_subst (dom e) (ri_supply_move p u)) (p \<bullet> P) (q \<bullet> R)"
    by (rule ri_demand_joint_discharge_graph, fact m, fact q, fact c, fact j, rule ri_dres_rep_parts(1), fact a, rule ri_dres_rep_parts(1), fact b, fact g)
  have ex: "\<exists>S. ri_proc_subst (ri_chart_env G H j) (ri_sem_demand_target G H T e) (ri_chart_env G H j) T id (ri_demand_subst (dom e) (ri_supply_move p u)) Q S"
    by (rule ri_proc_subst_total, rule ri_sc_target, fact sc, rule ri_proc_subst_pair, fact graph)
  from ex obtain S where s: "ri_proc_subst (ri_chart_env G H j) (ri_sem_demand_target G H T e) (ri_chart_env G H j) T id (ri_demand_subst (dom e) (ri_supply_move p u)) Q S" by (elim exE)
  have ss: "ri_sc (ri_chart_env G H j) T (q \<bullet> R) S" by (rule ri_sc_subst, fact sc, fact graph, fact s)
  have cr: "ri_config_rep G H T c R" unfolding ri_config_rep_def by (rule conjI, fact bw, rule conjI, fact c, rule ri_proc_subst_target, fact g)
  have js: "ri_config_rep G H T j S" unfolding ri_config_rep_def by (rule conjI, fact bw, rule conjI, fact j, rule ri_proc_subst_target, fact s)
  have orb: "ri_config_orbit G H T c R j S" unfolding ri_config_orbit_def
    by (rule conjI, fact cr, rule conjI, fact js, rule exI[where x=q], rule conjI, fact q, fact ss)
  show ?thesis by (rule exI[where x=S], rule conjI, fact s, fact orb)
qed

end
