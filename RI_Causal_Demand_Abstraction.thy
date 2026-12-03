theory RI_Causal_Demand_Abstraction
  imports RI_Causal_VSync_Recombined RI_Causal_Parallel_Mixed
begin

text \<open>Every concrete typed nonempty demand has a semantic presentation on
  the very same chart. The indices are unchanged, including multiple
  coordinates with the same reference.\<close>
lemma ri_causal_chart_decl_inverse:
  assumes c: "ri_chart_ok G H c" and at: "ri_chart_env G H c a = Some K"
  shows "\<exists>u. ri_realize_ref c u = a \<and> ri_ref_kind G H u = Some K"
proof -
  have mem: "a \<in> dom (ri_chart_env G H c)" using at by (auto simp: dom_def)
  have im: "a \<in> ri_realize_ref c ` ri_refs G H"
    by (rule mem[folded ri_chart_ref_image])
  from im obtain u where u: "u \<in> ri_refs G H" and eq: "a = ri_realize_ref c u" by (elim imageE)
  have dec: "ri_chart_env G H c (ri_realize_ref c u) = ri_ref_kind G H u"
    by (rule ri_chart_ref_at, fact c, fact u)
  have kind: "ri_ref_kind G H u = Some K"
    by (rule trans, fact dec[symmetric], fact at[unfolded eq])
  show ?thesis by (rule exI[where x=u], rule conjI, fact eq[symmetric], fact kind)
qed

lemma ri_causal_abstract_demand:
  assumes c: "ri_chart_ok G H c"
    and ok: "ri_demand_ok (ri_chart_env G H c) T delta"
    and ne: "dom delta \<noteq> {}"
  shows "\<exists>d. ri_sem_demand_ok G H T d \<and> ri_realize_demand c d = delta"
proof -
  let ?ref = "\<lambda>a. SOME u. ri_realize_ref c u = a \<and> ri_ref_kind G H u = ri_chart_env G H c a"
  let ?d = "\<lambda>y. map_option ?ref (delta y)"
  have fin: "finite (dom delta)" and dis: "dom delta \<inter> dom T = {}"
    using ok unfolding ri_demand_ok_def by blast+
  have typed: "\<And>y a. delta y = Some a \<Longrightarrow> \<exists>D. ri_chart_env G H c a = Some (RIValueKind D)"
    using ok unfolding ri_demand_ok_def by blast
  have choose: "\<And>y a. delta y = Some a \<Longrightarrow>
    ri_realize_ref c (?ref a) = a \<and> ri_ref_kind G H (?ref a) = ri_chart_env G H c a"
  proof -
    fix y a assume dy: "delta y = Some a"
    from typed[OF dy] obtain D where dec: "ri_chart_env G H c a = Some (RIValueKind D)" by (elim exE)
    from ri_causal_chart_decl_inverse[OF c dec] obtain u where r: "ri_realize_ref c u = a"
      and knd: "ri_ref_kind G H u = Some (RIValueKind D)" by (elim exE conjE)
    have w: "ri_realize_ref c u = a \<and> ri_ref_kind G H u = ri_chart_env G H c a"
      by (rule conjI, fact r, rule trans, fact knd, fact dec[symmetric])
    have ex: "\<exists>u. ri_realize_ref c u = a \<and> ri_ref_kind G H u = ri_chart_env G H c a"
      by (rule exI[where x=u], fact w)
    show "ri_realize_ref c (?ref a) = a \<and> ri_ref_kind G H (?ref a) = ri_chart_env G H c a"
      by (rule someI_ex, fact ex)
  qed
  have eq: "ri_realize_demand c ?d = delta"
  proof (rule ext)
    fix y
    show "ri_realize_demand c ?d y = delta y"
    proof (cases "delta y")
      case None
      show ?thesis unfolding ri_realize_demand_def None by simp
    next
      case (Some a)
      have r: "ri_realize_ref c (?ref a) = a" by (rule choose[THEN conjunct1], fact Some)
      show ?thesis unfolding ri_realize_demand_def Some by (simp add: r)
    qed
  qed
  have dom_eq: "dom ?d = dom delta" by (rule trans, rule sym, rule ri_realize_demand_dom[where c=c], rule arg_cong[where f=dom], fact eq)
  have decl: "\<forall>y u. ?d y = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D))"
  proof (intro allI impI)
    fix y u assume row: "?d y = Some u"
    from row obtain a where dy: "delta y = Some a" and ue: "u = ?ref a" by (cases "delta y") auto
    from typed[OF dy] obtain D where dec: "ri_chart_env G H c a = Some (RIValueKind D)" by (elim exE)
    have ref_dec: "ri_ref_kind G H (?ref a) = ri_chart_env G H c a" by (rule choose[THEN conjunct2], fact dy)
    show "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)" unfolding ue
      by (rule exI[where x=D], rule trans, fact ref_dec, fact dec)
  qed
  have good: "ri_sem_demand_ok G H T ?d" unfolding ri_sem_demand_ok_def dom_eq
    by (rule conjI, fact fin, rule conjI, fact dis, rule conjI, fact ne, fact decl)
  show ?thesis by (rule exI[where x="?d"], rule conjI, fact good, fact eq)
qed

text \<open>Lift the actual indexed receive graph, not a replacement
  graph obtained from an independently chosen semantic residual.\<close>
lemma ri_causal_semantic_demand_receive:
  assumes cp: "ri_config_rep G H T c P"
    and ok: "ri_demand_ok (ri_chart_env G H c) T delta" and ne: "dom delta \<noteq> {}"
    and pay: "ri_demand_assignment (ri_chart_env G H c) T delta nu"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIADemand delta) B"
    and graph: "ri_proc_subst (ri_chart_env G H c) (ri_demand_target (ri_chart_env G H c) T delta)
      (ri_chart_env G H c) T id (ri_demand_subst (dom delta) nu) B Y"
  shows "\<exists>d. ri_sem_demand_ok G H T d \<and> ri_realize_demand c d = delta \<and>
    dom d = dom delta \<and> ri_sem_supply_ok G H T d nu \<and>
    ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d
      (ri_config_class G H (ri_sem_demand_target G H T d) c B) \<and>
    ri_sem_discharge G H T d nu (ri_config_class G H (ri_sem_demand_target G H T d) c B)
      (ri_config_class G H T c Y) \<and> ri_config_rep G H T c Y"
proof -
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  from ri_causal_abstract_demand[OF chart ok ne] obtain d where sem: "ri_sem_demand_ok G H T d"
    and real: "ri_realize_demand c d = delta" by (elim exE conjE)
  have dom_eq: "dom d = dom delta" by (rule trans, rule sym, rule ri_realize_demand_dom[where c=c], rule arg_cong[where f=dom], fact real)
  have sem_pay: "ri_sem_supply_ok G H T d nu"
    by (rule ri_sem_supply_realize[THEN iffD2], fact chart, fact sem, fact pay[folded real])
  have lts: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) B"
    by (simp only: real, fact step)
  let ?C = "ri_config_class G H (ri_sem_demand_target G H T d) c B"
  have sem_step: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d ?C"
    by (rule ri_sem_demand_class_step_rep[THEN iffD2], fact cp, fact sem,
      rule exI[where x=B], rule conjI, fact lts, rule refl)
  have target: "ri_demand_target (ri_chart_env G H c) T delta = ri_sem_demand_target G H T d"
    by (rule ri_sem_demand_target_realize[OF chart sem, unfolded real])
  have raw: "ri_sem_discharge_raw G H T d nu c B Y" unfolding ri_sem_discharge_raw_def dom_eq
    by (fact graph[unfolded target])
  have rep: "ri_dres_rep G H T d c B" unfolding ri_dres_rep_def
    by (rule conjI, fact sem, rule ri_sem_demand_endpoint, fact cp, fact sem, fact lts)
  have recv: "ri_sem_discharge G H T d nu ?C (ri_config_class G H T c Y)"
    by (rule ri_sem_dischargeI, fact world, fact sem_pay, fact rep, fact raw)
  have cy: "ri_config_rep G H T c Y" by (rule ri_sem_discharge_raw_endpoint, fact world, fact rep, fact raw)
  show ?thesis by (rule exI[where x=d], rule conjI, fact sem, rule conjI, fact real, rule conjI, fact dom_eq,
      rule conjI, fact sem_pay, rule conjI, fact sem_step, rule conjI, fact recv, fact cy)
qed

end
