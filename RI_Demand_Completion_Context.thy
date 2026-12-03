theory RI_Demand_Completion_Context
  imports RI_Demand_Full_Graph
begin

text \<open>Completion is a proof predicate, not a transition rule. It requires
  one original reduction and the actual full substitution graph for each
  indexed assignment and each enumeration. The graph result is unique on
  the existing nominal process quotient.\<close>
definition ri_demand_completion :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_demand \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_demand_completion k G T P d Q \<longleftrightarrow>
    (\<forall>u zs. ri_demand_assignment G T d u \<longrightarrow> distinct zs \<longrightarrow> set zs = dom d \<longrightarrow>
      (\<exists>R. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q R \<and>
      ri_red k G T (RIPPar (ri_demand_providers d u zs) P) R))"

lemma ri_demand_completion_at:
  assumes c: "ri_demand_completion k G T P d Q" and p: "ri_demand_assignment G T d u"
    and dz: "distinct zs" and sz: "set zs = dom d"
  shows "\<exists>R. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q R \<and>
      ri_red k G T (RIPPar (ri_demand_providers d u zs) P) R"
  using c p dz sz unfolding ri_demand_completion_def by blast

lemma ri_demand_completion_vin:
  fixes G :: "'d::fs ri_nctx"
  assumes dim: "ri_input_dim G e D" and x: "x \<notin> dom T" and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and graph: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
  shows "ri_demand_completion k G T (RIPVIn e x P) (ri_canonical_demand k e z) Q"
proof (unfold ri_demand_completion_def, intro allI impI)
  let ?d = "ri_canonical_demand k e z"
  fix u zs assume pay: "ri_demand_assignment G T ?d u" and dz: "distinct zs" and sz: "set zs = dom ?d"
  have fresh: "z ` ri_resources k e \<inter> dom T = {}" using fr by blast
  have ok: "ri_demand_ok G T ?d" by (rule ri_canonical_demand_ok, rule dim, rule inj, rule fresh)
  have wf: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_proc_subst_source, rule graph)
  have fg: "finite (dom G)" by (rule ri_proc_wf_finite[THEN conjunct1], rule wf)
  have ft0: "finite (dom (T(x := Some D)))" by (rule ri_proc_wf_finite[THEN conjunct2], rule wf)
  have ft: "finite (dom T)" using ft0 unfolding ri_scope_dom_update by simp
  obtain rs where en: "ri_provider_enum k e rs" using ri_provider_enum_exists[where k=k and e=e] by blast
  have dr: "distinct rs" and sr: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by blast+
  have dm: "distinct (map z rs)" using dr inj unfolding sr[symmetric] by (simp add: distinct_map)
  have sm: "set (map z rs) = dom ?d" by (simp only: set_map sr ri_canonical_demand_dom)
  obtain R where full: "ri_proc_subst G (ri_demand_target G T ?d) G T id (ri_demand_subst (dom ?d) u) Q R"
    and red: "ri_red k G T (RIPPar (ri_demand_providers ?d u (map z rs)) (RIPVIn e x P)) R"
    using ri_canonical_full_fill_exists[OF dim x inj fresh pay en graph] by (elim exE conjE)
  have sets: "set zs = set (map z rs)" by (rule trans, rule sz, rule sym, rule sm)
  have sub: "set zs \<subseteq> dom ?d" unfolding sz by (rule subset_refl)
  have sc: "ri_sc G T (ri_demand_providers ?d u zs) (ri_demand_providers ?d u (map z rs))"
    by (rule ri_demand_providers_order, rule fg, rule ft, rule pay, rule dz, rule dm, rule sets, rule sub)
  have src: "ri_proc_wf G T (RIPVIn e x P)" by (rule ri_proc_wf.WFVIn, rule fg, rule ft, rule dim, rule x, rule wf)
  have sc': "ri_sc G T (RIPPar (ri_demand_providers ?d u zs) (RIPVIn e x P)) (RIPPar (ri_demand_providers ?d u (map z rs)) (RIPVIn e x P))"
    by (rule ri_sc_par_left, rule sc, rule src)
  have r: "ri_red k G T (RIPPar (ri_demand_providers ?d u zs) (RIPVIn e x P)) R"
    by (rule ri_red.RedCong, rule sc', rule red, rule ri_sc.SCRef, rule ri_red_subject, rule red)
  show "\<exists>R. ri_proc_subst G (ri_demand_target G T ?d) G T id (ri_demand_subst (dom ?d) u) Q R \<and>
      ri_red k G T (RIPPar (ri_demand_providers ?d u zs) (RIPVIn e x P)) R"
    by (rule exI[where x=R], rule conjI, rule full, rule r)
qed

lemma ri_completion_wf_par_components:
  assumes wf: "ri_proc_wf G T (RIPPar P Q)"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
proof -
  have i: "ri_proc_subst G T G T id RI_X (RIPPar P Q) (RIPPar P Q)"
    by (rule ri_proc_subst_identity, rule wf)
  obtain A B where shape: "RIPPar P Q = RIPPar A B"
    and l: "ri_proc_subst G T G T id RI_X P A"
    and r: "ri_proc_subst G T G T id RI_X Q B" using i by (elim ri_subst_par_inv)
  show ?thesis by (rule conjI, rule ri_proc_subst_source, rule l, rule ri_proc_subst_source, rule r)
qed

lemma ri_demand_completion_par:
  assumes c: "ri_demand_completion k G T P d A" and ok: "ri_demand_ok G T d"
    and q: "ri_proc_wf G T Q"
  shows "ri_demand_completion k G T (RIPPar P Q) d (RIPPar A Q)"
proof (unfold ri_demand_completion_def, intro allI impI)
  fix u zs assume pay: "ri_demand_assignment G T d u" and dz: "distinct zs" and sz: "set zs = dom d"
  let ?V = "ri_demand_providers d u zs"
  obtain R where g: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    and r: "ri_red k G T (RIPPar ?V P) R" using ri_demand_completion_at[OF c pay dz sz] by (elim exE conjE)
  note fin = ri_proc_wf_finite[OF q]
  have v: "ri_proc_wf G T ?V" by (rule ri_demand_providers_wf, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule pay, unfold sz, rule subset_refl)
  have p: "ri_proc_wf G T P" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_red_source, rule r)
  have sc: "ri_sc G T (RIPPar ?V (RIPPar P Q)) (RIPPar (RIPPar ?V P) Q)"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, rule v, rule p, rule q)
  have rr: "ri_red k G T (RIPPar (RIPPar ?V P) Q) (RIPPar R Q)" by (rule ri_red.ActLeft, rule r, rule q)
  have red: "ri_red k G T (RIPPar ?V (RIPPar P Q)) (RIPPar R Q)"
    by (rule ri_red.RedCong, rule sc, rule rr, rule ri_sc.SCRef, rule ri_red_subject, rule rr)
  have graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar A Q) (RIPPar R Q)"
    by (rule ri_demand_full_par, rule g, rule ok, rule pay, rule q)
  show "\<exists>S. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar A Q) S \<and>
    ri_red k G T (RIPPar ?V (RIPPar P Q)) S" by (rule exI[where x="RIPPar R Q"], rule conjI, rule graph, rule red)
qed

lemma ri_demand_completion_cong:
  assumes c: "ri_demand_completion k G T P0 d Q0" and ok: "ri_demand_ok G T d"
    and pre: "ri_sc G T P P0" and post: "ri_sc G (ri_demand_target G T d) Q0 Q"
  shows "ri_demand_completion k G T P d Q"
proof (unfold ri_demand_completion_def, intro allI impI)
  fix u zs assume pay: "ri_demand_assignment G T d u" and dz: "distinct zs" and sz: "set zs = dom d"
  let ?V = "ri_demand_providers d u zs"
  obtain R where g: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q0 R"
    and r: "ri_red k G T (RIPPar ?V P0) R" using ri_demand_completion_at[OF c pay dz sz] by (elim exE conjE)
  note fin = ri_sc_finite[OF pre]
  have ex: "\<exists>S. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q S"
    by (rule ri_demand_full_total, rule ok, rule pay, rule ri_sc_target, rule post, rule fin[THEN conjunct2])
  obtain S where h: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q S" using ex by blast
  have v: "ri_proc_wf G T ?V" by (rule ri_demand_providers_wf, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule pay, unfold sz, rule subset_refl)
  have sc: "ri_sc G T (RIPPar ?V P) (RIPPar ?V P0)" by (rule ri_sc_par_right, rule v, rule pre)
  have sc': "ri_sc G T R S" by (rule ri_sc_subst, rule post, rule g, rule h)
  have red: "ri_red k G T (RIPPar ?V P) S" by (rule ri_red.RedCong, rule sc, rule r, rule sc')
  show "\<exists>S. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q S \<and>
    ri_red k G T (RIPPar ?V P) S" by (rule exI[where x=S], rule conjI, rule h, rule red)
qed

lemma ri_demand_target_fresh_name:
  assumes no: "n \<notin> ri_demand_subjects d"
  shows "ri_demand_target (G(n := Some K)) T d = ri_demand_target G T d"
proof (rule ext)
  fix x
  show "ri_demand_target (G(n := Some K)) T d x = ri_demand_target G T d x"
  proof (cases "d x")
    case None show ?thesis by (simp only: ri_demand_target_def None option.case)
  next
    case (Some a)
    have ne: "a \<noteq> n" using no Some unfolding ri_demand_subjects_def by blast
    have at: "(G(n := Some K)) a = G a" using ne by simp
    show ?thesis by (simp only: ri_demand_target_def Some option.case ri_value_dim_at_def at)
  qed
qed

lemma ri_demand_assignment_name_extend:
  assumes pay: "ri_demand_assignment G T d u" and fr: "n \<notin> dom G"
  shows "ri_demand_assignment (G(n := Some K)) T d u"
proof (unfold ri_demand_assignment_def, intro allI impI)
  fix x a assume at: "d x = Some a"
  obtain D where dec: "G a = Some (RIValueKind D)" and adm: "ri_value_adm T (u x) D"
    using pay at unfolding ri_demand_assignment_def by blast
  have dec': "(G(n := Some K)) a = Some (RIValueKind D)"
    by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, rule fr, rule dec)
  show "\<exists>D. (G(n := Some K)) a = Some (RIValueKind D) \<and> ri_value_adm T (u x) D"
    by (rule exI[where x=D], rule conjI, rule dec', rule adm)
qed

lemma ri_demand_completion_res:
  fixes G :: "'d::fs ri_nctx"
  assumes c: "ri_demand_completion k (G(n := Some K)) T P d A" and ok: "ri_demand_ok G T d"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and no: "n \<notin> ri_demand_subjects d"
  shows "ri_demand_completion k G T (RIPNew n K P) d (RIPNew n K A)"
proof (unfold ri_demand_completion_def, intro allI impI)
  fix u zs assume pay: "ri_demand_assignment G T d u" and dz: "distinct zs" and sz: "set zs = dom d"
  let ?H = "G(n := Some K)"
  let ?V = "(ri_demand_providers d u zs :: 'd ri_proc)"
  let ?s = "ri_demand_subst (dom d) u"
  have pay': "ri_demand_assignment ?H T d u" by (rule ri_demand_assignment_name_extend, rule pay, rule fr)
  obtain R where g: "ri_proc_subst ?H (ri_demand_target ?H T d) ?H T id ?s A R"
    and r: "ri_red k ?H T (RIPPar ?V P) R" using ri_demand_completion_at[OF c pay' dz sz] by (elim exE conjE)
  have teq: "ri_demand_target ?H T d = ri_demand_target G T d" by (rule ri_demand_target_fresh_name, rule no)
  have g': "ri_proc_subst ?H (ri_demand_target G T d) ?H T id ?s A R" by (fact g[unfolded teq])
  have ideq: "(id(n := n) :: ri_name \<Rightarrow> ri_name) = id" by (rule ext, simp add: fun_upd_apply)
  have pair: "ri_subst_pair G (ri_demand_target G T d) G T id ?s" by (rule ri_demand_full_pair, rule ok, rule fg, rule ft, rule pay)
  have graph: "ri_proc_subst G (ri_demand_target G T d) G T id ?s (RIPNew n K A) (RIPNew n K R)"
    by (rule ri_proc_subst.PSNew, rule pair, rule fr, rule fr, unfold ideq, rule g')
  have fh: "finite (dom ?H)" by (rule ri_ctx_update_finite, rule fg)
  have v: "ri_proc_wf G T ?V" by (rule ri_demand_providers_wf, rule fg, rule ft, rule pay, unfold sz, rule subset_refl)
  have vb: "ri_proc_wf ?H T ?V" by (rule ri_demand_providers_wf, rule fh, rule ft, rule pay', unfold sz, rule subset_refl)
  have names: "ri_proc_names ?V \<subseteq> dom G" by (rule ri_proc_wf_names[OF v])
  have unused: "n \<notin> ri_proc_names ?V" using names fr by blast
  have p: "ri_proc_wf ?H T P" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_red_source, rule r)
  have sc: "ri_sc G T (RIPNew n K (RIPPar ?V P)) (RIPPar ?V (RIPNew n K P))"
    by (rule ri_sc_extrusion, rule fr, rule unused, rule vb, rule p)
  have rr: "ri_red k G T (RIPNew n K (RIPPar ?V P)) (RIPNew n K R)"
    by (rule ri_red.ActNew, rule fg, rule ft, rule fr, rule r)
  have red: "ri_red k G T (RIPPar ?V (RIPNew n K P)) (RIPNew n K R)"
    by (rule ri_red.RedCong, rule ri_sc.SCSym, rule sc, rule rr, rule ri_sc.SCRef, rule ri_red_subject, rule rr)
  show "\<exists>S. ri_proc_subst G (ri_demand_target G T d) G T id ?s (RIPNew n K A) S \<and>
    ri_red k G T (RIPPar ?V (RIPNew n K P)) S" by (rule exI[where x="RIPNew n K R"], rule conjI, rule graph, rule red)
qed

end
