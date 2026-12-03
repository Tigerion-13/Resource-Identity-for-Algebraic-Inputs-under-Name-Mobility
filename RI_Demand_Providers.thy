theory RI_Demand_Providers
  imports RI_Canonical_Demand RI_Test_Provider_Partition
begin

text \<open>Demand-Realization and Demand-Split. Only indices in dom d
are used. the is not a choice of provider: d is a partial function and
the selected index has a declaration. Lists are enumeration witnesses.\<close>
definition ri_demand_providers :: "ri_demand \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vvar list \<Rightarrow> 'd::fs ri_proc" where
  "ri_demand_providers d u zs = ri_test_list (\<lambda>z. RIPVOut (the (d z)) (u z)) zs"

lemma ri_demand_provider_wf:
  fixes G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_demand_assignment G T d u" and mem: "z \<in> dom d"
  shows "ri_proc_wf G T (RIPVOut (the (d z)) (u z))"
proof -
  obtain a where at: "d z = Some a" using mem by (auto simp: dom_def)
  have ex: "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T (u z) D"
    using pay at unfolding ri_demand_assignment_def by blast
  obtain D where dec: "G a = Some (RIValueKind D)" and adm: "ri_value_adm T (u z) D"
    using ex by (elim exE conjE)
  have w: "ri_proc_wf G T (RIPVOut a (u z))"
    by (rule ri_proc_wf.WFVOut, rule fg, rule ft, rule dec, rule adm)
  show ?thesis unfolding at using w by simp
qed

lemma ri_demand_providers_wf:
  fixes G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_demand_assignment G T d u" and sub: "set zs \<subseteq> dom d"
  shows "ri_proc_wf G T (ri_demand_providers d u zs)"
  unfolding ri_demand_providers_def
  by (rule ri_test_list_wf[where B="dom d"], rule fg, rule ft,
      rule ballI, rule ri_demand_provider_wf, rule fg, rule ft, rule pay, assumption, rule sub)

lemma ri_demand_providers_order:
  fixes G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_demand_assignment G T d u"
    and a: "distinct zs" and b: "distinct ws" and sets: "set zs = set ws"
    and sub: "set zs \<subseteq> dom d"
  shows "ri_sc G T (ri_demand_providers d u zs) (ri_demand_providers d u ws)"
  unfolding ri_demand_providers_def
  by (rule ri_test_list_order[where B="dom d"], rule fg, rule ft,
      rule ballI, rule ri_demand_provider_wf, rule fg, rule ft, rule pay, assumption,
      rule a, rule b, rule sets, rule sub)

lemma ri_demand_providers_restrict:
  assumes sub: "set zs \<subseteq> J"
  shows "ri_demand_providers (ri_demand_restrict d J) u zs = ri_demand_providers d u zs"
  using sub unfolding ri_demand_providers_def
proof (induction zs)
  case Nil show ?case by (simp only: ri_test_list.simps)
next
  case (Cons z zs)
  have z: "z \<in> J" using Cons.prems by simp
  have sub: "set zs \<subseteq> J" using Cons.prems by simp
  have at: "ri_demand_restrict d J z = d z" by (rule ri_demand_restrict_at, rule z)
  show ?case unfolding ri_test_list.simps at Cons.IH[OF sub] by (rule refl)
qed

lemma ri_demand_providers_partition:
  fixes G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_demand_assignment G T d u"
    and enum: "distinct zs" "set zs = dom d"
    and sel: "distinct js" "set js \<subseteq> dom d"
    and rem: "es = filter (\<lambda>z. z \<notin> set js) zs"
  shows "ri_sc G T (ri_demand_providers d u zs)
    (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js)
      (ri_demand_providers (ri_demand_restrict d (dom d - set js)) u es))"
    and "distinct es" and "set es = dom d - set js"
proof -
  let ?F = "\<lambda>z. RIPVOut (the (d z)) (u z) :: 'd ri_proc"
  have wf: "\<forall>z\<in>dom d. ri_proc_wf G T (?F z)"
    by (rule ballI, rule ri_demand_provider_wf, rule fg, rule ft, rule pay, assumption)
  have sc: "ri_sc G T (ri_test_list ?F zs) (RIPPar (ri_test_list ?F js) (ri_test_list ?F es))"
    by (rule ri_test_partition(1)[where B="dom d" and F="?F" and os=zs and xs=js and ys=es],
        rule fg, rule ft, rule wf, rule enum(1), rule enum(2), rule sel(1), rule sel(2), rule rem)
  have de: "distinct es" unfolding rem using enum(1) by simp
  have se0: "set es = set zs - set js" unfolding rem by auto
  have se: "set es = dom d - set js" by (fact se0[unfolded enum(2)])
  have j: "ri_demand_providers (ri_demand_restrict d (set js)) u js = (ri_demand_providers d u js :: 'd ri_proc)"
    by (rule ri_demand_providers_restrict, rule subset_refl)
  have e: "ri_demand_providers (ri_demand_restrict d (dom d - set js)) u es = (ri_demand_providers d u es :: 'd ri_proc)"
    by (rule ri_demand_providers_restrict, unfold se, rule subset_refl)
  have sc0: "ri_sc G T (ri_demand_providers d u zs)
    (RIPPar (ri_demand_providers d u js) (ri_demand_providers d u es))"
    unfolding ri_demand_providers_def by (fact sc)
  show "ri_sc G T (ri_demand_providers d u zs)
    (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js)
      (ri_demand_providers (ri_demand_restrict d (dom d - set js)) u es))"
    by (subst j, subst e, rule sc0)
  show "distinct es" by (rule de)
  show "set es = dom d - set js" by (rule se)
qed

lemma ri_canonical_provider_exact:
  assumes inj: "inj_on z (ri_resources k e)" and sub: "set rs \<subseteq> ri_resources k e"
  shows "ri_demand_providers (ri_canonical_demand k e z) u (map z rs) =
    (ri_provider_list e (u \<circ> z) rs :: 'd::fs ri_proc)"
  using sub unfolding ri_demand_providers_def
proof (induction rs)
  case Nil show ?case by (simp add: ri_test_list.simps ri_provider_list.simps)
next
  case (Cons r rs)
  have r: "r \<in> ri_resources k e" using Cons.prems by simp
  have sub: "set rs \<subseteq> ri_resources k e" using Cons.prems by simp
  have at: "ri_canonical_demand k e z (z r) = Some (ri_rho e r)"
    by (rule ri_canonical_demand_at, rule inj, rule r)
  have ml: "map z (r # rs) = z r # map z rs" by simp
  have tail: "ri_test_list (\<lambda>x. RIPVOut (the (ri_canonical_demand k e z x)) (u x)) (map z rs) =
    (ri_provider_list e (u \<circ> z) rs :: 'd ri_proc)" by (rule Cons.IH, rule sub)
  have hd: "(RIPVOut (the (ri_canonical_demand k e z (z r))) (u (z r)) :: 'd ri_proc) =
    RIPVOut (ri_rho e r) ((u \<circ> z) r)" using at by simp
  show ?case unfolding ml ri_test_list.simps ri_provider_list.simps
    by (simp only: hd tail)
qed

end
