theory RI_R6_Selected_Uniform
  imports RI_R6_Uniform_Completion
begin

text \<open>Lift the uniform completion result to exactly the fixed selected
packet and section of EXT6. One seed extension witnesses admissibility
of the internal provider payloads. The subsequent quantifier ranges over
ALL old admissible complete extensions agreeing with those providers.
The seed is never used to constrain their external payloads.\<close>

theorem ri_r6_selected_uniform:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx"
    and u0 :: "ri_role set \<Rightarrow> ri_value_expression"
    and v :: "'i \<Rightarrow> ri_value_expression"
  assumes old: "ext6_selected (ri_resources k e) I J (ri_rho e) s t"
    and j: "j \<in> ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e)"
    and agree0: "\<And>r. r \<in> I \<Longrightarrow> u0 r = v (t r)"
    and tm: "ri_typed_map G H g" and pay0: "ri_payload_resources G T k e u0"
    and dim: "ri_input_dim G e D" and ft: "finite (dom T)"
    and fresh: "x \<notin> dom T" and wf: "ri_proc_wf H (T(x := Some D)) P"
    and di: "distinct is" and setis: "set is = ext6_internal (ri_resources k (ri_rename g e)) I j"
    and ext_ne: "ext6_external (ri_resources k (ri_rename g e)) I j \<noteq> {}"
    and inj: "inj_on z (ri_resources k (ri_rename g e))"
    and fr: "z ` ri_resources k (ri_rename g e) \<inter> insert x (dom T) = {}"
    and sc: "ri_sc H T Q (RIPPar (ext_packet (g \<circ> s) v (map (t \<circ> j) is)) Q')"
    and de: "d = ri_canonical_demand k (ri_rename g e) z"
    and be: "b = ri_demand_restrict d (dom d - set (map z is))"
  shows "\<exists>B. ri_lts k H T (RIPPar (RIPVIn (ri_rename g e) x P) Q) (RIADemand b) B \<and>
    dom b = z ` ext6_external (ri_resources k (ri_rename g e)) I j \<and>
    (\<forall>u. ri_payload_resources G T k e u \<longrightarrow> (\<forall>r\<in>I. u r = v (t r)) \<longrightarrow>
      (\<exists>R. ri_proc_subst H (T(x := Some D)) H T id
        (RI_X(x := ri_aggregate k (ri_rename g e) (u \<circ> j))) P R \<and>
       ri_proc_subst H (ri_demand_target H T b) H T id
        (ri_demand_subst (dom b) ((u \<circ> j) \<circ> inv_into (ri_resources k (ri_rename g e)) z)) B (RIPPar R Q')))"
proof -
  let ?e = "ri_rename g e"
  let ?S = "ri_resources k ?e"
  let ?K = "ext6_internal ?S I j"
  let ?E = "ext6_external ?S I j"
  let ?js = "map z is"
  let ?a = "(u0 \<circ> j) \<circ> inv_into ?S z"
  have Ks: "?K \<subseteq> ?S" unfolding ext6_internal_def by auto
  have sub: "set is \<subseteq> ?S" unfolding setis by (fact Ks)
  have proper: "set is \<subset> ?S" using ext_ne Ks unfolding setis ext6_external_def by auto
  have dd: "dom d = z ` ?S" unfolding de by (rule ri_canonical_demand_dom)
  have js: "set ?js = z ` set is" by simp
  have ji0: "inj_on z (set is)"
  proof (rule inj_onI)
    fix r q assume r: "r \<in> set is" and q: "q \<in> set is" and eq: "z r = z q"
    have rr: "r \<in> ?S" by (rule subsetD, fact sub, fact r)
    have qq: "q \<in> ?S" by (rule subsetD, fact sub, fact q)
    show "r = q" by (rule inj_onD, fact inj, fact eq, fact rr, fact qq)
  qed
  have dj: "distinct ?js" using di ji0 by (simp add: distinct_map)
  have jp: "set ?js \<subset> dom d"
  proof -
    have inc: "z ` set is \<subseteq> z ` ?S" by (rule image_mono, fact sub)
    have ex: "\<exists>r. r \<in> ?S \<and> r \<notin> set is" using proper by auto
    from ex obtain r where rr: "r \<in> ?S" and no: "r \<notin> set is" by (elim exE conjE)
    have no': "z r \<notin> z ` set is"
    proof
      assume mem: "z r \<in> z ` set is"
      from mem obtain q where eq: "z r = z q" and q: "q \<in> set is" by (elim imageE)
      have qs: "q \<in> ?S" by (rule subsetD, fact sub, fact q)
      have rq: "r = q" by (rule inj_onD, fact inj, fact eq, fact rr, fact qs)
      have bad: "r \<in> set is" by (fact q[unfolded rq[symmetric]])
      show False by (rule notE, fact no, fact bad)
    qed
    have yes: "z r \<in> z ` ?S" by (rule imageI, fact rr)
    show ?thesis unfolding js dd using inc no' yes by auto
  qed
  have pay': "ri_payload_resources H T k ?e (u0 \<circ> j)"
    by (rule ri_ext_section_payload, fact tm, fact pay0, fact j)
  have da: "ri_demand_assignment H T d ?a" unfolding de
    by (rule ri_boundary_payload_lift, fact inj, fact pay')
  have pa: "ri_demand_assignment H T (ri_demand_restrict d (set ?js)) ?a"
    by (rule ri_demand_assignment_restrict, fact da)
  have pack: "(ext_packet (g \<circ> s) v (map (t \<circ> j) is) :: 'd ri_proc) = ri_provider_list ?e (u0 \<circ> j) is"
    by (rule ri_ext6_selected_packet, fact old, fact j, rule agree0, assumption,
      simp only: setis subset_refl)
  have sc0: "ri_sc H T Q (RIPPar (ri_provider_list ?e (u0 \<circ> j) is) Q')"
    by (fact sc[unfolded pack])
  have full_pack: "(ri_demand_providers d ?a ?js :: 'd ri_proc) = ri_provider_list ?e (u0 \<circ> j) is"
    unfolding de by (rule ri_boundary_provider_exact, fact inj, fact sub)
  have restricted_pack: "(ri_demand_providers (ri_demand_restrict d (set ?js)) ?a ?js :: 'd ri_proc) = ri_demand_providers d ?a ?js"
    by (rule ri_demand_providers_restrict, rule subset_refl)
  have sc1: "ri_sc H T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set ?js)) ?a ?js) Q')"
    unfolding restricted_pack full_pack by (fact sc0)
  have dim': "ri_input_dim H ?e D" by (rule ri_input_dim_rename, fact dim, fact tm)
  have dom_b: "dom b = z ` ?E" unfolding be de set_map setis ext6_external_def
    by (rule ext6_demand_domain, fact inj, fact Ks)
  have ex: "\<exists>B. ri_lts k H T (RIPPar (RIPVIn ?e x P) Q) (RIADemand b) B \<and>
      (\<forall>w. ri_demand_assignment H T d w \<longrightarrow> (\<forall>y\<in>set ?js. w y = ?a y) \<longrightarrow>
       (\<exists>R. ri_proc_subst H (T(x := Some D)) H T id
        (RI_X(x := ri_aggregate k ?e (w \<circ> z))) P R \<and>
       ri_proc_subst H (ri_demand_target H T b) H T id (ri_demand_subst (dom b) w) B (RIPPar R Q')))"
    by (rule ri_r6_boundary_uniform, fact dim', fact ft, fact fresh, fact inj, fact fr, fact wf, fact de,
      fact be, fact dj, fact jp, fact pa, fact sc1)
  from ex obtain B where out: "ri_lts k H T (RIPPar (RIPVIn ?e x P) Q) (RIADemand b) B"
    and uni: "\<forall>w. ri_demand_assignment H T d w \<longrightarrow> (\<forall>y\<in>set ?js. w y = ?a y) \<longrightarrow>
       (\<exists>R. ri_proc_subst H (T(x := Some D)) H T id
        (RI_X(x := ri_aggregate k ?e (w \<circ> z))) P R \<and>
       ri_proc_subst H (ri_demand_target H T b) H T id (ri_demand_subst (dom b) w) B (RIPPar R Q'))"
    by (elim exE conjE)
  show ?thesis
  proof (rule exI[where x=B], rule conjI, fact out, rule conjI, fact dom_b, intro allI impI)
    fix u assume pay: "ri_payload_resources G T k e u" and agree: "\<forall>r\<in>I. u r = v (t r)"
    let ?w = "(u \<circ> j) \<circ> inv_into ?S z"
    have p: "ri_payload_resources H T k ?e (u \<circ> j)" by (rule ri_ext_section_payload, fact tm, fact pay, fact j)
    have dp: "ri_demand_assignment H T d ?w" unfolding de by (rule ri_boundary_payload_lift, fact inj, fact p)
    have ag: "\<forall>y\<in>set ?js. ?w y = ?a y"
    proof (rule ballI)
      fix y assume y: "y \<in> set ?js"
      have im: "y \<in> z ` set is" by (fact y[unfolded js])
      from im obtain r where yr: "y = z r" and r: "r \<in> set is" by (elim imageE)
      have rs: "r \<in> ?S" by (rule subsetD, fact sub, fact r)
      have ji: "j r \<in> I" using r unfolding setis ext6_internal_def by auto
      have a1: "u (j r) = v (t (j r))" by (rule agree[THEN bspec[where x="j r"]], fact ji)
      have a0: "u0 (j r) = v (t (j r))" by (rule agree0, fact ji)
      have w_at: "?w (z r) = (u \<circ> j) r" by (rule ri_boundary_payload_at, fact inj, fact rs)
      have a_at: "?a (z r) = (u0 \<circ> j) r" by (rule ri_boundary_payload_at, fact inj, fact rs)
      have ev: "(u \<circ> j) r = (u0 \<circ> j) r" by (simp only: comp_apply a1 a0)
      show "?w y = ?a y" unfolding yr w_at a_at by (fact ev)
    qed
    have rex: "\<exists>R. ri_proc_subst H (T(x := Some D)) H T id
        (RI_X(x := ri_aggregate k ?e (?w \<circ> z))) P R \<and>
       ri_proc_subst H (ri_demand_target H T b) H T id (ri_demand_subst (dom b) ?w) B (RIPPar R Q')"
      by (rule mp[where P="\<forall>y\<in>set ?js. ?w y = ?a y"],
          rule mp[where P="ri_demand_assignment H T d ?w"],
          rule uni[THEN spec[where x="?w"]], fact dp, fact ag)
    have agg: "ri_aggregate k ?e (?w \<circ> z) = ri_aggregate k ?e (u \<circ> j)"
      by (rule ri_boundary_payload_aggregate, fact inj)
    show "\<exists>R. ri_proc_subst H (T(x := Some D)) H T id
        (RI_X(x := ri_aggregate k ?e (u \<circ> j))) P R \<and>
       ri_proc_subst H (ri_demand_target H T b) H T id (ri_demand_subst (dom b) ?w) B (RIPPar R Q')"
      by (fact rex[unfolded agg])
  qed
qed

end
