theory RI_EXT6_Operational
  imports RI_EXT6_Conditional "DIM2_D_group.RI_Boundary_Prescribed_Matching"
begin

text \<open>Flat selected packets. The SC premise exposes the actual chosen
indexed providers and an explicit residual Q'. It is not inferred from a
residual label alone, nor from equality of provider process terms.\<close>

lemma ext6_provider_list_agree:
  fixes u v :: "ri_role set \<Rightarrow> ri_value_expression"
  assumes agree: "\<And>r. r \<in> set rs \<Longrightarrow> u r = v r"
  shows "(ri_provider_list e u rs :: 'd::fs ri_proc) = ri_provider_list e v rs"
  using agree
proof (induction rs)
  case Nil
  show ?case by (simp only: ri_provider_list.simps)
next
  case (Cons r rs)
  have head: "u r = v r" by (rule Cons.prems) simp
  have tail: "(ri_provider_list e u rs :: 'd ri_proc) = ri_provider_list e v rs"
  proof (rule Cons.IH)
    fix a assume a: "a \<in> set rs"
    have mem: "a \<in> set (r # rs)" using a by simp
    show "u a = v a" by (rule Cons.prems, fact mem)
  qed
  show ?case by (simp only: ri_provider_list.simps head tail)
qed

lemma ri_ext6_selected_packet:
  fixes u :: "ri_role set \<Rightarrow> ri_value_expression" and v :: "'i \<Rightarrow> ri_value_expression"
  assumes old: "ext6_selected (ri_resources k e) I J (ri_rho e) s t"
    and j: "j \<in> ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e)"
    and agree: "\<And>r. r \<in> I \<Longrightarrow> u r = v (t r)"
    and sub: "set is \<subseteq> ext6_internal (ri_resources k (ri_rename g e)) I j"
  shows "(ext_packet (g \<circ> s) v (map (t \<circ> j) is) :: 'd::fs ri_proc) =
    ri_provider_list (ri_rename g e) (u \<circ> j) is"
proof -
  let ?K = "ext6_internal (ri_resources k (ri_rename g e)) I j"
  have new: "ext6_selected (ri_resources k (ri_rename g e)) ?K J
    (ri_rho (ri_rename g e)) (g \<circ> s) (t \<circ> j)"
    by (rule ri_ext6_mobility_selected, fact old, fact j)
  have mat: "ext_match ?K J (ri_rho (ri_rename g e)) (g \<circ> s) (t \<circ> j)"
    using new unfolding ext6_selected_def by (rule conjunct2)
  have labels: "\<forall>r\<in>?K. (g \<circ> s) ((t \<circ> j) r) = ri_rho (ri_rename g e) r"
    using mat unfolding ext_match_def by (rule conjunct2[THEN conjunct2])
  have eq: "(ext_packet (g \<circ> s) v (map (t \<circ> j) is) :: 'd ri_proc) =
      ri_provider_list (ri_rename g e) (v \<circ> (t \<circ> j)) is"
  proof (rule ext_packet_selected)
    fix r assume r: "r \<in> set is"
    have mem: "r \<in> ?K" by (rule subsetD, fact sub, fact r)
    show "(g \<circ> s) ((t \<circ> j) r) = ri_rho (ri_rename g e) r"
      by (rule labels[THEN bspec[where x=r]], fact mem)
  qed
  have eq2: "(ri_provider_list (ri_rename g e) (v \<circ> (t \<circ> j)) is :: 'd ri_proc) =
      ri_provider_list (ri_rename g e) (u \<circ> j) is"
  proof (rule ext6_provider_list_agree)
    fix r assume r: "r \<in> set is"
    have mem: "r \<in> ?K" by (rule subsetD, fact sub, fact r)
    have ji: "j r \<in> I" using mem unfolding ext6_internal_def by auto
    have a: "u (j r) = v (t (j r))" by (rule agree, fact ji)
    show "(v \<circ> (t \<circ> j)) r = (u \<circ> j) r" unfolding comp_apply by (rule sym, fact a)
  qed
  show ?thesis by (rule trans, fact eq, fact eq2)
qed

lemma ext6_demand_domain:
  assumes inj: "inj_on z (ri_resources k e)" and sub: "K \<subseteq> ri_resources k e"
  shows "dom (ri_demand_restrict (ri_canonical_demand k e z) (dom (ri_canonical_demand k e z) - z ` K)) =
    z ` (ri_resources k e - K)"
proof -
  have diff: "z ` ri_resources k e - z ` K = z ` (ri_resources k e - K)"
    using inj sub unfolding inj_on_def by auto
  have rem: "dom (ri_demand_restrict (ri_canonical_demand k e z)
      (dom (ri_canonical_demand k e z) - z ` K)) =
    dom (ri_canonical_demand k e z) - z ` K"
    by (rule ri_demand_full_remainder)
  have dom_eq: "dom (ri_canonical_demand k e z) = z ` ri_resources k e"
    by (rule ri_canonical_demand_dom)
  have rhs: "dom (ri_canonical_demand k e z) - z ` K = z ` (ri_resources k e - K)"
    unfolding dom_eq by (fact diff)
  show ?thesis by (rule trans, fact rem, fact rhs)
qed

text \<open>One full admissible extension u of the fixed internal payload is
used to obtain a concrete receive graph. The boundary label is determined
by the selected section and fresh binder map, not by u. Existing completion
then applies to every admissible assignment to the actual residual demand.\<close>

theorem ri_ext6_selected_partial_step:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx"
    and u :: "ri_role set \<Rightarrow> ri_value_expression"
    and v :: "'i \<Rightarrow> ri_value_expression"
  assumes old: "ext6_selected (ri_resources k e) I J (ri_rho e) s t"
    and j: "j \<in> ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e)"
    and agree: "\<And>r. r \<in> I \<Longrightarrow> u r = v (t r)"
    and tm: "ri_typed_map G H g" and pay: "ri_payload_resources G T k e u"
    and dim: "ri_input_dim G e D" and ft: "finite (dom T)"
    and fresh: "x \<notin> dom T" and wf: "ri_proc_wf H (T(x := Some D)) P"
    and en: "ri_provider_enum k (ri_rename g e) rs"
    and di: "distinct is" and setis: "set is = ext6_internal (ri_resources k (ri_rename g e)) I j"
    and ext_ne: "ext6_external (ri_resources k (ri_rename g e)) I j \<noteq> {}"
    and inj: "inj_on z (ri_resources k (ri_rename g e))"
    and fr: "z ` ri_resources k (ri_rename g e) \<inter> insert x (dom T) = {}"
    and sc: "ri_sc H T Q (RIPPar (ext_packet (g \<circ> s) v (map (t \<circ> j) is)) Q')"
    and d_def: "d = ri_canonical_demand k (ri_rename g e) z"
    and b_def: "b = ri_demand_restrict d (dom d - set (map z is))"
  shows "\<exists>B R. ri_lts k H T (RIPPar (RIPVIn (ri_rename g e) x P) Q) (RIADemand b) B \<and>
    dom b = z ` ext6_external (ri_resources k (ri_rename g e)) I j \<and>
    ri_proc_subst H (T(x := Some D)) H T id (RI_X(x := ri_aggregate k (ri_rename g e) (u \<circ> j))) P R \<and>
    ri_proc_subst H (ri_demand_target H T b) H T id
      (ri_demand_subst (dom b) ((u \<circ> j) \<circ> inv_into (ri_resources k (ri_rename g e)) z)) B (RIPPar R Q')"
proof -
  let ?e = "ri_rename g e"
  let ?S = "ri_resources k ?e"
  let ?K = "ext6_internal ?S I j"
  let ?E = "ext6_external ?S I j"
  let ?v = "u \<circ> j"
  let ?a = "?v \<circ> inv_into ?S z"
  have sub: "set is \<subseteq> ?K" by (simp only: setis subset_refl)
  have Ksub: "?K \<subseteq> ?S" unfolding ext6_internal_def by auto
  have proper: "set is \<subset> ?S" using ext_ne Ksub unfolding setis ext6_external_def by auto
  have pack: "(ext_packet (g \<circ> s) v (map (t \<circ> j) is) :: 'd ri_proc) = ri_provider_list ?e ?v is"
    by (rule ri_ext6_selected_packet, fact old, fact j, rule agree, assumption, fact sub)
  have sc': "ri_sc H T Q (RIPPar (ri_provider_list ?e ?v is) Q')" by (fact sc[unfolded pack])
  have dim': "ri_input_dim H ?e D" by (rule ri_input_dim_rename, fact dim, fact tm)
  have pay': "ri_payload_resources H T k ?e ?v" by (rule ri_ext_section_payload, fact tm, fact pay, fact j)
  have adm: "ri_value_adm T (ri_aggregate k ?e ?v) D" by (rule ri_aggregate_adm, fact dim', fact pay')
  have recv_ex: "\<exists>R. ri_proc_subst H (T(x := Some D)) H T id (RI_X(x := ri_aggregate k ?e ?v)) P R \<and> ri_proc_wf H T R"
    by (rule ri_proc_value_receive, fact wf, fact ft, fact fresh, fact adm)
  from recv_ex obtain R where recv: "ri_proc_subst H (T(x := Some D)) H T id (RI_X(x := ri_aggregate k ?e ?v)) P R"
    and rw: "ri_proc_wf H T R" by (elim exE conjE)
  let ?es = "filter (\<lambda>r. r \<notin> set is) rs"
  have ex: "\<exists>B. ri_lts k H T (RIPPar (RIPVIn ?e x P) Q) (RIADemand b) B \<and>
      ri_proc_subst H (ri_demand_target H T b) H T id (ri_demand_subst (dom b) ?a) B (RIPPar R Q') \<and>
      distinct (map z ?es) \<and> set (map z ?es) = dom b \<and>
      ri_demand_providers b ?a (map z ?es) = (ri_provider_list ?e ?v ?es :: 'd ri_proc)"
    by (rule ri_boundary_exposed_vsync[where rs=rs and es="?es" and d=d], fact en, fact pay', fact dim', fact fresh,
        fact recv, fact inj, fact fr, fact di, fact proper, fact sc', fact d_def, rule refl, fact b_def, rule refl)
  from ex obtain B where step: "ri_lts k H T (RIPPar (RIPVIn ?e x P) Q) (RIADemand b) B"
    and full: "ri_proc_subst H (ri_demand_target H T b) H T id (ri_demand_subst (dom b) ?a) B (RIPPar R Q')"
    and dz: "distinct (map z ?es)" and sz: "set (map z ?es) = dom b"
    and packet: "ri_demand_providers b ?a (map z ?es) = (ri_provider_list ?e ?v ?es :: 'd ri_proc)"
    by (elim exE conjE)
  have domain: "dom b = z ` ?E"
    unfolding b_def d_def set_map setis ext6_external_def
    by (rule ext6_demand_domain, fact inj, fact Ksub)
  show ?thesis by (rule exI[where x=B], rule exI[where x=R], rule conjI, fact step,
    rule conjI, fact domain, rule conjI, fact recv, fact full)
qed

lemma ri_ext6_empty_demand_impossible:
  assumes step: "ri_lts k G T P (RIADemand d) Q" and empty: "dom d = {}"
  shows False
proof -
  have w: "ri_action_wf G T (RIADemand d)" by (rule ri_lts_label, fact step)
  have ne: "dom d \<noteq> {}" by (rule w[unfolded ri_action_wf.simps, THEN conjunct2])
  show False by (rule notE, fact ne, fact empty)
qed

text \<open>When all new resources choose internal representatives the selected
packet is a complete acquisition. Use V-Sync and Tau, never V-Fill with
an empty demand. The unconsumed packet Q' remains in parallel.\<close>

theorem ri_ext6_selected_internal_step:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx"
    and u :: "ri_role set \<Rightarrow> ri_value_expression"
    and v :: "'i \<Rightarrow> ri_value_expression"
  assumes old: "ext6_selected (ri_resources k e) I J (ri_rho e) s t"
    and j: "j \<in> ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e)"
    and agree: "\<And>r. r \<in> I \<Longrightarrow> u r = v (t r)"
    and tm: "ri_typed_map G H g" and pay: "ri_payload_resources G T k e u"
    and dim: "ri_input_dim G e D" and ft: "finite (dom T)"
    and fresh: "x \<notin> dom T" and wf: "ri_proc_wf H (T(x := Some D)) P"
    and di: "distinct is" and setis: "set is = ext6_internal (ri_resources k (ri_rename g e)) I j"
    and empty: "ext6_external (ri_resources k (ri_rename g e)) I j = {}"
    and sc: "ri_sc H T Q (RIPPar (ext_packet (g \<circ> s) v (map (t \<circ> j) is)) Q')"
  shows "\<exists>R. ri_lts k H T (RIPPar (RIPVIn (ri_rename g e) x P) Q) RITau (RIPPar R Q') \<and>
    ri_proc_subst H (T(x := Some D)) H T id (RI_X(x := ri_aggregate k (ri_rename g e) (u \<circ> j))) P R"
proof -
  let ?e = "ri_rename g e"
  let ?S = "ri_resources k ?e"
  let ?K = "ext6_internal ?S I j"
  let ?V = "ri_provider_list ?e (u \<circ> j) is :: 'd ri_proc"
  let ?P = "RIPVIn ?e x P"
  have part: "?K \<union> ext6_external ?S I j = ?S \<and> ?K \<inter> ext6_external ?S I j = {}"
    by (rule ext6_partition)
  have KS: "?K = ?S" using part empty by simp
  have setS: "set is = ?S" by (rule trans, fact setis, fact KS)
  have en: "ri_provider_enum k ?e is" unfolding ri_provider_enum_def by (rule conjI, fact di, fact setS)
  have sub: "set is \<subseteq> ?K" by (simp only: setis subset_refl)
  have pack: "(ext_packet (g \<circ> s) v (map (t \<circ> j) is) :: 'd ri_proc) = ?V"
    by (rule ri_ext6_selected_packet, fact old, fact j, rule agree, assumption, fact sub)
  have sc': "ri_sc H T Q (RIPPar ?V Q')" by (fact sc[unfolded pack])
  have dim': "ri_input_dim H ?e D" by (rule ri_input_dim_rename, fact dim, fact tm)
  have pay': "ri_payload_resources H T k ?e (u \<circ> j)" by (rule ri_ext_section_payload, fact tm, fact pay, fact j)
  have adm: "ri_value_adm T (ri_aggregate k ?e (u \<circ> j)) D" by (rule ri_aggregate_adm, fact dim', fact pay')
  have ex: "\<exists>R. ri_proc_subst H (T(x := Some D)) H T id (RI_X(x := ri_aggregate k ?e (u \<circ> j))) P R \<and> ri_proc_wf H T R"
    by (rule ri_proc_value_receive, fact wf, fact ft, fact fresh, fact adm)
  from ex obtain R where recv: "ri_proc_subst H (T(x := Some D)) H T id (RI_X(x := ri_aggregate k ?e (u \<circ> j))) P R"
    and rw: "ri_proc_wf H T R" by (elim exE conjE)
  have prim: "ri_prim k H T (RIPPar ?V ?P) R" by (rule ri_prim.VSync, fact en, fact pay', fact dim', fact fresh, fact recv)
  have red: "ri_red k H T (RIPPar ?V ?P) R" by (rule ri_red.Prim, fact prim)
  have src: "ri_proc_wf H T (RIPPar ?V ?P)" by (rule ri_red_source, fact red)
  have both: "ri_proc_wf H T ?V \<and> ri_proc_wf H T ?P"
    by (rule ri_completion_wf_par_components, fact src)
  have VW: "ri_proc_wf H T ?V" by (rule both[THEN conjunct1])
  have PW: "ri_proc_wf H T ?P" by (rule both[THEN conjunct2])
  have QW: "ri_proc_wf H T (RIPPar ?V Q')" by (rule ri_sc_target, fact sc')
  have qw: "ri_proc_wf H T Q'" by (rule ri_completion_wf_par_components[THEN conjunct2], fact QW)
  have a: "ri_sc H T (RIPPar ?P Q) (RIPPar ?P (RIPPar ?V Q'))" by (rule ri_sc_par_right, fact PW, fact sc')
  have b: "ri_sc H T (RIPPar ?P (RIPPar ?V Q')) (RIPPar ?V (RIPPar ?P Q'))"
    by (rule ri_sc_par_swap_heads, fact PW, fact VW, fact qw)
  have c: "ri_sc H T (RIPPar ?V (RIPPar ?P Q')) (RIPPar (RIPPar ?V ?P) Q')"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact VW, fact PW, fact qw)
  have pre: "ri_sc H T (RIPPar ?P Q) (RIPPar (RIPPar ?V ?P) Q')"
    by (rule ri_sc.SCTrans, fact a, rule ri_sc.SCTrans, fact b, fact c)
  have act: "ri_red k H T (RIPPar (RIPPar ?V ?P) Q') (RIPPar R Q')"
    by (rule ri_red.ActLeft, fact red, fact qw)
  have dst: "ri_proc_wf H T (RIPPar R Q')" by (rule ri_red_subject, fact act)
  have full: "ri_red k H T (RIPPar ?P Q) (RIPPar R Q')"
    by (rule ri_red.RedCong, fact pre, fact act, rule ri_sc.SCRef, fact dst)
  have tau: "ri_lts k H T (RIPPar ?P Q) RITau (RIPPar R Q')" by (rule ri_red_lts_tau, fact full)
  show ?thesis by (rule exI[where x=R], rule conjI, fact tau, fact recv)
qed

lemmas ri_ext6_completion = ri_lts_demand_full_exists


lemma ri_ext6_typed_conditional:
  fixes q :: "ri_role set \<Rightarrow> ri_value_expression" and w :: "ri_role set \<Rightarrow> int"
  assumes tm: "ri_typed_map G H g" and dim: "ri_input_dim G e D"
    and pay: "ri_payload_resources G T k e (\<lambda>r. if r \<in> I then q r else RI_C (of_int (w r)))"
    and j: "j \<in> ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e)"
  shows "ri_value_eq T D
    (ri_aggregate k e (\<lambda>r. if r \<in> I then q r else RI_C (of_int (w r))))
    (ri_aggregate k (ri_rename g e) ((\<lambda>r. if r \<in> I then q r else RI_C (of_int (w r))) \<circ> j))
    \<longleftrightarrow> ri_poly_eq
      (ext6_external_literals w (ext6_specialize I q (ri_res_expr k e)))
      (ext6_external_literals w (ext6_specialize I q (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e))))"
  unfolding ext6_specialize_literals
  by (rule ri_ext_typed_fixed_payload, fact tm, fact dim, fact pay, fact j)

end
