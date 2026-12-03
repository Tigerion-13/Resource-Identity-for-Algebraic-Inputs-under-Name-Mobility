theory RI_Boundary_Typed_Provenance
  imports RI_Boundary_Typed_Cut
begin

text \<open>Public lookup through an actual typed active context. Only
  name restrictions can occur on this path; no value binder changes
  the value environment. A public subject must avoid every restriction
  on its own path, not just belong to the free-name set of the process.\<close>

fun ri_boundary_binders :: "('p,'k) ri_act_frame list \<Rightarrow> ri_name set" where
  "ri_boundary_binders [] = {}"
| "ri_boundary_binders (RIAParL Q # C) = ri_boundary_binders C"
| "ri_boundary_binders (RIAParR Q # C) = ri_boundary_binders C"
| "ri_boundary_binders (RIANew n K # C) = insert n (ri_boundary_binders C)"

lemma ri_public_output_plug_iff:
  "ri_public_output_at (ri_act_plug C P) (ri_active_address C @ i) a v \<longleftrightarrow>
    ri_public_output_at P i a v \<and> a \<notin> ri_boundary_binders C"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH conj_commute conj_left_commute)
qed

lemma ri_boundary_context_decl:
  assumes c: "ri_act_wf G T C H U" and fr: "a \<notin> ri_boundary_binders C"
  shows "H a = G a"
  using c fr
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case by (rule refl)
next
  case ALeft
  show ?case by (rule ALeft.IH, use ALeft.prems in simp)
next
  case ARight
  show ?case by (rule ARight.IH, use ARight.prems in simp)
next
  case (ANew G T n K C H U)
  have ne: "a \<noteq> n" using ANew.prems by simp
  have tail: "a \<notin> ri_boundary_binders C" using ANew.prems by simp
  have step: "H a = (G(n := Some K)) a" by (rule ANew.IH[OF tail])
  have same: "(G(n := Some K)) a = G a" using ne by simp
  show ?case by (rule trans[OF step same])
qed

lemma ri_boundary_wf_output_dim:
  assumes wf: "ri_proc_wf G T (RIPVOut a v)"
  shows "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T v D"
  using wf by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)

lemma ri_public_output_typed:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T P" and out: "ri_public_output_at P i a v"
  shows "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T v D"
proof -
  have pos: "i \<in> ri_output_positions P" by (rule ri_public_output_position[OF out])
  have ex: "ri_boundary_exposed_at G T P i" by (rule ri_boundary_exposed_total[OF wf pos])
  obtain C H U b w where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U (RIPVOut b w)"
    and p: "P = ri_act_plug C (RIPVOut b w)" and ix: "i = ri_active_address C"
    using ex unfolding ri_boundary_exposed_at_def by (elim exE conjE)
  have addr: "ri_active_address C @ [] = ri_active_address C" by simp
  have look: "ri_public_output_at (ri_act_plug C (RIPVOut b w)) (ri_active_address C @ []) a v"
    unfolding addr by (fact out[unfolded p ix])
  have inside: "ri_public_output_at (RIPVOut b w :: 'd ri_proc) [] a v \<and> a \<notin> ri_boundary_binders C"
    by (rule ri_public_output_plug_iff[THEN iffD1, OF look])
  have fr: "a \<notin> ri_boundary_binders C" by (rule conjunct2[OF inside])
  have leaf: "a = b \<and> v = w" using inside by simp
  have ab: "a = b" by (rule conjunct1[OF leaf])
  have vw: "v = w" by (rule conjunct2[OF leaf])
  obtain D where dec: "H b = Some (RIValueKind D)" and adm: "ri_value_adm U w D"
    using ri_boundary_wf_output_dim[OF o] by (elim exE conjE)
  have old: "H a = G a" by (rule ri_boundary_context_decl[OF c fr])
  have d: "G a = Some (RIValueKind D)" by (rule trans, rule sym, rule old, rule dec[folded ab])
  have tu: "T = U" by (rule ri_act_same_values[OF c])
  have val: "ri_value_adm T v D" by (fact adm[folded tu vw])
  show ?thesis by (rule exI[where x=D], rule conjI, rule d, rule val)
qed

lemma ri_sc_route_public_typed:
  assumes route: "ri_sc_route G T P Q c M" and ij: "(i,j) \<in> M"
    and out: "ri_public_output_at P i a v"
  shows "\<exists>w D. ri_public_output_at Q j a w \<and> G a = Some (RIValueKind D) \<and> ri_value_eq T D v w"
proof -
  note sc = ri_sc_route_forget[OF route]
  have p: "ri_proc_wf G T P" by (rule ri_sc_source[OF sc])
  have q: "ri_proc_wf G T Q" by (rule ri_sc_target[OF sc])
  obtain w where r: "ri_public_output_at Q j a w" and poly: "ri_poly_eq v w"
    using ri_sc_route_public_payload[OF route ij out] by (elim exE conjE)
  obtain D where d: "G a = Some (RIValueKind D)" and v: "ri_value_adm T v D"
    using ri_public_output_typed[OF p out] by (elim exE conjE)
  obtain E where e: "G a = Some (RIValueKind E)" and w: "ri_value_adm T w E"
    using ri_public_output_typed[OF q r] by (elim exE conjE)
  have same: "E = D" using d e by simp
  have val_eq: "ri_value_eq T D v w" unfolding ri_value_eq_def
    by (rule conjI, rule v, rule conjI, rule w[unfolded same], rule poly)
  show ?thesis by (rule exI[where x=w], rule exI[where x=D], rule conjI, rule r, rule conjI, rule d, rule val_eq)
qed

lemma ri_provider_list_as_test:
  "(ri_provider_list e u rs :: 'd::fs ri_proc) = ri_test_list (\<lambda>r. RIPVOut (ri_rho e r) (u r)) rs"
  by (induction rs) (simp_all add: ri_provider_list.simps ri_test_list.simps)

lemma ri_test_output_slot_lookup:
  fixes subj :: "'i \<Rightarrow> ri_name" and pay :: "'i \<Rightarrow> ri_value_expression"
  assumes idx: "j < length rs"
  shows "ri_public_output_at (ri_test_list (\<lambda>r. RIPVOut (subj r) (pay r)) rs :: 'd::fs ri_proc)
      (ri_provider_address j) a v \<longleftrightarrow> a = subj (rs ! j) \<and> v = pay (rs ! j)"
  using idx
proof (induction rs arbitrary: j)
  case Nil
  show ?case using Nil.prems by simp
next
  case (Cons r rs)
  show ?case
  proof (cases j)
    case 0
    then show ?thesis by simp
  next
    case (Suc k)
    have k: "k < length rs" using Cons.prems unfolding Suc by simp
    note ih = Cons.IH[OF k]
    show ?thesis unfolding Suc by (simp only: ri_test_list.simps ri_provider_address.simps ri_public_output_par_right nth_Cons_Suc ih)
  qed
qed

lemma ri_demand_slot_lookup:
  fixes S :: "'d::fs ri_proc"
  assumes idx: "i < length zs"
  shows "ri_public_output_at (RIPPar (ri_demand_providers delta nu zs) S) (ri_boundary_slot i) a v
    \<longleftrightarrow> a = the (delta (zs ! i)) \<and> v = nu (zs ! i)"
  unfolding ri_boundary_slot_def ri_demand_providers_def ri_public_output_par_left
  by (rule ri_test_output_slot_lookup[OF idx])

lemma ri_vsync_slot_lookup_inner:
  fixes P :: "'d::fs ri_proc"
  assumes idx: "j < length rs"
    and out: "ri_public_output_at (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) (ri_vsync_slot C j) a w"
  shows "a = ri_rho e (rs ! j) \<and> w = v (rs ! j)"
proof -
  have inside: "ri_public_output_at (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)) (ri_boundary_slot j) a w"
    using out unfolding ri_vsync_slot_def ri_public_output_plug_iff by (rule conjunct1)
  have slot: "ri_public_output_at (ri_provider_list e v rs :: 'd ri_proc) (ri_provider_address j) a w"
    by (fact inside[unfolded ri_boundary_slot_def ri_public_output_par_left])
  have lookup: "ri_public_output_at (ri_test_list (\<lambda>r. RIPVOut (ri_rho e r) (v r)) rs :: 'd ri_proc)
      (ri_provider_address j) a w \<longleftrightarrow> a = ri_rho e (rs ! j) \<and> w = v (rs ! j)"
    by (rule ri_test_output_slot_lookup[OF idx])
  show ?thesis by (rule iffD1[OF lookup slot[unfolded ri_provider_list_as_test]])
qed

text \<open>The positional covering premise is exactly the one in the
  earlier slot theorem. The conclusion now also identifies the actual
  subjects and typed payloads of the corresponding slots. Syntactic
  payload equality is not claimed, since SCAlgOut can change it.\<close>
theorem ri_boundary_slot_typed_transfer:
  fixes G :: "'d::fs ri_nctx"
  assumes route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
    (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) c M"
    and cover: "\<And>i. i < length zs \<Longrightarrow>
      ri_route_at M (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}"
  shows "\<exists>f. inj_on f {i. i < length zs} \<and>
    (\<forall>i<length zs. f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M \<and>
      the (delta (zs ! i)) = ri_rho e (rs ! f i) \<and>
      (\<exists>D. G (the (delta (zs ! i))) = Some (RIValueKind D) \<and> ri_value_eq T D (nu (zs ! i)) (v (rs ! f i))))"
proof -
  have ex: "\<exists>f. inj_on f {i. i < length zs} \<and>
    (\<forall>i<length zs. f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M)"
  proof (rule ri_boundary_slot_transfer[OF route])
    fix i assume i: "i < length zs"
    show "ri_route_at M (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}" by (rule cover[OF i])
  qed
  from ex obtain f where inj: "inj_on f {i. i < length zs}" and point: "\<forall>i<length zs. f i < length rs \<and>
    (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M" by (elim exE conjE)
  show ?thesis
  proof (rule exI[where x=f], rule conjI, rule inj, intro allI impI)
    fix i assume i: "i < length zs"
    have facts: "f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M"
      by (rule mp, rule point[THEN spec[where x=i]], rule i)
    have j: "f i < length rs" by (rule conjunct1[OF facts])
    have ij: "(ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M" by (rule conjunct2[OF facts])
    let ?a = "the (delta (zs ! i))"
    let ?u = "nu (zs ! i)"
    have out: "ri_public_output_at (RIPPar (ri_demand_providers delta nu zs) S) (ri_boundary_slot i) ?a ?u"
      by (rule ri_demand_slot_lookup[OF i, THEN iffD2], rule conjI, rule refl, rule refl)
    obtain w D where look: "ri_public_output_at (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)))
      (ri_vsync_slot C (f i)) ?a w" and dec: "G ?a = Some (RIValueKind D)" and sem: "ri_value_eq T D ?u w"
      using ri_sc_route_public_typed[OF route ij out] by (elim exE conjE)
    note match = ri_vsync_slot_lookup_inner[OF j look]
    have a: "?a = ri_rho e (rs ! f i)" by (rule conjunct1[OF match])
    have w: "w = v (rs ! f i)" by (rule conjunct2[OF match])
    show "f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M \<and>
      ?a = ri_rho e (rs ! f i) \<and> (\<exists>D. G ?a = Some (RIValueKind D) \<and> ri_value_eq T D ?u (v (rs ! f i)))"
      by (rule conjI, rule j, rule conjI, rule ij, rule conjI, rule a, rule exI[where x=D], rule conjI, rule dec, rule sem[unfolded w])
  qed
qed

end
