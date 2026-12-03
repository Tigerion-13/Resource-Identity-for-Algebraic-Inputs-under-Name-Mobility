theory RI_Boundary_Exposure_Cuts
  imports RI_Boundary_List_Cuts
begin

lemma ri_boundary_address_append:
  "ri_active_address (C @ E) = ri_active_address C @ ri_active_address E"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH)
qed

lemma ri_boundary_cut_plug:
  assumes ctx: "ri_act_wf G T C H U" and cut: "ri_boundary_cut H U P i A"
  shows "ri_boundary_cut G T (ri_act_plug C P) (ri_active_address C @ i) (ri_act_plug C A)"
proof -
  obtain E I V a v where e: "ri_act_wf H U E I V" and out: "ri_proc_wf I V (RIPVOut a v)"
    and p: "P = ri_act_plug E (RIPVOut a v)" and i: "i = ri_active_address E"
    and q: "A = ri_act_plug E RIPZero" using cut unfolding ri_boundary_cut_def by (elim exE conjE)
  have c: "ri_act_wf G T (C @ E) I V" by (rule ri_act_append[OF ctx e])
  have pp: "ri_act_plug C P = ri_act_plug (C @ E) (RIPVOut a v)" unfolding p ri_act_plug_append by (rule refl)
  have qq: "ri_act_plug C A = ri_act_plug (C @ E) RIPZero" unfolding q ri_act_plug_append by (rule refl)
  have addr: "ri_active_address C @ i = ri_active_address (C @ E)" unfolding i ri_boundary_address_append by (rule refl)
  show ?thesis unfolding ri_boundary_cut_def
    by (rule exI[where x="C @ E"], rule exI[where x=I], rule exI[where x=V], rule exI[where x=a], rule exI[where x=v],
        rule conjI, rule c, rule conjI, rule out, rule conjI, rule pp, rule conjI, rule addr, rule qq)
qed

lemma ri_boundary_cuts_plug:
  assumes ctx: "ri_act_wf G T C H U" and cut: "ri_boundary_cuts H U P ps A"
  shows "ri_boundary_cuts G T (ri_act_plug C P) (map (\<lambda>i. ri_active_address C @ i) ps) (ri_act_plug C A)"
  using cut
proof (induction ps arbitrary: P A)
  case Nil
  have eq: "P = A" by (rule ri_boundary_cuts_nil_inv[OF Nil.prems])
  have wf: "ri_proc_wf H U A" by (rule ri_boundary_cuts_typed[OF Nil.prems])
  show ?case unfolding eq list.map by (rule ri_boundary_cuts.BCNil, rule ri_act_plug_wf[OF ctx wf])
next
  case (Cons i ps)
  obtain B where l: "ri_boundary_cut H U P i B" and r: "ri_boundary_cuts H U B ps A"
    using ri_boundary_cuts_cons_inv[OF Cons.prems] by (elim exE conjE)
  have lift: "ri_boundary_cut G T (ri_act_plug C P) (ri_active_address C @ i) (ri_act_plug C B)"
    by (rule ri_boundary_cut_plug[OF ctx l])
  have tail: "ri_boundary_cuts G T (ri_act_plug C B) (map (\<lambda>i. ri_active_address C @ i) ps) (ri_act_plug C A)"
    by (rule Cons.IH[OF r])
  show ?case by (simp only: list.map, rule ri_boundary_cuts.BCCons[OF lift tail])
qed

lemma ri_boundary_cuts_left:
  assumes h: "ri_boundary_cuts G T P ps A" and w: "ri_proc_wf G T Q"
  shows "ri_boundary_cuts G T (RIPPar P Q) (map ((#) RIBLeft) ps) (RIPPar A Q)"
  using h
proof (induction ps arbitrary: P A)
  case Nil
  have eq: "P = A" by (rule ri_boundary_cuts_nil_inv[OF Nil.prems])
  have wf: "ri_proc_wf G T A" by (rule ri_boundary_cuts_typed[OF Nil.prems])
  note fin = ri_proc_wf_finite[OF w]
  show ?case unfolding eq list.map by (rule ri_boundary_cuts.BCNil, rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] wf w])
next
  case (Cons i ps)
  obtain B where l: "ri_boundary_cut G T P i B" and r: "ri_boundary_cuts G T B ps A"
    using ri_boundary_cuts_cons_inv[OF Cons.prems] by (elim exE conjE)
  have lift: "ri_boundary_cut G T (RIPPar P Q) (RIBLeft # i) (RIPPar B Q)"
    by (rule ri_boundary_cut_left[OF l w])
  have tail: "ri_boundary_cuts G T (RIPPar B Q) (map ((#) RIBLeft) ps) (RIPPar A Q)"
    by (rule Cons.IH[OF r])
  show ?case by (simp only: list.map, rule ri_boundary_cuts.BCCons[OF lift tail])
qed

text \<open>Lift the pointwise slot equations to whole lists explicitly.
The slot constants can occur unapplied as arguments of map, so their
pointwise definitions alone need not rewrite that occurrence.\<close>
lemma ri_boundary_slot_map:
  "map ri_boundary_slot js = map ((#) RIBLeft) (map ri_provider_address js)"
proof -
  have fun_eq: "ri_boundary_slot = ((#) RIBLeft) \<circ> ri_provider_address"
    by (rule ext, simp only: comp_apply ri_boundary_slot_def)
  show ?thesis unfolding fun_eq map_map by (rule refl)
qed

lemma ri_boundary_vsync_slot_map:
  "map (ri_vsync_slot C) js = map (\<lambda>i. ri_active_address C @ i) (map ri_boundary_slot js)"
proof -
  have fun_eq: "ri_vsync_slot C = ((@) (ri_active_address C)) \<circ> ri_boundary_slot"
    by (rule ext, simp only: comp_apply ri_vsync_slot_def)
  show ?thesis unfolding fun_eq map_map by (rule refl)
qed

lemma ri_boundary_nth_enum:
  "map ((!) xs) [0..<length xs] = xs"
proof (rule nth_equalityI)
  show "length (map ((!) xs) [0..<length xs]) = length xs" by simp
  fix i assume i: "i < length (map ((!) xs) [0..<length xs])"
  have b: "i < length xs" using i by simp
  show "map ((!) xs) [0..<length xs] ! i = xs ! i" using b by simp
qed

lemma ri_boundary_filter_none:
  assumes sub: "set rs \<subseteq> J"
  shows "filter (\<lambda>r. r \<notin> J) rs = []"
  using sub by (induction rs) auto

lemma ri_boundary_all_mask_zero:
  fixes F :: "'i \<Rightarrow> 'd::fs ri_proc"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and wf: "\<forall>r\<in>set rs. ri_proc_wf G T (F r)"
  shows "ri_sc G T (ri_test_list (ri_boundary_mask F (set rs)) rs) RIPZero"
proof -
  have f: "filter (\<lambda>r. r \<notin> set rs) rs = []" by (rule ri_boundary_filter_none, rule subset_refl)
  note sc = ri_boundary_mask_filter[OF fg ft wf, where J="set rs"]
  show ?thesis by (fact sc[unfolded f ri_test_list.simps])
qed

text \<open>The external providers are cut at their displayed addresses,
not by searching the source for matching output terms.\<close>
lemma ri_boundary_external_cuts:
  fixes G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and pay: "ri_demand_assignment G T d nu"
    and dz: "distinct zs" and sz: "set zs = dom d" and w: "ri_proc_wf G T S"
  shows "\<exists>A. ri_boundary_cuts G T (RIPPar (ri_demand_providers d nu zs) S)
      (map ri_boundary_slot [0..<length zs]) A \<and> ri_sc G T A S"
proof -
  let ?F = "(\<lambda>z. RIPVOut (the (d z)) (nu z)) :: ri_vvar \<Rightarrow> 'd ri_proc"
  let ?Z = "ri_test_list (ri_boundary_mask ?F (set zs)) zs"
  have wf: "\<forall>z\<in>set zs. ri_proc_wf G T (?F z)"
    by (rule ballI, rule ri_demand_provider_wf[OF fg ft pay], unfold sz, assumption)
  have idx: "\<forall>i\<in>set [0..<length zs]. i < length zs" by simp
  have di: "distinct (map ((!) zs) [0..<length zs])" unfolding ri_boundary_nth_enum by (rule dz)
  have no: "set (map ((!) zs) [0..<length zs]) \<inter> {} = {}" by simp
  have raw: "ri_boundary_cuts G T (ri_test_list (ri_boundary_mask ?F {}) zs) (map ri_provider_address [0..<length zs])
    (ri_test_list (ri_boundary_mask ?F ({} \<union> set (map ((!) zs) [0..<length zs]))) zs)"
    by (rule ri_boundary_mask_cuts[OF fg ft wf dz idx di no])
  have inner: "ri_boundary_cuts G T (ri_demand_providers d nu zs) (map ri_provider_address [0..<length zs]) ?Z"
    using raw by (simp only: ri_boundary_mask_empty ri_boundary_nth_enum Un_empty_left ri_demand_providers_def)
  have whole: "ri_boundary_cuts G T (RIPPar (ri_demand_providers d nu zs) S) (map ri_boundary_slot [0..<length zs]) (RIPPar ?Z S)"
    unfolding ri_boundary_slot_map by (rule ri_boundary_cuts_left, rule inner, rule w)
  have zero: "ri_sc G T ?Z RIPZero" by (rule ri_boundary_all_mask_zero[OF fg ft wf])
  have mid: "ri_sc G T (RIPPar ?Z S) (RIPPar RIPZero S)" by (rule ri_sc_par_left[OF zero w])
  have z: "ri_proc_wf G T RIPZero" by (rule ri_sc_target[OF zero])
  have sc: "ri_sc G T (RIPPar ?Z S) S"
    by (rule ri_sc.SCTrans, rule mid, rule ri_sc.SCTrans, rule ri_sc_par_comm_wf[OF z w], rule ri_sc_par_unit[OF w])
  show ?thesis by (rule exI[where x="RIPPar ?Z S"], rule conjI, rule whole, rule sc)
qed

text \<open>Remove exactly the chosen slots of a fixed primitive.  The
remaining provider list is the filter of the original resource enumeration.\<close>
lemma ri_boundary_leaf_cuts:
  fixes G :: "'d::fs ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and en: "ri_provider_enum k e rs"
    and pay: "ri_payload_resources H U k e v"
    and w: "ri_proc_wf H U (RIPVIn e x P)"
    and idx: "\<forall>i\<in>set js. i < length rs" and dis: "distinct (map ((!) rs) js)"
  shows "\<exists>B. ri_boundary_cuts G T (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)))
      (map (ri_vsync_slot C) js) B \<and>
    ri_sc G T B (ri_act_plug C (RIPPar (RIPVIn e x P) (ri_provider_list e v (filter (\<lambda>r. r \<notin> set (map ((!) rs) js)) rs))))"
proof -
  let ?F = "(\<lambda>r. RIPVOut (ri_rho e r) (v r)) :: ri_role set \<Rightarrow> 'd ri_proc"
  let ?J = "set (map ((!) rs) js)"
  let ?Z = "ri_test_list (ri_boundary_mask ?F ?J) rs"
  let ?I = "filter (\<lambda>r. r \<notin> ?J) rs"
  have dr: "distinct rs" and sr: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by auto
  note fin = ri_act_hole_finite[OF ctx]
  have fg: "finite (dom H)" by (rule fin[THEN conjunct1])
  have ft: "finite (dom U)" by (rule fin[THEN conjunct2])
  have wf: "\<forall>r\<in>set rs. ri_proc_wf H U (?F r)"
    by (rule ballI, rule ri_provider_output_wf[OF fg ft pay], unfold sr, assumption)
  have no: "?J \<inter> {} = {}" by simp
  have raw: "ri_boundary_cuts H U (ri_test_list (ri_boundary_mask ?F {}) rs) (map ri_provider_address js)
      (ri_test_list (ri_boundary_mask ?F ({} \<union> ?J)) rs)"
    by (rule ri_boundary_mask_cuts[OF fg ft wf dr idx dis no])
  have inner: "ri_boundary_cuts H U (ri_provider_list e v rs) (map ri_provider_address js) ?Z"
    using raw by (simp only: ri_boundary_mask_empty Un_empty_left ri_provider_list_as_test)
  have leaf: "ri_boundary_cuts H U (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)) (map ri_boundary_slot js) (RIPPar ?Z (RIPVIn e x P))"
    unfolding ri_boundary_slot_map by (rule ri_boundary_cuts_left, rule inner, rule w)
  have whole: "ri_boundary_cuts G T (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)))
      (map (ri_vsync_slot C) js) (ri_act_plug C (RIPPar ?Z (RIPVIn e x P)))"
    unfolding ri_boundary_vsync_slot_map by (rule ri_boundary_cuts_plug, rule ctx, rule leaf)
  have filtered: "ri_sc H U ?Z (ri_provider_list e v ?I)"
    unfolding ri_provider_list_as_test by (rule ri_boundary_mask_filter[OF fg ft wf])
  have wfI: "ri_proc_wf H U (ri_provider_list e v ?I)" by (rule ri_sc_target[OF filtered])
  have a: "ri_sc H U (RIPPar ?Z (RIPVIn e x P)) (RIPPar (ri_provider_list e v ?I) (RIPVIn e x P))"
    by (rule ri_sc_par_left[OF filtered w])
  have b: "ri_sc H U (RIPPar (ri_provider_list e v ?I) (RIPVIn e x P)) (RIPPar (RIPVIn e x P) (ri_provider_list e v ?I))"
    by (rule ri_sc_par_comm_wf[OF wfI w])
  have sc: "ri_sc G T (ri_act_plug C (RIPPar ?Z (RIPVIn e x P)))
      (ri_act_plug C (RIPPar (RIPVIn e x P) (ri_provider_list e v ?I)))"
    by (rule ri_act_plug_sc[OF ctx ri_sc.SCTrans[OF a b]])
  show ?thesis by (rule exI[where x="ri_act_plug C (RIPPar ?Z (RIPVIn e x P))"], rule conjI, rule whole, rule sc)
qed

end
