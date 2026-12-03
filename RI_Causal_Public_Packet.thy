theory RI_Causal_Public_Packet
  imports RI_Causal_VSync_Provenance
begin

text \<open>A public output can be extruded from its actual active path
without changing the cut residual. The scope condition is relative to
that path, not merely a name occurring somewhere in the whole term.\<close>
lemma ri_cpar_public_plug_exposure:
  fixes G :: "'d::fs ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and wf: "ri_proc_wf H U (RIPVOut a v)"
    and fr: "a \<notin> ri_boundary_binders C"
  shows "ri_sc G T (ri_act_plug C (RIPVOut a v)) (RIPPar (RIPVOut a v) (ri_act_plug C RIPZero))"
  using ctx wf fr
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule ri_sc.SCSym, rule ri_sc_par_unit, fact AHole.prems(1))
next
  case (ALeft G T C H U S)
  have fr0: "a \<notin> ri_boundary_binders C" using ALeft.prems(2) by simp
  show ?case unfolding ri_act_plug.simps
    by (rule ri_vout_exposure_par, rule ALeft.IH, fact ALeft.prems(1), fact fr0, fact ALeft.hyps(2))
next
  case (ARight G T S C H U)
  have fr0: "a \<notin> ri_boundary_binders C" using ARight.prems(2) by simp
  have sc: "ri_sc G T (ri_act_plug C (RIPVOut a v)) (RIPPar (RIPVOut a v) (ri_act_plug C RIPZero))"
    by (rule ARight.IH, fact ARight.prems(1), fact fr0)
  have src: "ri_proc_wf G T (ri_act_plug C (RIPVOut a v))" by (rule ri_sc_source, fact sc)
  have both: "ri_proc_wf G T (RIPPar (RIPVOut a v) (ri_act_plug C RIPZero))" by (rule ri_sc_target, fact sc)
  note parts = ri_completion_wf_par_components[OF both]
  have p: "ri_sc G T (RIPPar S (ri_act_plug C (RIPVOut a v))) (RIPPar (ri_act_plug C (RIPVOut a v)) S)"
    by (rule ri_sc_par_comm_wf, fact ARight.hyps(1), fact src)
  have q: "ri_sc G T (RIPPar (ri_act_plug C (RIPVOut a v)) S) (RIPPar (RIPVOut a v) (RIPPar (ri_act_plug C RIPZero) S))"
    by (rule ri_vout_exposure_par, fact sc, fact ARight.hyps(1))
  have tail: "ri_sc G T (RIPPar (ri_act_plug C RIPZero) S) (RIPPar S (ri_act_plug C RIPZero))"
    by (rule ri_sc_par_comm_wf, fact parts[THEN conjunct2], fact ARight.hyps(1))
  have last: "ri_sc G T (RIPPar (RIPVOut a v) (RIPPar (ri_act_plug C RIPZero) S)) (RIPPar (RIPVOut a v) (RIPPar S (ri_act_plug C RIPZero)))"
    by (rule ri_sc_par_right, fact parts[THEN conjunct1], fact tail)
  show ?case unfolding ri_act_plug.simps by (rule ri_sc.SCTrans, fact p, rule ri_sc.SCTrans, fact q, fact last)
next
  case (ANew G T n K C H U)
  have fr0: "a \<notin> ri_boundary_binders C" using ANew.prems(2) by simp
  have an: "a \<noteq> n" using ANew.prems(2) by simp
  have ne: "n \<noteq> a"
  proof
    assume eq: "n = a"
    have rev_eq: "a = n" by (rule sym, fact eq)
    from an rev_eq show False by (rule notE)
  qed
  show ?case unfolding ri_act_plug.simps
    by (rule ri_vout_exposure_res, rule ANew.IH, fact ANew.prems(1), fact fr0,
        fact ANew.hyps(3), fact ne, fact ANew.hyps(1), fact ANew.hyps(2))
qed

lemma ri_cpar_public_cut_exposure:
  fixes G :: "'d::fs ri_nctx"
  assumes cut: "ri_boundary_cut G T P i Q" and look: "ri_public_output_at P i a v"
  shows "ri_sc G T P (RIPPar (RIPVOut a v) Q)"
proof -
  from cut obtain C H U b w where ctx: "ri_act_wf G T C H U" and wf: "ri_proc_wf H U (RIPVOut b w)"
    and src: "P = ri_act_plug C (RIPVOut b w)" and ix: "i = ri_active_address C"
    and dst: "Q = ri_act_plug C RIPZero" unfolding ri_boundary_cut_def by (elim exE conjE)
  have lookup: "ri_public_output_at (ri_act_plug C (RIPVOut b w)) (ri_active_address C @ []) a v"
    using look[unfolded src ix] by simp
  have inside: "ri_public_output_at (RIPVOut b w :: 'd ri_proc) [] a v \<and> a \<notin> ri_boundary_binders C"
    by (rule ri_public_output_plug_iff[THEN iffD1], fact lookup)
  have eqs: "a = b \<and> v = w" using inside by simp
  have eq_a: "a = b" by (fact eqs[THEN conjunct1])
  have eq_v: "v = w" by (fact eqs[THEN conjunct2])
  have fr: "b \<notin> ri_boundary_binders C" by (fact inside[THEN conjunct2, unfolded eq_a])
  show ?thesis unfolding src dst eq_a eq_v
    by (rule ri_cpar_public_plug_exposure, fact ctx, fact wf, fact fr)
qed

lemma ri_cpar_public_cut_lts:
  assumes cut: "ri_boundary_cut G T P i Q" and look: "ri_public_output_at P i a v"
  shows "ri_lts k G T P (RIAVOut a v) Q"
  by (rule ri_vout_exposure_lts, rule ri_cpar_public_cut_exposure, fact cut, fact look)

text \<open>Deleting one active output changes no other public lookup.
This is a structural statement about the actual address of the hole;
no structural congruence or arbitrary choice of an equal output is used.\<close>
lemma ri_cpar_other_public_plug:
  assumes look: "ri_public_output_at (ri_act_plug C (RIPVOut a v)) i b w"
    and ne: "i \<noteq> ri_active_address C"
  shows "ri_public_output_at (ri_act_plug C RIPZero) i b w"
  using look ne
proof (induction C arbitrary: i)
  case Nil
  then show ?case by simp
next
  case (Cons frame C)
  show ?case
  proof (cases frame)
    case (RIAParL S)
    have l: "ri_public_output_at (RIPPar (ri_act_plug C (RIPVOut a v)) S) i b w"
      by (fact Cons.prems(1)[unfolded RIAParL ri_act_plug.simps])
    have pos: "i \<in> ri_output_positions (RIPPar (ri_act_plug C (RIPVOut a v)) S)"
      by (rule ri_public_output_position, fact l)
    from ri_cpar_output_position_partition[OF pos] show ?thesis
    proof (rule disjE)
      assume ex_left: "\<exists>j. i = RIBLeft # j \<and> j \<in> ri_output_positions (ri_act_plug C (RIPVOut a v))"
      from ex_left obtain j where ix: "i = RIBLeft # j" by (elim exE conjE)
      have inner: "ri_public_output_at (ri_act_plug C (RIPVOut a v)) j b w" using l unfolding ix by simp
      have neq: "j \<noteq> ri_active_address C" using Cons.prems(2) unfolding RIAParL ix by simp
      have r: "ri_public_output_at (ri_act_plug C RIPZero) j b w" by (rule Cons.IH, fact inner, fact neq)
      show ?thesis unfolding RIAParL ix ri_act_plug.simps by (rule ri_public_output_at.POLeft, fact r)
    next
      assume ex_right: "\<exists>j. i = RIBRight # j \<and> j \<in> ri_output_positions S"
      from ex_right obtain j where ix: "i = RIBRight # j" by (elim exE conjE)
      have r: "ri_public_output_at S j b w" using l unfolding ix by simp
      show ?thesis unfolding RIAParL ix ri_act_plug.simps by (rule ri_public_output_at.PORight, fact r)
    qed
  next
    case (RIAParR S)
    have l: "ri_public_output_at (RIPPar S (ri_act_plug C (RIPVOut a v))) i b w"
      by (fact Cons.prems(1)[unfolded RIAParR ri_act_plug.simps])
    have pos: "i \<in> ri_output_positions (RIPPar S (ri_act_plug C (RIPVOut a v)))"
      by (rule ri_public_output_position, fact l)
    from ri_cpar_output_position_partition[OF pos] show ?thesis
    proof (rule disjE)
      assume ex_left: "\<exists>j. i = RIBLeft # j \<and> j \<in> ri_output_positions S"
      from ex_left obtain j where ix: "i = RIBLeft # j" by (elim exE conjE)
      have r: "ri_public_output_at S j b w" using l unfolding ix by simp
      show ?thesis unfolding RIAParR ix ri_act_plug.simps by (rule ri_public_output_at.POLeft, fact r)
    next
      assume ex_right: "\<exists>j. i = RIBRight # j \<and> j \<in> ri_output_positions (ri_act_plug C (RIPVOut a v))"
      from ex_right obtain j where ix: "i = RIBRight # j" by (elim exE conjE)
      have inner: "ri_public_output_at (ri_act_plug C (RIPVOut a v)) j b w" using l unfolding ix by simp
      have neq: "j \<noteq> ri_active_address C" using Cons.prems(2) unfolding RIAParR ix by simp
      have r: "ri_public_output_at (ri_act_plug C RIPZero) j b w" by (rule Cons.IH, fact inner, fact neq)
      show ?thesis unfolding RIAParR ix ri_act_plug.simps by (rule ri_public_output_at.PORight, fact r)
    qed
  next
    case (RIANew n K)
    have l: "ri_public_output_at (RIPNew n K (ri_act_plug C (RIPVOut a v))) i b w"
      by (fact Cons.prems(1)[unfolded RIANew ri_act_plug.simps])
    have pos: "i \<in> ri_output_positions (RIPNew n K (ri_act_plug C (RIPVOut a v)))"
      by (rule ri_public_output_position, fact l)
    from pos obtain j where ix: "i = RIBBody # j"
      unfolding ri_output_positions_new ri_path_prefix_def by auto
    have inner: "ri_public_output_at (ri_act_plug C (RIPVOut a v)) j b w" using l unfolding ix by simp
    have fr: "b \<noteq> n" using l unfolding ix by simp
    have neq: "j \<noteq> ri_active_address C" using Cons.prems(2) unfolding RIANew ix by simp
    have r: "ri_public_output_at (ri_act_plug C RIPZero) j b w" by (rule Cons.IH, fact inner, fact neq)
    show ?thesis unfolding RIANew ix ri_act_plug.simps by (rule ri_public_output_at.PONew, fact r, fact fr)
  qed
qed

lemma ri_cpar_public_cut_other:
  assumes cut: "ri_boundary_cut G T P i Q" and look: "ri_public_output_at P j a v" and ne: "j \<noteq> i"
  shows "ri_public_output_at Q j a v"
proof -
  from cut obtain C H U b w where src: "P = ri_act_plug C (RIPVOut b w)"
    and ix: "i = ri_active_address C" and dst: "Q = ri_act_plug C RIPZero"
    unfolding ri_boundary_cut_def by (elim exE conjE)
  show ?thesis unfolding dst by (rule ri_cpar_other_public_plug, fact look[unfolded src], fact ne[unfolded ix])
qed

text \<open>Actual public packet extraction. Entries retain their source
addresses even when their output terms are equal. The exact cut result
is the spectator residual. This is valid for every selected list of
public outputs, with no premise that the packet is already exposed.\<close>
lemma ri_cpar_public_packet_exposure:
  fixes G :: "'d::fs ri_nctx" and es :: "(ri_boundary_path \<times> ri_name \<times> ri_value_expression) list"
  assumes cuts: "ri_boundary_cuts G T P (map fst es) Q"
    and dis: "distinct (map fst es)"
    and labels: "\<forall>e\<in>set es. ri_public_output_at P (fst e) (fst (snd e)) (snd (snd e))"
  shows "ri_sc G T P (RIPPar (ri_test_list (\<lambda>e. RIPVOut (fst (snd e)) (snd (snd e))) es) Q)"
  using cuts dis labels
proof (induction es arbitrary: P Q)
  case Nil
  have cut: "ri_boundary_cuts G T P [] Q" by (fact Nil.prems(1)[unfolded list.map])
  have eq: "P = Q" by (rule ri_boundary_cuts_nil_inv, fact cut)
  have wf: "ri_proc_wf G T Q" by (rule ri_boundary_cuts_typed, fact cut)
  have sc: "ri_sc G T (RIPPar Q RIPZero) Q" by (rule ri_sc_par_unit, fact wf)
  have z: "ri_proc_wf G T RIPZero" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_source, fact sc)
  show ?case unfolding eq ri_test_list.simps
    by (rule ri_sc.SCSym, rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact z, fact wf, fact sc)
next
  case (Cons e es)
  let ?out = "RIPVOut (fst (snd e)) (snd (snd e)) :: 'd ri_proc"
  let ?packet = "ri_test_list (\<lambda>e. RIPVOut (fst (snd e)) (snd (snd e))) es :: 'd ri_proc"
  have full: "ri_boundary_cuts G T P (fst e # map fst es) Q" by (fact Cons.prems(1)[unfolded list.map])
  from ri_boundary_cuts_cons_inv[OF full] obtain P0 where cut: "ri_boundary_cut G T P (fst e) P0"
    and tail: "ri_boundary_cuts G T P0 (map fst es) Q" by (elim exE conjE)
  have look: "ri_public_output_at P (fst e) (fst (snd e)) (snd (snd e))" using Cons.prems(3) by simp
  have d: "distinct (map fst es)" using Cons.prems(2) by simp
  have tail_labels: "\<forall>f\<in>set es. ri_public_output_at P0 (fst f) (fst (snd f)) (snd (snd f))"
  proof (rule ballI)
    fix f assume f: "f \<in> set es"
    have l: "ri_public_output_at P (fst f) (fst (snd f)) (snd (snd f))" using Cons.prems(3) f by simp
    have absent: "fst e \<notin> fst ` set es"
      using Cons.prems(2) by simp
    have member: "fst f \<in> fst ` set es"
      by (rule imageI, fact f)
    have ne: "fst f \<noteq> fst e"
    proof
      assume eq: "fst f = fst e"
      have member_e: "fst e \<in> fst ` set es"
        by (fact member[unfolded eq])
      from absent member_e show False by (rule notE)
    qed
    show "ri_public_output_at P0 (fst f) (fst (snd f)) (snd (snd f))"
      by (rule ri_cpar_public_cut_other, fact cut, fact l, fact ne)
  qed
  have first: "ri_sc G T P (RIPPar ?out P0)" by (rule ri_cpar_public_cut_exposure, fact cut, fact look)
  have next_sc: "ri_sc G T P0 (RIPPar ?packet Q)" by (rule Cons.IH, fact tail, fact d, fact tail_labels)
  have out_wf: "ri_proc_wf G T ?out" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_target, fact first)
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF next_sc]]
  have lift: "ri_sc G T (RIPPar ?out P0) (RIPPar ?out (RIPPar ?packet Q))"
    by (rule ri_sc_par_right, fact out_wf, fact next_sc)
  have reassoc: "ri_sc G T (RIPPar ?out (RIPPar ?packet Q)) (RIPPar (RIPPar ?out ?packet) Q)"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact out_wf, fact parts[THEN conjunct1], fact parts[THEN conjunct2])
  show ?case unfolding ri_test_list.simps
    by (rule ri_sc.SCTrans, fact first, rule ri_sc.SCTrans, fact lift, fact reassoc)
qed

text \<open>A successful ordered cut cannot repeat an address: a cut removes
that address and all subsequent cuts only remove further addresses.\<close>
lemma ri_cpar_cuts_distinct:
  assumes h: "ri_boundary_cuts G T P ps Q"
  shows "distinct ps \<and> set ps \<subseteq> ri_output_positions P"
  using h
proof (induction rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by simp
next
  case (BCCons G T P i Q ps R)
  have at: "i \<in> ri_output_positions P" by (rule ri_boundary_cut_selected, fact BCCons.hyps(1))
  have del: "ri_output_positions Q = ri_output_positions P - {i}"
    by (rule ri_boundary_cut_positions, fact BCCons.hyps(1))
  have tail: "set ps \<subseteq> ri_output_positions P - {i}" by (fact BCCons.IH[THEN conjunct2, unfolded del])
  show ?case using at tail BCCons.IH by auto
qed

lemma ri_cpar_public_packet_of_cuts:
  fixes G :: "'d::fs ri_nctx"
  assumes cuts: "ri_boundary_cuts G T P ps Q"
    and public_at: "\<forall>i\<in>set ps. \<exists>a v. ri_public_output_at P i a v"
  shows "\<exists>es. map fst es = ps \<and>
    (\<forall>e\<in>set es. ri_public_output_at P (fst e) (fst (snd e)) (snd (snd e))) \<and>
    ri_sc G T P (RIPPar (ri_test_list (\<lambda>e. RIPVOut (fst (snd e)) (snd (snd e))) es) Q)"
proof -
  let ?lab = "\<lambda>i. SOME av. ri_public_output_at P i (fst av) (snd av)"
  let ?es = "map (\<lambda>i. (i,?lab i)) ps"
  have eq: "map fst ?es = ps" by (simp add: map_map comp_def)
  have labels: "\<forall>e\<in>set ?es. ri_public_output_at P (fst e) (fst (snd e)) (snd (snd e))"
  proof (rule ballI)
    fix e assume mem: "e \<in> set ?es"
    from mem obtain i where i: "i \<in> set ps" and e: "e = (i,?lab i)" by auto
    have ex: "\<exists>a v. ri_public_output_at P i a v" using public_at i by blast
    from ex obtain a v where av: "ri_public_output_at P i a v" by (elim exE)
    have ex_pair: "\<exists>av. ri_public_output_at P i (fst av) (snd av)"
      by (rule exI[where x="(a,v)"], simp only: fst_conv snd_conv, fact av)
    have chosen: "ri_public_output_at P i (fst (?lab i)) (snd (?lab i))" by (rule someI_ex, fact ex_pair)
    show "ri_public_output_at P (fst e) (fst (snd e)) (snd (snd e))"
      unfolding e by (simp only: fst_conv snd_conv, fact chosen)
  qed
  have cuts_es: "ri_boundary_cuts G T P (map fst ?es) Q" unfolding eq by (fact cuts)
  have di: "distinct (map fst ?es)" by (rule ri_cpar_cuts_distinct[THEN conjunct1], fact cuts_es)
  have exposure: "ri_sc G T P (RIPPar (ri_test_list (\<lambda>e. RIPVOut (fst (snd e)) (snd (snd e))) ?es) Q)"
    by (rule ri_cpar_public_packet_exposure, fact cuts_es, fact di, fact labels)
  show ?thesis by (rule exI[where x="?es"], rule conjI, fact eq, rule conjI, fact labels, fact exposure)
qed

text \<open>Selected public providers of the common left component can now
be extracted from the fixed reduction itself. Publicness is an explicit
premise; a private subject must instead retain its lexical owner and
cannot be extruded into a public packet by this lemma. No exposure of F
as a packet in the source is assumed. The right cut, exact residual
route, filtered primitive and actual terminal route are all retained.\<close>
theorem ri_cpar_record_vsync_public_left_packet:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>i\<in>set js. i < length rs" and dis: "distinct js"
    and public_at: "\<forall>i\<in>set (ri_cpar_left_paths (ri_cpar_vsync_sources r js)). \<exists>a v. ri_public_output_at F i a v"
  shows "\<exists>F0 P0 Z d q es.
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r js)) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r js) Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)) \<and>
    ri_sc G T Z (ri_act_plug (ri_red_path r)
      (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs)))) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    map fst es = ri_cpar_left_paths (ri_cpar_vsync_sources r js) \<and>
    (\<forall>entry\<in>set es. ri_public_output_at F (fst entry) (fst (snd entry)) (snd (snd entry))) \<and>
    ri_sc G T F (RIPPar (ri_test_list (\<lambda>entry. RIPVOut (fst (snd entry)) (snd (snd entry))) es) F0)"
proof -
  from ri_cpar_record_vsync_partition[OF red leaf idx dis] obtain F0 P0 Z d q where
    f: "ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0"
    and p: "ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r js)) P0"
    and cut: "ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r js) Z"
    and sc: "ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js))"
    and mid: "ri_sc G T Z (ri_act_plug (ri_red_path r)
      (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs))))"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r)"
    by (elim exE conjE)
  have ex: "\<exists>es. map fst es = ri_cpar_left_paths (ri_cpar_vsync_sources r js) \<and>
    (\<forall>entry\<in>set es. ri_public_output_at F (fst entry) (fst (snd entry)) (snd (snd entry))) \<and>
    ri_sc G T F (RIPPar (ri_test_list (\<lambda>entry. RIPVOut (fst (snd entry)) (snd (snd entry))) es) F0)"
    by (rule ri_cpar_public_packet_of_cuts, fact f, fact public_at)
  from ex obtain es where eq: "map fst es = ri_cpar_left_paths (ri_cpar_vsync_sources r js)"
    and labels: "\<forall>entry\<in>set es. ri_public_output_at F (fst entry) (fst (snd entry)) (snd (snd entry))"
    and packet: "ri_sc G T F (RIPPar (ri_test_list (\<lambda>entry. RIPVOut (fst (snd entry)) (snd (snd entry))) es) F0)"
    by (elim exE conjE)
  show ?thesis by (rule exI[where x=F0], rule exI[where x=P0], rule exI[where x=Z], rule exI[where x=d],
      rule exI[where x=q], rule exI[where x=es], rule conjI, fact f, rule conjI, fact p,
      rule conjI, fact cut, rule conjI, fact sc, rule conjI, fact mid, rule conjI, fact post,
      rule conjI, fact eq, rule conjI, fact labels, fact packet)
qed

end
