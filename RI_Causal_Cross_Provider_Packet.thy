theory RI_Causal_Cross_Provider_Packet
  imports RI_Causal_Private_Boundary
begin

text \<open>Bridge from the role-indexed ownership invariant to the
  previously verified positional public-output extraction. The value
  is existential here; it is the value at the actual source address.\<close>
lemma ri_role_public_value_output:
  assumes use_at: "ri_role_public P i u a" and pos: "i \<in> ri_prefix_positions RITagVOut P"
  shows "\<exists>v. ri_public_output_at P i a v"
  using use_at pos
proof (induction rule: ri_role_public.induct)
  case (RPOut a v)
  show ?case by (rule exI[where x=v], rule ri_public_output_at.POOut)
next
  case RPIn
  show ?case using RPIn.prems by simp
next
  case (RPLeft P i r a Q)
  have at: "i \<in> ri_prefix_positions RITagVOut P"
    using RPLeft.prems unfolding ri_prefix_positions_par ri_path_prefix_def by auto
  from RPLeft.IH[OF at] obtain v where q: "ri_public_output_at P i a v" by (elim exE)
  show ?case by (rule exI[where x=v], rule ri_public_output_at.POLeft, fact q)
next
  case (RPRight Q i r a P)
  have at: "i \<in> ri_prefix_positions RITagVOut Q"
    using RPRight.prems unfolding ri_prefix_positions_par ri_path_prefix_def by auto
  from RPRight.IH[OF at] obtain v where q: "ri_public_output_at Q i a v" by (elim exE)
  show ?case by (rule exI[where x=v], rule ri_public_output_at.PORight, fact q)
next
  case (RPNew P i r a n K)
  have at: "i \<in> ri_prefix_positions RITagVOut P"
    using RPNew.prems unfolding ri_prefix_positions_new ri_path_prefix_def by auto
  from RPNew.IH[OF at] obtain v where q: "ri_public_output_at P i a v" by (elim exE)
  show ?case by (rule exI[where x=v], rule ri_public_output_at.PONew, fact q, fact RPNew.hyps(2))
qed

lemma ri_record_vsync_provider_role_exists:
  assumes red: "ri_red_cert k G T X Y r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "n < length rs"
  shows "\<exists>u. u \<in> ri_roles e \<and> rs ! n = ri_mu k e u"
proof -
  from ri_red_cert_joint_normalize_fixed_leaf[OF red leaf] obtain c d where
    prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)" by (elim exE conjE)
  have en: "ri_provider_enum k e rs" by (rule ri_prim_cert_vsync_data[THEN conjunct2, THEN conjunct2, THEN conjunct1], fact prim)
  have eq: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by (rule conjunct2)
  have member: "rs ! n \<in> set rs" by (rule nth_mem, fact idx)
  have im: "rs ! n \<in> ri_mu k e ` ri_roles e" by (fact member[unfolded eq, folded ri_mu_image])
  from im obtain u where at: "u \<in> ri_roles e" and eq_u: "rs ! n = ri_mu k e u" by (elim imageE)
  show ?thesis by (rule exI[where x=u], rule conjI, fact at, fact eq_u)
qed

text \<open>For a receiver in the right operand every actual provider
  whose origin is in the left operand is public there. There is no
  separate public-packet premise and no comparison of provider labels
  to choose the occurrence.\<close>
lemma ri_cpar_vsync_cross_provider_left:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "n < length rs"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and prov: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j"
  shows "\<exists>w. ri_public_output_at F j (ri_rho e (rs ! n)) w"
proof -
  from ri_record_vsync_provider_role_exists[OF red leaf idx] obtain u where
    role_at: "u \<in> ri_roles e" and resource: "rs ! n = ri_mu k e u" by (elim exE conjE)
  have opposite: "(\<exists>i j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j) \<or>
      (\<exists>i j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i \<and>
      ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j)"
    by (rule disjI2, rule exI[where x=i], rule exI[where x=j], rule conjI, fact recv, fact prov)
  have pair: "ri_role_public (RIPPar F P) (ri_record_prefix_origin r RITagVIn [RIBRight]) u (ri_incidence e u) \<and>
      ri_role_public (RIPPar F P) (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)) [] (ri_incidence e u)"
    by (rule ri_cpar_vsync_cross_role_public(3), fact red, fact leaf, fact role_at, fact idx, fact resource, fact opposite)
  have name: "ri_rho e (rs ! n) = ri_incidence e u" unfolding resource by (rule ri_rho_mu, fact role_at)
  have use_at: "ri_role_public F j [] (ri_rho e (rs ! n))"
    using pair[THEN conjunct2] by (simp only: prov ri_role_public_left name)
  have sel: "(RITagVOut,ri_boundary_slot n) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))"
    using idx by auto
  have at: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) \<in> ri_prefix_positions RITagVOut (RIPPar F P)"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact sel)
  have local_at: "j \<in> ri_prefix_positions RITagVOut F"
    using at unfolding prov ri_prefix_positions_par ri_path_prefix_def by auto
  show ?thesis by (rule ri_role_public_value_output, fact use_at, fact local_at)
qed

text \<open>Discharge precisely the public-at premise of
  ri_cpar_record_vsync_public_left_packet from RI6c25. Arbitrary subsets
  of the fixed provider enumeration are allowed.\<close>
theorem ri_cpar_vsync_left_public_automatic:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>n\<in>set js. n < length rs"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
  shows "\<forall>j\<in>set (ri_cpar_left_paths (ri_cpar_vsync_sources r js)). \<exists>a w. ri_public_output_at F j a w"
proof (intro ballI)
  fix j assume mem: "j \<in> set (ri_cpar_left_paths (ri_cpar_vsync_sources r js))"
  from mem obtain p where p: "p \<in> set (ri_cpar_vsync_sources r js)" and hd: "hd p = RIBLeft" and tl: "j = tl p"
    unfolding ri_cpar_left_paths_def by auto
  from p obtain n where n: "n \<in> set js" and peq: "p = ri_route_at (converse (ri_red_pre_route r)) (ri_vsync_slot (ri_red_path r) n)"
    unfolding ri_cpar_vsync_sources_def ri_cpar_vsync_slots_def by auto
  have lt: "n < length rs" by (rule bspec, fact idx, fact n)
  have origin: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = p"
    by (rule trans, rule ri_record_provider_origin_exact, fact red, rule peq[symmetric])
  have sel: "(RITagVOut,ri_boundary_slot n) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" using lt by auto
  have at: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) \<in> ri_prefix_positions RITagVOut (RIPPar F P)"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact sel)
  have nz: "p \<noteq> []" using at unfolding origin ri_prefix_positions_par ri_path_prefix_def by auto
  have eq: "p = RIBLeft # j"
  proof (cases p)
    case Nil
    have bad: "p = []" by (fact Nil)
    from nz bad show ?thesis by (rule notE)
  next
    case (Cons a ps)
    have h: "a = RIBLeft" using hd unfolding Cons by simp
    have t: "j = ps" using tl unfolding Cons by simp
    show ?thesis unfolding Cons h t by (rule refl)
  qed
  have prov: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j" by (rule trans, fact origin, fact eq)
  from ri_cpar_vsync_cross_provider_left[OF red leaf lt recv prov] obtain w where out_at: "ri_public_output_at F j (ri_rho e (rs ! n)) w" by (elim exE)
  show "\<exists>a w. ri_public_output_at F j a w" by (rule exI[where x="ri_rho e (rs ! n)"], rule exI[where x=w], fact out_at)
qed


theorem ri_cpar_record_vsync_left_packet_from_receiver:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>i\<in>set js. i < length rs" and dis: "distinct js"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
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
  have public_at: "\<forall>j\<in>set (ri_cpar_left_paths (ri_cpar_vsync_sources r js)). \<exists>a w. ri_public_output_at F j a w"
    by (rule ri_cpar_vsync_left_public_automatic, fact red, fact leaf, fact idx, fact recv)
  show ?thesis by (rule ri_cpar_record_vsync_public_left_packet, fact red, fact leaf, fact idx, fact dis, fact public_at)
qed

end
