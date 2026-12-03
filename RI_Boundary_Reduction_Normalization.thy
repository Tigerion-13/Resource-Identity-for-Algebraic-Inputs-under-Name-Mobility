theory RI_Boundary_Reduction_Normalization
  imports RI_Boundary_Reduction_Record
begin

text \<open>Normalization of a FIXED reduction record. The only existential
objects introduced here are SC certificates for the normalized routes.
The primitive package, context and both routes are constrained to the
actual recursive projections of the given record.\<close>
definition ri_red_routed_exposure where
  "ri_red_routed_exposure k G T P Q r \<longleftrightarrow>
    (\<exists>H U L R p c d. ri_red_leaf r = (H,U,L,R,p) \<and>
      ri_act_wf G T (ri_red_path r) H U \<and> ri_prim_cert k H U L R p \<and>
      ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r) \<and>
      ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r))"

lemma ri_red_routed_exposureI:
  assumes leaf: "ri_red_leaf r = (H,U,L,R,p)"
    and ctx: "ri_act_wf G T (ri_red_path r) H U"
    and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)"
  shows "ri_red_routed_exposure k G T P Q r"
  unfolding ri_red_routed_exposure_def
  by (rule exI[where x=H], rule exI[where x=U], rule exI[where x=L], rule exI[where x=R],
      rule exI[where x=p], rule exI[where x=c], rule exI[where x=d],
      rule conjI, rule leaf, rule conjI, rule ctx, rule conjI, rule prim, rule conjI, rule pre, rule post)

lemma ri_red_routed_exposure_prim:
  fixes G :: "'d::fs ri_nctx"
  assumes p: "ri_prim_cert k G T P Q p"
  shows "ri_red_routed_exposure k G T P Q (RIBRPrim (G,T,P,Q,p))"
proof -
  let ?r = "(RIBRPrim (G,T,P,Q,p) :: 'd ri_red_record)"
  note wf = ri_prim_typed[OF ri_prim_cert_forget[OF p]]
  note fin = ri_proc_wf_finite[OF wf[THEN conjunct1]]
  have ctx: "ri_act_wf G T [] G T"
    by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have pre: "ri_sc_route G T P P (RIBCRef G T P) (ri_route_id (ri_output_positions P))"
    by (rule ri_sc_route.SCRef, rule wf[THEN conjunct1])
  have post: "ri_sc_route G T Q Q (RIBCRef G T Q) (ri_route_id (ri_output_positions Q))"
    by (rule ri_sc_route.SCRef, rule wf[THEN conjunct2])
  show ?thesis
  proof (rule ri_red_routed_exposureI[where H=G and U=T and L=P and R=Q and p=p and c="RIBCRef G T P" and d="RIBCRef G T Q"])
    show "ri_red_leaf ?r = (G,T,P,Q,p)" by (rule ri_red_leaf.simps(1))
    show "ri_act_wf G T (ri_red_path ?r) G T"
      unfolding ri_red_path.simps by (rule ctx)
    show "ri_prim_cert k G T P Q p" by (rule p)
    show "ri_sc_route G T P (ri_act_plug (ri_red_path ?r) P)
      (RIBCRef G T P) (ri_red_pre_route ?r)"
      unfolding ri_red_path.simps ri_act_plug.simps ri_red_pre_route.simps by (rule pre)
    show "ri_sc_route G T (ri_act_plug (ri_red_path ?r) Q) Q
      (RIBCRef G T Q) (ri_red_post_route ?r)"
      unfolding ri_red_path.simps ri_act_plug.simps ri_red_post_route.simps by (rule post)
  qed
qed

lemma ri_red_routed_exposure_act:
  assumes ctx: "ri_act_wf G T C H U" and h: "ri_red_routed_exposure k H U P Q r"
  shows "ri_red_routed_exposure k G T (ri_act_plug C P) (ri_act_plug C Q) (RIBRAct C r)"
proof -
  from h obtain J W L R p c d where leaf: "ri_red_leaf r = (J,W,L,R,p)"
    and inner: "ri_act_wf H U (ri_red_path r) J W" and prim: "ri_prim_cert k J W L R p"
    and pre: "ri_sc_route H U P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)"
    and post: "ri_sc_route H U (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)"
    unfolding ri_red_routed_exposure_def by (elim exE conjE)
  have path: "ri_act_wf G T (C @ ri_red_path r) J W"
    by (rule ri_act_append, rule ctx, rule inner)
  obtain c' where l: "ri_sc_route G T (ri_act_plug C P) (ri_act_plug C (ri_act_plug (ri_red_path r) L)) c'
    (ri_context_route C (ri_red_pre_route r))"
    using ri_act_plug_route[OF ctx pre] by (elim exE)
  obtain d' where s: "ri_sc_route G T (ri_act_plug C (ri_act_plug (ri_red_path r) R)) (ri_act_plug C Q) d'
    (ri_context_route C (ri_red_post_route r))"
    using ri_act_plug_route[OF ctx post] by (elim exE)
  show ?thesis
  proof (rule ri_red_routed_exposureI[where H=J and U=W and L=L and R=R and p=p and c=c' and d=d'])
    show "ri_red_leaf (RIBRAct C r) = (J,W,L,R,p)" unfolding ri_red_leaf.simps by (rule leaf)
    show "ri_act_wf G T (ri_red_path (RIBRAct C r)) J W" unfolding ri_red_path.simps by (rule path)
    show "ri_prim_cert k J W L R p" by (rule prim)
    show "ri_sc_route G T (ri_act_plug C P) (ri_act_plug (ri_red_path (RIBRAct C r)) L) c' (ri_red_pre_route (RIBRAct C r))"
      unfolding ri_red_path.simps ri_act_plug_append ri_red_pre_route.simps by (rule l)
    show "ri_sc_route G T (ri_act_plug (ri_red_path (RIBRAct C r)) R) (ri_act_plug C Q) d' (ri_red_post_route (RIBRAct C r))"
      unfolding ri_red_path.simps ri_act_plug_append ri_red_post_route.simps by (rule s)
  qed
qed

lemma ri_red_routed_exposure_cong:
  assumes l: "ri_sc_route G T P P' c M" and h: "ri_red_routed_exposure k G T P' Q' r"
    and s: "ri_sc_route G T Q' Q d N"
  shows "ri_red_routed_exposure k G T P Q (RIBRCong c M r d N)"
proof -
  from h obtain H U L R p c' d' where leaf: "ri_red_leaf r = (H,U,L,R,p)"
    and ctx: "ri_act_wf G T (ri_red_path r) H U" and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P' (ri_act_plug (ri_red_path r) L) c' (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q' d' (ri_red_post_route r)"
    unfolding ri_red_routed_exposure_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_red_routed_exposureI[where H=H and U=U and L=L and R=R and p=p and c="RIBCTrans c c'" and d="RIBCTrans d' d"])
    show "ri_red_leaf (RIBRCong c M r d N) = (H,U,L,R,p)" unfolding ri_red_leaf.simps by (rule leaf)
    show "ri_act_wf G T (ri_red_path (RIBRCong c M r d N)) H U" unfolding ri_red_path.simps by (rule ctx)
    show "ri_prim_cert k H U L R p" by (rule prim)
    show "ri_sc_route G T P (ri_act_plug (ri_red_path (RIBRCong c M r d N)) L) (RIBCTrans c c')
        (ri_red_pre_route (RIBRCong c M r d N))"
      unfolding ri_red_path.simps ri_red_pre_route.simps by (rule ri_sc_route.SCTrans, rule l, rule pre)
    show "ri_sc_route G T (ri_act_plug (ri_red_path (RIBRCong c M r d N)) R) Q (RIBCTrans d' d)
        (ri_red_post_route (RIBRCong c M r d N))"
      unfolding ri_red_path.simps ri_red_post_route.simps by (rule ri_sc_route.SCTrans, rule post, rule s)
  qed
qed

theorem ri_red_cert_normalize:
  assumes h: "ri_red_cert k G T P Q r"
  shows "ri_red_routed_exposure k G T P Q r"
  using h
proof (induction rule: ri_red_cert.induct)
  case RecPrim
  show ?case by (rule ri_red_routed_exposure_prim, rule RecPrim.hyps)
next
  case RecAct
  show ?case by (rule ri_red_routed_exposure_act, rule RecAct.hyps(1), rule RecAct.IH)
next
  case RecCong
  show ?case by (rule ri_red_routed_exposure_cong, rule RecCong.hyps(1), rule RecCong.IH, rule RecCong.hyps(3))
qed

lemma ri_red_cert_normalize_fixed_leaf:
  assumes h: "ri_red_cert k G T P Q r" and leaf_eq: "ri_red_leaf r = (H,U,L,R,p)"
  shows "\<exists>c d. ri_act_wf G T (ri_red_path r) H U \<and> ri_prim_cert k H U L R p \<and>
      ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r) \<and>
      ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)"
proof -
  from ri_red_cert_normalize[OF h] obtain H' U' L' R' p' c d where leaf: "ri_red_leaf r = (H',U',L',R',p')"
    and ctx: "ri_act_wf G T (ri_red_path r) H' U'" and prim: "ri_prim_cert k H' U' L' R' p'"
    and pre: "ri_sc_route G T P (ri_act_plug (ri_red_path r) L') c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R') Q d (ri_red_post_route r)"
    unfolding ri_red_routed_exposure_def by (elim exE conjE)
  have eq: "(H',U',L',R',p') = (H,U,L,R,p)" by (rule trans[OF leaf[symmetric] leaf_eq])
  have hs: "H' = H" and us: "U' = U" and ls: "L' = L" and rs: "R' = R" and ps: "p' = p"
    using eq by simp_all
  show ?thesis
    by (rule exI[where x=c], rule exI[where x=d], rule conjI, fact ctx[unfolded hs us],
        rule conjI, fact prim[unfolded hs us ls rs ps], rule conjI, fact pre[unfolded ls], fact post[unfolded rs])
qed

end
