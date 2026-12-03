theory RI_RC_B_Active_Owner_Record
  imports RI_RC_B_Packet_Record RI_Causal_Selected_Owner
begin

text \<open>Unlike the live-output lemma, extraction here does not require
that the coordinate still occurs in the local reduct. The frame is
fixed by the supplied certificate. This is necessary for suffixes in
which the selected name becomes vacuous.\<close>
lemma ri_rc_b_frame_owner_extract:
  fixes G :: "'d::fs ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and bound: "a \<in> ri_boundary_binders C"
    and decl: "H a = Some K" and wf: "ri_proc_wf H U P"
  shows "ri_owner_extract G T a K (ri_act_plug C P) (ri_act_plug (ri_open_selected_frame a C) P)"
  using ctx bound decl wf
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case using AHole.prems(1) by simp
next
  case (ALeft G T C H U S)
  have mem: "a \<in> ri_boundary_binders C" by (fact ALeft.prems(1)[unfolded ri_boundary_binders.simps])
  show ?case unfolding ri_act_plug.simps ri_open_selected_frame.simps
    by (rule ri_owner_extract.OELeft, rule ALeft.IH[OF mem ALeft.prems(2,3)], fact ALeft.hyps(2))
next
  case (ARight G T S C H U)
  have mem: "a \<in> ri_boundary_binders C" by (fact ARight.prems(1)[unfolded ri_boundary_binders.simps])
  show ?case unfolding ri_act_plug.simps ri_open_selected_frame.simps
    by (rule ri_owner_extract.OERight, fact ARight.hyps(1), rule ARight.IH[OF mem ARight.prems(2,3)])
next
  case (ANew G T n L C H U)
  show ?case
  proof (cases "a = n")
    case True
    have dis: "dom (G(n := Some L)) \<inter> ri_boundary_binders C = {}"
      by (rule ri_prefix_context_binders_disjoint, fact ANew.hyps(4))
    have absent: "n \<notin> ri_boundary_binders C" using dis unfolding ri_scope_dom_update by auto
    have look: "H n = (G(n := Some L)) n" by (rule ri_boundary_context_decl, fact ANew.hyps(4), fact absent)
    have kind: "K = L" using ANew.prems(2)[unfolded True] look by simp
    have body: "ri_proc_wf (G(n := Some L)) T (ri_act_plug C P)" by (rule ri_act_plug_wf[OF ANew.hyps(4) ANew.prems(3)])
    have opened_n: "ri_open_selected_frame n (RIANew n L # C) = C" by simp
    show ?thesis
      by (simp only: True kind opened_n ri_act_plug.simps,
          rule ri_owner_extract.OEHere, fact ANew.hyps(3), fact body)
  next
    case False
    have mem: "a \<in> ri_boundary_binders C" using ANew.prems(1) False by simp
    have opened: "ri_open_selected_frame a (RIANew n L # C) = RIANew n L # ri_open_selected_frame a C" using False by simp
    show ?thesis by (simp only: opened ri_act_plug.simps,
        rule ri_owner_extract.OENew, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), rule ANew.IH[OF mem ANew.prems(2,3)])
  qed
qed

text \<open>Opening the named frame of the actual normalized record
retains the complete original primitive package and both original SC
routes. The reclosed opened endpoints are structurally congruent to the
actual outer endpoints. This does not assert that an arbitrary earlier
owner presentation has already been transported to this frame.\<close>
theorem ri_rc_b_open_actual_frame:
  fixes G :: "'d::fs ri_nctx"
  assumes edge: "ri_red_cert k G T P Q r" and leaf: "ri_red_leaf r = (H,U,L,R,p)"
    and bound: "a \<in> ri_boundary_binders (ri_red_path r)" and decl: "H a = Some K"
  shows "\<exists>c d s A B.
    ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r) \<and>
    (\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r) \<and>
    (\<forall>t. ri_prefix_route t d = ri_red_prefix_post t r) \<and>
    A = ri_act_plug (ri_open_selected_frame a (ri_red_path r)) L \<and>
    B = ri_act_plug (ri_open_selected_frame a (ri_red_path r)) R \<and>
    ri_owner_extract G T a K (ri_act_plug (ri_red_path r) L) A \<and>
    ri_owner_extract G T a K (ri_act_plug (ri_red_path r) R) B \<and>
    ri_red_cert k (G(a := Some K)) T A B s \<and>
    ri_red_leaf s = ri_red_leaf r \<and>
    ri_sc G T P (RIPNew a K A) \<and> ri_sc G T (RIPNew a K B) Q"
proof -
  let ?C = "ri_red_path r"
  let ?Opened = "ri_open_selected_frame a ?C"
  let ?A = "ri_act_plug ?Opened L"
  let ?B = "ri_act_plug ?Opened R"
  from ri_red_cert_joint_normalize_fixed_leaf[OF edge leaf] obtain c d where
    ctx: "ri_act_wf G T ?C H U" and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P (ri_act_plug ?C L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug ?C R) Q d (ri_red_post_route r)"
    and pre_routes: "\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r"
    and post_routes: "\<forall>t. ri_prefix_route t d = ri_red_prefix_post t r" by (elim exE conjE)
  note typed = ri_prim_typed[OF ri_prim_cert_forget[OF prim]]
  have source_owner: "ri_owner_extract G T a K (ri_act_plug ?C L) ?A"
    by (rule ri_rc_b_frame_owner_extract[OF ctx bound decl typed[THEN conjunct1]])
  have target_owner: "ri_owner_extract G T a K (ri_act_plug ?C R) ?B"
    by (rule ri_rc_b_frame_owner_extract[OF ctx bound decl typed[THEN conjunct2]])
  have opened: "ri_act_wf (G(a := Some K)) T ?Opened H U"
    by (rule ri_causal_open_selected_wf[OF ctx bound decl])
  let ?Record = "RIBRAct ?Opened (RIBRPrim (H,U,L,R,p))"
  have step_at: "ri_red_cert k (G(a := Some K)) T ?A ?B ?Record"
    by (rule ri_red_cert.RecAct, fact opened, rule ri_red_cert.RecPrim, fact prim)
  have same: "ri_red_leaf ?Record = ri_red_leaf r" unfolding leaf by simp
  have close_source: "ri_sc G T P (RIPNew a K ?A)"
    by (rule ri_sc.SCTrans, rule ri_sc_route_forget, fact pre, rule ri_owner_extract_reclose, fact source_owner)
  have close_target: "ri_sc G T (RIPNew a K ?B) Q"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule ri_owner_extract_reclose, fact target_owner, rule ri_sc_route_forget, fact post)
  show ?thesis by (rule exI[where x=c], rule exI[where x=d], rule exI[where x="?Record"], rule exI[where x="?A"], rule exI[where x="?B"],
      rule conjI, fact pre, rule conjI, fact post, rule conjI, fact pre_routes, rule conjI, fact post_routes,
      rule conjI, rule refl, rule conjI, rule refl, rule conjI, fact source_owner, rule conjI, fact target_owner,
      rule conjI, fact step_at, rule conjI, fact same, rule conjI, fact close_source, fact close_target)
qed

end
