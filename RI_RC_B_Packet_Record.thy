theory RI_RC_B_Packet_Record
  imports RI_RC_B_Gate_Phase
begin

text \<open>Packet erasure at the actual supplied certificate. The local
primitive is the same leaf package, not a certificate recovered from a
new endpoint-only reduction. No packet output is consumed.\<close>
lemma ri_rc_b_packet_record_step:
  fixes G :: "'d::fs ri_nctx"
  assumes sc: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) P) S"
    and edge: "ri_red_cert k G T S V r"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
  shows "\<exists>Q s. ri_red_cert k G T P Q s \<and> ri_red_leaf s = ri_red_leaf r \<and>
    ri_sc G T (RIPPar (ri_pack_outputs c t hs) Q) V"
proof -
  let ?Packet = "ri_pack_outputs c t hs :: 'd ri_proc"
  from ri_rc_b_record_pre_sc[OF sc edge] obtain d M e N where
    moved: "ri_red_cert k G T (RIPPar ?Packet P) V (RIBRCong d M r e N)" by (elim exE)
  let ?Record = "RIBRCong d M r e N"
  from ri_red_cert_normalize[OF moved] obtain H U L W p a b where
    leaf: "ri_red_leaf ?Record = (H,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by blast
  have origins: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin ?Record tag i = RIBRight # j"
    by (rule ri_pack_all_slots_right[OF moved leaf fresh])
  from ri_cpar_actual_internal_right[OF moved leaf origins] obtain C Q where
    ctx: "ri_act_wf G T C H U" and pre: "ri_sc G T P (ri_act_plug C L)"
    and qeq: "Q = ri_act_plug C W" and post: "ri_sc G T (RIPPar ?Packet Q) V"
    by (elim exE conjE)
  from ri_red_cert_joint_normalize_fixed_leaf[OF moved leaf] obtain a b where
    prim: "ri_prim_cert k H U L W p" by (elim exE conjE)
  have root: "ri_red_cert k H U L W (RIBRPrim (H,U,L,W,p))"
    by (rule ri_red_cert.RecPrim, fact prim)
  have act: "ri_red_cert k G T (ri_act_plug C L) Q (RIBRAct C (RIBRPrim (H,U,L,W,p)))"
    unfolding qeq by (rule ri_red_cert.RecAct, fact ctx, fact root)
  from ri_rc_b_record_pre_sc[OF pre act] obtain f I g J where
    inner: "ri_red_cert k G T P Q (RIBRCong f I (RIBRAct C (RIBRPrim (H,U,L,W,p))) g J)" by (elim exE)
  let ?Inner = "RIBRCong f I (RIBRAct C (RIBRPrim (H,U,L,W,p))) g J"
  have le: "ri_red_leaf ?Inner = ri_red_leaf r" using leaf by simp
  show ?thesis by (rule exI[where x=Q], rule exI[where x="?Inner"], rule conjI, fact inner, rule conjI, fact le, fact post)
qed

text \<open>All actual suffix edges are retained, one for one, in the
packet-erased body path. This records equality of complete primitive
packages (including local contexts, redex and reduct). It does not
claim equality of source addresses across an arbitrary SC route.\<close>
theorem ri_rc_b_packet_record_path:
  fixes G :: "'d::fs ri_nctx"
  assumes pre: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) P) Start"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    and run: "ri_rc_b_record_path k G T Start rs V"
  shows "\<exists>Q ss. ri_rc_b_record_path k G T P ss Q \<and>
    map ri_red_leaf ss = map ri_red_leaf rs \<and>
    ri_sc G T (RIPPar (ri_pack_outputs c t hs) Q) V"
  using run
proof (induction rule: ri_rc_b_record_path.induct)
  case PathNil
  show ?case by (rule exI[where x=P], rule exI[where x="[]"], rule conjI,
      rule ri_rc_b_record_path.PathNil, rule conjI, rule refl, fact pre)
next
  case (PathSnoc rs Q V r)
  from PathSnoc.IH obtain A ss where body: "ri_rc_b_record_path k G T P ss A"
    and leaves: "map ri_red_leaf ss = map ri_red_leaf rs"
    and at: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) A) Q" by (elim exE conjE)
  have names: "ri_proc_names A \<subseteq> ri_proc_names P"
    by (rule ri_red_star_names_subset, rule ri_rc_b_record_path_forget, fact body)
  have af: "t ` set hs \<inter> ri_proc_names A = {}" using fresh names by blast
  from ri_rc_b_packet_record_step[OF at PathSnoc.hyps(2) af] obtain B s where
    child: "ri_red_cert k G T A B s" and leaf: "ri_red_leaf s = ri_red_leaf r"
    and terminal: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) B) V" by (elim exE conjE)
  have more: "ri_rc_b_record_path k G T P (ss @ [s]) B"
    by (rule ri_rc_b_record_path.PathSnoc, fact body, fact child)
  have same: "map ri_red_leaf (ss @ [s]) = map ri_red_leaf (rs @ [r])"
    by (simp only: map_append list.map leaves leaf)
  show ?case by (rule exI[where x=B], rule exI[where x="ss @ [s]"], rule conjI, fact more, rule conjI, fact same, fact terminal)
qed

end
