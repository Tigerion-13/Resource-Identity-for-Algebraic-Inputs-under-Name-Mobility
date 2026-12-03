theory RI_RC_B_Record_Transport
  imports RI_RC_B_Record_Core
begin

lemma ri_rc_b_record_wrap:
  assumes pre: "ri_sc G T A P" and edge: "ri_red_cert k G T P Q r" and post: "ri_sc G T Q B"
  shows "\<exists>s. ri_red_cert k G T A B s \<and> ri_red_leaf s = ri_red_leaf r"
proof -
  from ri_sc_route_exists[OF pre] obtain c M where c: "ri_sc_route G T A P c M" by (elim exE)
  from ri_sc_route_exists[OF post] obtain d N where d: "ri_sc_route G T Q B d N" by (elim exE)
  show ?thesis by (rule exI[where x="RIBRCong c M r d N"], rule conjI, rule ri_red_cert.RecCong, fact c, fact edge, fact d, simp)
qed

lemma ri_rc_b_record_pre:
  assumes pre: "ri_sc G T A P" and edge: "ri_red_cert k G T P Q r"
  shows "\<exists>s. ri_red_cert k G T A Q s \<and> ri_red_leaf s = ri_red_leaf r"
  by (rule ri_rc_b_record_wrap, fact pre, fact edge, rule ri_sc.SCRef, rule ri_red_subject, rule ri_red_cert_forget, fact edge)

lemma ri_rc_b_normal_record:
  assumes ctx: "ri_act_wf G T C H U" and prim: "ri_prim_cert k H U L R p"
  shows "ri_red_cert k G T (ri_act_plug C L) (ri_act_plug C R) (RIBRAct C (RIBRPrim (H,U,L,R,p)))"
  by (rule ri_red_cert.RecAct, fact ctx, rule ri_red_cert.RecPrim, fact prim)

lemma ri_rc_b_record_perm:
  assumes edge: "ri_red_cert k G T P Q r"
  shows "\<exists>s. ri_red_cert k (q \<bullet> G) (q \<bullet> T) (q \<bullet> P) (q \<bullet> Q) s \<and>
    ri_red_leaf s = ri_rc_b_move_leaf q (ri_red_leaf r)"
proof -
  obtain H U L R p where leaf_at: "ri_red_leaf r = (H,U,L,R,p)" by (metis prod.exhaust)
  from ri_red_cert_joint_normalize_fixed_leaf[OF edge leaf_at] obtain c d where
    ctx: "ri_act_wf G T (ri_red_path r) H U" and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)" by (elim exE conjE)
  let ?C = "ri_act_transport q (ri_red_path r)"
  let ?Record = "(RIBRAct ?C (RIBRPrim (q \<bullet> H,q \<bullet> U,q \<bullet> L,q \<bullet> R,ri_rc_b_move_prim q p)) :: _ ri_red_record)"
  have norm: "ri_red_cert k (q \<bullet> G) (q \<bullet> T) (ri_act_plug ?C (q \<bullet> L)) (ri_act_plug ?C (q \<bullet> R)) ?Record"
    by (rule ri_rc_b_normal_record, rule ri_act_wf_perm_forward, fact ctx, rule ri_rc_b_prim_cert_perm, fact prim)
  have left_at: "ri_sc (q \<bullet> G) (q \<bullet> T) (q \<bullet> P) (ri_act_plug ?C (q \<bullet> L))"
    unfolding ri_act_plug_perm by (rule ri_sc_perm_forward, rule ri_sc_route_forget, fact pre)
  have right_at: "ri_sc (q \<bullet> G) (q \<bullet> T) (ri_act_plug ?C (q \<bullet> R)) (q \<bullet> Q)"
    unfolding ri_act_plug_perm by (rule ri_sc_perm_forward, rule ri_sc_route_forget, fact post)
  from ri_sc_route_exists[OF left_at] obtain c_move M_move where
    pre_move: "ri_sc_route (q \<bullet> G) (q \<bullet> T) (q \<bullet> P) (ri_act_plug ?C (q \<bullet> L)) c_move M_move"
    by (elim exE)
  from ri_sc_route_exists[OF right_at] obtain d_move N_move where
    post_move: "ri_sc_route (q \<bullet> G) (q \<bullet> T) (ri_act_plug ?C (q \<bullet> R)) (q \<bullet> Q) d_move N_move"
    by (elim exE)
  let ?WrappedRecord = "RIBRCong c_move M_move ?Record d_move N_move"
  have moved: "ri_red_cert k (q \<bullet> G) (q \<bullet> T) (q \<bullet> P) (q \<bullet> Q) ?WrappedRecord"
    by (rule ri_red_cert.RecCong, fact pre_move, fact norm, fact post_move)
  have data_eq: "ri_red_leaf ?WrappedRecord = ri_rc_b_move_leaf q (ri_red_leaf r)"
    unfolding leaf_at by (simp only: ri_red_leaf.simps ri_rc_b_move_leaf.simps)
  show ?thesis by (rule exI[where x="?WrappedRecord"], rule conjI, fact moved, fact data_eq)
qed

lemma ri_rc_b_act_weaken_fresh:
  assumes ctx: "ri_act_wf G T C H U" and fresh: "a \<notin> dom H"
  shows "ri_act_wf (G(a := Some K)) T C (H(a := Some K)) U"
  using ctx fresh
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case by (rule ri_act_wf.AHole, rule ri_ctx_update_finite, fact AHole.hyps(1), fact AHole.hyps(2))
next
  case (ALeft G T C H U S)
  have nf: "a \<notin> dom G" using ALeft.prems ri_ctx_extension_domain[OF ri_act_name_extension[OF ALeft.hyps(1)]] by blast
  show ?case by (rule ri_act_wf.ALeft, rule ALeft.IH, fact ALeft.prems, rule ri_owner_weaken_one, fact ALeft.hyps(2), fact nf)
next
  case (ARight G T S C H U)
  have nf: "a \<notin> dom G" using ARight.prems ri_ctx_extension_domain[OF ri_act_name_extension[OF ARight.hyps(2)]] by blast
  show ?case by (rule ri_act_wf.ARight, rule ri_owner_weaken_one, fact ARight.hyps(1), fact nf, rule ARight.IH, fact ARight.prems)
next
  case (ANew G T n L C H U)
  have nf_big: "a \<notin> dom (G(n := Some L))"
    using ANew.prems ri_ctx_extension_domain[OF ri_act_name_extension[OF ANew.hyps(4)]] by blast
  have ne: "n \<noteq> a" using nf_big by auto
  have nf: "n \<notin> dom (G(a := Some K))" using ANew.hyps(3) ne by simp
  have eq: "(G(n := Some L))(a := Some K) = (G(a := Some K))(n := Some L)"
    by (rule ri_sc_update_comm, fact ne)
  show ?case by (rule ri_act_wf.ANew, rule ri_ctx_update_finite, fact ANew.hyps(1), fact ANew.hyps(2), fact nf,
    fact ANew.IH[OF ANew.prems, unfolded eq])
qed

lemma ri_rc_b_normal_weaken:
  assumes ctx: "ri_act_wf G T C H U" and prim: "ri_prim_cert k H U L R p"
    and fresh: "a \<notin> dom H" and avoid: "a \<notin> ri_rc_b_name_avoid p"
  shows "\<exists>s. ri_red_cert k (G(a := Some K)) T (ri_act_plug C L) (ri_act_plug C R) s \<and>
    ri_red_leaf s = (H(a := Some K),U,L,R,p) \<and> ri_rc_b_leaf_core F (H,U,L,R,p) (ri_red_leaf s)"
proof -
  have fw: "finite (dom (H(a := Some K)))" by (rule ri_ctx_update_finite, rule ri_act_hole_finite[THEN conjunct1], fact ctx)
  have ext: "ri_ctx_extends H (H(a := Some K))" by (rule ri_ctx_fresh_extend, fact fresh)
  have old_avoid: "ri_rc_b_name_avoid p \<inter> dom H = {}" using prim by (cases rule: ri_prim_cert.cases) auto
  have new_avoid: "ri_rc_b_name_avoid p \<inter> dom (H(a := Some K)) = {}" using old_avoid avoid by auto
  have pc: "ri_prim_cert k (H(a := Some K)) U L R p" by (rule ri_rc_b_prim_cert_weaken_fresh[OF prim fw ext new_avoid])
  let ?Record = "RIBRAct C (RIBRPrim (H(a := Some K),U,L,R,p))"
  have edge: "ri_red_cert k (G(a := Some K)) T (ri_act_plug C L) (ri_act_plug C R) ?Record"
    by (rule ri_rc_b_normal_record, rule ri_rc_b_act_weaken_fresh[OF ctx fresh], fact pc)
  have eq_at: "ri_red_leaf ?Record = (H(a := Some K),U,L,R,p)" by simp
  have core: "ri_rc_b_leaf_core F (H,U,L,R,p) (ri_red_leaf ?Record)"
    unfolding eq_at by (rule ri_rc_b_leaf_core.CoreWeak, fact ext)
  show ?thesis by (rule exI[where x="?Record"], rule conjI, fact edge, rule conjI, fact eq_at, fact core)
qed

lemma ri_rc_b_record_weaken:
  assumes edge: "ri_red_cert k G T P Q r" and leaf_at: "ri_red_leaf r = (H,U,L,R,p)"
    and fresh: "a \<notin> dom H" and avoid: "a \<notin> ri_rc_b_name_avoid p"
  shows "\<exists>s. ri_red_cert k (G(a := Some K)) T P Q s \<and> ri_red_leaf s = (H(a := Some K),U,L,R,p)"
proof -
  from ri_red_cert_joint_normalize_fixed_leaf[OF edge leaf_at] obtain c d where
    ctx: "ri_act_wf G T (ri_red_path r) H U" and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)" by (elim exE conjE)
  have nf: "a \<notin> dom G" using fresh ri_ctx_extension_domain[OF ri_act_name_extension[OF ctx]] by blast
  note fin = ri_act_outer_finite[OF ctx]
  have fg: "finite (dom (G(a := Some K)))" by (rule ri_ctx_update_finite, fact fin[THEN conjunct1])
  have ext: "ri_ctx_extends G (G(a := Some K))" by (rule ri_ctx_fresh_extend, fact nf)
  have tex: "ri_ctx_extends T T" by (simp add: ri_ctx_extends_def)
  have left_at: "ri_sc (G(a := Some K)) T P (ri_act_plug (ri_red_path r) L)"
    by (rule ri_sc_weaken, rule ri_sc_route_forget, fact pre, fact fg, fact fin[THEN conjunct2], fact ext, fact tex)
  have right_at: "ri_sc (G(a := Some K)) T (ri_act_plug (ri_red_path r) R) Q"
    by (rule ri_sc_weaken, rule ri_sc_route_forget, fact post, fact fg, fact fin[THEN conjunct2], fact ext, fact tex)
  from ri_rc_b_normal_weaken[OF ctx prim fresh avoid, where K=K and F="{}"] obtain s where norm: "ri_red_cert k (G(a := Some K)) T (ri_act_plug (ri_red_path r) L) (ri_act_plug (ri_red_path r) R) s"
    and eq: "ri_red_leaf s = (H(a := Some K),U,L,R,p)"
    and core_unused: "ri_rc_b_leaf_core {} (H,U,L,R,p) (ri_red_leaf s)"
    by blast
  from ri_rc_b_record_wrap[OF left_at norm right_at] obtain t where result: "ri_red_cert k (G(a := Some K)) T P Q t" and data_at: "ri_red_leaf t = ri_red_leaf s" by (elim exE conjE)
  show ?thesis by (rule exI[where x=t], rule conjI, fact result, simp only: data_at eq)
qed

end
