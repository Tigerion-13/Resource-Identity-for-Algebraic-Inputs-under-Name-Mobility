theory RI_Name_Prefix_World
  imports RI_Name_Prefix_Discharge
begin

lemma ri_nin_prefix_transport_body:
  fixes E F :: "'d::fs ri_nctx"
  assumes ch: "E a = Some RINameKind" and bf: "b \<notin> dom E"
    and rel: "ri_root_nwss k (E(b := Some K)) T P Q"
    and names: "ri_name_only_perm p" and env: "p \<bullet> E = F"
  shows "F (p \<bullet> a) = Some RINameKind"
    and "p \<bullet> b \<notin> dom F"
    and "ri_root_nwss k (F(p \<bullet> b := Some K)) T (p \<bullet> P) (p \<bullet> Q)"
proof -
  have ch_raw: "(p \<bullet> E) (p \<bullet> a) = E a" by (rule ri_ctx_perm_at)
  show "F (p \<bullet> a) = Some RINameKind" by (rule trans, fact ch_raw[unfolded env], fact ch)
  have bf_raw: "p \<bullet> b \<notin> dom (p \<bullet> E)" unfolding ri_ctx_perm_dom ri_boundary_perm_mem by (fact bf)
  show "p \<bullet> b \<notin> dom F" by (fact bf_raw[unfolded env])
  have rr: "ri_root_nwss k (p \<bullet> (E(b := Some K))) T (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_root_nwss_name_perm, fact rel, fact names)
  show "ri_root_nwss k (F(p \<bullet> b := Some K)) T (p \<bullet> P) (p \<bullet> Q)"
    by (fact rr[unfolded ri_ctx_update_perm env])
qed

lemma ri_nin_image_world:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_nin_image k G H T X Y"
    and dx: "ri_world_action G H T J L f g X U" and dy: "ri_world_action G H T J L f g Y V"
  shows "ri_nin_image k J L T U V"
proof -
  from r obtain c a b K P Q where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and xx: "X = ri_config_class G H T c (RIPNIn a b K P)" and yy: "Y = ri_config_class G H T c (RIPNIn a b K Q)"
    unfolding ri_nin_image_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" by (fact dx[unfolded ri_world_action_def, THEN conjunct1])
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have target: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact world)
  obtain d where dc: "ri_chart_ok J L d" using ri_chart_exists[OF ri_world_finite_parts(1)[OF target] ri_world_finite_parts(2)[OF target]] by (elim exE)
  obtain p where real: "ri_iso_realizes G H f g c d p" using ri_iso_realizes_exists[OF iso world ri_config_rep_chart[OF cp] dc] by (elim exE)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d" by (rule ri_iso_realizes_env, fact iso, fact real, rule ri_config_rep_chart, fact cp, fact dc)
  have names: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact real)
  note moved = ri_nin_prefix_transport_body[OF ch bf rel names env]
  let ?A = "RIPNIn (p \<bullet> a) (p \<bullet> b) K (p \<bullet> P)"
  let ?B = "RIPNIn (p \<bullet> a) (p \<bullet> b) K (p \<bullet> Q)"
  have pa: "p \<bullet> RIPNIn a b K P = ?A" by (simp only: ri_proc.perm_simps permute_pure)
  have pb: "p \<bullet> RIPNIn a b K Q = ?B" by (simp only: ri_proc.perm_simps permute_pure)
  have ca: "ri_config_rep J L T d ?A" by (rule ri_nin_prefix_rep, fact target, fact dc, fact moved(1), fact moved(2), rule ri_root_nwss_typed(1), fact moved(3))
  have cb: "ri_config_rep J L T d ?B" by (rule ri_nin_prefix_rep, fact target, fact dc, fact moved(1), fact moved(2), rule ri_root_nwss_typed(2), fact moved(3))
  have ax: "ri_world_action G H T J L f g X (ri_config_class J L T d (p \<bullet> RIPNIn a b K P))"
    unfolding xx by (rule ri_world_action_intro, fact iso, fact cp, fact dc, fact real)
  have ay: "ri_world_action G H T J L f g Y (ri_config_class J L T d (p \<bullet> RIPNIn a b K Q))"
    unfolding yy by (rule ri_world_action_intro, fact iso, fact cq, fact dc, fact real)
  have ue: "U = ri_config_class J L T d ?A" by (rule ri_world_action_unique, fact dx, fact ax[unfolded pa])
  have ve: "V = ri_config_class J L T d ?B" by (rule ri_world_action_unique, fact dy, fact ay[unfolded pb])
  show ?thesis unfolding ue ve by (rule ri_nin_imageI, fact ca, fact cb, fact moved(1), fact moved(2), fact moved(3))
qed

end
