theory RI_Value_Prefix_World
  imports RI_Value_Prefix_Discharge
begin

lemma ri_vin_prefix_transport_body:
  fixes E F :: "'d::fs ri_nctx"
  assumes dim: "ri_input_dim E e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k E (T(x := Some D)) P Q"
    and names: "ri_name_only_perm p" and env: "p \<bullet> E = F"
  shows "ri_input_dim F (p \<bullet> e) D"
    and "x \<notin> dom T"
    and "ri_root_nwss k F (T(x := Some D)) (p \<bullet> P) (p \<bullet> Q)"
proof -
  have fe: "finite (dom E)" by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_root_nwss_typed(1), fact rel)
  show "ri_input_dim F (p \<bullet> e) D" unfolding env[symmetric]
    by (rule ri_input_dim_perm_forward, fact fe, fact dim)
  show "x \<notin> dom T" by (fact xf)
  show "ri_root_nwss k F (T(x := Some D)) (p \<bullet> P) (p \<bullet> Q)"
    unfolding env[symmetric] by (rule ri_root_nwss_name_perm, fact rel, fact names)
qed

lemma ri_vin_image_world:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_vin_image k G H T X Y"
    and dx: "ri_world_action G H T J L f g X U" and dy: "ri_world_action G H T J L f g Y V"
  shows "ri_vin_image k J L T U V"
proof -
  from r obtain c e x D P Q where cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and xx: "X = ri_config_class G H T c (RIPVIn e x P)" and yy: "Y = ri_config_class G H T c (RIPVIn e x Q)"
    unfolding ri_vin_image_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" by (fact dx[unfolded ri_world_action_def, THEN conjunct1])
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have target: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact world)
  obtain d where dc: "ri_chart_ok J L d" using ri_chart_exists[OF ri_world_finite_parts(1)[OF target] ri_world_finite_parts(2)[OF target]] by (elim exE)
  obtain p where real: "ri_iso_realizes G H f g c d p" using ri_iso_realizes_exists[OF iso world ri_config_rep_chart[OF cp] dc] by (elim exE)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d" by (rule ri_iso_realizes_env, fact iso, fact real, rule ri_config_rep_chart, fact cp, fact dc)
  have names: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact real)
  note moved = ri_vin_prefix_transport_body[OF dim xf rel names env]
  let ?A = "RIPVIn (p \<bullet> e) x (p \<bullet> P)"
  let ?B = "RIPVIn (p \<bullet> e) x (p \<bullet> Q)"
  have pa: "p \<bullet> RIPVIn e x P = ?A" by (simp only: ri_proc.perm_simps ri_name_only_var[OF names])
  have pb: "p \<bullet> RIPVIn e x Q = ?B" by (simp only: ri_proc.perm_simps ri_name_only_var[OF names])
  have ca: "ri_config_rep J L T d ?A" by (rule ri_vin_prefix_rep, fact target, fact dc, fact moved(1), fact moved(2), rule ri_root_nwss_typed(1), fact moved(3))
  have cb: "ri_config_rep J L T d ?B" by (rule ri_vin_prefix_rep, fact target, fact dc, fact moved(1), fact moved(2), rule ri_root_nwss_typed(2), fact moved(3))
  have ax: "ri_world_action G H T J L f g X (ri_config_class J L T d (p \<bullet> RIPVIn e x P))"
    unfolding xx by (rule ri_world_action_intro, fact iso, fact cp, fact dc, fact real)
  have ay: "ri_world_action G H T J L f g Y (ri_config_class J L T d (p \<bullet> RIPVIn e x Q))"
    unfolding yy by (rule ri_world_action_intro, fact iso, fact cq, fact dc, fact real)
  have ue: "U = ri_config_class J L T d ?A" by (rule ri_world_action_unique, fact dx, fact ax[unfolded pa])
  have ve: "V = ri_config_class J L T d ?B" by (rule ri_world_action_unique, fact dy, fact ay[unfolded pb])
  show ?thesis unfolding ue ve by (rule ri_vin_imageI, fact ca, fact cb, fact moved(1), fact moved(2), fact moved(3))
qed

end
