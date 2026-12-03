theory RI_Value_Prefix_Mon
  imports RI_Value_Prefix_World
begin

text \<open>A public extension may collide with a chart realization, but
not with a value binder. Refresh the chart, then weaken the typed body.\<close>
lemma ri_vin_prefix_weaken:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and ext: "ri_ctx_extends G J" and fj: "finite (dom J)" and chart: "ri_chart_ok J H c"
  shows "ri_vin_image k J H T (ri_config_class J H T c (RIPVIn e x P)) (ri_config_class J H T c (RIPVIn e x Q))"
proof -
  let ?E = "ri_chart_env G H c"
  let ?F = "ri_chart_env J H c"
  have w: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  note fin = ri_world_finite_parts[OF w]
  have ff: "finite (dom ?F)" by (rule ri_chart_env_finite, fact fj, fact fin(2))
  have ee: "ri_ctx_extends ?E ?F" by (rule ri_chart_public_env_extends, fact ext, fact chart)
  have re: "ri_root_nwss k ?F (T(x := Some D)) P Q" by (rule ri_root_nwss_ext, fact rel, fact ff, fact ee)
  have de: "ri_input_dim ?F e D" by (rule ri_input_dim_weaken, fact dim, fact ee)
  have world: "ri_world_wf J H T" by (rule ri_world_ext_public, fact w, fact fj)
  have ca: "ri_config_rep J H T c (RIPVIn e x P)" by (rule ri_vin_prefix_rep, fact world, fact chart, fact de, fact xf, rule ri_root_nwss_typed(1), fact re)
  have cb: "ri_config_rep J H T c (RIPVIn e x Q)" by (rule ri_vin_prefix_rep, fact world, fact chart, fact de, fact xf, rule ri_root_nwss_typed(2), fact re)
  show ?thesis by (rule ri_vin_imageI, fact ca, fact cb, fact de, fact xf, fact re)
qed

lemma ri_vin_image_mon:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_vin_image k G H T X Y"
    and dx: "ri_public_extension G H T J X U" and dy: "ri_public_extension G H T J Y V"
  shows "ri_vin_image k J H T U V"
proof -
  from r obtain c e x D P Q where cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and xx: "X = ri_config_class G H T c (RIPVIn e x P)" and yy: "Y = ri_config_class G H T c (RIPVIn e x Q)"
    unfolding ri_vin_image_def by (elim exE conjE)
  have ext: "ri_ctx_extends G J" and fj: "finite (dom J)" using dx unfolding ri_public_extension_def by blast+
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  obtain d where dc: "ri_chart_ok J H d" using ri_chart_exists[OF fj fh] by (elim exE)
  have old: "ri_chart_ok G H d" by (rule ri_chart_public_shrink, fact ext, fact dc)
  have refresh_exists: "\<exists>p. ri_chart_refresh G H T c d p"
    by (rule ri_chart_refresh_exists, fact fh, rule ri_config_rep_chart, fact cp, fact old)
  from refresh_exists obtain p where refresh: "ri_chart_refresh G H T c d p"
    by (elim exE)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d" by (rule ri_chart_refresh_env, fact refresh, rule ri_config_rep_chart, fact cp, fact old)
  have names: "ri_name_only_perm p" by (fact refresh[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  note moved = ri_vin_prefix_transport_body[OF dim xf rel names env]
  let ?A = "RIPVIn (p \<bullet> e) x (p \<bullet> P)"
  let ?B = "RIPVIn (p \<bullet> e) x (p \<bullet> Q)"
  have pa: "p \<bullet> RIPVIn e x P = ?A" by (simp only: ri_proc.perm_simps ri_name_only_var[OF names])
  have pb: "p \<bullet> RIPVIn e x Q = ?B" by (simp only: ri_proc.perm_simps ri_name_only_var[OF names])
  have op: "ri_config_orbit G H T c (RIPVIn e x P) d ?A" unfolding pa[symmetric] by (rule ri_config_refresh_rep, fact cp, fact old, fact refresh)
  have oq: "ri_config_orbit G H T c (RIPVIn e x Q) d ?B" unfolding pb[symmetric] by (rule ri_config_refresh_rep, fact cq, fact old, fact refresh)
  have ca: "ri_config_rep G H T d ?A" by (rule ri_config_orbit_rep(2), fact op)
  have cb: "ri_config_rep G H T d ?B" by (rule ri_config_orbit_rep(2), fact oq)
  have xa: "X = ri_config_class G H T d ?A" unfolding xx by (rule ri_config_class_eq[THEN iffD2], fact cp, fact ca, fact op)
  have yb: "Y = ri_config_class G H T d ?B" unfolding yy by (rule ri_config_class_eq[THEN iffD2], fact cq, fact cb, fact oq)
  have ax: "ri_public_extension G H T J X (ri_config_class J H T d ?A)" unfolding xa by (rule ri_pack_extension_rep, fact ca, fact ext, fact fj, fact dc)
  have ay: "ri_public_extension G H T J Y (ri_config_class J H T d ?B)" unfolding yb by (rule ri_pack_extension_rep, fact cb, fact ext, fact fj, fact dc)
  have ue: "U = ri_config_class J H T d ?A" by (rule ri_public_extension_unique, fact dx, fact ax)
  have ve: "V = ri_config_class J H T d ?B" by (rule ri_public_extension_unique, fact dy, fact ay)
  show ?thesis unfolding ue ve by (rule ri_vin_prefix_weaken, fact ca, fact moved(1), fact moved(2), fact moved(3), fact ext, fact fj, fact dc)
qed

end
