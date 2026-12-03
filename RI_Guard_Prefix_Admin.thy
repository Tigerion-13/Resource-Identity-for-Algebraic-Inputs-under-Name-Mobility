theory RI_Guard_Prefix_Admin
  imports RI_Guard_Prefix_Image
begin

lemma ri_guard_image_pdis:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_guard_image k G H T X Y" and ge: "G = J(n := Some K)"
    and dx: "ri_public_discharge J H T n K m X U" and dy: "ri_public_discharge J H T n K m Y V"
  shows "ri_guard_image k J H T U V"
proof -
  from r obtain c a P Q where cp: "ri_config_rep G H T c (ri_guard_wrap a P)" and cq: "ri_config_rep G H T c (ri_guard_wrap a Q)"
    and rel: "ri_root_nwss k (ri_chart_env G H c) T P Q"
    and xx: "X = ri_config_class G H T c (ri_guard_wrap a P)" and yy: "Y = ri_config_class G H T c (ri_guard_wrap a Q)"
    unfolding ri_guard_image_def by blast
  let ?E = "ri_chart_env J H c"
  let ?F = "ri_chart_env G H c"
  let ?g = "id(n := m)"
  let ?a = "ri_guard_map ?g RI_X a"
  have nf: "n \<notin> dom J" and md: "J m = Some K" using dx unfolding ri_public_discharge_def by blast+
  have ok: "ri_chart_ok (J(n := Some K)) H c" by (fact ri_config_rep_chart[OF cp, unfolded ge])
  have chart: "ri_chart_ok J H c" by (rule ri_public_discharge_chart(1), fact nf, fact ok)
  have ne: "n \<notin> dom ?E" by (rule ri_public_discharge_chart(2)[where K=K], fact nf, fact ok)
  have env: "?F = ?E(n := Some K)" unfolding ge by (rule ri_public_discharge_chart(3), fact nf, fact ok)
  have world: "ri_world_wf J H T" by (rule ri_public_discharge_world[where n=n and K=K], fact nf, fact ri_config_rep_world[OF cp, unfolded ge])
  note fin = ri_world_finite_parts[OF world]
  have fe: "finite (dom ?E)" by (rule ri_chart_env_finite, fact fin(1), fact fin(2))
  have mm: "m \<in> dom J" by (rule domI, fact md)
  have mdecl: "?E m = Some K" by (rule trans, rule ri_chart_public_at, fact mm, fact md)
  have rb: "ri_root_nwss k (?E(n := Some K)) T P Q" by (fact rel[unfolded env])
  obtain A where ga: "ri_proc_subst (?E(n := Some K)) T ?E T ?g RI_X P A"
    using ri_proc_name_receive[OF ri_root_nwss_typed(1)[OF rb] fe ne mdecl] by blast
  obtain B where gb: "ri_proc_subst (?E(n := Some K)) T ?E T ?g RI_X Q B"
    and rr: "ri_root_nwss k ?E T A B"
    using ri_root_nwss_name_receive[OF rb ne mdecl ga] by blast
  have guard: "ri_guard_ok ?F T a" by (rule ri_guard_wrap_inv[THEN conjunct2], rule ri_config_rep_proc, fact cp)
  have pa: "ri_public_discharge_raw J H T n K m c (ri_guard_wrap a P) (ri_guard_wrap ?a A)"
    unfolding ri_public_discharge_raw_def env[symmetric] by (rule ri_guard_wrap_subst, fact ga[folded env], fact guard)
  have pb: "ri_public_discharge_raw J H T n K m c (ri_guard_wrap a Q) (ri_guard_wrap ?a B)"
    unfolding ri_public_discharge_raw_def env[symmetric] by (rule ri_guard_wrap_subst, fact gb[folded env], fact guard)
  have sa: "ri_public_discharge J H T n K m X (ri_config_class J H T c (ri_guard_wrap ?a A))"
    unfolding xx ge by (rule ri_public_dischargeI, fact nf, fact md, fact cp[unfolded ge], fact pa)
  have sb: "ri_public_discharge J H T n K m Y (ri_config_class J H T c (ri_guard_wrap ?a B))"
    unfolding yy ge by (rule ri_public_dischargeI, fact nf, fact md, fact cq[unfolded ge], fact pb)
  have ue: "U = ri_config_class J H T c (ri_guard_wrap ?a A)" by (rule ri_public_discharge_unique, fact dx, fact sa)
  have ve: "V = ri_config_class J H T c (ri_guard_wrap ?a B)" by (rule ri_public_discharge_unique, fact dy, fact sb)
  have ca: "ri_config_rep J H T c (ri_guard_wrap ?a A)" unfolding ri_config_rep_def
    by (rule conjI, fact world, rule conjI, fact chart, rule ri_proc_subst_target, fact pa[unfolded ri_public_discharge_raw_def])
  have cb: "ri_config_rep J H T c (ri_guard_wrap ?a B)" unfolding ri_config_rep_def
    by (rule conjI, fact world, rule conjI, fact chart, rule ri_proc_subst_target, fact pb[unfolded ri_public_discharge_raw_def])
  show ?thesis unfolding ue ve by (rule ri_guard_imageI, fact ca, fact cb, fact rr)
qed

lemma ri_guard_image_vdis:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_guard_image k G H T X Y" and te: "T = W(n := Some K)"
    and dx: "ri_value_discharge G H W n K v X U" and dy: "ri_value_discharge G H W n K v Y V"
  shows "ri_guard_image k G H W U V"
proof -
  from r obtain c a P Q where cp: "ri_config_rep G H T c (ri_guard_wrap a P)" and cq: "ri_config_rep G H T c (ri_guard_wrap a Q)"
    and rel: "ri_root_nwss k (ri_chart_env G H c) T P Q"
    and xx: "X = ri_config_class G H T c (ri_guard_wrap a P)" and yy: "Y = ri_config_class G H T c (ri_guard_wrap a Q)"
    unfolding ri_guard_image_def by blast
  let ?E = "ri_chart_env G H c"
  let ?s = "RI_X(n := v)"
  let ?a = "ri_guard_map id ?s a"
  have nf: "n \<notin> dom W" and adm: "ri_value_adm W v K" using dx unfolding ri_value_discharge_def by blast+
  have world: "ri_world_wf G H W" by (rule ri_value_discharge_world[where x=n and D=K], fact nf, fact ri_config_rep_world[OF cp, unfolded te])
  note fin = ri_world_finite_parts[OF world]
  have rb: "ri_root_nwss k ?E (W(n := Some K)) P Q" by (fact rel[unfolded te])
  obtain A where ga: "ri_proc_subst ?E (W(n := Some K)) ?E W id ?s P A"
    using ri_proc_value_receive[OF ri_root_nwss_typed(1)[OF rb] fin(3) nf adm] by blast
  obtain B where gb: "ri_proc_subst ?E (W(n := Some K)) ?E W id ?s Q B" and rr: "ri_root_nwss k ?E W A B"
    using ri_root_nwss_value_receive[OF rb nf adm ga] by blast
  have guard: "ri_guard_ok ?E T a" by (rule ri_guard_wrap_inv[THEN conjunct2], rule ri_config_rep_proc, fact cp)
  have pa: "ri_value_discharge_raw G H W n K v c (ri_guard_wrap a P) (ri_guard_wrap ?a A)"
    unfolding ri_value_discharge_raw_def by (rule ri_guard_wrap_subst, fact ga, fact guard[unfolded te])
  have pb: "ri_value_discharge_raw G H W n K v c (ri_guard_wrap a Q) (ri_guard_wrap ?a B)"
    unfolding ri_value_discharge_raw_def by (rule ri_guard_wrap_subst, fact gb, fact guard[unfolded te])
  have sa: "ri_value_discharge G H W n K v X (ri_config_class G H W c (ri_guard_wrap ?a A))"
    unfolding xx te by (rule ri_value_dischargeI, fact nf, fact adm, fact cp[unfolded te], fact pa)
  have sb: "ri_value_discharge G H W n K v Y (ri_config_class G H W c (ri_guard_wrap ?a B))"
    unfolding yy te by (rule ri_value_dischargeI, fact nf, fact adm, fact cq[unfolded te], fact pb)
  have ue: "U = ri_config_class G H W c (ri_guard_wrap ?a A)" by (rule ri_value_discharge_unique, fact dx, fact sa)
  have ve: "V = ri_config_class G H W c (ri_guard_wrap ?a B)" by (rule ri_value_discharge_unique, fact dy, fact sb)
  have ca: "ri_config_rep G H W c (ri_guard_wrap ?a A)" unfolding ri_config_rep_def
    by (rule conjI, fact world, rule conjI, rule ri_config_rep_chart, fact cp, rule ri_proc_subst_target, fact pa[unfolded ri_value_discharge_raw_def])
  have cb: "ri_config_rep G H W c (ri_guard_wrap ?a B)" unfolding ri_config_rep_def
    by (rule conjI, fact world, rule conjI, rule ri_config_rep_chart, fact cq, rule ri_proc_subst_target, fact pb[unfolded ri_value_discharge_raw_def])
  show ?thesis unfolding ue ve by (rule ri_guard_imageI, fact ca, fact cb, fact rr)
qed

lemma ri_guard_image_world:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_guard_image k G H T X Y" and dx: "ri_world_action G H T J L f g X U" and dy: "ri_world_action G H T J L f g Y V"
  shows "ri_guard_image k J L T U V"
proof -
  from r obtain c a P Q where cp: "ri_config_rep G H T c (ri_guard_wrap a P)" and cq: "ri_config_rep G H T c (ri_guard_wrap a Q)"
    and rel: "ri_root_nwss k (ri_chart_env G H c) T P Q"
    and xx: "X = ri_config_class G H T c (ri_guard_wrap a P)" and yy: "Y = ri_config_class G H T c (ri_guard_wrap a Q)"
    unfolding ri_guard_image_def by blast
  have iso: "ri_world_iso G H J L f g" by (fact dx[unfolded ri_world_action_def, THEN conjunct1])
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have target: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact world)
  obtain d where dc: "ri_chart_ok J L d" using ri_chart_exists[OF ri_world_finite_parts(1)[OF target] ri_world_finite_parts(2)[OF target]] by blast
  obtain p where real: "ri_iso_realizes G H f g c d p" using ri_iso_realizes_exists[OF iso world ri_config_rep_chart[OF cp] dc] by blast
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d" by (rule ri_iso_realizes_env, fact iso, fact real, rule ri_config_rep_chart, fact cp, fact dc)
  have names: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact real)
  have moved: "ri_root_nwss k (ri_chart_env J L d) T (p \<bullet> P) (p \<bullet> Q)" unfolding env[symmetric]
    by (rule ri_root_nwss_name_perm, fact rel, fact names)
  let ?A = "ri_guard_wrap (ri_guard_move p a) (p \<bullet> P)"
  let ?B = "ri_guard_wrap (ri_guard_move p a) (p \<bullet> Q)"
  have ax: "ri_world_action G H T J L f g X (ri_config_class J L T d ?A)"
    unfolding xx ri_guard_wrap_move[symmetric] by (rule ri_world_action_intro, fact iso, fact cp, fact dc, fact real)
  have ay: "ri_world_action G H T J L f g Y (ri_config_class J L T d ?B)"
    unfolding yy ri_guard_wrap_move[symmetric] by (rule ri_world_action_intro, fact iso, fact cq, fact dc, fact real)
  have ue: "U = ri_config_class J L T d ?A" by (rule ri_world_action_unique, fact dx, fact ax)
  have ve: "V = ri_config_class J L T d ?B" by (rule ri_world_action_unique, fact dy, fact ay)
  have ca: "ri_config_rep J L T d ?A" unfolding ri_guard_wrap_move[symmetric]
    by (rule ri_iso_config_rep, fact iso, fact cp, fact dc, fact real)
  have cb: "ri_config_rep J L T d ?B" unfolding ri_guard_wrap_move[symmetric]
    by (rule ri_iso_config_rep, fact iso, fact cq, fact dc, fact real)
  show ?thesis unfolding ue ve by (rule ri_guard_imageI, fact ca, fact cb, fact moved)
qed

lemma ri_guard_image_mon:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_guard_image k G H T X Y" and dx: "ri_public_extension G H T J X U" and dy: "ri_public_extension G H T J Y V"
  shows "ri_guard_image k J H T U V"
proof -
  from r obtain c a P Q where cp: "ri_config_rep G H T c (ri_guard_wrap a P)" and cq: "ri_config_rep G H T c (ri_guard_wrap a Q)"
    and rel: "ri_root_nwss k (ri_chart_env G H c) T P Q"
    and xx: "X = ri_config_class G H T c (ri_guard_wrap a P)" and yy: "Y = ri_config_class G H T c (ri_guard_wrap a Q)"
    unfolding ri_guard_image_def by blast
  have ext: "ri_ctx_extends G J" and fj: "finite (dom J)" using dx unfolding ri_public_extension_def by blast+
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  note fin = ri_world_finite_parts[OF world]
  obtain d where dc: "ri_chart_ok J H d" using ri_chart_exists[OF fj fin(2)] by blast
  have old: "ri_chart_ok G H d" by (rule ri_chart_public_shrink, fact ext, fact dc)
  obtain p where refresh: "ri_chart_refresh G H T c d p"
    using ri_chart_refresh_exists[OF fin(2) ri_config_rep_chart[OF cp] old] by blast
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d" by (rule ri_chart_refresh_env, fact refresh, rule ri_config_rep_chart, fact cp, fact old)
  have names: "ri_name_only_perm p" by (fact refresh[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  have moved: "ri_root_nwss k (ri_chart_env G H d) T (p \<bullet> P) (p \<bullet> Q)" unfolding env[symmetric]
    by (rule ri_root_nwss_name_perm, fact rel, fact names)
  let ?A = "ri_guard_wrap (ri_guard_move p a) (p \<bullet> P)"
  let ?B = "ri_guard_wrap (ri_guard_move p a) (p \<bullet> Q)"
  have op: "ri_config_orbit G H T c (ri_guard_wrap a P) d ?A" unfolding ri_guard_wrap_move[symmetric]
    by (rule ri_config_refresh_rep, fact cp, fact old, fact refresh)
  have oq: "ri_config_orbit G H T c (ri_guard_wrap a Q) d ?B" unfolding ri_guard_wrap_move[symmetric]
    by (rule ri_config_refresh_rep, fact cq, fact old, fact refresh)
  have ca: "ri_config_rep G H T d ?A" by (rule ri_config_orbit_rep(2), fact op)
  have cb: "ri_config_rep G H T d ?B" by (rule ri_config_orbit_rep(2), fact oq)
  have xa: "X = ri_config_class G H T d ?A" unfolding xx by (rule ri_config_class_eq[THEN iffD2], fact cp, fact ca, fact op)
  have yb: "Y = ri_config_class G H T d ?B" unfolding yy by (rule ri_config_class_eq[THEN iffD2], fact cq, fact cb, fact oq)
  have ax: "ri_public_extension G H T J X (ri_config_class J H T d ?A)" unfolding xa by (rule ri_pack_extension_rep, fact ca, fact ext, fact fj, fact dc)
  have ay: "ri_public_extension G H T J Y (ri_config_class J H T d ?B)" unfolding yb by (rule ri_pack_extension_rep, fact cb, fact ext, fact fj, fact dc)
  have ue: "U = ri_config_class J H T d ?A" by (rule ri_public_extension_unique, fact dx, fact ax)
  have ve: "V = ri_config_class J H T d ?B" by (rule ri_public_extension_unique, fact dy, fact ay)
  have ff: "finite (dom (ri_chart_env J H d))" by (rule ri_chart_env_finite, fact fj, fact fin(2))
  have ee: "ri_ctx_extends (ri_chart_env G H d) (ri_chart_env J H d)" by (rule ri_chart_public_env_extends, fact ext, fact dc)
  have rr: "ri_root_nwss k (ri_chart_env J H d) T (p \<bullet> P) (p \<bullet> Q)" by (rule ri_root_nwss_ext, fact moved, fact ff, fact ee)
  have cw: "ri_world_wf J H T" by (rule ri_world_ext_public, fact world, fact fj)
  have ca': "ri_config_rep J H T d ?A" unfolding ri_config_rep_def
    by (rule conjI, fact cw, rule conjI, fact dc, rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact ca, fact ff, fact fin(3), fact ee, simp add: ri_ctx_extends_def)
  have cb': "ri_config_rep J H T d ?B" unfolding ri_config_rep_def
    by (rule conjI, fact cw, rule conjI, fact dc, rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cb, fact ff, fact fin(3), fact ee, simp add: ri_ctx_extends_def)
  show ?thesis unfolding ue ve by (rule ri_guard_imageI, fact ca', fact cb', fact rr)
qed

end
