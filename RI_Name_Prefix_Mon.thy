theory RI_Name_Prefix_Mon
  imports RI_Name_Prefix_World
begin

text \<open>Refresh the binder before weakening: a public extension can
contain both an old chart name and the old input binder. Neither collision
is forbidden by the original Mon clause.\<close>
lemma ri_nin_prefix_weaken:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and ext: "ri_ctx_extends G J" and fj: "finite (dom J)" and chart: "ri_chart_ok J H c"
  shows "ri_nin_image k J H T (ri_config_class J H T c (RIPNIn a b K P)) (ri_config_class J H T c (RIPNIn a b K Q))"
proof -
  let ?E = "ri_chart_env G H c"
  let ?F = "ri_chart_env J H c"
  have w: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  note fin = ri_world_finite_parts[OF w]
  have fe: "finite (dom ?E)" by (rule ri_chart_env_finite, fact fin(1), fact fin(2))
  have ff: "finite (dom ?F)" by (rule ri_chart_env_finite, fact fj, fact fin(2))
  have ee: "ri_ctx_extends ?E ?F" by (rule ri_chart_public_env_extends, fact ext, fact chart)
  obtain z where zf: "z \<notin> dom ?F" using ri_subst_fresh_decl[OF ff] by (elim exE)
  have ze: "z \<notin> dom ?E" by (rule ri_ctx_extends_absent_small, fact ee, fact zf)
  let ?p = "(atom b \<rightleftharpoons> atom z)"
  have fixenv: "?p \<bullet> ?E = ?E" by (rule ri_name_swap_outer(1), fact fe, fact fin(3), fact bf, fact ze)
  have pz: "?p \<bullet> b = z" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have rr: "ri_root_nwss k (?p \<bullet> (?E(b := Some K))) T (?p \<bullet> P) (?p \<bullet> Q)"
    by (rule ri_root_nwss_name_perm, fact rel, rule ri_name_only_swap)
  have rb: "ri_root_nwss k (?E(z := Some K)) T (?p \<bullet> P) (?p \<bullet> Q)" by (fact rr[unfolded ri_ctx_update_perm fixenv pz])
  have re: "ri_root_nwss k (?F(z := Some K)) T (?p \<bullet> P) (?p \<bullet> Q)"
    by (rule ri_root_nwss_ext, fact rb, rule ri_ctx_update_finite, fact ff, rule ri_ctx_extends_update_same, fact ee)
  have cha: "?F a = Some RINameKind" by (rule ri_ctx_extends_at, fact ee, fact ch)
  have world: "ri_world_wf J H T" by (rule ri_world_ext_public, fact w, fact fj)
  have alpha_p: "RIPNIn a b K P = RIPNIn a z K (?p \<bullet> P)" by (rule ri_nin_typed_alpha, rule ri_root_nwss_typed(1), fact rel, fact ze)
  have alpha_q: "RIPNIn a b K Q = RIPNIn a z K (?p \<bullet> Q)" by (rule ri_nin_typed_alpha, rule ri_root_nwss_typed(2), fact rel, fact ze)
  have ca: "ri_config_rep J H T c (RIPNIn a z K (?p \<bullet> P))" by (rule ri_nin_prefix_rep, fact world, fact chart, fact cha, fact zf, rule ri_root_nwss_typed(1), fact re)
  have cb: "ri_config_rep J H T c (RIPNIn a z K (?p \<bullet> Q))" by (rule ri_nin_prefix_rep, fact world, fact chart, fact cha, fact zf, rule ri_root_nwss_typed(2), fact re)
  show ?thesis unfolding alpha_p alpha_q by (rule ri_nin_imageI, fact ca, fact cb, fact cha, fact zf, fact re)
qed

lemma ri_nin_image_mon:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_nin_image k G H T X Y"
    and dx: "ri_public_extension G H T J X U" and dy: "ri_public_extension G H T J Y V"
  shows "ri_nin_image k J H T U V"
proof -
  from r obtain c a b K P Q where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and xx: "X = ri_config_class G H T c (RIPNIn a b K P)" and yy: "Y = ri_config_class G H T c (RIPNIn a b K Q)"
    unfolding ri_nin_image_def by (elim exE conjE)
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
  note moved = ri_nin_prefix_transport_body[OF ch bf rel names env]
  let ?A = "RIPNIn (p \<bullet> a) (p \<bullet> b) K (p \<bullet> P)"
  let ?B = "RIPNIn (p \<bullet> a) (p \<bullet> b) K (p \<bullet> Q)"
  have pa: "p \<bullet> RIPNIn a b K P = ?A" by (simp only: ri_proc.perm_simps permute_pure)
  have pb: "p \<bullet> RIPNIn a b K Q = ?B" by (simp only: ri_proc.perm_simps permute_pure)
  have op: "ri_config_orbit G H T c (RIPNIn a b K P) d ?A" unfolding pa[symmetric] by (rule ri_config_refresh_rep, fact cp, fact old, fact refresh)
  have oq: "ri_config_orbit G H T c (RIPNIn a b K Q) d ?B" unfolding pb[symmetric] by (rule ri_config_refresh_rep, fact cq, fact old, fact refresh)
  have ca: "ri_config_rep G H T d ?A" by (rule ri_config_orbit_rep(2), fact op)
  have cb: "ri_config_rep G H T d ?B" by (rule ri_config_orbit_rep(2), fact oq)
  have xa: "X = ri_config_class G H T d ?A" unfolding xx by (rule ri_config_class_eq[THEN iffD2], fact cp, fact ca, fact op)
  have yb: "Y = ri_config_class G H T d ?B" unfolding yy by (rule ri_config_class_eq[THEN iffD2], fact cq, fact cb, fact oq)
  have ax: "ri_public_extension G H T J X (ri_config_class J H T d ?A)" unfolding xa by (rule ri_pack_extension_rep, fact ca, fact ext, fact fj, fact dc)
  have ay: "ri_public_extension G H T J Y (ri_config_class J H T d ?B)" unfolding yb by (rule ri_pack_extension_rep, fact cb, fact ext, fact fj, fact dc)
  have ue: "U = ri_config_class J H T d ?A" by (rule ri_public_extension_unique, fact dx, fact ax)
  have ve: "V = ri_config_class J H T d ?B" by (rule ri_public_extension_unique, fact dy, fact ay)
  show ?thesis unfolding ue ve by (rule ri_nin_prefix_weaken, fact ca, fact moved(1), fact moved(2), fact moved(3), fact ext, fact fj, fact dc)
qed

end
