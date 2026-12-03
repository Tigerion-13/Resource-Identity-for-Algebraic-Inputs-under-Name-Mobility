theory RI_Value_Prefix_Discharge
  imports RI_Value_Prefix_Image
begin

lemma ri_vin_image_pdis:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_vin_image k G H T X Y" and ge: "G = J(n := Some K)"
    and dx: "ri_public_discharge J H T n K m X U" and dy: "ri_public_discharge J H T n K m Y V"
  shows "ri_vin_image k J H T U V"
proof -
  from r obtain c e x D P Q where cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and xx: "X = ri_config_class G H T c (RIPVIn e x P)" and yy: "Y = ri_config_class G H T c (RIPVIn e x Q)"
    unfolding ri_vin_image_def by (elim exE conjE)
  let ?E = "ri_chart_env J H c"
  let ?F = "ri_chart_env G H c"
  let ?g = "id(n := m)"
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
  have rbody: "ri_root_nwss k (?E(n := Some K)) (T(x := Some D)) P Q" by (fact rel[unfolded env])
  from ri_proc_name_receive[OF ri_root_nwss_typed(1)[OF rbody] fe ne mdecl] obtain A where ga:
    "ri_proc_subst (?E(n := Some K)) (T(x := Some D)) ?E (T(x := Some D)) ?g RI_X P A" by (elim exE conjE)
  from ri_root_nwss_name_receive[OF rbody ne mdecl ga] obtain B where gb:
    "ri_proc_subst (?E(n := Some K)) (T(x := Some D)) ?E (T(x := Some D)) ?g RI_X Q B"
    and rr: "ri_root_nwss k ?E (T(x := Some D)) A B" by (elim exE conjE)
  have tm: "ri_typed_map ?F ?E ?g" unfolding env by (rule ri_name_receive_map, fact fe, fact ne, fact mdecl)
  have pair: "ri_subst_pair ?F T ?E T ?g RI_X" unfolding ri_subst_pair_def
    by (rule conjI, fact tm, rule ri_typed_vsubst_id, fact fin(3))
  have lift: "RI_X(x := RI_X x) = RI_X" by (rule ext) simp
  have pa: "ri_public_discharge_raw J H T n K m c (RIPVIn e x P) (RIPVIn (ri_rename ?g e) x A)"
    unfolding ri_public_discharge_raw_def env[symmetric]
    by (rule ri_proc_subst.PSVIn, fact pair, fact dim, fact xf, fact xf, unfold lift, fact ga[folded env])
  have pb: "ri_public_discharge_raw J H T n K m c (RIPVIn e x Q) (RIPVIn (ri_rename ?g e) x B)"
    unfolding ri_public_discharge_raw_def env[symmetric]
    by (rule ri_proc_subst.PSVIn, fact pair, fact dim, fact xf, fact xf, unfold lift, fact gb[folded env])
  have sa: "ri_public_discharge J H T n K m X (ri_config_class J H T c (RIPVIn (ri_rename ?g e) x A))"
    unfolding xx ge by (rule ri_public_dischargeI, fact nf, fact md, fact cp[unfolded ge], fact pa)
  have sb: "ri_public_discharge J H T n K m Y (ri_config_class J H T c (RIPVIn (ri_rename ?g e) x B))"
    unfolding yy ge by (rule ri_public_dischargeI, fact nf, fact md, fact cq[unfolded ge], fact pb)
  have ue: "U = ri_config_class J H T c (RIPVIn (ri_rename ?g e) x A)" by (rule ri_public_discharge_unique, fact dx, fact sa)
  have ve: "V = ri_config_class J H T c (RIPVIn (ri_rename ?g e) x B)" by (rule ri_public_discharge_unique, fact dy, fact sb)
  have nd: "ri_input_dim ?E (ri_rename ?g e) D" by (rule ri_input_dim_rename, fact dim, fact tm)
  have ca: "ri_config_rep J H T c (RIPVIn (ri_rename ?g e) x A)" by (rule ri_vin_prefix_rep, fact world, fact chart, fact nd, fact xf, rule ri_root_nwss_typed(1), fact rr)
  have cb: "ri_config_rep J H T c (RIPVIn (ri_rename ?g e) x B)" by (rule ri_vin_prefix_rep, fact world, fact chart, fact nd, fact xf, rule ri_root_nwss_typed(2), fact rr)
  show ?thesis unfolding ue ve by (rule ri_vin_imageI, fact ca, fact cb, fact nd, fact xf, fact rr)
qed

lemma ri_vin_image_vdis:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_vin_image k G H T X Y" and te: "T = W(n := Some K)"
    and dx: "ri_value_discharge G H W n K v X U" and dy: "ri_value_discharge G H W n K v Y V"
  shows "ri_vin_image k G H W U V"
proof -
  from r obtain c e x D P Q where cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and xx: "X = ri_config_class G H T c (RIPVIn e x P)" and yy: "Y = ri_config_class G H T c (RIPVIn e x Q)"
    unfolding ri_vin_image_def by (elim exE conjE)
  let ?E = "ri_chart_env G H c"
  let ?s = "RI_X(n := v)"
  let ?W = "W(x := Some D)"
  have nf: "n \<notin> dom W" and adm: "ri_value_adm W v K" using dx unfolding ri_value_discharge_def by blast+
  have xw: "x \<notin> dom W" and xn: "x \<noteq> n" using xf unfolding te ri_scope_dom_update by auto+
  have comm: "T(x := Some D) = ?W(n := Some K)" unfolding te by (rule ri_sc_update_comm, fact xn[symmetric])
  have nw: "n \<notin> dom ?W" using nf xn unfolding ri_scope_dom_update by auto
  have adm_big: "ri_value_adm ?W v K" by (rule ri_value_adm_weaken, fact adm, rule ri_ctx_fresh_extend, fact xw)
  have world: "ri_world_wf G H W" by (rule ri_value_discharge_world[where x=n and D=K], fact nf, fact ri_config_rep_world[OF cp, unfolded te])
  note fin = ri_world_finite_parts[OF world]
  have fw: "finite (dom ?W)" by (rule ri_ctx_update_finite, fact fin(3))
  have fe: "finite (dom ?E)" by (rule ri_chart_env_finite, fact fin(1), fact fin(2))
  have rb: "ri_root_nwss k ?E (?W(n := Some K)) P Q" by (fact rel[unfolded comm])
  from ri_proc_value_receive[OF ri_root_nwss_typed(1)[OF rb] fw nw adm_big] obtain A where ga:
    "ri_proc_subst ?E (?W(n := Some K)) ?E ?W id ?s P A" by (elim exE conjE)
  from ri_root_nwss_value_receive[OF rb nw adm_big ga] obtain B where gb:
    "ri_proc_subst ?E (?W(n := Some K)) ?E ?W id ?s Q B"
    and rr: "ri_root_nwss k ?E ?W A B" by (elim exE conjE)
  have pair: "ri_subst_pair ?E T ?E W id ?s" unfolding te ri_subst_pair_def
    by (rule conjI, rule ri_typed_map_id, fact fe, rule ri_value_receive_map, fact fin(3), fact nf, fact adm)
  have at_x: "?s x = RI_X x" using xn by simp
  have lift: "?s(x := RI_X x) = ?s"
  proof (rule ext)
    fix y :: ri_vvar
    show "(?s(x := RI_X x)) y = ?s y"
    proof (cases "y = x")
      case True
      have lhs: "(?s(x := RI_X x)) y = RI_X x"
        unfolding True by (simp only: fun_upd_same)
      have rhs: "?s y = RI_X x" using at_x by (simp only: True)
      show ?thesis by (rule trans, fact lhs, rule sym, fact rhs)
    next
      case False
      show ?thesis using False by (simp only: fun_upd_apply if_False)
    qed
  qed
  have ga0: "ri_proc_subst ?E (T(x := Some D)) ?E ?W id (?s(x := RI_X x)) P A" unfolding comm lift by (fact ga)
  have gb0: "ri_proc_subst ?E (T(x := Some D)) ?E ?W id (?s(x := RI_X x)) Q B" unfolding comm lift by (fact gb)
  have pa0: "ri_proc_subst ?E T ?E W id ?s (RIPVIn e x P) (RIPVIn (ri_rename id e) x A)"
    by (rule ri_proc_subst.PSVIn, fact pair, fact dim, fact xf, fact xw, fact ga0)
  have pb0: "ri_proc_subst ?E T ?E W id ?s (RIPVIn e x Q) (RIPVIn (ri_rename id e) x B)"
    by (rule ri_proc_subst.PSVIn, fact pair, fact dim, fact xf, fact xw, fact gb0)
  have pa: "ri_value_discharge_raw G H W n K v c (RIPVIn e x P) (RIPVIn e x A)"
    unfolding ri_value_discharge_raw_def using pa0 by (simp only: ri_rename_id te)
  have pb: "ri_value_discharge_raw G H W n K v c (RIPVIn e x Q) (RIPVIn e x B)"
    unfolding ri_value_discharge_raw_def using pb0 by (simp only: ri_rename_id te)
  have sa: "ri_value_discharge G H W n K v X (ri_config_class G H W c (RIPVIn e x A))"
    unfolding xx te by (rule ri_value_dischargeI, fact nf, fact adm, fact cp[unfolded te], fact pa)
  have sb: "ri_value_discharge G H W n K v Y (ri_config_class G H W c (RIPVIn e x B))"
    unfolding yy te by (rule ri_value_dischargeI, fact nf, fact adm, fact cq[unfolded te], fact pb)
  have ue: "U = ri_config_class G H W c (RIPVIn e x A)" by (rule ri_value_discharge_unique, fact dx, fact sa)
  have ve: "V = ri_config_class G H W c (RIPVIn e x B)" by (rule ri_value_discharge_unique, fact dy, fact sb)
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have ca: "ri_config_rep G H W c (RIPVIn e x A)" by (rule ri_vin_prefix_rep, fact world, fact chart, fact dim, fact xw, rule ri_root_nwss_typed(1), fact rr)
  have cb: "ri_config_rep G H W c (RIPVIn e x B)" by (rule ri_vin_prefix_rep, fact world, fact chart, fact dim, fact xw, rule ri_root_nwss_typed(2), fact rr)
  show ?thesis unfolding ue ve by (rule ri_vin_imageI, fact ca, fact cb, fact dim, fact xw, fact rr)
qed

end
