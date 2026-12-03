theory RI_Name_Prefix_Discharge
  imports RI_Name_Prefix_Image
begin

text \<open>Discharge of a prefix is not inferred from weak reachability.
The typed graph is built with the same binder on both sides; functionality
of the original substitution and semantic graph fixes the exact target.\<close>
lemma ri_nin_image_pdis:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_nin_image k G H T X Y" and ge: "G = J(n := Some D)"
    and dx: "ri_public_discharge J H T n D m X U" and dy: "ri_public_discharge J H T n D m Y V"
  shows "ri_nin_image k J H T U V"
proof -
  from r obtain c a b K P Q where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and xx: "X = ri_config_class G H T c (RIPNIn a b K P)" and yy: "Y = ri_config_class G H T c (RIPNIn a b K Q)"
    unfolding ri_nin_image_def by (elim exE conjE)
  let ?E = "ri_chart_env J H c"
  let ?F = "ri_chart_env G H c"
  let ?g = "id(n := m)"
  have nf: "n \<notin> dom J" and md: "J m = Some D" using dx unfolding ri_public_discharge_def by blast+
  have ok: "ri_chart_ok (J(n := Some D)) H c" by (fact ri_config_rep_chart[OF cp, unfolded ge])
  have small: "ri_chart_ok J H c" by (rule ri_public_discharge_chart(1), fact nf, fact ok)
  have ne: "n \<notin> dom ?E" by (rule ri_public_discharge_chart(2)[where K=D], fact nf, fact ok)
  have env: "?F = ?E(n := Some D)" unfolding ge by (rule ri_public_discharge_chart(3), fact nf, fact ok)
  have bsmall: "b \<notin> dom ?E" using bf unfolding env ri_scope_dom_update by simp
  have bn: "b \<noteq> n" using bf unfolding env ri_scope_dom_update by auto
  have world: "ri_world_wf J H T" by (rule ri_public_discharge_world[where n=n and K=D], fact nf, fact ri_config_rep_world[OF cp, unfolded ge])
  note fin = ri_world_finite_parts[OF world]
  have fe: "finite (dom ?E)" by (rule ri_chart_env_finite, fact fin(1), fact fin(2))
  have mm: "m \<in> dom J" by (rule domI, fact md)
  have mdecl: "?E m = Some D" by (rule trans, rule ri_chart_public_at, fact mm, fact md)
  have mb: "m \<noteq> b" using bsmall mdecl unfolding dom_def by auto
  have comm: "(?F(b := Some K)) = (?E(b := Some K))(n := Some D)"
    unfolding env by (rule ri_sc_update_comm, fact bn[symmetric])
  have ne_big: "n \<notin> dom (?E(b := Some K))" using ne bn unfolding ri_scope_dom_update by auto
  have m_big: "(?E(b := Some K)) m = Some D" using mb mdecl by simp
  have rbody: "ri_root_nwss k ((?E(b := Some K))(n := Some D)) T P Q" by (fact rel[unfolded comm])
  have fe_big: "finite (dom (?E(b := Some K)))" by (rule ri_ctx_update_finite, fact fe)
  from ri_proc_name_receive[OF ri_root_nwss_typed(1)[OF rbody] fe_big ne_big m_big] obtain A where ga:
    "ri_proc_subst ((?E(b := Some K))(n := Some D)) T (?E(b := Some K)) T ?g RI_X P A" by (elim exE conjE)
  from ri_root_nwss_name_receive[where G="?E(b := Some K)" and n=n and K=D and b=m, OF rbody ne_big m_big ga] obtain B where
    gb: "ri_proc_subst ((?E(b := Some K))(n := Some D)) T (?E(b := Some K)) T ?g RI_X Q B"
    and rr: "ri_root_nwss k (?E(b := Some K)) T A B" by (elim exE conjE)
  have tm: "ri_typed_map ?F ?E ?g" unfolding env by (rule ri_name_receive_map, fact fe, fact ne, fact mdecl)
  have pair: "ri_subst_pair ?F T ?E T ?g RI_X" unfolding ri_subst_pair_def
    by (rule conjI, fact tm, rule ri_typed_vsubst_id, fact fin(3))
  have fixb: "?g b = b" using bn by simp
  have lifted: "?g(b := b) = ?g"
  proof (rule ext)
    fix z :: ri_name
    show "(?g(b := b)) z = ?g z" using fixb by (cases "z = b") simp_all
  qed
  have pa: "ri_public_discharge_raw J H T n D m c (RIPNIn a b K P) (RIPNIn (?g a) b K A)"
    unfolding ri_public_discharge_raw_def env[symmetric]
    by (rule ri_proc_subst.PSNIn, fact pair, fact ch, fact bf, fact bsmall, unfold comm lifted, fact ga)
  have pb: "ri_public_discharge_raw J H T n D m c (RIPNIn a b K Q) (RIPNIn (?g a) b K B)"
    unfolding ri_public_discharge_raw_def env[symmetric]
    by (rule ri_proc_subst.PSNIn, fact pair, fact ch, fact bf, fact bsmall, unfold comm lifted, fact gb)
  have sa: "ri_public_discharge J H T n D m X (ri_config_class J H T c (RIPNIn (?g a) b K A))"
    unfolding xx ge by (rule ri_public_dischargeI, fact nf, fact md, fact cp[unfolded ge], fact pa)
  have sb: "ri_public_discharge J H T n D m Y (ri_config_class J H T c (RIPNIn (?g a) b K B))"
    unfolding yy ge by (rule ri_public_dischargeI, fact nf, fact md, fact cq[unfolded ge], fact pb)
  have ue: "U = ri_config_class J H T c (RIPNIn (?g a) b K A)" by (rule ri_public_discharge_unique, fact dx, fact sa)
  have ve: "V = ri_config_class J H T c (RIPNIn (?g a) b K B)" by (rule ri_public_discharge_unique, fact dy, fact sb)
  have cha: "?E (?g a) = Some RINameKind" by (rule ri_typed_map_kind, fact tm, fact ch)
  have ca: "ri_config_rep J H T c (RIPNIn (?g a) b K A)" by (rule ri_nin_prefix_rep, fact world, fact small, fact cha, fact bsmall, rule ri_root_nwss_typed(1), fact rr)
  have cb: "ri_config_rep J H T c (RIPNIn (?g a) b K B)" by (rule ri_nin_prefix_rep, fact world, fact small, fact cha, fact bsmall, rule ri_root_nwss_typed(2), fact rr)
  show ?thesis unfolding ue ve by (rule ri_nin_imageI, fact ca, fact cb, fact cha, fact bsmall, fact rr)
qed

lemma ri_nin_image_vdis:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_nin_image k G H T X Y" and te: "T = W(x := Some D)"
    and dx: "ri_value_discharge G H W x D v X U" and dy: "ri_value_discharge G H W x D v Y V"
  shows "ri_nin_image k G H W U V"
proof -
  from r obtain c a b K P Q where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and xx: "X = ri_config_class G H T c (RIPNIn a b K P)" and yy: "Y = ri_config_class G H T c (RIPNIn a b K Q)"
    unfolding ri_nin_image_def by (elim exE conjE)
  let ?E = "ri_chart_env G H c"
  let ?s = "RI_X(x := v)"
  have xf: "x \<notin> dom W" and adm: "ri_value_adm W v D" using dx unfolding ri_value_discharge_def by blast+
  have world: "ri_world_wf G H W" by (rule ri_value_discharge_world[where x=x and D=D], fact xf, fact ri_config_rep_world[OF cp, unfolded te])
  note fin = ri_world_finite_parts[OF world]
  have fe: "finite (dom ?E)" by (rule ri_chart_env_finite, fact fin(1), fact fin(2))
  have rbody: "ri_root_nwss k (?E(b := Some K)) (W(x := Some D)) P Q" by (fact rel[unfolded te])
  from ri_proc_value_receive[OF ri_root_nwss_typed(1)[OF rbody] fin(3) xf adm] obtain A where
    ga: "ri_proc_subst (?E(b := Some K)) (W(x := Some D)) (?E(b := Some K)) W id ?s P A" by (elim exE conjE)
  from ri_root_nwss_value_receive[where G="?E(b := Some K)" and x=x and D=D and v=v, OF rbody xf adm ga] obtain B where
    gb: "ri_proc_subst (?E(b := Some K)) (W(x := Some D)) (?E(b := Some K)) W id ?s Q B"
    and rr: "ri_root_nwss k (?E(b := Some K)) W A B" by (elim exE conjE)
  have pair: "ri_subst_pair ?E (W(x := Some D)) ?E W id ?s" unfolding ri_subst_pair_def
    by (rule conjI, rule ri_typed_map_id, fact fe, rule ri_value_receive_map, fact fin(3), fact xf, fact adm)
  have lift: "(id(b := b) :: ri_name \<Rightarrow> ri_name) = id" by (rule ext) simp
  have pa: "ri_value_discharge_raw G H W x D v c (RIPNIn a b K P) (RIPNIn a b K A)"
    unfolding ri_value_discharge_raw_def
  proof -
    have graph: "ri_proc_subst ?E (W(x := Some D)) ?E W id ?s (RIPNIn a b K P) (RIPNIn (id a) b K A)"
      by (rule ri_proc_subst.PSNIn, fact pair, fact ch, fact bf, fact bf, unfold lift, fact ga)
    show "ri_proc_subst ?E (W(x := Some D)) ?E W id ?s (RIPNIn a b K P) (RIPNIn a b K A)" using graph by (simp only: id_apply)
  qed
  have pb: "ri_value_discharge_raw G H W x D v c (RIPNIn a b K Q) (RIPNIn a b K B)"
    unfolding ri_value_discharge_raw_def
  proof -
    have graph: "ri_proc_subst ?E (W(x := Some D)) ?E W id ?s (RIPNIn a b K Q) (RIPNIn (id a) b K B)"
      by (rule ri_proc_subst.PSNIn, fact pair, fact ch, fact bf, fact bf, unfold lift, fact gb)
    show "ri_proc_subst ?E (W(x := Some D)) ?E W id ?s (RIPNIn a b K Q) (RIPNIn a b K B)" using graph by (simp only: id_apply)
  qed
  have sa: "ri_value_discharge G H W x D v X (ri_config_class G H W c (RIPNIn a b K A))"
    unfolding xx te by (rule ri_value_dischargeI, fact xf, fact adm, fact cp[unfolded te], fact pa)
  have sb: "ri_value_discharge G H W x D v Y (ri_config_class G H W c (RIPNIn a b K B))"
    unfolding yy te by (rule ri_value_dischargeI, fact xf, fact adm, fact cq[unfolded te], fact pb)
  have ue: "U = ri_config_class G H W c (RIPNIn a b K A)" by (rule ri_value_discharge_unique, fact dx, fact sa)
  have ve: "V = ri_config_class G H W c (RIPNIn a b K B)" by (rule ri_value_discharge_unique, fact dy, fact sb)
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have ca: "ri_config_rep G H W c (RIPNIn a b K A)" by (rule ri_nin_prefix_rep, fact world, fact chart, fact ch, fact bf, rule ri_root_nwss_typed(1), fact rr)
  have cb: "ri_config_rep G H W c (RIPNIn a b K B)" by (rule ri_nin_prefix_rep, fact world, fact chart, fact ch, fact bf, rule ri_root_nwss_typed(2), fact rr)
  show ?thesis unfolding ue ve by (rule ri_nin_imageI, fact ca, fact cb, fact ch, fact bf, fact rr)
qed

end
