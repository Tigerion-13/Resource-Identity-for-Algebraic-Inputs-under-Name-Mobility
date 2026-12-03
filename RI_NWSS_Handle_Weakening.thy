theory RI_NWSS_Handle_Weakening
  imports RI_Unary_Close_Realization
begin

text \<open>HW in FV157: public extension followed by promotion, on the
original graphs. The concrete name is not fixed by the old chart: choose
one common chart avoiding it, or start from a given chart already avoiding it.\<close>
lemma ri_nwss_equiv_hw_edges:
  fixes G :: "'d::fs ri_nctx"
  assumes rel_at: "ri_nwss_equiv k G H T X Y"
    and ex: "ri_public_extension G H T (G(n := Some K)) X A"
    and ey: "ri_public_extension G H T (G(n := Some K)) Y B"
    and px: "ri_promotion G H T n h K A U" and py: "ri_promotion G H T n h K B V"
  shows "ri_nwss_equiv k G (H(h := Some K)) T U V"
proof -
  have middle: "ri_nwss_equiv k (G(n := Some K)) H T A B"
    by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact rel_at, fact ex, fact ey)
  show ?thesis by (rule ri_nwss_equiv_promotion, fact middle, fact px, fact py)
qed

lemma ri_hw_factor_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and hf: "h \<notin> dom H"
    and nf: "n \<notin> dom (ri_chart_env G H c)"
  shows "ri_public_extension G H T (G(n := Some K)) (ri_config_class G H T c P)
      (ri_config_class (G(n := Some K)) H T (c(h := n)) P)"
    and "ri_promotion G H T n h K (ri_config_class (G(n := Some K)) H T (c(h := n)) P)
      (ri_config_class G (H(h := Some K)) T (c(h := n)) P)"
proof -
  let ?d = "c(h := n)"
  let ?J = "G(n := Some K)"
  have old_chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have public_fresh: "n \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact old_chart, fact nf)
  have chart_big: "ri_chart_ok ?J H c" by (rule ri_chart_public_single, fact old_chart, fact nf)
  have norm: "ri_config_orbit G H T c P ?d P" by (rule ri_prom_normalize, fact cp, fact hf)
  have dp: "ri_config_rep G H T ?d P" by (rule ri_config_orbit_rep(2), fact norm)
  have eq: "ri_config_class G H T c P = ri_config_class G H T ?d P"
    by (rule ri_config_class_eq[THEN iffD2], fact cp, fact dp, fact norm)
  have chart_norm: "ri_chart_ok ?J H ?d" by (rule ri_prom_chart_update, fact chart_big, fact hf)
  have ext: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact public_fresh)
  have fin: "finite (dom ?J)" by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have big: "ri_config_rep ?J H T ?d P" by (rule ri_config_public_rep, fact dp, fact ext, fact fin, fact chart_norm)
  show "ri_public_extension G H T ?J (ri_config_class G H T c P) (ri_config_class ?J H T ?d P)"
    unfolding eq ri_public_extension_def
    by (rule conjI, fact ext, rule conjI, fact fin, rule exI[where x="?d"], rule exI[where x=P],
        rule conjI, fact dp, rule conjI, fact chart_norm, rule conjI, rule refl, rule refl)
  have at: "?d h = n" by (rule fun_upd_same)
  show "ri_promotion G H T n h K (ri_config_class ?J H T ?d P) (ri_config_class G (H(h := Some K)) T ?d P)"
    by (rule ri_promotionI, fact public_fresh, fact hf, fact at, fact big)
qed

lemma ri_nwss_equiv_hw_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel_at: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and hf: "h \<notin> dom H" and nf: "n \<notin> dom (ri_chart_env G H c)"
  shows "ri_nwss_equiv k G (H(h := Some K)) T
    (ri_config_class G (H(h := Some K)) T (c(h := n)) P)
    (ri_config_class G (H(h := Some K)) T (c(h := n)) Q)"
proof -
  let ?d = "c(h := n)"
  let ?J = "G(n := Some K)"
  let ?L = "H(h := Some K)"
  have ex: "ri_public_extension G H T ?J (ri_config_class G H T c P) (ri_config_class ?J H T ?d P)"
    by (rule ri_hw_factor_rep(1), fact cp, fact hf, fact nf)
  have ey: "ri_public_extension G H T ?J (ri_config_class G H T c Q) (ri_config_class ?J H T ?d Q)"
    by (rule ri_hw_factor_rep(1), fact cq, fact hf, fact nf)
  have px: "ri_promotion G H T n h K (ri_config_class ?J H T ?d P) (ri_config_class G ?L T ?d P)"
    by (rule ri_hw_factor_rep(2), fact cp, fact hf, fact nf)
  have py: "ri_promotion G H T n h K (ri_config_class ?J H T ?d Q) (ri_config_class G ?L T ?d Q)"
    by (rule ri_hw_factor_rep(2), fact cq, fact hf, fact nf)
  show ?thesis by (rule ri_nwss_equiv_hw_edges, fact rel_at, fact ex, fact ey, fact px, fact py)
qed

text \<open>For each prescribed public-fresh name (not merely some such name)
and each prescribed fresh handle, exhibit both edges on both sides. The
same chart and its same update are used for the two endpoints.\<close>
lemma ri_nwss_equiv_hw_total:
  fixes G :: "'d::fs ri_nctx"
  assumes rel_at: "ri_nwss_equiv k G H T X Y" and nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
  shows "\<exists>A B U V. ri_public_extension G H T (G(n := Some K)) X A \<and>
    ri_public_extension G H T (G(n := Some K)) Y B \<and>
    ri_promotion G H T n h K A U \<and> ri_promotion G H T n h K B V \<and>
    ri_nwss_equiv k G (H(h := Some K)) T U V"
proof -
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nwss_equiv_parts(1), fact rel_at)
  have yc: "Y \<in> ri_config_carrier G H T" by (rule ri_nwss_equiv_parts(2), fact rel_at)
  from ri_nwss_pair_fresh_chart[OF xc yc nf] obtain c P Q where cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and xx: "X = ri_config_class G H T c P"
    and yy: "Y = ri_config_class G H T c Q" and fresh_at: "n \<notin> dom (ri_chart_env G H c)"
    by (elim exE conjE)
  let ?d = "c(h := n)"
  let ?J = "G(n := Some K)"
  let ?L = "H(h := Some K)"
  let ?A = "ri_config_class ?J H T ?d P"
  let ?B = "ri_config_class ?J H T ?d Q"
  let ?U = "ri_config_class G ?L T ?d P"
  let ?V = "ri_config_class G ?L T ?d Q"
  have ex: "ri_public_extension G H T ?J X ?A" unfolding xx by (rule ri_hw_factor_rep(1), fact cp, fact hf, fact fresh_at)
  have ey: "ri_public_extension G H T ?J Y ?B" unfolding yy by (rule ri_hw_factor_rep(1), fact cq, fact hf, fact fresh_at)
  have px: "ri_promotion G H T n h K ?A ?U" by (rule ri_hw_factor_rep(2), fact cp, fact hf, fact fresh_at)
  have py: "ri_promotion G H T n h K ?B ?V" by (rule ri_hw_factor_rep(2), fact cq, fact hf, fact fresh_at)
  have end_at: "ri_nwss_equiv k G ?L T ?U ?V" by (rule ri_nwss_equiv_hw_edges, fact rel_at, fact ex, fact ey, fact px, fact py)
  show ?thesis by (rule exI[where x="?A"], rule exI[where x="?B"], rule exI[where x="?U"], rule exI[where x="?V"],
      rule conjI, fact ex, rule conjI, fact ey, rule conjI, fact px, rule conjI, fact py, fact end_at)
qed

lemma ri_nwss_equiv_hw:
  fixes G :: "'d::fs ri_nctx"
  assumes rel_at: "ri_nwss_equiv k G H T X Y" and hf: "h \<notin> dom H"
  shows "\<exists>n A B U V. n \<notin> dom G \<and>
    ri_public_extension G H T (G(n := Some K)) X A \<and>
    ri_public_extension G H T (G(n := Some K)) Y B \<and>
    ri_promotion G H T n h K A U \<and> ri_promotion G H T n h K B V \<and>
    ri_nwss_equiv k G (H(h := Some K)) T U V"
proof -
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nwss_equiv_parts(1), fact rel_at)
  have wf: "ri_world_wf G H T" by (rule ri_config_carrier_world, fact xc)
  have fg: "finite (dom G)" by (rule ri_world_finite_parts(1), fact wf)
  have fa: "finite (atom ` dom G)" by (rule finite_imageI, fact fg)
  obtain n :: ri_name where an: "atom n \<notin> atom ` dom G" by (rule obtain_at_base[OF fa])
  have nf: "n \<notin> dom G" using an by auto
  from ri_nwss_equiv_hw_total[OF rel_at nf hf, where K=K] obtain A B U V where
    ex: "ri_public_extension G H T (G(n := Some K)) X A" and ey: "ri_public_extension G H T (G(n := Some K)) Y B"
    and px: "ri_promotion G H T n h K A U" and py: "ri_promotion G H T n h K B V"
    and end_at: "ri_nwss_equiv k G (H(h := Some K)) T U V" by (elim exE conjE)
  show ?thesis by (rule exI[where x=n], rule exI[where x=A], rule exI[where x=B], rule exI[where x=U], rule exI[where x=V],
      rule conjI, fact nf, rule conjI, fact ex, rule conjI, fact ey, rule conjI, fact px, rule conjI, fact py, fact end_at)
qed

end
