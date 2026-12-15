theory RI_Root_Finite_Promotion
  imports RI_Pack_Restoring_Plan
begin

text \<open>From the concrete chart environment to the prescribed semantic
handle world. Only the forward direction is proved: treating handle names
as public permits more discharge operations, so the converse must not be
assumed. The induction promotes each actual handle once.\<close>
lemma ri_root_nwss_at_chart:
  assumes rel: "ri_root_nwss k G T P Q"
  shows "ri_nwss_equiv k G Map.empty T
    (ri_config_class G Map.empty T c P) (ri_config_class G Map.empty T c Q)"
proof -
  note wf = ri_root_nwss_typed[OF rel]
  have ep: "ri_root_class G T P = ri_config_class G Map.empty T c P"
    unfolding ri_root_class_def
    by (rule ri_root_class_exact[THEN iffD2], fact wf(1), fact wf(1), rule ri_sc.SCRef, fact wf(1))
  have eq: "ri_root_class G T Q = ri_config_class G Map.empty T c Q"
    unfolding ri_root_class_def
    by (rule ri_root_class_exact[THEN iffD2], fact wf(2), fact wf(2), rule ri_sc.SCRef, fact wf(2))
  show ?thesis by (fact rel[unfolded ri_root_nwss_def ep eq])
qed

lemma ri_root_finite_promotion_aux:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fin: "finite S" and sets: "dom H = S"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "ri_root_nwss k (ri_chart_env G H c) T P Q"
  shows "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  using fin sets cp cq rel
proof (induction S arbitrary: G H rule: finite_induct)
  case empty
  have he: "H = Map.empty"
  proof (rule ext)
    fix h :: ri_handle
    have "h \<notin> dom H" unfolding empty.prems(1) by simp
    then show "H h = Map.empty h" by (simp add: dom_def)
  qed
  show ?case unfolding he
    by (rule ri_root_nwss_at_chart, fact empty.prems(4)[unfolded he ri_root_env])
next
  case (insert h S)
  let ?Hs = "H(h := None)"
  have hm: "h \<in> dom H" unfolding insert.prems(1) by (rule insertI1)
  from hm obtain K where hk: "H h = Some K" unfolding dom_def by blast
  have hs: "dom ?Hs = S" using insert.hyps(2) insert.prems(1) by (auto simp: dom_def fun_upd_apply)
  have hf: "h \<notin> dom ?Hs" by simp
  have hfull: "?Hs(h := Some K) = H"
  proof (rule ext)
    fix j :: ri_handle
    show "(?Hs(h := Some K)) j = H j" using hk by (cases "j = h") (simp_all add: fun_upd_apply)
  qed
  have ok: "ri_chart_ok G (?Hs(h := Some K)) c"
    unfolding hfull by (rule ri_config_rep_chart, fact insert.prems(2))
  have fresh: "c h \<notin> dom (ri_chart_env G ?Hs c)"
    by (rule ri_chart_handle_shrink_fresh, fact ok, fact hf)
  have nf: "c h \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_chart_handle_shrink, fact ok, fact fresh)
  let ?J = "G(c h := Some K)"
  have chart: "ri_chart_ok ?J ?Hs c"
    by (rule ri_prom_chart_iff[where n="c h" and h=h and K=K and c=c, THEN iffD2], fact nf, fact hf, rule refl, fact ok)
  have env: "ri_chart_env ?J ?Hs c = ri_chart_env G H c"
  proof -
    have e: "ri_chart_env G (?Hs(h := Some K)) c = ri_chart_env ?J ?Hs c"
      by (rule ri_prom_chart_env[where n="c h" and h=h and K=K and c=c], fact nf, fact hf, rule refl, fact chart)
    show ?thesis by (rule sym, fact e[unfolded hfull])
  qed
  note fs = ri_world_finite_parts[OF ri_config_rep_world[OF insert.prems(2)]]
  have world: "ri_world_wf ?J ?Hs T"
    unfolding ri_world_wf_def hs
    by (rule conjI, rule ri_ctx_update_finite, fact fs(1), rule conjI, fact insert.hyps(1), fact fs(3))
  have p: "ri_config_rep ?J ?Hs T c P" unfolding ri_config_rep_def env
    by (rule conjI, fact world, rule conjI, fact chart, rule ri_config_rep_proc, fact insert.prems(2))
  have q: "ri_config_rep ?J ?Hs T c Q" unfolding ri_config_rep_def env
    by (rule conjI, fact world, rule conjI, fact chart, rule ri_config_rep_proc, fact insert.prems(3))
  have rel_small: "ri_nwss_equiv k ?J ?Hs T (ri_config_class ?J ?Hs T c P) (ri_config_class ?J ?Hs T c Q)"
    by (rule insert.IH[where G="?J" and H="?Hs"], fact hs, fact p, fact q, unfold env, fact insert.prems(4))
  have px: "ri_promotion G ?Hs T (c h) h K (ri_config_class ?J ?Hs T c P)
      (ri_config_class G (?Hs(h := Some K)) T c P)"
    by (rule ri_promotionI[where c=c], fact nf, fact hf, rule refl, fact p)
  have py: "ri_promotion G ?Hs T (c h) h K (ri_config_class ?J ?Hs T c Q)
      (ri_config_class G (?Hs(h := Some K)) T c Q)"
    by (rule ri_promotionI[where c=c], fact nf, fact hf, rule refl, fact q)
  have final_at: "ri_nwss_equiv k G (?Hs(h := Some K)) T
      (ri_config_class G (?Hs(h := Some K)) T c P) (ri_config_class G (?Hs(h := Some K)) T c Q)"
    by (rule ri_nwss_equiv_promotion, fact rel_small, fact px, fact py)
  show ?case by (fact final_at[unfolded hfull])
qed

theorem ri_root_nwss_promote_chart:
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "ri_root_nwss k (ri_chart_env G H c) T P Q"
  shows "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  by (rule ri_root_finite_promotion_aux[where S="dom H"], rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp,
      rule refl, fact cp, fact cq, fact rel)

text \<open>Name-only transport of the root relation, using the original
World field. No general noninjective map is treated as a permutation.\<close>
lemma ri_root_nwss_name_perm:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_root_nwss k G T P Q" and names: "ri_name_only_perm p"
  shows "ri_root_nwss k (p \<bullet> G) T (p \<bullet> P) (p \<bullet> Q)"
proof -
  let ?f = "(\<lambda>a::ri_name. p \<bullet> a)"
  let ?c = ri_root_chart
  have bij: "bij_betw ?f (dom G) (dom (p \<bullet> G))"
    unfolding bij_betw_def by (rule conjI, rule ri_perm_name_inj_on, rule sym, rule ri_ctx_perm_dom)
  have rows: "\<forall>a\<in>dom G. (p \<bullet> G) (?f a) = G a"
    by (rule ballI, rule ri_ctx_perm_at)
  have iso: "ri_world_iso G Map.empty (p \<bullet> G) Map.empty ?f id"
    unfolding ri_world_iso_def by (rule conjI, fact bij, simp add: rows bij_betw_def)
  have real: "ri_iso_realizes G Map.empty ?f id ?c ?c p"
    unfolding ri_iso_realizes_def ri_refs_def by (rule conjI, fact names, simp add: ri_realize_ref.simps ri_iso_ref.simps)
  have cp: "ri_config_rep G Map.empty T ?c P" by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel)
  have cq: "ri_config_rep G Map.empty T ?c Q" by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel)
  have xp: "ri_world_action G Map.empty T (p \<bullet> G) Map.empty ?f id (ri_root_class G T P) (ri_root_class (p \<bullet> G) T (p \<bullet> P))"
    unfolding ri_root_class_def by (rule ri_world_action_intro, fact iso, fact cp, rule ri_root_chart_ok, fact real)
  have xq: "ri_world_action G Map.empty T (p \<bullet> G) Map.empty ?f id (ri_root_class G T Q) (ri_root_class (p \<bullet> G) T (p \<bullet> Q))"
    unfolding ri_root_class_def by (rule ri_world_action_intro, fact iso, fact cq, rule ri_root_chart_ok, fact real)
  show ?thesis unfolding ri_root_nwss_def
    by (rule ri_nwss_world_apply, rule ri_nwss_equiv_is_nwss, fact rel[unfolded ri_root_nwss_def], fact xp, fact xq)
qed

end
