theory RI_NWSS_Promotion_World
  imports RI_NWSS_Promotion_Discharge
begin

text \<open>Delete the image of exactly the promoted handle. Coordinate
maps need only be bijective on declared domains.\<close>
lemma ri_prom_bij_delete:
  assumes bij_at: "bij_betw g (insert h A) B" and hf: "h \<notin> A"
  shows "bij_betw g A (B - {g h})"
proof -
  have inj_at: "inj_on g (insert h A)" by (fact bij_at[unfolded bij_betw_def, THEN conjunct1])
  have im_at: "g ` (insert h A) = B" by (fact bij_at[unfolded bij_betw_def, THEN conjunct2])
  have inj_small: "inj_on g A" using inj_at unfolding inj_on_def by blast
  have im_small: "g ` A = B - {g h}"
  proof (rule equalityI)
    show "g ` A \<subseteq> B - {g h}"
    proof (rule subsetI)
      fix y assume ym: "y \<in> g ` A"
      from ym obtain a where am: "a \<in> A" and ya: "y = g a" by blast
      have ai: "a \<in> insert h A" by (rule insertI2, fact am)
      have hi: "h \<in> insert h A" by (rule insertI1)
      have yi: "g a \<in> g ` (insert h A)" by (rule imageI, fact ai)
      have yb: "y \<in> B" unfolding ya by (fact yi[unfolded im_at])
      have neq_at: "y \<noteq> g h"
      proof
        assume same_at: "y = g h"
        have eq_at: "g a = g h" by (fact same_at[unfolded ya])
        have ah: "a = h" by (rule inj_onD, fact inj_at, fact eq_at, fact ai, fact hi)
        show False using am hf unfolding ah by contradiction
      qed
      show "y \<in> B - {g h}" using yb neq_at by simp
    qed
  next
    show "B - {g h} \<subseteq> g ` A"
    proof (rule subsetI)
      fix y assume ym: "y \<in> B - {g h}"
      have yi: "y \<in> g ` (insert h A)" using ym unfolding im_at by simp
      from yi obtain a where ai: "a \<in> insert h A" and ya: "y = g a" by blast
      have am: "a \<in> A" using ym ai ya by auto
      show "y \<in> g ` A" unfolding ya by (rule imageI, fact am)
    qed
  qed
  show ?thesis unfolding bij_betw_def by (rule conjI, fact inj_small, fact im_small)
qed

lemma ri_prom_world_remove_handle:
  assumes iso_at: "ri_world_iso G (H(h := Some K)) J M f g" and hf: "h \<notin> dom H"
  shows "M (g h) = Some K"
    "g h \<notin> dom (M(g h := None))"
    "(M(g h := None))(g h := Some K) = M"
    "ri_world_iso G H J (M(g h := None)) f g"
proof -
  have hm: "h \<in> dom (H(h := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
  have decls_at: "\<forall>a\<in>dom (H(h := Some K)). M (g a) = (H(h := Some K)) a"
    by (rule ri_world_iso_parts(4), fact iso_at)
  have row_at: "M (g h) = (H(h := Some K)) h" by (rule bspec, fact decls_at, fact hm)
  have gh_at: "M (g h) = Some K" by (fact row_at[unfolded fun_upd_same])
  show "M (g h) = Some K" by (fact gh_at)
  show "g h \<notin> dom (M(g h := None))" by simp
  show "(M(g h := None))(g h := Some K) = M"
  proof (rule ext)
    fix a
    show "((M(g h := None))(g h := Some K)) a = M a"
    proof (cases "a = g h")
      case True
      show ?thesis unfolding True fun_upd_same gh_at by (rule refl)
    next
      case False
      show ?thesis using False by simp
    qed
  qed
  have bij_at: "bij_betw g (dom (H(h := Some K))) (dom M)" by (rule ri_world_iso_parts(2), fact iso_at)
  have bij_small: "bij_betw g (dom H) (dom M - {g h})"
    by (rule ri_prom_bij_delete, fact bij_at[unfolded ri_scope_dom_update], fact hf)
  have dom_eq: "dom (M(g h := None)) = dom M - {g h}" unfolding dom_def by auto
  have inj_at: "inj_on g (dom (H(h := Some K)))" by (fact bij_at[unfolded bij_betw_def, THEN conjunct1])
  show "ri_world_iso G H J (M(g h := None)) f g"
  unfolding ri_world_iso_def
  proof (intro conjI)
    show "bij_betw f (dom G) (dom J)" by (rule ri_world_iso_parts(1), fact iso_at)
    show "bij_betw g (dom H) (dom (M(g h := None)))" unfolding dom_eq by (fact bij_small)
    show "\<forall>a\<in>dom G. J (f a) = G a" by (rule ri_world_iso_parts(3), fact iso_at)
    show "\<forall>a\<in>dom H. (M(g h := None)) (g a) = H a"
    proof (rule ballI)
      fix a assume am: "a \<in> dom H"
      have an: "a \<noteq> h" using am hf by auto
      have ai: "a \<in> dom (H(h := Some K))" unfolding ri_scope_dom_update by (rule insertI2, fact am)
      have gan: "g a \<noteq> g h"
      proof
        assume eq_at: "g a = g h"
        have ah: "a = h" by (rule inj_onD, fact inj_at, fact eq_at, fact ai, fact hm)
        show False using an ah by contradiction
      qed
      have row_a: "M (g a) = (H(h := Some K)) a" by (rule bspec, fact decls_at, fact ai)
      show "(M(g h := None)) (g a) = H a" using row_a an gan by simp
    qed
  qed
qed

lemma ri_prom_world_pull:
  fixes G J :: "'d::fs ri_nctx"
  assumes prom_at: "ri_promotion G H T n h K X U"
    and act_at: "ri_world_action G (H(h := Some K)) T J M f g U V"
    and mf: "m \<notin> dom J"
  shows "\<exists>Y. ri_world_action (G(n := Some K)) H T (J(m := Some K)) (M(g h := None)) (f(n := m)) g X Y \<and>
    ri_promotion J (M(g h := None)) T m (g h) K Y V"
proof -
  let ?L = "M(g h := None)"
  let ?j = "g h"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact prom_at)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact prom_at)
  have iso_at: "ri_world_iso G (H(h := Some K)) J M f g" by (fact act_at[unfolded ri_world_action_def, THEN conjunct1])
  have base_iso: "ri_world_iso G H J ?L f g" by (rule ri_prom_world_remove_handle(4), fact iso_at, fact hf)
  have jf: "?j \<notin> dom ?L" by simp
  have recover_at: "(?L(?j := Some K)) = M" by (rule ri_prom_world_remove_handle(3), fact iso_at, fact hf)
  have pub_iso: "ri_world_iso (G(n := Some K)) H (J(m := Some K)) ?L (f(n := m)) g"
    by (rule ri_world_iso_public_update, fact base_iso, fact nf, fact mf)
  have map_eq: "g(h := g h) = g" by (rule ext) simp
  have han_act: "ri_world_action G (H(h := Some K)) T J (?L(?j := Some K)) f (g(h := ?j)) U V"
    unfolding recover_at map_eq by (fact act_at)
  have ex_at: "\<exists>Y. ri_world_action (G(n := Some K)) H T (J(m := Some K)) ?L (f(n := m)) g X Y"
    by (rule ri_world_action_total, fact pub_iso, rule ri_promotion_carriers(1), fact prom_at)
  from ex_at obtain Y where old_act: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) ?L (f(n := m)) g X Y" by (elim exE)
  have ex_prom: "\<exists>Z. ri_promotion J ?L T m ?j K Y Z"
    by (rule ri_promotion_total, fact mf, fact jf, rule ri_world_action_target, fact old_act)
  from ex_prom obtain Z where end_prom: "ri_promotion J ?L T m ?j K Y Z" by (elim exE)
  have eq_at: "V = Z" by (rule ri_promotion_world_naturality, fact prom_at, fact old_act, fact han_act, fact end_prom)
  show ?thesis by (rule exI[where x=Y], rule conjI, fact old_act, fact end_prom[unfolded eq_at[symmetric]])
qed

lemma ri_nwss_prom_world_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_world_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J M f g A B
  assume ax: "ri_world_action G (H(h := Some K)) T J M f g U A"
    and ay: "ri_world_action G (H(h := Some K)) T J M f g V B"
  have ac: "A \<in> ri_config_carrier J M T" by (rule ri_world_action_target, fact ax)
  from ac obtain c P where cp: "ri_config_rep J M T c P" unfolding ri_config_carrier_def mem_Collect_eq by blast
  have fin_at: "finite (dom J)" by (rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have atoms_at: "finite (atom ` dom J)" by (rule finite_imageI, fact fin_at)
  obtain m :: ri_name where atom_at: "atom m \<notin> atom ` dom J" by (rule obtain_at_base[OF atoms_at])
  have mf: "m \<notin> dom J" using atom_at by auto
  let ?L = "M(g h := None)"
  obtain A0 where ax0: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) ?L (f(n := m)) g X A0"
    and pa: "ri_promotion J ?L T m (g h) K A0 A"
    using ri_prom_world_pull[OF px ax mf] by (elim exE conjE)
  obtain B0 where ay0: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) ?L (f(n := m)) g Y B0"
    and pb: "ri_promotion J ?L T m (g h) K B0 B"
    using ri_prom_world_pull[OF py ay mf] by (elim exE conjE)
  have end_rel: "R (J(m := Some K)) ?L T A0 B0"
    by (rule ri_nwss_world_apply, fact family_at, fact rel_at, fact ax0, fact ay0)
  have iso_at: "ri_world_iso G (H(h := Some K)) J M f g" by (fact ax[unfolded ri_world_action_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have recover_at: "(?L(g h := Some K)) = M" by (rule ri_prom_world_remove_handle(3), fact iso_at, fact hf)
  have result_at: "ri_nwss_prom_image R J (?L(g h := Some K)) T A B"
    by (rule ri_nwss_prom_imageI, fact end_rel, fact pa, fact pb)
  show "ri_nwss_prom_image R J M T A B" by (fact result_at[unfolded recover_at])
qed

end
