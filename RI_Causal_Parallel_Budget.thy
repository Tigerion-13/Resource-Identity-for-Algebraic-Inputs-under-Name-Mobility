theory RI_Causal_Parallel_Budget
  imports RI_Causal_Tau_One_Layer RI_Causal_Admin_Closure
begin

text \<open>Only CPar consumes budget. The unary constructors and symmetry
may be iterated without increasing it. The word witness is the original
causal word, not a new operational semantics.\<close>
definition ri_causal_budget :: "'d::fs ri_nwss_family \<Rightarrow> nat \<Rightarrow> 'd ri_nwss_family" where
  "ri_causal_budget R n G H T X Y \<longleftrightarrow>
    (\<exists>w. count_list w RICPar \<le> n \<and> ri_causal_word R w G H T X Y)"

lemma ri_causal_budgetI:
  assumes le: "count_list w RICPar \<le> n" and rel: "ri_causal_word R w G H T X Y"
  shows "ri_causal_budget R n G H T X Y"
  unfolding ri_causal_budget_def by (rule exI[where x=w], rule conjI, fact le, fact rel)

lemma ri_causal_budget_mono:
  assumes le: "m \<le> n" and rel: "ri_causal_budget R m G H T X Y"
  shows "ri_causal_budget R n G H T X Y"
  using rel le unfolding ri_causal_budget_def by (blast intro: order_trans)

lemma ri_causal_budget_base:
  assumes rel: "R G H T X Y"
  shows "ri_causal_budget R n G H T X Y"
proof -
  have w: "ri_causal_word R [] G H T X Y" unfolding ri_causal_word.simps by (fact rel)
  show ?thesis by (rule ri_causal_budgetI[where w="[]"], simp, fact w)
qed

lemma ri_causal_budget_sym:
  assumes rel: "ri_causal_budget R n G H T X Y"
  shows "ri_causal_budget R n G H T Y X"
proof -
  from rel obtain w where le: "count_list w RICPar \<le> n" and rw: "ri_causal_word R w G H T X Y"
    unfolding ri_causal_budget_def by (elim exE conjE)
  have w': "ri_causal_word R (RICSym # w) G H T Y X"
    unfolding ri_causal_word.simps ri_admin_flip_def by (fact rw)
  show ?thesis by (rule ri_causal_budgetI[where w="RICSym # w"], simp add: le, fact w')
qed

lemma ri_causal_budget_prom:
  assumes rel: "ri_causal_budget R b (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_causal_budget R b G (H(h := Some K)) T U V"
proof -
  from rel obtain w where le: "count_list w RICPar \<le> b" and rw: "ri_causal_word R w (G(n := Some K)) H T X Y"
    unfolding ri_causal_budget_def by (elim exE conjE)
  have w': "ri_causal_word R (RICProm # w) G (H(h := Some K)) T U V"
    unfolding ri_causal_word.simps by (rule ri_nwss_prom_imageI, fact rw, fact px, fact py)
  show ?thesis by (rule ri_causal_budgetI[where w="RICProm # w"], simp add: le, fact w')
qed

lemma ri_causal_budget_seal:
  assumes rel: "ri_causal_budget R b G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_causal_budget R b G H T U V"
proof -
  from rel obtain w where le: "count_list w RICPar \<le> b" and rw: "ri_causal_word R w G (H(h := Some K)) T X Y"
    unfolding ri_causal_budget_def by (elim exE conjE)
  have w': "ri_causal_word R (RICSeal # w) G H T U V"
    unfolding ri_causal_word.simps by (rule ri_nwss_seal_imageI, fact rw, fact sx, fact sy)
  show ?thesis by (rule ri_causal_budgetI[where w="RICSeal # w"], simp add: le, fact w')
qed

lemma ri_causal_budget_unary:
  "ri_causal_unary_closed (ri_causal_budget R b)"
  unfolding ri_causal_unary_closed_def
  by (blast intro: ri_causal_budget_prom ri_causal_budget_seal)

lemma ri_causal_budget_par:
  assumes rel: "ri_causal_budget R b G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q" and cf: "ri_config_rep G H T c F"
  shows "ri_causal_budget R (Suc b) G H T (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
proof -
  from rel obtain w where le: "count_list w RICPar \<le> b"
    and rw: "ri_causal_word R w G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    unfolding ri_causal_budget_def by (elim exE conjE)
  have w': "ri_causal_word R (RICPar # w) G H T (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
    unfolding ri_causal_word.simps by (rule ri_cpar_imageI, fact cf, fact cp, fact cq, fact rw)
  show ?thesis by (rule ri_causal_budgetI[where w="RICPar # w"], simp add: le, fact w')
qed

lemma ri_causal_budget_par_image:
  assumes rel: "ri_cpar_image (ri_causal_budget R b) G H T X Y"
  shows "ri_causal_budget R (Suc b) G H T X Y"
  using rel unfolding ri_cpar_image_def by (blast intro: ri_causal_budget_par)

lemma ri_causal_budget_par_unary:
  assumes rel: "ri_unary_closure (ri_cpar_image (ri_causal_budget R b)) G H T X Y"
  shows "ri_causal_budget R (Suc b) G H T X Y"
  by (rule ri_unary_closure_least[where R="ri_cpar_image (ri_causal_budget R b)"],
      rule ri_causal_budget_par_image, assumption,
      rule ri_causal_budget_prom, assumption, assumption, assumption,
      rule ri_causal_budget_seal, assumption, assumption, assumption, fact rel)

lemma ri_causal_budget_exact:
  assumes adm: "ri_admin_closed R"
  shows "ri_causal R G H T X Y \<longleftrightarrow> (\<exists>b. ri_causal_budget R b G H T X Y)"
proof (rule iffI)
  assume rel: "ri_causal R G H T X Y"
  from ri_causal_word_exists[OF rel] obtain w where rw: "ri_causal_word R w G H T X Y" by (elim exE)
  show "\<exists>b. ri_causal_budget R b G H T X Y"
    by (rule exI[where x="count_list w RICPar"], rule ri_causal_budgetI, rule order_refl, fact rw)
next
  assume ex: "\<exists>b. ri_causal_budget R b G H T X Y"
  from ex obtain b w where rw: "ri_causal_word R w G H T X Y"
    unfolding ri_causal_budget_def by (elim exE conjE)
  show "ri_causal R G H T X Y" by (rule ri_causal_word_intro, fact adm, fact rw)
qed

lemma ri_causal_word_symmetric:
  assumes sym_at: "\<And>G H T X Y. R G H T X Y \<Longrightarrow> R G H T Y X"
    and rel: "ri_causal_word R w G H T X Y"
  shows "ri_causal_word R w G H T Y X"
  using rel
proof (induction w arbitrary: G H T X Y)
  case Nil
  show ?case unfolding ri_causal_word.simps by (rule sym_at, fact Nil.prems[unfolded ri_causal_word.simps])
next
  case (Cons a w)
  show ?case
  proof (cases a)
    case RICPar
    show ?thesis using Cons.prems unfolding RICPar ri_causal_word.simps ri_cpar_image_def
      by (blast intro: Cons.IH)
  next
    case RICProm
    show ?thesis using Cons.prems unfolding RICProm ri_causal_word.simps ri_nwss_prom_image_def
      by (blast intro: Cons.IH)
  next
    case RICSeal
    show ?thesis using Cons.prems unfolding RICSeal ri_causal_word.simps ri_nwss_seal_image_def
      by (blast intro: Cons.IH)
  next
    case RICSym
    show ?thesis using Cons.prems unfolding RICSym ri_causal_word.simps ri_admin_flip_def
      by (blast intro: Cons.IH)
  qed
qed

theorem ri_causal_budget_admin:
  assumes adm: "ri_admin_closed R"
  shows "ri_admin_closed (ri_causal_budget R b)"
proof (rule ri_admin_closedI)
  fix G H T X Y assume r: "ri_causal_budget R b G H T X Y"
  from r obtain w where le: "count_list w RICPar \<le> b" and rw: "ri_causal_word R w G H T X Y"
    unfolding ri_causal_budget_def by (elim exE conjE)
  have aw: "ri_admin_closed (ri_causal_word R w)" by (rule ri_causal_word_admin, fact adm)
  note parts = ri_admin_parts[OF aw rw]
  have incl: "\<And>J L U A B. ri_causal_word R w J L U A B \<Longrightarrow> ri_causal_budget R b J L U A B"
  proof -
    fix J L U A B
    assume rel: "ri_causal_word R w J L U A B"
    show "ri_causal_budget R b J L U A B"
      by (rule ri_causal_budgetI[OF le rel])
  qed
  have pdis: "ri_nwss_pdis_at (ri_causal_budget R b) G H T X Y"
    by (rule ri_nwss_pdis_mono[where R="ri_causal_word R w"], erule incl, fact parts(3))
  have vdis: "ri_nwss_vdis_at (ri_causal_budget R b) G H T X Y"
    by (rule ri_nwss_vdis_mono[where R="ri_causal_word R w"], erule incl, fact parts(4))
  have mon: "ri_nwss_mon_at (ri_causal_budget R b) G H T X Y"
    by (rule ri_nwss_mon_mono[where R="ri_causal_word R w"], erule incl, fact parts(5))
  have world: "ri_nwss_world_at (ri_causal_budget R b) G H T X Y"
    by (rule ri_nwss_world_mono[where R="ri_causal_word R w"], erule incl, fact parts(6))
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at (ri_causal_budget R b) G H T X Y \<and> ri_nwss_vdis_at (ri_causal_budget R b) G H T X Y \<and>
    ri_nwss_mon_at (ri_causal_budget R b) G H T X Y \<and> ri_nwss_world_at (ri_causal_budget R b) G H T X Y"
    by (rule conjI, fact parts(1), rule conjI, fact parts(2), rule conjI, fact pdis,
        rule conjI, fact vdis, rule conjI, fact mon, fact world)
qed


end
