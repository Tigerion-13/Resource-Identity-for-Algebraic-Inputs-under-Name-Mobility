theory RI_Causal_Budget_One_Tau
  imports RI_Causal_Tau_One_Layer
    RI_Causal_Parallel_Mixed
begin

section \<open>Causal Parallel Budget\<close>

(* Source theory: RI_Causal_Parallel_Budget (v1.1.0). Original body follows. *)

text \<open>Only CPar consumes budget. The unary constructors and symmetry
may be iterated without increasing it. The word witness is the original
causal word, not a new operational semantics.\<close>
definition ri_causal_budget :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> nat \<Rightarrow> 'd ri_nwss_family" where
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



section \<open>Causal Budget Induction\<close>

(* Source theory: RI_Causal_Budget_Induction (v1.1.0). Original body follows. *)

text \<open>Local child obligations suffice for unary matching. The
endpoint family is already administratively and syntactically closed;
we do NOT assume it is NWSS.\<close>
lemma ri_causal_local_prom_obligations:
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
    and outer_rel: "R G (H(h := Some K)) T U V"
  shows "ri_nwss_obligations k R G (H(h := Some K)) T U V"
proof (rule ri_nwss_obligationsI)
  show "ri_nwss_tau_at k R G (H(h := Some K)) T U V"
    by (rule ri_causal_local_prom_tau, fact closed, fact child_obs, fact px, fact py)
  show "ri_nwss_nin_at k R G (H(h := Some K)) T U V"
    by (rule ri_causal_local_prom_nin, fact closed, fact child_obs, fact px, fact py)
  show "ri_nwss_vin_at k R G (H(h := Some K)) T U V"
    by (rule ri_causal_local_prom_vin, fact closed, fact child_obs, fact px, fact py)
  show "ri_nwss_out_at k R G (H(h := Some K)) T U V"
    by (rule ri_causal_local_prom_out, fact closed, fact child_obs, fact px, fact py)
  show "ri_nwss_bout_at k R G (H(h := Some K)) T U V"
    by (rule ri_causal_local_prom_bout, fact closed, fact child_obs, fact px, fact py)
  show "ri_nwss_pdis_at R G (H(h := Some K)) T U V" by (rule ri_admin_parts(3), fact adm, fact outer_rel)
  show "ri_nwss_vdis_at R G (H(h := Some K)) T U V" by (rule ri_admin_parts(4), fact adm, fact outer_rel)
  show "ri_nwss_mon_at R G (H(h := Some K)) T U V" by (rule ri_admin_parts(5), fact adm, fact outer_rel)
  show "ri_nwss_world_at R G (H(h := Some K)) T U V" by (rule ri_admin_parts(6), fact adm, fact outer_rel)
qed

lemma ri_causal_local_seal_obligations:
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
    and outer_rel: "R G H T U V"
  shows "ri_nwss_obligations k R G H T U V"
proof (rule ri_nwss_obligationsI)
  show "ri_nwss_tau_at k R G H T U V"
    by (rule ri_causal_local_seal_tau, fact closed, fact child_obs, fact sx, fact sy)
  show "ri_nwss_nin_at k R G H T U V"
    by (rule ri_causal_local_seal_nin, fact closed, fact child_obs, fact sx, fact sy)
  show "ri_nwss_vin_at k R G H T U V"
    by (rule ri_causal_local_seal_vin, fact closed, fact child_obs, fact sx, fact sy)
  show "ri_nwss_out_at k R G H T U V"
    by (rule ri_causal_local_seal_out, fact closed, fact child_obs, fact sx, fact sy)
  show "ri_nwss_bout_at k R G H T U V"
    by (rule ri_causal_local_seal_bout, fact closed, fact adm, fact child_obs, fact sx, fact sy)
  show "ri_nwss_pdis_at R G H T U V" by (rule ri_admin_parts(3), fact adm, fact outer_rel)
  show "ri_nwss_vdis_at R G H T U V" by (rule ri_admin_parts(4), fact adm, fact outer_rel)
  show "ri_nwss_mon_at R G H T U V" by (rule ri_admin_parts(5), fact adm, fact outer_rel)
  show "ri_nwss_world_at R G H T U V" by (rule ri_admin_parts(6), fact adm, fact outer_rel)
qed

text \<open>Fixed-budget induction on the word. At CPar, the consumer
must handle a child whose parallel budget is strictly smaller. At the
unary constructors, only the strict word tail's local obligations are
used. In particular no hypothesis of NWSS for the current budget occurs.\<close>
lemma ri_causal_budget_word_obligations:
  assumes nw: "ri_nwss k R"
    and par_at: "\<And>w G H T X Y. Suc (count_list w RICPar) \<le> b \<Longrightarrow>
      ri_cpar_image (ri_causal_word R w) G H T X Y \<Longrightarrow>
      ri_nwss_obligations k (ri_causal_budget R b) G H T X Y"
    and le: "count_list w RICPar \<le> b" and rel: "ri_causal_word R w G H T X Y"
  shows "ri_nwss_obligations k (ri_causal_budget R b) G H T X Y"
proof -
  have adm: "ri_admin_closed (ri_causal_budget R b)"
    by (rule ri_causal_budget_admin, rule ri_nwss_admin_closed, fact nw)
  have closed: "ri_causal_unary_closed (ri_causal_budget R b)" by (rule ri_causal_budget_unary)
  from le rel show ?thesis
  proof (induction w arbitrary: G H T X Y)
    case Nil
    have base_at: "R G H T X Y" by (fact Nil.prems(2)[unfolded ri_causal_word.simps])
    have child_obs: "ri_nwss_obligations k R G H T X Y" by (rule ri_nwss_parts(4), fact nw, fact base_at)
    show ?case by (rule ri_nwss_obligations_mono[where R=R], erule ri_causal_budget_base, fact child_obs)
  next
    case (Cons a w)
    show ?case
    proof (cases a)
      case RICPar
      have lt: "Suc (count_list w RICPar) \<le> b" using Cons.prems(1) unfolding RICPar by simp
      have rw: "ri_cpar_image (ri_causal_word R w) G H T X Y"
        by (fact Cons.prems(2)[unfolded RICPar ri_causal_word.simps])
      show ?thesis by (rule par_at, fact lt, fact rw)
    next
      case RICSym
      have le0: "count_list w RICPar \<le> b" using Cons.prems(1) unfolding RICSym by simp
      have rw: "ri_causal_word R w G H T Y X"
        by (fact Cons.prems(2)[unfolded RICSym ri_causal_word.simps ri_admin_flip_def])
      have back_at: "ri_causal_word R w G H T X Y"
      proof (rule ri_causal_word_symmetric[where R=R and w=w and G=G and H=H and T=T and X=Y and Y=X])
        fix G0 H0 T0 X0 Y0
        assume pair0: "R G0 H0 T0 X0 Y0"
        show "R G0 H0 T0 Y0 X0"
          by (rule ri_nwss_parts(3)[OF nw pair0])
      next
        show "ri_causal_word R w G H T Y X" by (rule rw)
      qed
      show ?thesis by (rule Cons.IH, fact le0, fact back_at)
    next
      case RICProm
      have le0: "count_list w RICPar \<le> b" using Cons.prems(1) unfolding RICProm by simp
      have outer_rel: "ri_causal_budget R b G H T X Y" by (rule ri_causal_budgetI, fact Cons.prems(1), fact Cons.prems(2))
      from Cons.prems(2) have cases_at: "ri_causal_word R w G H T X Y \<or>
        (\<exists>J n h K A B. H = J(h := Some K) \<and> ri_causal_word R w (G(n := Some K)) J T A B \<and>
          ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y)"
        unfolding RICProm ri_causal_word.simps ri_nwss_prom_image_def .
      from cases_at show ?thesis
      proof (rule disjE)
        assume rw: "ri_causal_word R w G H T X Y"
        show ?thesis by (rule Cons.IH, fact le0, fact rw)
      next
        assume ex: "\<exists>J n h K A B. H = J(h := Some K) \<and> ri_causal_word R w (G(n := Some K)) J T A B \<and>
          ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y"
        from ex obtain J n h K A B where he: "H = J(h := Some K)"
          and rw: "ri_causal_word R w (G(n := Some K)) J T A B"
          and px: "ri_promotion G J T n h K A X" and py: "ri_promotion G J T n h K B Y" by (elim exE conjE)
        have obs_at: "ri_nwss_obligations k (ri_causal_budget R b) (G(n := Some K)) J T A B"
          by (rule Cons.IH, fact le0, fact rw)
        show ?thesis unfolding he by (rule ri_causal_local_prom_obligations, fact closed, fact adm, fact obs_at,
          fact px, fact py, fact outer_rel[unfolded he])
      qed
    next
      case RICSeal
      have le0: "count_list w RICPar \<le> b" using Cons.prems(1) unfolding RICSeal by simp
      have outer_rel: "ri_causal_budget R b G H T X Y" by (rule ri_causal_budgetI, fact Cons.prems(1), fact Cons.prems(2))
      from Cons.prems(2) have cases_at: "ri_causal_word R w G H T X Y \<or>
        (\<exists>h K A B. ri_causal_word R w G (H(h := Some K)) T A B \<and>
          ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y)"
        unfolding RICSeal ri_causal_word.simps ri_nwss_seal_image_def .
      from cases_at show ?thesis
      proof (rule disjE)
        assume rw: "ri_causal_word R w G H T X Y"
        show ?thesis by (rule Cons.IH, fact le0, fact rw)
      next
        assume ex: "\<exists>h K A B. ri_causal_word R w G (H(h := Some K)) T A B \<and>
          ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y"
        from ex obtain h K A B where rw: "ri_causal_word R w G (H(h := Some K)) T A B"
          and sx: "ri_handle_seal G H T h K A X" and sy: "ri_handle_seal G H T h K B Y" by (elim exE conjE)
        have obs_at: "ri_nwss_obligations k (ri_causal_budget R b) G (H(h := Some K)) T A B"
          by (rule Cons.IH, fact le0, fact rw)
        show ?thesis by (rule ri_causal_local_seal_obligations, fact closed, fact adm, fact obs_at,
          fact sx, fact sy, fact outer_rel)
      qed
    qed
  qed
qed

lemma ri_causal_budget_zero_nwss:
  assumes nw: "ri_nwss k R"
  shows "ri_nwss k (ri_causal_budget R 0)"
proof (rule ri_nwssI)
  fix G H T X Y assume rel: "ri_causal_budget R 0 G H T X Y"
  have adm: "ri_admin_closed (ri_causal_budget R 0)" by (rule ri_causal_budget_admin, rule ri_nwss_admin_closed, fact nw)
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    by (rule conjI, rule ri_admin_parts(1), fact adm, fact rel, rule ri_admin_parts(2), fact adm, fact rel)
next
  fix G H T X Y assume rel: "ri_causal_budget R 0 G H T X Y"
  show "ri_causal_budget R 0 G H T Y X" by (rule ri_causal_budget_sym, fact rel)
next
  fix G H T X Y assume rel: "ri_causal_budget R 0 G H T X Y"
  from rel obtain w where le: "count_list w RICPar \<le> 0" and rw: "ri_causal_word R w G H T X Y"
    unfolding ri_causal_budget_def by (elim exE conjE)
  show "ri_nwss_obligations k (ri_causal_budget R 0) G H T X Y"
  proof (rule ri_causal_budget_word_obligations[where w=w])
    show "ri_nwss k R" by (fact nw)
  next
    fix v J L U A B assume impossible: "Suc (count_list v RICPar) \<le> 0"
      and img: "ri_cpar_image (ri_causal_word R v) J L U A B"
    show "ri_nwss_obligations k (ri_causal_budget R 0) J L U A B" using impossible by simp
  next
    show "count_list w RICPar \<le> 0" by (fact le)
    show "ri_causal_word R w G H T X Y" by (fact rw)
  qed
qed


section \<open>Causal Budget Closure\<close>

(* Source theory: RI_Causal_Budget_Closure (v1.1.0). Original body follows. *)

text \<open>The remaining one-layer visible contract. Its endpoint family
is deliberately the unary closure of ONE parallel image, not the whole
causal family. No matching assumption on that endpoint family occurs.\<close>
definition ri_cpar_visible_contract :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family \<Rightarrow> bool" where
  "ri_cpar_visible_contract k R \<longleftrightarrow>
    (\<forall>G H T X Y. ri_cpar_image R G H T X Y \<longrightarrow>
      ri_nwss_nin_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y \<and>
      ri_nwss_vin_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y \<and>
      ri_nwss_out_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y \<and>
      ri_nwss_bout_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y)"

lemma ri_causal_budget_par_obligations:
  assumes nw: "ri_nwss k R" and lower: "ri_nwss k (ri_causal_budget R m)"
    and vis: "ri_cpar_visible_contract k (ri_causal_budget R m)"
    and le: "Suc m \<le> b" and pair_at: "ri_cpar_image (ri_causal_budget R m) G H T X Y"
  shows "ri_nwss_obligations k (ri_causal_budget R b) G H T X Y"
proof -
  let ?L = "ri_causal_budget R m"
  let ?S = "ri_unary_closure (ri_cpar_image ?L)"
  let ?B = "ri_causal_budget R b"
  have tau_at: "ri_nwss_tau_at k ?S G H T X Y"
    by (rule ri_cpar_nwss_tau_field_unary, fact lower, fact pair_at)
  have fields: "ri_nwss_nin_at k ?S G H T X Y \<and> ri_nwss_vin_at k ?S G H T X Y \<and>
    ri_nwss_out_at k ?S G H T X Y \<and> ri_nwss_bout_at k ?S G H T X Y"
    using vis pair_at unfolding ri_cpar_visible_contract_def by blast
  have incl: "\<And>J L U A B. ?S J L U A B \<Longrightarrow> ?B J L U A B"
  proof -
    fix J L U A B assume r: "?S J L U A B"
    show "?B J L U A B" by (rule ri_causal_budget_mono, fact le, rule ri_causal_budget_par_unary, fact r)
  qed
  have outer_rel: "?B G H T X Y"
    by (rule ri_causal_budget_mono, fact le, rule ri_causal_budget_par_image, fact pair_at)
  have adm: "ri_admin_closed ?B" by (rule ri_causal_budget_admin, rule ri_nwss_admin_closed, fact nw)
  show ?thesis
  proof (rule ri_nwss_obligationsI)
    show "ri_nwss_tau_at k ?B G H T X Y"
      by (rule ri_nwss_tau_mono[where R="?S"], erule incl, fact tau_at)
    show "ri_nwss_nin_at k ?B G H T X Y"
      by (rule ri_nwss_nin_mono[where R="?S"], erule incl, fact fields[THEN conjunct1])
    show "ri_nwss_vin_at k ?B G H T X Y"
      by (rule ri_nwss_vin_mono[where R="?S"], erule incl, fact fields[THEN conjunct2, THEN conjunct1])
    show "ri_nwss_out_at k ?B G H T X Y"
      by (rule ri_nwss_out_mono[where R="?S"], erule incl, fact fields[THEN conjunct2, THEN conjunct2, THEN conjunct1])
    show "ri_nwss_bout_at k ?B G H T X Y"
      by (rule ri_nwss_bout_mono[where R="?S"], erule incl, fact fields[THEN conjunct2, THEN conjunct2, THEN conjunct2])
    show "ri_nwss_pdis_at ?B G H T X Y" by (rule ri_admin_parts(3), fact adm, fact outer_rel)
    show "ri_nwss_vdis_at ?B G H T X Y" by (rule ri_admin_parts(4), fact adm, fact outer_rel)
    show "ri_nwss_mon_at ?B G H T X Y" by (rule ri_admin_parts(5), fact adm, fact outer_rel)
    show "ri_nwss_world_at ?B G H T X Y" by (rule ri_admin_parts(6), fact adm, fact outer_rel)
  qed
qed

lemma ri_cpar_word_budget_image:
  assumes r: "ri_cpar_image (ri_causal_word R w) G H T X Y"
  shows "ri_cpar_image (ri_causal_budget R (count_list w RICPar)) G H T X Y"
proof -
  from r obtain c F P Q where cf: "ri_config_rep G H T c F"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rw: "ri_causal_word R w G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)" and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  have rb: "ri_causal_budget R (count_list w RICPar) G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_causal_budgetI, rule order_refl, fact rw)
  show ?thesis unfolding x y by (rule ri_cpar_imageI, fact cf, fact cp, fact cq, fact rb)
qed

text \<open>Strong induction on the number of common-parallel constructors.
A provider replay may use its child NWSS arbitrarily often: that child
has a strictly smaller budget. Within the current budget, unary
matching uses only local obligations from a strict word tail.\<close>
theorem ri_causal_budget_nwss_if_visible:
  fixes R :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes nw: "ri_nwss k R"
    and vis: "\<And>S. ri_nwss k (S :: 'd ri_nwss_family) \<Longrightarrow> ri_cpar_visible_contract k S"
  shows "ri_nwss k (ri_causal_budget R b)"
proof (induction b rule: less_induct)
  case (less b)
  have adm: "ri_admin_closed (ri_causal_budget R b)" by (rule ri_causal_budget_admin, rule ri_nwss_admin_closed, fact nw)
  show ?case
  proof (rule ri_nwssI)
    fix G H T X Y assume rel: "ri_causal_budget R b G H T X Y"
    show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
      by (rule conjI, rule ri_admin_parts(1), fact adm, fact rel, rule ri_admin_parts(2), fact adm, fact rel)
  next
    fix G H T X Y assume rel: "ri_causal_budget R b G H T X Y"
    show "ri_causal_budget R b G H T Y X" by (rule ri_causal_budget_sym, fact rel)
  next
    fix G H T X Y assume rel: "ri_causal_budget R b G H T X Y"
    from rel obtain w where le: "count_list w RICPar \<le> b" and rw: "ri_causal_word R w G H T X Y"
      unfolding ri_causal_budget_def by (elim exE conjE)
    show "ri_nwss_obligations k (ri_causal_budget R b) G H T X Y"
    proof (rule ri_causal_budget_word_obligations[where w=w])
      show "ri_nwss k R" by (fact nw)
    next
      fix v J L U A B assume sl: "Suc (count_list v RICPar) \<le> b"
        and img: "ri_cpar_image (ri_causal_word R v) J L U A B"
      have lt: "count_list v RICPar < b" using sl by simp
      have lower: "ri_nwss k (ri_causal_budget R (count_list v RICPar))"
        by (rule less.IH, fact lt)
      have visible_at: "ri_cpar_visible_contract k (ri_causal_budget R (count_list v RICPar))" by (rule vis, fact lower)
      have image_at: "ri_cpar_image (ri_causal_budget R (count_list v RICPar)) J L U A B"
        by (rule ri_cpar_word_budget_image, fact img)
      show "ri_nwss_obligations k (ri_causal_budget R b) J L U A B"
        by (rule ri_causal_budget_par_obligations, fact nw, fact lower, fact visible_at, fact sl, fact image_at)
    next
      show "count_list w RICPar \<le> b" by (fact le)
      show "ri_causal_word R w G H T X Y" by (fact rw)
    qed
  qed
qed

text \<open>Conditional final theorem, with precisely the four remaining
visible one-parallel fields explicitly exposed as a premise. This is
not a completed proof of the premise or of unconditional Causal Closure.\<close>
theorem ri_causal_closure_if_visible:
  fixes R :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes nw: "ri_nwss k R"
    and vis: "\<And>S. ri_nwss k (S :: 'd ri_nwss_family) \<Longrightarrow> ri_cpar_visible_contract k S"
  shows "ri_nwss k (ri_causal R)"
proof -
  have adm: "ri_admin_closed R" by (rule ri_nwss_admin_closed, fact nw)
  have eq: "ri_causal R = ri_nwss_union (range (ri_causal_budget R))"
  proof (intro ext)
    fix G H T X Y
    show "ri_causal R G H T X Y = ri_nwss_union (range (ri_causal_budget R)) G H T X Y"
      unfolding ri_nwss_union_def using ri_causal_budget_exact[OF adm, where G=G and H=H and T=T and X=X and Y=Y] by blast
  qed
  have all_at: "ri_nwss k (ri_nwss_union (range (ri_causal_budget R)))"
  proof (rule ri_nwss_union_closed)
    fix S assume mem: "S \<in> range (ri_causal_budget R)"
    from mem obtain b where se: "S = ri_causal_budget R b" by blast
    show "ri_nwss k S" unfolding se by (rule ri_causal_budget_nwss_if_visible, fact nw, rule vis, assumption)
  qed
  show ?thesis unfolding eq by (fact all_at)
qed

corollary ri_causal_equiv_if_visible:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes vis: "\<And>S. ri_nwss k (S :: 'd ri_nwss_family) \<Longrightarrow> ri_cpar_visible_contract k S"
    and rel: "ri_causal (ri_nwss_equiv k) G H T X Y"
  shows "ri_nwss_equiv k G H T X Y"
  by (rule ri_nwss_equiv_greatest, rule ri_causal_closure_if_visible, rule ri_nwss_equiv_is_nwss, rule vis, assumption, fact rel)


section \<open>Causal Budget One Tau\<close>

(* Source theory: RI_Causal_Budget_One_Tau (v1.1.0). Original body follows. *)

lemma ri_causal_tau_field_apply:
  assumes child_obs: "ri_nwss_tau_at k R G H T X Y"
    and step_at: "ri_sem_tau k G H T X A"
  shows "\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B"
proof -
  have all_at: "\<forall>A. ri_sem_tau k G H T X A \<longrightarrow> (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B)"
    by (fact child_obs[unfolded ri_nwss_tau_at_def])
  have impl_at: "ri_sem_tau k G H T X A \<longrightarrow> (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B)"
    by (rule all_at[THEN spec])
  show ?thesis by (rule mp, fact impl_at, fact step_at)
qed

lemma ri_causal_prom_tau_only:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_tau_at k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_tau_at k R G (H(h := Some K)) T U V"
proof (unfold ri_nwss_tau_at_def, intro allI impI)
  fix A assume edge_at: "ri_sem_tau k G (H(h := Some K)) T U A"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have ac: "A \<in> ri_config_carrier G (H(h := Some K)) T" using ri_nb_class_carriers(2)[OF edge_at] by (simp only: ri_nb_target.simps)
  obtain A0 where pa: "ri_promotion G H T n h K A0 A" using ri_promotion_surjective[OF nf hf ac] by (elim exE)
  have pa_tgt: "ri_promotion G H (ri_nb_target (G(n := Some K)) H T RISNTau) n h K A0 A" by (simp only: ri_nb_target.simps pa)
  have lab_at: "ri_nb_ok (G(n := Some K)) H T RISNTau" by simp
  have iff_at: "ri_sem_tau k (G(n := Some K)) H T X A0 \<longleftrightarrow>
    ri_nb_class_step k G (H(h := Some K)) T U (ri_prom_nb n h RISNTau) A"
    by (rule ri_prom_nb_step_iff, fact px, fact pa_tgt, fact lab_at)
  have edge_old: "ri_sem_tau k (G(n := Some K)) H T X A0"
    by (rule iff_at[unfolded ri_prom_nb.simps, THEN iffD2], fact edge_at)
  obtain B0 where path_at: "ri_sem_tau_star k (G(n := Some K)) H T Y B0" and rel_end: "R (G(n := Some K)) H T A0 B0"
    using ri_causal_tau_field_apply[OF child_obs edge_old] by (elim exE conjE)
  have bc: "B0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
  obtain B where pb: "ri_promotion G H T n h K B0 B" using ri_promotion_total[OF nf hf bc] by (elim exE)
  have path_new: "ri_sem_tau_star k G (H(h := Some K)) T V B"
    by (rule ri_prom_tau_star_iff[THEN iffD1], fact py, fact pb, fact path_at)
  show "\<exists>B. ri_sem_tau_star k G (H(h := Some K)) T V B \<and> R G (H(h := Some K)) T A B"
    by (rule exI[where x=B], rule conjI, fact path_new, rule ri_causal_target_prom, fact closed, fact rel_end, fact pa, fact pb)
qed

lemma ri_causal_seal_tau_only:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_tau_at k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_tau_at k R G H T U V"
  unfolding ri_nwss_tau_at_def
proof (intro allI impI)
  fix M assume st: "ri_sem_tau k G H T U M"
  from ri_seal_tau_inversion[OF sx st] obtain A where
    child: "ri_sem_tau k G (H(h := Some K)) T X A"
    and sa: "ri_handle_seal G H T h K A M" by (elim exE conjE)
  from ri_causal_tau_field_apply[OF child_obs child] obtain B where
    run_at: "ri_sem_tau_star k G (H(h := Some K)) T Y B"
    and rel_new: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  from ri_seal_tau_star_forward[OF sy run_at] obtain N where
    run_new: "ri_sem_tau_star k G H T V N" and sb: "ri_handle_seal G H T h K B N" by (elim exE conjE)
  have pair_new: "R G H T M N" by (rule ri_causal_target_seal, fact closed, fact rel_new, fact sa, fact sb)
  show "\<exists>B. ri_sem_tau_star k G H T V B \<and> R G H T M B"
    by (rule exI[where x=N], rule conjI, fact run_new, fact pair_new)
qed

lemma ri_causal_budget_word_tau:
  assumes nw: "ri_nwss k R"
    and par_at: "\<And>w G H T X Y. Suc (count_list w RICPar) \<le> b \<Longrightarrow>
      ri_cpar_image (ri_causal_word R w) G H T X Y \<Longrightarrow>
      ri_nwss_tau_at k (ri_causal_budget R b) G H T X Y"
    and le: "count_list w RICPar \<le> b" and rel: "ri_causal_word R w G H T X Y"
  shows "ri_nwss_tau_at k (ri_causal_budget R b) G H T X Y"
proof -
  have closed: "ri_causal_unary_closed (ri_causal_budget R b)" by (rule ri_causal_budget_unary)
  from le rel show ?thesis
  proof (induction w arbitrary: G H T X Y)
    case Nil
    have base_at: "R G H T X Y" by (fact Nil.prems(2)[unfolded ri_causal_word.simps])
    have child_obs: "ri_nwss_tau_at k R G H T X Y" by (rule ri_nwss_obligations_parts(1), rule ri_nwss_parts(4), fact nw, fact base_at)
    show ?case by (rule ri_nwss_tau_mono[where R=R], erule ri_causal_budget_base, fact child_obs)
  next
    case (Cons a w)
    show ?case
    proof (cases a)
      case RICPar
      have lt: "Suc (count_list w RICPar) \<le> b" using Cons.prems(1) unfolding RICPar by simp
      have rw: "ri_cpar_image (ri_causal_word R w) G H T X Y"
        by (fact Cons.prems(2)[unfolded RICPar ri_causal_word.simps])
      show ?thesis by (rule par_at, fact lt, fact rw)
    next
      case RICSym
      have le0: "count_list w RICPar \<le> b" using Cons.prems(1) unfolding RICSym by simp
      have rw: "ri_causal_word R w G H T Y X"
        by (fact Cons.prems(2)[unfolded RICSym ri_causal_word.simps ri_admin_flip_def])
      have back_at: "ri_causal_word R w G H T X Y"
      proof (rule ri_causal_word_symmetric[where R=R and w=w and G=G and H=H and T=T and X=Y and Y=X])
        fix G0 H0 T0 X0 Y0
        assume pair0: "R G0 H0 T0 X0 Y0"
        show "R G0 H0 T0 Y0 X0"
          by (rule ri_nwss_parts(3)[OF nw pair0])
      next
        show "ri_causal_word R w G H T Y X" by (rule rw)
      qed
      show ?thesis by (rule Cons.IH, fact le0, fact back_at)
    next
      case RICProm
      have le0: "count_list w RICPar \<le> b" using Cons.prems(1) unfolding RICProm by simp
      have outer_rel: "ri_causal_budget R b G H T X Y" by (rule ri_causal_budgetI, fact Cons.prems(1), fact Cons.prems(2))
      from Cons.prems(2) have cases_at: "ri_causal_word R w G H T X Y \<or>
        (\<exists>J n h K A B. H = J(h := Some K) \<and> ri_causal_word R w (G(n := Some K)) J T A B \<and>
          ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y)"
        unfolding RICProm ri_causal_word.simps ri_nwss_prom_image_def .
      from cases_at show ?thesis
      proof (rule disjE)
        assume rw: "ri_causal_word R w G H T X Y"
        show ?thesis by (rule Cons.IH, fact le0, fact rw)
      next
        assume ex: "\<exists>J n h K A B. H = J(h := Some K) \<and> ri_causal_word R w (G(n := Some K)) J T A B \<and>
          ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y"
        from ex obtain J n h K A B where he: "H = J(h := Some K)"
          and rw: "ri_causal_word R w (G(n := Some K)) J T A B"
          and px: "ri_promotion G J T n h K A X" and py: "ri_promotion G J T n h K B Y" by (elim exE conjE)
        have obs_at: "ri_nwss_tau_at k (ri_causal_budget R b) (G(n := Some K)) J T A B"
          by (rule Cons.IH, fact le0, fact rw)
        show ?thesis unfolding he by (rule ri_causal_prom_tau_only, fact closed, fact obs_at, fact px, fact py)
      qed
    next
      case RICSeal
      have le0: "count_list w RICPar \<le> b" using Cons.prems(1) unfolding RICSeal by simp
      have outer_rel: "ri_causal_budget R b G H T X Y" by (rule ri_causal_budgetI, fact Cons.prems(1), fact Cons.prems(2))
      from Cons.prems(2) have cases_at: "ri_causal_word R w G H T X Y \<or>
        (\<exists>h K A B. ri_causal_word R w G (H(h := Some K)) T A B \<and>
          ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y)"
        unfolding RICSeal ri_causal_word.simps ri_nwss_seal_image_def .
      from cases_at show ?thesis
      proof (rule disjE)
        assume rw: "ri_causal_word R w G H T X Y"
        show ?thesis by (rule Cons.IH, fact le0, fact rw)
      next
        assume ex: "\<exists>h K A B. ri_causal_word R w G (H(h := Some K)) T A B \<and>
          ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y"
        from ex obtain h K A B where rw: "ri_causal_word R w G (H(h := Some K)) T A B"
          and sx: "ri_handle_seal G H T h K A X" and sy: "ri_handle_seal G H T h K B Y" by (elim exE conjE)
        have obs_at: "ri_nwss_tau_at k (ri_causal_budget R b) G (H(h := Some K)) T A B"
          by (rule Cons.IH, fact le0, fact rw)
        show ?thesis by (rule ri_causal_seal_tau_only, fact closed, fact obs_at, fact sx, fact sy)
      qed
    qed
  qed
qed

text \<open>Unconditional Tau on the entire budget-one family, including
arbitrarily many unary constructors before or after CPar. This theorem
uses no visible one-layer contract.\<close>
theorem ri_causal_budget_one_tau:
  assumes nw: "ri_nwss k R" and rel: "ri_causal_budget R 1 G H T X Y"
  shows "ri_nwss_tau_at k (ri_causal_budget R 1) G H T X Y"
proof -
  have zero_nw: "ri_nwss k (ri_causal_budget R 0)" by (rule ri_causal_budget_zero_nwss, fact nw)
  from rel obtain w where le: "count_list w RICPar \<le> 1" and rw: "ri_causal_word R w G H T X Y"
    unfolding ri_causal_budget_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_causal_budget_word_tau[where w=w])
    show "ri_nwss k R" by (fact nw)
  next
    fix v J L U A B assume sl: "Suc (count_list v RICPar) \<le> 1"
      and img: "ri_cpar_image (ri_causal_word R v) J L U A B"
    have count_eq: "count_list v RICPar = 0" using sl by simp
    have im: "ri_cpar_image (ri_causal_budget R 0) J L U A B"
      by (rule ri_cpar_word_budget_image[OF img, unfolded count_eq])
    have field_at: "ri_nwss_tau_at k (ri_unary_closure (ri_cpar_image (ri_causal_budget R 0))) J L U A B"
      by (rule ri_cpar_nwss_tau_field_unary, fact zero_nw, fact im)
    show "ri_nwss_tau_at k (ri_causal_budget R 1) J L U A B"
    proof (rule ri_nwss_tau_mono[where R="ri_unary_closure (ri_cpar_image (ri_causal_budget R 0))"])
      fix J' L' U' A' B' assume r: "ri_unary_closure (ri_cpar_image (ri_causal_budget R 0)) J' L' U' A' B'"
      have rb: "ri_causal_budget R (Suc 0) J' L' U' A' B'" by (rule ri_causal_budget_par_unary, fact r)
      show "ri_causal_budget R 1 J' L' U' A' B'" using rb by simp
    next
      show "ri_nwss_tau_at k (ri_unary_closure (ri_cpar_image (ri_causal_budget R 0))) J L U A B" by (fact field_at)
    qed
  next
    show "count_list w RICPar \<le> 1" by (fact le)
    show "ri_causal_word R w G H T X Y" by (fact rw)
  qed
qed

end
