theory RI_Causal_Budget_Closure
  imports RI_Causal_Budget_Induction
begin

text \<open>The remaining one-layer visible contract. Its endpoint family
is deliberately the unary closure of ONE parallel image, not the whole
causal family. No matching assumption on that endpoint family occurs.\<close>
definition ri_cpar_visible_contract :: "ri_discipline \<Rightarrow> 'd::fs ri_nwss_family \<Rightarrow> bool" where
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
  fixes R :: "'d::fs ri_nwss_family"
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
  fixes R :: "'d::fs ri_nwss_family"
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
  fixes G :: "'d::fs ri_nctx"
  assumes vis: "\<And>S. ri_nwss k (S :: 'd ri_nwss_family) \<Longrightarrow> ri_cpar_visible_contract k S"
    and rel: "ri_causal (ri_nwss_equiv k) G H T X Y"
  shows "ri_nwss_equiv k G H T X Y"
  by (rule ri_nwss_equiv_greatest, rule ri_causal_closure_if_visible, rule ri_nwss_equiv_is_nwss, rule vis, assumption, fact rel)

end
