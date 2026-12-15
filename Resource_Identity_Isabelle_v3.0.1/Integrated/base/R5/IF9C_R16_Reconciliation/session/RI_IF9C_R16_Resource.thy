theory RI_IF9C_R16_Resource
  imports "DIM2_D_group.RI_Input_Full_Abstraction"
begin

section \<open>Quotient and incidence interface\<close>

text \<open>The finite role carrier and equivalence classes of the paper
  already occur in the core. These lemmas make the compatibility sandwich
  and the mobility-induced identification corollary explicit, without
  creating a second resource semantics.\<close>

lemma ri_if8_occurrence_class:
  assumes "p \<in> ri_roles e"
  shows "ri_mu Occurrence e p = {p}"
  by (rule ri_mu_occ[OF assms])

lemma ri_if8_sharing_class:
  "ri_mu Sharing e p = {q \<in> ri_roles e. ri_incidence e q = ri_incidence e p}"
  unfolding ri_mu_def role_class_def by simp

lemma ri_if8_compatible_sandwich:
  assumes "p \<in> ri_roles e" "refl_on (ri_roles e) E"
    "\<And>x y. (x,y) \<in> E \<Longrightarrow> ri_incidence e x = ri_incidence e y"
  shows "ri_mu Occurrence e p \<subseteq> {q \<in> ri_roles e. (p,q) \<in> E}"
    "{q \<in> ri_roles e. (p,q) \<in> E} \<subseteq> ri_mu Sharing e p"
proof -
  have pp: "(p,p) \<in> E" using assms(1,2) unfolding refl_on_def by blast
  show "ri_mu Occurrence e p \<subseteq> {q \<in> ri_roles e. (p,q) \<in> E}"
    using assms(1) pp by simp
  show "{q \<in> ri_roles e. (p,q) \<in> E} \<subseteq> ri_mu Sharing e p"
    unfolding ri_if8_sharing_class using assms(3) by auto
qed

lemma ri_if8_linear_mu:
  assumes linear: "inj_on (ri_incidence e) (ri_roles e)" and p: "p \<in> ri_roles e"
  shows "ri_mu Occurrence e p = ri_mu Sharing e p"
  unfolding ri_mu_occ[OF p] ri_if8_sharing_class
  using linear p unfolding inj_on_def by auto

lemma ri_if8_linear_presentations_equal:
  assumes linear: "inj_on (ri_incidence e) (ri_roles e)"
  shows "ri_resources Occurrence e = ri_resources Sharing e"
    "ri_res_expr Occurrence e = ri_res_expr Sharing e"
proof -
  have img: "ri_mu Occurrence e ` ri_roles e = ri_mu Sharing e ` ri_roles e"
    by (rule image_cong[OF refl], rule ri_if8_linear_mu[OF linear], assumption)
  show "ri_resources Occurrence e = ri_resources Sharing e"
    using img by (simp only: ri_mu_image)
  show "ri_res_expr Occurrence e = ri_res_expr Sharing e"
    unfolding ri_res_expr_def
  proof (rule ri_reindex_cong)
    fix p assume "p \<in> ri_expr_vars (ri_occ_expr e)"
    then have "p \<in> ri_roles e" by (simp only: ri_occ_vars)
    then show "ri_mu Occurrence e p = ri_mu Sharing e p" by (rule ri_if8_linear_mu[OF linear])
  qed
qed

theorem ri_if8_occurrence_sharing_iso_iff:
  "ri_input_iso Occurrence e Sharing e \<longleftrightarrow> inj_on (ri_incidence e) (ri_roles e)"
proof
  assume iso: "ri_input_iso Occurrence e Sharing e"
  obtain h where bij: "bij_betw h (ri_resources Occurrence e) (ri_resources Sharing e)"
    using iso unfolding ri_pres_iso_def by blast
  have c1: "card (ri_roles e) = card (ri_resources Occurrence e)"
    by (rule bij_betw_same_card, rule ri_occ_bij)
  have c2: "card (ri_resources Occurrence e) = card (ri_resources Sharing e)"
    by (rule bij_betw_same_card[OF bij])
  have c3: "card (ri_resources Sharing e) = card (ri_input_names e)"
    by (rule bij_betw_same_card, rule ri_sharing_bij)
  have c12: "card (ri_roles e) = card (ri_resources Sharing e)" by (rule trans[OF c1 c2])
  have card: "card (ri_input_names e) = card (ri_roles e)" by (rule sym[OF trans[OF c12 c3]])
  show "inj_on (ri_incidence e) (ri_roles e)"
    by (rule eq_card_imp_inj_on, rule ri_roles_finite, fact card[unfolded ri_input_names_def])
next
  assume lin: "inj_on (ri_incidence e) (ri_roles e)"
  show "ri_input_iso Occurrence e Sharing e"
    unfolding ri_if8_linear_presentations_equal[OF lin] by (rule ri_pres_iso_refl)
qed

text \<open>Paper Corollary 1. Typing of g is required for an admissible
  process-calculus replacement, but the carrier-level statement is stronger:
  it holds for arbitrary total extensions of g off its declared domain.\<close>

theorem ri_if8_mobility_induced_resource_identification:
  assumes lin: "inj_on (ri_incidence e) (ri_roles e)"
  shows "ri_input_iso Occurrence (ri_rename g e) Sharing (ri_rename g e)
    \<longleftrightarrow> inj_on g (ri_input_names e)"
  unfolding ri_if8_occurrence_sharing_iso_iff
proof
  assume moved: "inj_on (ri_incidence (ri_rename g e)) (ri_roles (ri_rename g e))"
  show "inj_on g (ri_input_names e)"
  proof (rule inj_onI)
    fix a b
    assume a: "a \<in> ri_input_names e" and b: "b \<in> ri_input_names e" and eq: "g a = g b"
    obtain p where p: "p \<in> ri_roles e" and pa: "a = ri_incidence e p"
      using a unfolding ri_input_names_def by blast
    obtain q where q: "q \<in> ri_roles e" and qb: "b = ri_incidence e q"
      using b unfolding ri_input_names_def by blast
    have pe: "ri_incidence (ri_rename g e) p = ri_incidence (ri_rename g e) q"
      unfolding ri_incidence_mobility[OF p] ri_incidence_mobility[OF q]
      using eq unfolding pa qb .
    have pq: "p = q" using moved p q pe unfolding ri_roles_mobility inj_on_def by blast
    show "a = b" unfolding pa qb pq by (rule refl)
  qed
next
  assume inj: "inj_on g (ri_input_names e)"
  show "inj_on (ri_incidence (ri_rename g e)) (ri_roles (ri_rename g e))"
    unfolding ri_roles_mobility
  proof (rule inj_onI)
    fix p q
    assume p: "p \<in> ri_roles e" and q: "q \<in> ri_roles e"
      and eq: "ri_incidence (ri_rename g e) p = ri_incidence (ri_rename g e) q"
    have a: "ri_incidence e p \<in> ri_input_names e" unfolding ri_input_names_def by (rule imageI[OF p])
    have b: "ri_incidence e q \<in> ri_input_names e" unfolding ri_input_names_def by (rule imageI[OF q])
    have ge: "g (ri_incidence e p) = g (ri_incidence e q)"
      using eq unfolding ri_incidence_mobility[OF p] ri_incidence_mobility[OF q] .
    have ie: "ri_incidence e p = ri_incidence e q" by (rule inj_onD[OF inj ge a b])
    show "p = q" by (rule inj_onD[OF lin ie p q])
  qed
qed

thm_oracles ri_if8_mobility_induced_resource_identification

end
