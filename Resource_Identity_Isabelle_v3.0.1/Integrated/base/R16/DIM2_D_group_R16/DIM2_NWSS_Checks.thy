theory DIM2_NWSS_Checks
  imports DIM2_Nominal_Checks RI_NWSS_Promotion_Closure
begin

text \<open>Specialization of the actual greatest NWSS to the singleton grade.
  These are checks of the existing definitions, not a new bisimulation.\<close>

lemmas dim2_b5a_replay = ri_nwss_obligationsI ri_nwss_obligations_mono
  ri_nwssI ri_nwss_parts ri_nwss_union_closed ri_nwss_equiv_is_nwss
  ri_nwss_equiv_greatest ri_nwss_equiv_iff ri_nwss_equiv_parts
  ri_nwss_tau_star_match ri_nwss_equiv_tau_star_match
  ri_lts_nin_full_exists ri_lts_nin_full_red
  ri_known_challenge_completion ri_fresh_challenge_completion
  ri_nwss_identity_is_nwss ri_nwss_equiv_refl
  ri_nwss_weak_barb_iff ri_nwss_equiv_weak_barb_iff
  ri_nwss_prom_image_seven_fields ri_nwss_prom_image_obligations
  ri_nwss_prom_image_is_nwss ri_nwss_equiv_promotion

lemma dim2_empty_nwss_greatest:
  fixes R :: "dim2_empty_grade ri_nwss_family"
  assumes nw: "ri_nwss k R" and rel: "R G H T X Y"
  shows "ri_nwss_equiv k G H T X Y"
  by (rule ri_nwss_equiv_greatest[OF nw rel])

lemma dim2_empty_nwss_refl:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes x: "X \<in> ri_config_carrier G H T"
  shows "ri_nwss_equiv k G H T X X"
  by (rule ri_nwss_equiv_refl[OF x])

lemma dim2_empty_nwss_tau_star:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes rel: "ri_nwss_equiv k G H T X Y"
    and path: "ri_sem_tau_star k G H T X A"
  shows "\<exists>B. ri_sem_tau_star k G H T Y B \<and> ri_nwss_equiv k G H T A B"
  by (rule ri_nwss_equiv_tau_star_match[OF rel path])

lemma dim2_empty_nwss_barb:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes rel: "ri_nwss_equiv k G H T X Y"
  shows "ri_sem_weak_barb k G H T X u \<longleftrightarrow> ri_sem_weak_barb k G H T Y u"
  by (rule ri_nwss_equiv_weak_barb_iff[OF rel])

lemma dim2_empty_nwss_promotion:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes rel: "ri_nwss_equiv k (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U"
    and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_equiv k G (H(h := Some K)) T U V"
  by (rule ri_nwss_equiv_promotion[OF rel px py])

lemma dim2_empty_nwss_fresh_challenge:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes step: "ri_nin_res_step k G H T X u K C"
    and recv: "ri_fresh_receive G H T K C Z"
    and ch: "ri_fresh_challenge G H T u d K X B"
  shows "ri_sem_tau k G H T B Z"
  by (rule ri_fresh_challenge_completion[OF step recv ch])

declare [[show_sorts = true]]
thm dim2_b5a_replay

ML \<open>
  val dim2_b5a_facts = @{thms dim2_b5a_replay dim2_empty_nwss_greatest
    dim2_empty_nwss_refl dim2_empty_nwss_tau_star dim2_empty_nwss_barb
    dim2_empty_nwss_promotion dim2_empty_nwss_fresh_challenge};
  val dim2_b5a_oracles = Thm_Deps.all_oracles dim2_b5a_facts;
  val _ = if null dim2_b5a_oracles then
    writeln ("DIM2 B5a selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_b5a_facts))
    else error "DIM2 B5a selected-fact oracle audit failed";
\<close>

end
