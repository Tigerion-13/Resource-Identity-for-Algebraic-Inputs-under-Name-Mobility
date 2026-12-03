theory RI_Guard_Prefix_Compatibility
  imports RI_Guard_Prefix_Admin
begin

definition ri_guard_candidate :: "ri_discipline \<Rightarrow> 'd::fs ri_nwss_family" where
  "ri_guard_candidate k G H T X Y \<longleftrightarrow> ri_nwss_equiv k G H T X Y \<or> ri_guard_image k G H T X Y"

lemma ri_guard_candidate_base:
  "ri_nwss_equiv k G H T X Y \<Longrightarrow> ri_guard_candidate k G H T X Y"
  unfolding ri_guard_candidate_def by (rule disjI1)

lemma ri_guard_candidate_image:
  "ri_guard_image k G H T X Y \<Longrightarrow> ri_guard_candidate k G H T X Y"
  unfolding ri_guard_candidate_def by (rule disjI2)

lemma ri_guard_candidate_image_obligations:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_guard_image k G H T X Y"
  shows "ri_nwss_obligations k (ri_guard_candidate k) G H T X Y"
proof (rule ri_nwss_obligationsI)
  show "ri_nwss_tau_at k (ri_guard_candidate k) G H T X Y"
    by (rule ri_nwss_tau_mono[where R="ri_nwss_equiv k"], erule ri_guard_candidate_base, rule ri_guard_image_tau, fact r)
next
  show "ri_nwss_nin_at k (ri_guard_candidate k) G H T X Y" by (rule ri_guard_image_other_actions(1), fact r)
next
  show "ri_nwss_vin_at k (ri_guard_candidate k) G H T X Y" by (rule ri_guard_image_other_actions(2), fact r)
next
  show "ri_nwss_out_at k (ri_guard_candidate k) G H T X Y" by (rule ri_guard_image_other_actions(3), fact r)
next
  show "ri_nwss_bout_at k (ri_guard_candidate k) G H T X Y" by (rule ri_guard_image_other_actions(4), fact r)
next
  show "ri_nwss_pdis_at (ri_guard_candidate k) G H T X Y"
    unfolding ri_nwss_pdis_at_def
  proof (intro allI impI)
    fix J n K b A B
    assume ge: "G = J(n := Some K)" and dx: "ri_public_discharge J H T n K b X A" and dy: "ri_public_discharge J H T n K b Y B"
    show "ri_guard_candidate k J H T A B" by (rule ri_guard_candidate_image, rule ri_guard_image_pdis, fact r, fact ge, fact dx, fact dy)
  qed
next
  show "ri_nwss_vdis_at (ri_guard_candidate k) G H T X Y"
    unfolding ri_nwss_vdis_at_def
  proof (intro allI impI)
    fix U x D v A B
    assume te: "T = U(x := Some D)" and dx: "ri_value_discharge G H U x D v X A" and dy: "ri_value_discharge G H U x D v Y B"
    show "ri_guard_candidate k G H U A B" by (rule ri_guard_candidate_image, rule ri_guard_image_vdis, fact r, fact te, fact dx, fact dy)
  qed
next
  show "ri_nwss_mon_at (ri_guard_candidate k) G H T X Y"
    unfolding ri_nwss_mon_at_def
  proof (intro allI impI)
    fix J A B
    assume dx: "ri_public_extension G H T J X A" and dy: "ri_public_extension G H T J Y B"
    show "ri_guard_candidate k J H T A B" by (rule ri_guard_candidate_image, rule ri_guard_image_mon, fact r, fact dx, fact dy)
  qed
next
  show "ri_nwss_world_at (ri_guard_candidate k) G H T X Y"
    unfolding ri_nwss_world_at_def
  proof (intro allI impI)
    fix J L f g A B
    assume dx: "ri_world_action G H T J L f g X A" and dy: "ri_world_action G H T J L f g Y B"
    show "ri_guard_candidate k J L T A B" by (rule ri_guard_candidate_image, rule ri_guard_image_world, fact r, fact dx, fact dy)
  qed
qed

theorem ri_guard_candidate_nwss:
  "ri_nwss k (ri_guard_candidate k :: 'd::fs ri_nwss_family)"
proof (rule ri_nwssI[where R="ri_guard_candidate k :: 'd ri_nwss_family" and k=k])
  fix G H T X Y assume r: "ri_guard_candidate k G H T X Y"
  from r show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    unfolding ri_guard_candidate_def by (elim disjE) (blast intro: ri_nwss_equiv_parts(1) ri_nwss_equiv_parts(2) ri_guard_image_carriers)+
next
  fix G H T X Y assume r: "ri_guard_candidate k G H T X Y"
  from r show "ri_guard_candidate k G H T Y X"
    unfolding ri_guard_candidate_def by (elim disjE) (blast intro: ri_nwss_equiv_parts(3) ri_guard_image_sym)+
next
  fix G H T X Y assume r: "ri_guard_candidate k G H T X Y"
  have cases_at: "ri_nwss_equiv k G H T X Y \<or> ri_guard_image k G H T X Y" by (fact r[unfolded ri_guard_candidate_def])
  from cases_at show "ri_nwss_obligations k (ri_guard_candidate k) G H T X Y"
  proof (elim disjE)
    assume b: "ri_nwss_equiv k G H T X Y"
    show ?thesis by (rule ri_nwss_obligations_mono[where R="ri_nwss_equiv k"], erule ri_guard_candidate_base, rule ri_nwss_equiv_parts(4), fact b)
  next
    assume im: "ri_guard_image k G H T X Y"
    show ?thesis by (rule ri_guard_candidate_image_obligations, fact im)
  qed
qed

theorem ri_root_nwss_guard:
  fixes G :: "'d::fs ri_nctx"
  assumes g: "ri_guard_ok G T a" and rel: "ri_root_nwss k G T P Q"
  shows "ri_root_nwss k G T (ri_guard_wrap a P) (ri_guard_wrap a Q)"
proof -
  let ?c = ri_root_chart
  have cp: "ri_config_rep G Map.empty T ?c (ri_guard_wrap a P)"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_guard_wrap_wf, rule ri_root_nwss_typed(1), fact rel, fact g)
  have cq: "ri_config_rep G Map.empty T ?c (ri_guard_wrap a Q)"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_guard_wrap_wf, rule ri_root_nwss_typed(2), fact rel, fact g)
  have rb: "ri_root_nwss k (ri_chart_env G Map.empty ?c) T P Q" unfolding ri_root_env by (fact rel)
  have im: "ri_guard_image k G Map.empty T (ri_config_class G Map.empty T ?c (ri_guard_wrap a P)) (ri_config_class G Map.empty T ?c (ri_guard_wrap a Q))"
    by (rule ri_guard_imageI, fact cp, fact cq, fact rb)
  show ?thesis unfolding ri_root_nwss_def ri_root_class_def
    by (rule ri_nwss_equiv_greatest[where R="ri_guard_candidate k"], rule ri_guard_candidate_nwss, rule ri_guard_candidate_image, fact im)
qed

lemma ri_root_nwss_nguard:
  assumes "ri_ncond_wf G c" "ri_root_nwss k G T P Q"
  shows "ri_root_nwss k G T (RIPNGuard c P) (RIPNGuard c Q)"
  using ri_root_nwss_guard[where a="RIGName c" and P=P and Q=Q and k=k and G=G and T=T] assms by simp

lemma ri_root_nwss_vguard:
  assumes "ri_vcond_wf T c" "ri_root_nwss k G T P Q"
  shows "ri_root_nwss k G T (RIPVGuard c P) (RIPVGuard c Q)"
  using ri_root_nwss_guard[where a="RIGValue c" and P=P and Q=Q and k=k and G=G and T=T] assms by simp

end
