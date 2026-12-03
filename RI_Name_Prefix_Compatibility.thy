theory RI_Name_Prefix_Compatibility
  imports RI_Name_Prefix_Mon
begin

text \<open>The candidate includes the greatest NWSS and exactly one
name-input layer. Actual input completions return to the greatest NWSS;
administrative steps preserve the layer. This is not an appeal to the
unproved root soundness or to prefix compatibility itself.\<close>
definition ri_nin_candidate :: "ri_discipline \<Rightarrow> 'd::fs ri_nwss_family" where
  "ri_nin_candidate k G H T X Y \<longleftrightarrow> ri_nwss_equiv k G H T X Y \<or> ri_nin_image k G H T X Y"

lemma ri_nin_candidate_base:
  "ri_nwss_equiv k G H T X Y \<Longrightarrow> ri_nin_candidate k G H T X Y"
  unfolding ri_nin_candidate_def by (rule disjI1)

lemma ri_nin_candidate_image:
  "ri_nin_image k G H T X Y \<Longrightarrow> ri_nin_candidate k G H T X Y"
  unfolding ri_nin_candidate_def by (rule disjI2)

lemma ri_nin_candidate_image_obligations:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_nin_image k G H T X Y"
  shows "ri_nwss_obligations k (ri_nin_candidate k) G H T X Y"
proof (rule ri_nwss_obligationsI)
  show "ri_nwss_tau_at k (ri_nin_candidate k) G H T X Y" by (rule ri_nin_image_other_actions(1), fact r)
next
  show "ri_nwss_nin_at k (ri_nin_candidate k) G H T X Y"
    by (rule ri_nwss_nin_mono[where R="ri_nwss_equiv k"], erule ri_nin_candidate_base, rule ri_nin_image_nin, fact r)
next
  show "ri_nwss_vin_at k (ri_nin_candidate k) G H T X Y" by (rule ri_nin_image_other_actions(2), fact r)
next
  show "ri_nwss_out_at k (ri_nin_candidate k) G H T X Y" by (rule ri_nin_image_other_actions(3), fact r)
next
  show "ri_nwss_bout_at k (ri_nin_candidate k) G H T X Y" by (rule ri_nin_image_other_actions(4), fact r)
next
  show "ri_nwss_pdis_at (ri_nin_candidate k) G H T X Y"
    unfolding ri_nwss_pdis_at_def
  proof (intro allI impI)
    fix J n K b A B
    assume ge: "G = J(n := Some K)" and dx: "ri_public_discharge J H T n K b X A" and dy: "ri_public_discharge J H T n K b Y B"
    show "ri_nin_candidate k J H T A B" by (rule ri_nin_candidate_image, rule ri_nin_image_pdis, fact r, fact ge, fact dx, fact dy)
  qed
next
  show "ri_nwss_vdis_at (ri_nin_candidate k) G H T X Y"
    unfolding ri_nwss_vdis_at_def
  proof (intro allI impI)
    fix U x D v A B
    assume te: "T = U(x := Some D)" and dx: "ri_value_discharge G H U x D v X A" and dy: "ri_value_discharge G H U x D v Y B"
    show "ri_nin_candidate k G H U A B" by (rule ri_nin_candidate_image, rule ri_nin_image_vdis, fact r, fact te, fact dx, fact dy)
  qed
next
  show "ri_nwss_mon_at (ri_nin_candidate k) G H T X Y"
    unfolding ri_nwss_mon_at_def
  proof (intro allI impI)
    fix J A B
    assume dx: "ri_public_extension G H T J X A" and dy: "ri_public_extension G H T J Y B"
    show "ri_nin_candidate k J H T A B" by (rule ri_nin_candidate_image, rule ri_nin_image_mon, fact r, fact dx, fact dy)
  qed
next
  show "ri_nwss_world_at (ri_nin_candidate k) G H T X Y"
    unfolding ri_nwss_world_at_def
  proof (intro allI impI)
    fix J L f g A B
    assume dx: "ri_world_action G H T J L f g X A" and dy: "ri_world_action G H T J L f g Y B"
    show "ri_nin_candidate k J L T A B" by (rule ri_nin_candidate_image, rule ri_nin_image_world, fact r, fact dx, fact dy)
  qed
qed

theorem ri_nin_candidate_nwss:
  "ri_nwss k (ri_nin_candidate k :: 'd::fs ri_nwss_family)"
proof (rule ri_nwssI[where R="ri_nin_candidate k :: 'd ri_nwss_family" and k=k])
  fix G H T X Y assume r: "ri_nin_candidate k G H T X Y"
  from r show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    unfolding ri_nin_candidate_def by (elim disjE) (blast intro: ri_nwss_equiv_parts(1) ri_nwss_equiv_parts(2) ri_nin_image_carriers)+
next
  fix G H T X Y assume r: "ri_nin_candidate k G H T X Y"
  from r show "ri_nin_candidate k G H T Y X"
    unfolding ri_nin_candidate_def by (elim disjE) (blast intro: ri_nwss_equiv_parts(3) ri_nin_image_sym)+
next
  fix G H T X Y assume r: "ri_nin_candidate k G H T X Y"
  have cases_at: "ri_nwss_equiv k G H T X Y \<or> ri_nin_image k G H T X Y" by (fact r[unfolded ri_nin_candidate_def])
  from cases_at show "ri_nwss_obligations k (ri_nin_candidate k) G H T X Y"
  proof (elim disjE)
    assume b: "ri_nwss_equiv k G H T X Y"
    show ?thesis by (rule ri_nwss_obligations_mono[where R="ri_nwss_equiv k"], erule ri_nin_candidate_base, rule ri_nwss_equiv_parts(4), fact b)
  next
    assume im: "ri_nin_image k G H T X Y"
    show ?thesis by (rule ri_nin_candidate_image_obligations, fact im)
  qed
qed

theorem ri_root_nwss_nin:
  fixes G :: "'d::fs ri_nctx"
  assumes ch: "G a = Some RINameKind" and nf: "n \<notin> dom G"
    and rel: "ri_root_nwss k (G(n := Some K)) T P Q"
  shows "ri_root_nwss k G T (RIPNIn a n K P) (RIPNIn a n K Q)"
proof -
  let ?c = ri_root_chart
  note wf = ri_root_nwss_typed[OF rel]
  note fin = ri_proc_wf_finite[OF wf(1)]
  have fg: "finite (dom G)" using fin[THEN conjunct1] unfolding ri_scope_dom_update by simp
  have world: "ri_world_wf G Map.empty T" unfolding ri_world_wf_def by (rule conjI, fact fg, rule conjI, simp, fact fin[THEN conjunct2])
  have cha: "ri_chart_env G Map.empty ?c a = Some RINameKind" unfolding ri_root_env by (fact ch)
  have fresh: "n \<notin> dom (ri_chart_env G Map.empty ?c)" unfolding ri_root_env by (fact nf)
  have rb: "ri_root_nwss k ((ri_chart_env G Map.empty ?c)(n := Some K)) T P Q" unfolding ri_root_env by (fact rel)
  have cp: "ri_config_rep G Map.empty T ?c (RIPNIn a n K P)" by (rule ri_nin_prefix_rep, fact world, rule ri_root_chart_ok, fact cha, fact fresh, rule ri_root_nwss_typed(1), fact rb)
  have cq: "ri_config_rep G Map.empty T ?c (RIPNIn a n K Q)" by (rule ri_nin_prefix_rep, fact world, rule ri_root_chart_ok, fact cha, fact fresh, rule ri_root_nwss_typed(2), fact rb)
  have im: "ri_nin_image k G Map.empty T (ri_config_class G Map.empty T ?c (RIPNIn a n K P)) (ri_config_class G Map.empty T ?c (RIPNIn a n K Q))"
    by (rule ri_nin_imageI, fact cp, fact cq, fact cha, fact fresh, fact rb)
  show ?thesis unfolding ri_root_nwss_def ri_root_class_def
    by (rule ri_nwss_equiv_greatest[where R="ri_nin_candidate k"], rule ri_nin_candidate_nwss, rule ri_nin_candidate_image, fact im)
qed

theorem ri_root_soundness_if_four_constructors:
  fixes G :: "'d::fs ri_nctx"
  assumes rep_at: "\<And>J V A B. ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow> ri_root_nwss k J V (RIPRep A) (RIPRep B)"
    and vin_at: "\<And>J V e x D A B. ri_input_dim (J :: 'd ri_nctx) e D \<Longrightarrow> x \<notin> dom V \<Longrightarrow>
      ri_root_nwss k J (V(x := Some D)) A B \<Longrightarrow> ri_root_nwss k J V (RIPVIn e x A) (RIPVIn e x B)"
    and ng_at: "\<And>J V c A B. ri_ncond_wf (J :: 'd ri_nctx) c \<Longrightarrow> ri_root_nwss k J V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPNGuard c A) (RIPNGuard c B)"
    and vg_at: "\<And>J V c A B. ri_vcond_wf V c \<Longrightarrow> ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPVGuard c A) (RIPVGuard c B)"
    and rel: "ri_root_nwss k G T P Q"
  shows "ri_ewbc k G T P Q"
  by (rule ri_root_soundness_if_constructors[where G=G and T=T and P=P and Q=Q and k=k],
      fact rep_at, rule ri_root_nwss_nin, assumption, assumption, assumption,
      fact vin_at, fact ng_at, fact vg_at, fact rel)


theorem ri_root_fa_if_four_constructors_and_pack:
  fixes G :: "'d::fs ri_nctx"
  assumes rep_at: "\<And>J V A B. ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow> ri_root_nwss k J V (RIPRep A) (RIPRep B)"
    and vin_at: "\<And>J V e x D A B. ri_input_dim (J :: 'd ri_nctx) e D \<Longrightarrow> x \<notin> dom V \<Longrightarrow>
      ri_root_nwss k J (V(x := Some D)) A B \<Longrightarrow> ri_root_nwss k J V (RIPVIn e x A) (RIPVIn e x B)"
    and ng_at: "\<And>J V c A B. ri_ncond_wf (J :: 'd ri_nctx) c \<Longrightarrow> ri_root_nwss k J V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPNGuard c A) (RIPNGuard c B)"
    and vg_at: "\<And>J V c A B. ri_vcond_wf V c \<Longrightarrow> ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPVGuard c A) (RIPVGuard c B)"
    and pack9: "ri_nwss k (ri_pack_candidate k :: 'd ri_nwss_family)"
  shows "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
proof (rule iffI)
  assume ew: "ri_ewbc k G T P Q"
  show "ri_root_nwss k G T P Q" by (rule ri_root_completeness_if_pack, fact pack9, fact ew)
next
  assume r: "ri_root_nwss k G T P Q"
  show "ri_ewbc k G T P Q"
    by (rule ri_root_soundness_if_four_constructors[where G=G and T=T and P=P and Q=Q and k=k],
        fact rep_at, fact vin_at, fact ng_at, fact vg_at, fact r)
qed

end
