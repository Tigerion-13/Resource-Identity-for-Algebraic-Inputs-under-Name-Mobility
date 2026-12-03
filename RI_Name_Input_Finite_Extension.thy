theory RI_Name_Input_Finite_Extension
  imports RI_Name_Input_Completion
begin

text \<open>A finite raw derivation has a finite avoidance set. This does
not assume that a prescribed new public name is absent from all internal
restriction representatives. We will pick an auxiliary fresh name and
then transport the entire closed reduction to the prescribed name.\<close>
lemma ri_nin_extend_formation:
  assumes form_at: "ri_lts_ok G T P (RIANIn a n K) Q"
    and df: "d \<notin> dom G" and dn: "d \<noteq> n"
  shows "ri_lts_ok (G(d := Some L)) T P (RIANIn a n K) Q"
proof -
  let ?J = "G(d := Some L)"
  have src_at: "ri_proc_wf G T P" by (rule ri_lts_ok_source, fact form_at)
  have dst_at: "ri_proc_wf (G(n := Some K)) T Q"
    using ri_lts_ok_target[OF form_at] by (simp only: ri_action_nctx.simps ri_action_vctx.simps)
  note fin_at = ri_proc_wf_finite[OF src_at]
  have ext_at: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact df)
  have src_big: "ri_proc_wf ?J T P" by (rule ri_proc_wf_weaken, fact src_at, rule ri_ctx_update_finite,
      fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact ext_at, simp add: ri_ctx_extends_def)
  have dst_big: "ri_proc_wf (?J(n := Some K)) T Q" by (rule ri_proc_wf_weaken, fact dst_at,
      rule ri_ctx_update_finite, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2],
      rule ri_ctx_extends_update_same, fact ext_at, simp add: ri_ctx_extends_def)
  note label_at = ri_lts_ok_label[OF form_at, unfolded ri_action_wf.simps]
  have chan_big: "?J a = Some RINameKind" by (rule ri_ctx_extends_at, fact ext_at, fact label_at[THEN conjunct1])
  have nf_big: "n \<notin> dom ?J" using label_at[THEN conjunct2] dn unfolding ri_scope_dom_update by auto
  show ?thesis unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps ri_action_wf.simps
    by (rule conjI, fact src_big, rule conjI, rule conjI, fact chan_big, fact nf_big, fact dst_big)
qed

definition ri_nin_finite_extension :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_name \<Rightarrow> ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_nin_finite_extension k G T P a n K Q \<longleftrightarrow>
    (\<exists>F. finite F \<and> insert n (dom G) \<subseteq> F \<and>
      (\<forall>d L. d \<notin> F \<longrightarrow> ri_lts k (G(d := Some L)) T P (RIANIn a n K) Q))"

lemma ri_nin_finite_extension_prefix:
  assumes chan_at: "G a = Some RINameKind" and nf: "n \<notin> dom G"
    and form_at: "ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P"
  shows "ri_nin_finite_extension k G T (RIPNIn a n K P) a n K P"
proof -
  have fg: "finite (dom G)" by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_lts_ok_source, fact form_at)
  show ?thesis unfolding ri_nin_finite_extension_def
  proof (rule exI[where x="insert n (dom G)"], intro conjI allI impI)
    show "finite (insert n (dom G))" using fg by simp
    show "insert n (dom G) \<subseteq> insert n (dom G)" by (rule subset_refl)
    fix d L assume outside_at: "d \<notin> insert n (dom G)"
    have df: "d \<notin> dom G" and dn: "d \<noteq> n" using outside_at by auto+
    have chan_big: "(G(d := Some L)) a = Some RINameKind" by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, fact df, fact chan_at)
    have nf_big: "n \<notin> dom (G(d := Some L))" using nf dn unfolding ri_scope_dom_update by auto
    show "ri_lts k (G(d := Some L)) T (RIPNIn a n K P) (RIANIn a n K) P"
      by (rule ri_lts.LNIn, fact chan_big, fact nf_big, rule ri_nin_extend_formation, fact form_at, fact df, fact dn)
  qed
qed

lemma ri_nin_finite_extension_par:
  assumes ext_at: "ri_nin_finite_extension k G T P a n K A" and q_at: "ri_proc_wf G T Q"
    and bn_at: "ri_action_bn (RIANIn a n K) \<inter> ri_proc_names Q = {}"
    and bv_at: "ri_action_bv (RIANIn a n K) \<inter> ri_proc_vars Q = {}"
    and form_at: "ri_lts_ok G T (RIPPar P Q) (RIANIn a n K) (RIPPar A Q)"
  shows "ri_nin_finite_extension k G T (RIPPar P Q) a n K (RIPPar A Q)"
proof -
  from ext_at obtain F where fin_at: "finite F" and sub_at: "insert n (dom G) \<subseteq> F"
    and all_at: "\<forall>d L. d \<notin> F \<longrightarrow> ri_lts k (G(d := Some L)) T P (RIANIn a n K) A"
    unfolding ri_nin_finite_extension_def by (elim exE conjE)
  show ?thesis unfolding ri_nin_finite_extension_def
  proof (rule exI[where x=F], rule conjI, fact fin_at, rule conjI, fact sub_at, intro allI impI)
    fix d L assume outside_at: "d \<notin> F"
    have df: "d \<notin> dom G" and dn: "d \<noteq> n" using sub_at outside_at by auto+
    note fin_q = ri_proc_wf_finite[OF q_at]
    have q_big: "ri_proc_wf (G(d := Some L)) T Q" by (rule ri_proc_wf_weaken, fact q_at,
        rule ri_ctx_update_finite, fact fin_q[THEN conjunct1], fact fin_q[THEN conjunct2], rule ri_ctx_fresh_extend, fact df, simp add: ri_ctx_extends_def)
    have st_at: "ri_lts k (G(d := Some L)) T P (RIANIn a n K) A" using all_at outside_at by blast
    show "ri_lts k (G(d := Some L)) T (RIPPar P Q) (RIANIn a n K) (RIPPar A Q)"
      by (rule ri_lts.LPar, fact st_at, fact q_big, fact bn_at, fact bv_at, rule ri_nin_extend_formation, fact form_at, fact df, fact dn)
  qed
qed

lemma ri_nin_finite_extension_res:
  assumes ext_at: "ri_nin_finite_extension k (G(r := Some M)) T P a n K A"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and rf: "r \<notin> dom G"
    and names_at: "r \<notin> ri_action_names (RIANIn a n K)"
    and form_at: "ri_lts_ok G T (RIPNew r M P) (RIANIn a n K) (RIPNew r M A)"
  shows "ri_nin_finite_extension k G T (RIPNew r M P) a n K (RIPNew r M A)"
proof -
  from ext_at obtain F where fin_at: "finite F" and sub_at: "insert n (dom (G(r := Some M))) \<subseteq> F"
    and all_at: "\<forall>d L. d \<notin> F \<longrightarrow> ri_lts k ((G(r := Some M))(d := Some L)) T P (RIANIn a n K) A"
    unfolding ri_nin_finite_extension_def by (elim exE conjE)
  have sub_small: "insert n (dom G) \<subseteq> F" using sub_at unfolding ri_scope_dom_update by blast
  show ?thesis unfolding ri_nin_finite_extension_def
  proof (rule exI[where x=F], rule conjI, fact fin_at, rule conjI, fact sub_small, intro allI impI)
    fix d L assume outside_at: "d \<notin> F"
    have df: "d \<notin> dom G" and dn: "d \<noteq> n" and rd: "r \<noteq> d"
      using sub_at outside_at unfolding ri_scope_dom_update by auto+
    have rf_big: "r \<notin> dom (G(d := Some L))" using rf rd unfolding ri_scope_dom_update by simp
    have env_eq: "(G(r := Some M))(d := Some L) = (G(d := Some L))(r := Some M)" by (rule ri_sc_update_comm, fact rd)
    have st_at: "ri_lts k ((G(r := Some M))(d := Some L)) T P (RIANIn a n K) A" using all_at outside_at by blast
    show "ri_lts k (G(d := Some L)) T (RIPNew r M P) (RIANIn a n K) (RIPNew r M A)"
      by (rule ri_lts.LRes, rule ri_ctx_update_finite, fact fg, fact ft, fact rf_big, fact st_at[unfolded env_eq],
          fact names_at, rule ri_nin_extend_formation, fact form_at, fact df, fact dn)
  qed
qed

lemma ri_nin_finite_extension_cong:
  assumes ext_at: "ri_nin_finite_extension k G T P0 a n K Q0"
    and pre_at: "ri_sc G T P P0" and post_at: "ri_sc (G(n := Some K)) T Q0 Q"
    and form_at: "ri_lts_ok G T P (RIANIn a n K) Q"
  shows "ri_nin_finite_extension k G T P a n K Q"
proof -
  from ext_at obtain F where fin_at: "finite F" and sub_at: "insert n (dom G) \<subseteq> F"
    and all_at: "\<forall>d L. d \<notin> F \<longrightarrow> ri_lts k (G(d := Some L)) T P0 (RIANIn a n K) Q0"
    unfolding ri_nin_finite_extension_def by (elim exE conjE)
  note fin_sc = ri_sc_finite[OF pre_at]
  show ?thesis unfolding ri_nin_finite_extension_def
  proof (rule exI[where x=F], rule conjI, fact fin_at, rule conjI, fact sub_at, intro allI impI)
    fix d L assume outside_at: "d \<notin> F"
    have df: "d \<notin> dom G" and dn: "d \<noteq> n" using sub_at outside_at by auto+
    have ext_big: "ri_ctx_extends G (G(d := Some L))" by (rule ri_ctx_fresh_extend, fact df)
    have pre_big: "ri_sc (G(d := Some L)) T P P0" by (rule ri_sc_weaken, fact pre_at,
        rule ri_ctx_update_finite, fact fin_sc[THEN conjunct1], fact fin_sc[THEN conjunct2], fact ext_big, simp add: ri_ctx_extends_def)
    have post_big: "ri_sc ((G(d := Some L))(n := Some K)) T Q0 Q" by (rule ri_sc_weaken, fact post_at,
        rule ri_ctx_update_finite, rule ri_ctx_update_finite, fact fin_sc[THEN conjunct1], fact fin_sc[THEN conjunct2],
        rule ri_ctx_extends_update_same, fact ext_big, simp add: ri_ctx_extends_def)
    have st_at: "ri_lts k (G(d := Some L)) T P0 (RIANIn a n K) Q0" using all_at outside_at by blast
    have post_form: "ri_sc (ri_action_nctx (G(d := Some L)) (RIANIn a n K)) (ri_action_vctx (G(d := Some L)) T (RIANIn a n K)) Q0 Q"
      unfolding ri_action_nctx.simps ri_action_vctx.simps by (fact post_big)
    show "ri_lts k (G(d := Some L)) T P (RIANIn a n K) Q"
      by (rule ri_lts.LCong, fact pre_big, fact st_at, fact post_form,
          rule ri_nin_extend_formation, fact form_at, fact df, fact dn)
  qed
qed

lemma ri_lts_nin_finite_extension_aux:
  assumes st_at: "ri_lts k G T P l Q" and eq_at: "l = RIANIn a n K"
  shows "ri_nin_finite_extension k G T P a n K Q"
  using st_at eq_at
proof (induction arbitrary: a n K rule: ri_lts.induct)
  case (LNIn G0 a0 n0 T0 K0 P0 k0)
  have prefix_at: "ri_nin_finite_extension k0 G0 T0 (RIPNIn a0 n0 K0 P0) a0 n0 K0 P0"
    by (rule ri_nin_finite_extension_prefix, fact LNIn.hyps(1), fact LNIn.hyps(2), fact LNIn.hyps(3))
  note eqs_at = LNIn.prems[unfolded ri_action.inject]
  show ?case using prefix_at eqs_at by simp
next
  case LVIn then show ?case by simp
next
  case LVOut then show ?case by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  show ?case by (rule ri_nin_finite_extension_par, rule LPar.IH, fact LPar.prems, fact LPar.hyps(2),
      fact LPar.hyps(3)[unfolded LPar.prems], fact LPar.hyps(4)[unfolded LPar.prems], fact LPar.hyps(5)[unfolded LPar.prems])
next
  case LRes
  show ?case by (rule ri_nin_finite_extension_res, rule LRes.IH, fact LRes.prems, fact LRes.hyps(1), fact LRes.hyps(2), fact LRes.hyps(3),
      fact LRes.hyps(5)[unfolded LRes.prems], fact LRes.hyps(6)[unfolded LRes.prems])
next
  case LOpen then show ?case by simp
next
  case LCong
  show ?case by (rule ri_nin_finite_extension_cong, rule LCong.IH, fact LCong.prems, fact LCong.hyps(1),
      fact LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps], fact LCong.hyps(4)[unfolded LCong.prems])
next
  case LTau then show ?case by simp
next
  case LVFill then show ?case by simp
qed

lemma ri_lts_nin_auxiliary_name:
  assumes st_at: "ri_lts k G T P (RIANIn a n K) Q" and fin_at: "finite S"
  shows "\<exists>e. e \<notin> S \<and> e \<notin> dom G \<and> e \<noteq> n \<and> ri_lts k (G(e := Some K)) T P (RIANIn a n K) Q"
proof -
  have ext_at: "ri_nin_finite_extension k G T P a n K Q" by (rule ri_lts_nin_finite_extension_aux, fact st_at, rule refl)
  from ext_at obtain F where finite_at: "finite F" and sub_at: "insert n (dom G) \<subseteq> F"
    and all_at: "\<forall>d L. d \<notin> F \<longrightarrow> ri_lts k (G(d := Some L)) T P (RIANIn a n K) Q"
    unfolding ri_nin_finite_extension_def by (elim exE conjE)
  have fin_atoms: "finite (atom ` (S \<union> F))" using fin_at finite_at by simp
  obtain e :: ri_name where atom_at: "atom e \<notin> atom ` (S \<union> F)" by (rule obtain_at_base[OF fin_atoms])
  have outside_at: "e \<notin> S \<union> F" using atom_at by auto
  have ef: "e \<notin> F" and es: "e \<notin> S" using outside_at by auto+
  have eg: "e \<notin> dom G" and en: "e \<noteq> n" using sub_at ef by auto+
  have raw_at: "ri_lts k (G(e := Some K)) T P (RIANIn a n K) Q" using all_at ef by blast
  show ?thesis by (rule exI[where x=e], rule conjI, fact es, rule conjI, fact eg, rule conjI, fact en, fact raw_at)
qed

end
