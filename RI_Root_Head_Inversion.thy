theory RI_Root_Head_Inversion
  imports RI_Root_Actual_Discharge
begin

text \<open>Tag support of the actual active positions. This is an
  observation on certificates, not a replacement transition system.
  In particular replication is opaque until Spawn.\<close>
definition ri_active_tags where
  "ri_active_tags P = {t. ri_prefix_positions t P \<noteq> {}}"

lemma ri_active_tags_par [simp]:
  "ri_active_tags (RIPPar P Q) = ri_active_tags P \<union> ri_active_tags Q"
  unfolding ri_active_tags_def ri_prefix_positions_par ri_path_prefix_def by auto

lemma ri_active_tags_new [simp]:
  "ri_active_tags (RIPNew n K P) = ri_active_tags P"
  unfolding ri_active_tags_def ri_prefix_positions_new ri_path_prefix_def by auto

lemma ri_active_tags_heads [simp]:
  "ri_active_tags (RIPZero :: 'd::fs ri_proc) = {}"
  "ri_active_tags (RIPNOut a b :: 'd ri_proc) = {RITagNOut}"
  "ri_active_tags (RIPVOut a v :: 'd ri_proc) = {RITagVOut}"
  "ri_active_tags (RIPNIn a n K P :: 'd ri_proc) = {RITagNIn}"
  "ri_active_tags (RIPVIn e x P :: 'd ri_proc) = {RITagVIn}"
  "ri_active_tags (RIPNGuard c P :: 'd ri_proc) = {RITagNGuard}"
  "ri_active_tags (RIPVGuard d P :: 'd ri_proc) = {RITagVGuard}"
  "ri_active_tags (RIPRep P :: 'd ri_proc) = {RITagRep}"
  unfolding ri_active_tags_def
  by (auto simp: ri_prefix_positions_zero ri_prefix_positions_nout ri_prefix_positions_vout
      ri_prefix_positions_nin ri_prefix_positions_vin ri_prefix_positions_nguard
      ri_prefix_positions_vguard ri_prefix_positions_rep split: if_splits)

lemma ri_route_nonempty_iff:
  assumes bij: "ri_route_bij A B M"
  shows "A \<noteq> {} \<longleftrightarrow> B \<noteq> {}"
  using ri_route_bij_parts(1,2)[OF bij] by auto

lemma ri_active_tags_sc:
  assumes sc: "ri_sc G T P Q"
  shows "ri_active_tags P = ri_active_tags Q"
proof -
  from ri_sc_route_exists[OF sc] obtain c M where rr: "ri_sc_route G T P Q c M" by (elim exE)
  show ?thesis
  proof (rule set_eqI)
    fix t
    have bij: "ri_route_bij (ri_prefix_positions t P) (ri_prefix_positions t Q) (ri_prefix_route t c)"
      by (rule ri_sc_prefix_route_bij, fact rr)
    show "(t \<in> ri_active_tags P) = (t \<in> ri_active_tags Q)"
      unfolding ri_active_tags_def mem_Collect_eq by (rule ri_route_nonempty_iff, fact bij)
  qed
qed

lemma ri_provider_tags_nonempty:
  assumes ne: "rs \<noteq> []"
  shows "RITagVOut \<in> ri_active_tags (ri_provider_list e u rs :: 'd::fs ri_proc)"
  using ne by (cases rs) simp_all

text \<open>Every real reduction requires a head that cannot occur in an
  isolated input. This covers all SC intermediates and all finite active
  contexts. In the VSync case the resource class list is nonempty.\<close>
lemma ri_prim_required_tag:
  fixes G :: "'d::fs ri_nctx"
  assumes prim: "ri_prim k G T P Q"
  shows "ri_active_tags P \<inter> {RITagRep,RITagNGuard,RITagVGuard,RITagNOut,RITagVOut} \<noteq> {}"
  using prim
proof (induction rule: ri_prim.induct)
  case NCom show ?case by simp
next
  case Spawn show ?case by simp
next
  case NGTrue show ?case by simp
next
  case NGFalse show ?case by simp
next
  case VGTrue show ?case by simp
next
  case VGFalse show ?case by simp
next
  case (VSync k e rs G T u D x P Q)
  have sets: "set rs = ri_resources k e" using VSync.hyps(1) unfolding ri_provider_enum_def by blast
  have ne: "rs \<noteq> []" using sets ri_resources_nonempty[of k e] by auto
  have hit: "RITagVOut \<in> ri_active_tags (ri_provider_list e u rs :: 'd ri_proc)"
    by (rule ri_provider_tags_nonempty, fact ne)
  show ?case using hit by auto
qed

lemma ri_red_required_tag:
  assumes step_at: "ri_red k G T P Q"
  shows "ri_active_tags P \<inter> {RITagRep,RITagNGuard,RITagVGuard,RITagNOut,RITagVOut} \<noteq> {}"
  using step_at
proof (induction rule: ri_red.induct)
  case Prim show ?case by (rule ri_prim_required_tag, fact Prim.hyps)
next
  case ActLeft show ?case using ActLeft.IH by auto
next
  case ActRight show ?case using ActRight.IH by auto
next
  case ActNew show ?case using ActNew.IH by simp
next
  case RedCong
  show ?case using RedCong.IH ri_active_tags_sc[OF RedCong.hyps(1)] by metis
qed

lemma ri_isolated_nin_no_red:
  "\<not> ri_red k G T (RIPNIn a n K P) Q"
  by (rule notI, drule ri_red_required_tag, simp)
lemma ri_isolated_vin_no_red:
  "\<not> ri_red k G T (RIPVIn e x P) Q"
  by (rule notI, drule ri_red_required_tag, simp)

fun ri_visible_required_tags :: "'d ri_action \<Rightarrow> ri_prefix_tag set" where
  "ri_visible_required_tags RITau = {}"
| "ri_visible_required_tags (RIANIn a n K) = {RITagNIn}"
| "ri_visible_required_tags (RIADemand d) = {RITagVIn}"
| "ri_visible_required_tags (RIANOut a b) = {RITagNOut}"
| "ri_visible_required_tags (RIAVOut a v) = {RITagVOut}"
| "ri_visible_required_tags (RIABOut a b K) = {RITagNOut}"

lemma ri_lts_required_tags:
  assumes edge: "ri_lts k G T P l Q"
  shows "ri_visible_required_tags l \<subseteq> ri_active_tags P"
  using edge
proof (induction rule: ri_lts.induct)
  case LNIn show ?case by simp
next
  case LVIn show ?case by simp
next
  case LVOut show ?case by simp
next
  case LNOut show ?case by simp
next
  case LPar show ?case using LPar.IH by auto
next
  case LRes show ?case using LRes.IH by simp
next
  case LOpen show ?case using LOpen.IH by simp
next
  case LCong
  note eq = ri_active_tags_sc[OF LCong.hyps(1)]
  show ?case unfolding eq by (fact LCong.IH)
next
  case LTau show ?case by simp
next
  case LVFill show ?case using LVFill.IH by auto
qed

text \<open>Inversion of the action sort, not yet inversion of the binder
  or the derivative. The latter must retain the actual SC route.\<close>
lemma ri_isolated_nin_action:
  assumes edge: "ri_lts k G T (RIPNIn a n K P) l Q"
  shows "\<exists>b m L. l = RIANIn b m L"
proof -
  have req: "ri_visible_required_tags l \<subseteq> {RITagNIn}"
    using ri_lts_required_tags[OF edge] by simp
  have not_tau: "l \<noteq> RITau"
  proof (rule notI)
    assume eq: "l = RITau"
    have red: "ri_red k G T (RIPNIn a n K P) Q" by (rule ri_lts_tau_reflection_aux[OF edge, THEN mp], fact eq)
    show False by (rule notE[OF ri_isolated_nin_no_red red])
  qed
  show ?thesis using req not_tau by (cases l) auto
qed

lemma ri_isolated_vin_action:
  assumes edge: "ri_lts k G T (RIPVIn e x P) l Q"
  shows "\<exists>d. l = RIADemand d"
proof -
  have req: "ri_visible_required_tags l \<subseteq> {RITagVIn}"
    using ri_lts_required_tags[OF edge] by simp
  have not_tau: "l \<noteq> RITau"
  proof (rule notI)
    assume eq: "l = RITau"
    have red: "ri_red k G T (RIPVIn e x P) Q" by (rule ri_lts_tau_reflection_aux[OF edge, THEN mp], fact eq)
    show False by (rule notE[OF ri_isolated_vin_no_red red])
  qed
  show ?thesis using req not_tau by (cases l) auto
qed

lemma ri_isolated_ng_action:
  assumes edge: "ri_lts k G T (RIPNGuard c P) l Q"
  shows "l = RITau"
  using ri_lts_required_tags[OF edge] by (cases l) auto
lemma ri_isolated_vg_action:
  assumes edge: "ri_lts k G T (RIPVGuard c P) l Q"
  shows "l = RITau"
  using ri_lts_required_tags[OF edge] by (cases l) auto
lemma ri_isolated_rep_action:
  assumes edge: "ri_lts k G T (RIPRep P) l Q"
  shows "l = RITau"
  using ri_lts_required_tags[OF edge] by (cases l) auto

end
