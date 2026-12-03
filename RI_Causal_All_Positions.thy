theory RI_Causal_All_Positions
imports RI_Causal_Indexed_Residual
begin

text \<open>All active leaves, including guards, inputs and replication.
  The interior of a prefix is not traversed. This is an auxiliary
  occurrence projection, not a change to any primitive or SC rule.\<close>
definition ri_all_positions :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path set" where
  "ri_all_positions P = (\<Union>t. ri_prefix_positions t P)"

lemma ri_all_positions_member:
  "i \<in> ri_all_positions P \<longleftrightarrow> (\<exists>t. i \<in> ri_prefix_positions t P)"
  unfolding ri_all_positions_def by blast

lemma ri_all_positions_zero [simp]: "ri_all_positions (RIPZero :: 'd::fs ri_proc) = {}"
  unfolding ri_all_positions_def by simp

lemma ri_all_positions_vout [simp]:
  "ri_all_positions (RIPVOut a v :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_vout split: if_splits intro!: exI[where x=RITagVOut])

lemma ri_all_positions_nout [simp]:
  "ri_all_positions (RIPNOut a n :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_nout split: if_splits intro!: exI[where x=RITagNOut])

lemma ri_all_positions_vin [simp]:
  "ri_all_positions (RIPVIn e x P :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_vin split: if_splits intro!: exI[where x=RITagVIn])

lemma ri_all_positions_nin [simp]:
  "ri_all_positions (RIPNIn a n K P :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_nin split: if_splits intro!: exI[where x=RITagNIn])

lemma ri_all_positions_nguard [simp]:
  "ri_all_positions (RIPNGuard c P :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_nguard split: if_splits intro!: exI[where x=RITagNGuard])

lemma ri_all_positions_vguard [simp]:
  "ri_all_positions (RIPVGuard c P :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_vguard split: if_splits intro!: exI[where x=RITagVGuard])

lemma ri_all_positions_rep [simp]:
  "ri_all_positions (RIPRep P :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_rep split: if_splits intro!: exI[where x=RITagRep])

lemma ri_all_positions_par:
  "ri_all_positions (RIPPar P Q) =
    ri_path_prefix [RIBLeft] (ri_all_positions P) \<union> ri_path_prefix [RIBRight] (ri_all_positions Q)"
  unfolding ri_all_positions_def ri_prefix_positions_par ri_path_prefix_def by auto

lemma ri_all_positions_new:
  "ri_all_positions (RIPNew a K P) = ri_path_prefix [RIBBody] (ri_all_positions P)"
  unfolding ri_all_positions_def ri_prefix_positions_new ri_path_prefix_def by auto

lemma ri_all_positions_root:
  assumes "[] \<in> ri_all_positions P"
  shows "ri_all_positions P = {[]}"
proof -
  from assms obtain t where at: "[] \<in> ri_prefix_positions t P"
    unfolding ri_all_positions_member by blast
  have p: "ri_prefix_position t P []" using at unfolding ri_prefix_positions_def by simp
  from p show ?thesis by (cases rule: ri_prefix_position.cases) simp_all
qed

lemma ri_all_positions_finite:
  assumes wf: "ri_proc_wf G T P"
  shows "finite (ri_all_positions P)"
  using wf by (induction rule: ri_proc_wf.induct)
    (simp_all add: ri_all_positions_par ri_all_positions_new ri_path_prefix_def)

lemma ri_all_positions_empty_sc:
  assumes wf: "ri_proc_wf G T P" and emp: "ri_all_positions P = {}"
  shows "ri_sc G T P RIPZero"
  using wf emp
proof (induction rule: ri_proc_wf.induct)
  case WFZero
  show ?case by (rule ri_sc.SCRef, rule ri_proc_wf.WFZero, fact WFZero.hyps(1), fact WFZero.hyps(2))
next
  case (WFPar G T P Q)
  have l: "ri_all_positions P = {}" and r: "ri_all_positions Q = {}"
    using WFPar.prems unfolding ri_all_positions_par ri_path_prefix_def by auto
  have lp: "ri_sc G T P RIPZero" by (rule WFPar.IH(1), fact l)
  have rq: "ri_sc G T Q RIPZero" by (rule WFPar.IH(2), fact r)
  have z: "ri_proc_wf G T RIPZero" by (rule ri_sc_target, fact lp)
  show ?case by (rule ri_sc.SCTrans, rule ri_sc.SCPar, fact lp, fact rq, rule ri_sc_par_unit, fact z)
next
  case WFRep
  show ?case using WFRep.prems by simp
next
  case (WFNew G T a K P)
  have emp: "ri_all_positions P = {}" using WFNew.prems unfolding ri_all_positions_new ri_path_prefix_def by auto
  have sc: "ri_sc (G(a := Some K)) T P RIPZero" by (rule WFNew.IH, fact emp)
  show ?case by (rule ri_sc.SCTrans, rule ri_sc.SCNew, fact WFNew.hyps(1), fact WFNew.hyps(2), fact WFNew.hyps(3), fact sc,
      rule ri_sc_new_unit, fact WFNew.hyps(1), fact WFNew.hyps(2), fact WFNew.hyps(3))
next
  case WFNIn
  show ?case using WFNIn.prems by simp
next
  case WFNOut
  show ?case using WFNOut.prems by simp
next
  case WFVIn
  show ?case using WFVIn.prems by simp
next
  case WFVOut
  show ?case using WFVOut.prems by simp
next
  case WFNGuard
  show ?case using WFNGuard.prems by simp
next
  case WFVGuard
  show ?case using WFVGuard.prems by simp
qed

end
