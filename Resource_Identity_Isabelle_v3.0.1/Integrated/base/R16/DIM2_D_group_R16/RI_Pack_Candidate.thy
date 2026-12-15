theory RI_Pack_Candidate
  imports RI_Root_Soundness_Bridge
begin

text \<open>FV157 Appendix D (D.1)--(D.4). The handle order is an explicit
finite enumeration witness; independence of this order and of the trigger
map is a subsequent proof obligation. The candidate uses the original
EWBC, not root NWSS. Every representative is typed at its own world.\<close>
definition ri_pack_forbidden :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> ri_name set" where
  "ri_pack_forbidden G H c P Q = dom G \<union> c ` dom H \<union> ri_proc_names P \<union> ri_proc_names Q"

definition ri_pack_trigger_ok :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> ri_chart \<Rightarrow> bool" where
  "ri_pack_trigger_ok G H c P Q t \<longleftrightarrow> inj_on t (dom H) \<and>
    t ` dom H \<inter> ri_pack_forbidden G H c P Q = {}"

definition ri_pack_env :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> ri_chart \<Rightarrow> 'd ri_nctx" where
  "ri_pack_env G H t a = (if a \<in> t ` dom H then Some RINameKind else G a)"

fun ri_pack_outputs :: "ri_chart \<Rightarrow> ri_chart \<Rightarrow> ri_handle list \<Rightarrow> 'd::fs ri_proc" where
  "ri_pack_outputs c t [] = RIPZero"
| "ri_pack_outputs c t (h # hs) = RIPPar (RIPNOut (t h) (c h)) (ri_pack_outputs c t hs)"

fun ri_pack_restrict :: "'d::fs ri_hctx \<Rightarrow> ri_chart \<Rightarrow> ri_handle list \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc" where
  "ri_pack_restrict H c [] P = P"
| "ri_pack_restrict H c (h # hs) P = RIPNew (c h) (the (H h)) (ri_pack_restrict H c hs P)"

definition ri_pack_process where
  "ri_pack_process H c t hs P = ri_pack_restrict H c hs (RIPPar (ri_pack_outputs c t hs) P)"

definition ri_pack_candidate where
  "ri_pack_candidate k G H T X Y \<longleftrightarrow>
    (\<exists>c P Q t hs. ri_config_rep G H T c P \<and> ri_config_rep G H T c Q \<and>
      X = ri_config_class G H T c P \<and> Y = ri_config_class G H T c Q \<and>
      ri_pack_trigger_ok G H c P Q t \<and> distinct hs \<and> set hs = dom H \<and>
      ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q))"

lemma ri_pack_forbidden_finite:
  assumes cp: "ri_config_rep G H T c P"
  shows "finite (ri_pack_forbidden G H c P Q)"
proof -
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  note fg = ri_world_finite_parts(1)[OF world_at]
  note fh = ri_world_finite_parts(2)[OF world_at]
  show ?thesis unfolding ri_pack_forbidden_def using fg fh ri_proc_names_finite[of P] ri_proc_names_finite[of Q] by simp
qed

lemma ri_pack_trigger_exists:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P"
  shows "\<exists>t. ri_pack_trigger_ok G H c P Q t"
proof -
  let ?A = "ri_pack_forbidden G H c P Q"
  let ?J = "(\<lambda>a. if a \<in> ?A then Some RINameKind else None) :: 'd ri_nctx"
  have dom_at: "dom ?J = ?A" unfolding dom_def by auto
  have finite_at: "finite ?A" by (rule ri_pack_forbidden_finite, fact cp)
  have fj: "finite (dom ?J)" unfolding dom_at by (fact finite_at)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  from ri_chart_exists[OF fj fh] obtain t where t: "ri_chart_ok ?J H t" by (elim exE)
  have ok: "ri_pack_trigger_ok G H c P Q t"
    using t unfolding ri_pack_trigger_ok_def ri_chart_ok_def dom_at by blast
  show ?thesis by (rule exI[where x=t], fact ok)
qed

lemma ri_pack_handle_enum:
  fixes A :: "ri_handle set"
  assumes "finite A"
  shows "\<exists>hs. distinct hs \<and> set hs = A"
  using assms
proof (induction A rule: finite_induct)
  case empty
  show ?case by (rule exI[where x="[]"], simp)
next
  case (insert h A)
  from insert.IH obtain hs where dist: "distinct hs" and sets: "set hs = A" by (elim exE conjE)
  show ?case by (rule exI[where x="h # hs"], simp add: dist sets insert.hyps)
qed

lemma ri_pack_candidate_carriers:
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "X \<in> ri_config_carrier G H T" "Y \<in> ri_config_carrier G H T"
proof -
  from rel obtain c P Q where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    unfolding ri_pack_candidate_def by blast
  show "X \<in> ri_config_carrier G H T" unfolding xx by (rule ri_config_class_member, fact cp)
  show "Y \<in> ri_config_carrier G H T" unfolding yy by (rule ri_config_class_member, fact cq)
qed

lemma ri_pack_candidate_sym:
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_pack_candidate k G H T Y X"
proof -
  from rel obtain c P Q t hs where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    and tok: "ri_pack_trigger_ok G H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  have tok': "ri_pack_trigger_ok G H c Q P t"
    using tok unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def by (simp add: Un_commute Un_left_commute Un_assoc)
  have ew': "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs Q) (ri_pack_process H c t hs P)"
    by (rule ri_weak_equiv_sym, fact ew)
  show ?thesis unfolding ri_pack_candidate_def
    by (rule exI[where x=c], rule exI[where x=Q], rule exI[where x=P], rule exI[where x=t], rule exI[where x=hs],
      rule conjI, fact cq, rule conjI, fact cp, rule conjI, fact yy, rule conjI, fact xx, rule conjI, fact tok',
      rule conjI, fact dist, rule conjI, fact sets, fact ew')
qed

lemma ri_pack_empty_env [simp]: "ri_pack_env G Map.empty t = G"
  by (rule ext, simp add: ri_pack_env_def)

lemma ri_pack_empty_trigger [simp]: "ri_pack_trigger_ok G Map.empty c P Q t"
  unfolding ri_pack_trigger_ok_def by simp

lemma ri_pack_empty_process [simp]: "ri_pack_process Map.empty c t [] P = RIPPar RIPZero P"
  unfolding ri_pack_process_def by simp

lemma ri_pack_empty_sc:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_sc G T (ri_pack_process Map.empty c t [] P) P"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have comm: "ri_sc G T (RIPPar RIPZero P) (RIPPar P RIPZero)"
    by (rule ri_sc_par_comm_wf, rule ri_proc_wf.WFZero, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact wf)
  show ?thesis unfolding ri_pack_empty_process
    by (rule ri_sc.SCTrans, fact comm, rule ri_sc_par_unit, fact wf)
qed

text \<open>Actual empty-root Pack membership (D.315). This is not Pack9.\<close>
lemma ri_pack_root_intro:
  assumes ew: "ri_ewbc k G T P Q"
  shows "ri_pack_candidate k G Map.empty T (ri_root_class G T P) (ri_root_class G T Q)"
proof -
  let ?c = ri_root_chart
  let ?t = ri_root_chart
  let ?P = "ri_pack_process Map.empty ?c ?t [] P"
  let ?Q = "ri_pack_process Map.empty ?c ?t [] Q"
  have typed_at: "ri_proc_wf G T P \<and> ri_proc_wf G T Q" by (rule ri_family_typed, rule ri_weak_equiv_family, fact ew)
  have cp: "ri_config_rep G Map.empty T ?c P" by (rule ri_root_rep_iff[THEN iffD2], fact typed_at[THEN conjunct1])
  have cq: "ri_config_rep G Map.empty T ?c Q" by (rule ri_root_rep_iff[THEN iffD2], fact typed_at[THEN conjunct2])
  have sp: "ri_sc G T ?P P" by (rule ri_pack_empty_sc, fact typed_at[THEN conjunct1])
  have sq: "ri_sc G T ?Q Q" by (rule ri_pack_empty_sc, fact typed_at[THEN conjunct2])
  have lp: "ri_ewbc k G T ?P P" by (rule ri_sc_weak_equiv, fact sp)
  have rq: "ri_ewbc k G T Q ?Q" by (rule ri_weak_equiv_sym, rule ri_sc_weak_equiv, fact sq)
  have mid: "ri_ewbc k G T ?P Q" by (rule ri_weak_equiv_trans, fact lp, fact ew)
  have ends: "ri_ewbc k G T ?P ?Q" by (rule ri_weak_equiv_trans, fact mid, fact rq)
  have pack_at: "ri_ewbc k (ri_pack_env G Map.empty ?t) T ?P ?Q" unfolding ri_pack_empty_env by (fact ends)
  show ?thesis unfolding ri_pack_candidate_def ri_root_class_def
    by (rule exI[where x="?c"], rule exI[where x=P], rule exI[where x=Q], rule exI[where x="?t"], rule exI[where x="[]"],
      rule conjI, fact cp, rule conjI, fact cq, rule conjI, rule refl, rule conjI, rule refl,
      rule conjI, rule ri_pack_empty_trigger, rule conjI, (simp only: distinct.simps), rule conjI, simp, fact pack_at)
qed

theorem ri_root_completeness_if_pack:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pack9: "ri_nwss k (ri_pack_candidate k :: 'd ri_nwss_family)" and ew: "ri_ewbc k G T P Q"
  shows "ri_root_nwss k G T P Q"
  unfolding ri_root_nwss_def
  by (rule ri_nwss_equiv_greatest, fact pack9, rule ri_pack_root_intro, fact ew)

end
