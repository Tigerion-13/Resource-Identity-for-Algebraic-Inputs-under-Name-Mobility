theory RI_Semantic_NB_Transport
  imports RI_Semantic_NB_Action
begin

lemma ri_nb_iso_step:
  fixes G :: "'d::fs ri_nctx"
  assumes iso: "ri_world_iso G H J L f g" and r: "ri_iso_realizes G H f g c d p"
    and c: "ri_chart_ok G H c" and d: "ri_chart_ok J L d" and ok: "ri_nb_ok G H T l"
    and step: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q"
  shows "ri_lts k (ri_chart_env J L d) T (p \<bullet> P) (ri_nb_realize d (ri_nb_move f g l)) (p \<bullet> Q)"
proof -
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d"
    by (rule ri_iso_realizes_env, fact iso, fact r, fact c, fact d)
  have vals: "p \<bullet> T = T" by (rule ri_name_only_values, rule ri_iso_realizes_only, fact r)
  have label: "ri_action_move p (ri_nb_realize c l :: 'd ri_action) = ri_nb_realize d (ri_nb_move f g l)"
    by (rule ri_nb_realize_move, fact r, fact ok)
  have moved: "ri_lts k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P)
      (ri_action_move p (ri_nb_realize c l)) (p \<bullet> Q)"
    by (rule ri_lts_move_forward, fact step)
  show ?thesis by (fact moved[unfolded env vals label])
qed

lemma ri_refresh_realizes_id:
  assumes r: "ri_chart_refresh G H T c d p"
  shows "ri_iso_realizes G H id id c d p"
proof (unfold ri_iso_realizes_def, rule conjI)
  show "ri_name_only_perm p" by (fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  show "\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref id id u)"
    unfolding ri_iso_ref_id
  proof (rule ballI)
    fix u assume u: "u \<in> ri_refs G H"
    show "p \<bullet> ri_realize_ref c u = ri_realize_ref d u" by (rule ri_chart_refresh_ref, fact r, fact u)
  qed
qed

lemma ri_nb_orbit_step:
  fixes G :: "'d::fs ri_nctx"
  assumes orbit: "ri_config_orbit G H T c P d R" and ok: "ri_nb_ok G H T l"
    and step: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q"
  shows "\<exists>S. ri_lts k (ri_chart_env G H d) T R (ri_nb_realize d l) S \<and>
    ri_config_orbit G H (ri_nb_target G H T l) c Q d S"
proof -
  from orbit obtain p where cp: "ri_config_rep G H T c P" and dr: "ri_config_rep G H T d R"
    and refresh: "ri_chart_refresh G H T c d p" and sc: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) R"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have d: "ri_chart_ok G H d" by (rule ri_config_rep_chart, fact dr)
  have realizes: "ri_iso_realizes G H id id c d p" by (rule ri_refresh_realizes_id, fact refresh)
  have moved_raw: "ri_lts k (ri_chart_env G H d) T (p \<bullet> P) (ri_nb_realize d (ri_nb_move id id l)) (p \<bullet> Q)"
    by (rule ri_nb_iso_step, rule ri_world_iso_id, fact realizes, fact c, fact d, fact ok, fact step)
  let ?E = "ri_chart_env G H d"
  let ?a = "(ri_nb_realize d l :: 'd ri_action)"
  have moved: "ri_lts k ?E T (p \<bullet> P) ?a (p \<bullet> Q)" by (fact moved_raw[unfolded ri_nb_move_id])
  have body: "ri_proc_wf (ri_action_nctx ?E ?a) (ri_action_vctx ?E T ?a) (p \<bullet> Q)"
    by (rule ri_lts_subject, fact moved)
  have post: "ri_sc (ri_action_nctx ?E ?a) (ri_action_vctx ?E T ?a) (p \<bullet> Q) (p \<bullet> Q)"
    by (rule ri_sc.SCRef, fact body)
  have form: "ri_lts_ok ?E T R ?a (p \<bullet> Q)" unfolding ri_lts_ok_def
    by (rule conjI, rule ri_config_rep_proc, fact dr, rule conjI, rule ri_lts_label, fact moved, fact body)
  have actual: "ri_lts k ?E T R ?a (p \<bullet> Q)"
    by (rule ri_lts.LCong, rule ri_sc.SCSym, fact sc, fact moved, fact post, fact form)
  have cq: "ri_config_rep G H (ri_nb_target G H T l) c Q"
    by (rule ri_nb_endpoint, fact cp, fact ok, fact step)
  have rebased: "ri_chart_refresh G H (ri_nb_target G H T l) c d p"
    by (rule ri_chart_refresh_rebase_values, fact refresh)
  have target: "ri_config_orbit G H (ri_nb_target G H T l) c Q d (p \<bullet> Q)"
    by (rule ri_config_refresh_rep, fact cq, fact d, fact rebased)
  show ?thesis by (rule exI[where x="p \<bullet> Q"], rule conjI, fact actual, fact target)
qed

text \<open>Representative-independent A-NB transition. As in RI6a1,
this is a fixed-index demand transition, not the dependent alpha class.
The source and target classes are formed from the actual raw step.\<close>
definition ri_nb_class_step :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    (ri_chart \<times> 'd ri_proc) set \<Rightarrow> ri_sem_nb \<Rightarrow> (ri_chart \<times> 'd ri_proc) set \<Rightarrow> bool" where
  "ri_nb_class_step k G H T X l Y \<longleftrightarrow> ri_nb_ok G H T l \<and>
    (\<exists>c P Q. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P \<and>
      ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q \<and>
      Y = ri_config_class G H (ri_nb_target G H T l) c Q)"

lemma ri_nb_class_step_intro:
  assumes cp: "ri_config_rep G H T c P" and ok: "ri_nb_ok G H T l"
    and st: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q"
  shows "ri_nb_class_step k G H T (ri_config_class G H T c P) l (ri_config_class G H (ri_nb_target G H T l) c Q)"
  unfolding ri_nb_class_step_def
  by (rule conjI, fact ok, rule exI[where x=c], rule exI[where x=P], rule exI[where x=Q],
      rule conjI, fact cp, rule conjI, rule refl, rule conjI, fact st, rule refl)

lemma ri_nb_class_step_rep:
  assumes rep: "ri_config_rep G H T c P" and ok: "ri_nb_ok G H T l"
  shows "ri_nb_class_step k G H T (ri_config_class G H T c P) l Y \<longleftrightarrow>
    (\<exists>Q. ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q \<and>
      Y = ri_config_class G H (ri_nb_target G H T l) c Q)"
proof (rule iffI)
  assume cls: "ri_nb_class_step k G H T (ri_config_class G H T c P) l Y"
  from cls obtain d R S where dr: "ri_config_rep G H T d R"
    and eq: "ri_config_class G H T c P = ri_config_class G H T d R"
    and st: "ri_lts k (ri_chart_env G H d) T R (ri_nb_realize d l) S"
    and y: "Y = ri_config_class G H (ri_nb_target G H T l) d S"
    unfolding ri_nb_class_step_def by (elim conjE exE)
  have same: "ri_config_orbit G H T c P d R"
    by (rule ri_config_class_eq[THEN iffD1], fact rep, fact dr, fact eq)
  have ex: "\<exists>Q. ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q \<and>
      ri_config_orbit G H (ri_nb_target G H T l) d S c Q"
    by (rule ri_nb_orbit_step, rule ri_config_orbit_sym, fact same, fact ok, fact st)
  from ex obtain Q where st': "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q"
    and orb: "ri_config_orbit G H (ri_nb_target G H T l) d S c Q" by (elim exE conjE)
  have eq': "ri_config_class G H (ri_nb_target G H T l) d S = ri_config_class G H (ri_nb_target G H T l) c Q"
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), fact orb,
        rule ri_config_orbit_rep(2), fact orb, fact orb)
  have y': "Y = ri_config_class G H (ri_nb_target G H T l) c Q" by (rule trans, fact y, fact eq')
  show "\<exists>Q. ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q \<and>
      Y = ri_config_class G H (ri_nb_target G H T l) c Q"
    by (rule exI[where x=Q], rule conjI, fact st', fact y')
next
  assume ex: "\<exists>Q. ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q \<and>
      Y = ri_config_class G H (ri_nb_target G H T l) c Q"
  from ex obtain Q where st: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q"
    and y: "Y = ri_config_class G H (ri_nb_target G H T l) c Q" by (elim exE conjE)
  show "ri_nb_class_step k G H T (ri_config_class G H T c P) l Y"
    unfolding y by (rule ri_nb_class_step_intro, fact rep, fact ok, fact st)
qed

lemma ri_nb_class_demand_agrees:
  "ri_nb_class_step k G H T X (RISNDemand delta) Y \<longleftrightarrow> ri_sem_demand_class_step k G H T X delta Y"
  unfolding ri_nb_class_step_def ri_sem_demand_class_step_def ri_nb_ok.simps ri_nb_realize.simps ri_nb_target.simps by (rule refl)

lemma ri_nb_class_step_world:
  fixes G :: "'d::fs ri_nctx"
  assumes action: "ri_world_action G H T J L f g X X'" and step: "ri_nb_class_step k G H T X l Y"
  shows "\<exists>Y'. ri_nb_class_step k J L T X' (ri_nb_move f g l) Y' \<and>
    ri_world_action G H (ri_nb_target G H T l) J L f g Y Y'"
proof -
  from action obtain c P d p where iso: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and r: "ri_iso_realizes G H f g c d p"
    and x: "X = ri_config_class G H T c P" and x': "X' = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have ok: "ri_nb_ok G H T l" by (fact step[unfolded ri_nb_class_step_def, THEN conjunct1])
  have ex: "\<exists>Q. ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q \<and>
      Y = ri_config_class G H (ri_nb_target G H T l) c Q"
    by (rule ri_nb_class_step_rep[THEN iffD1], fact cp, fact ok, fact step[unfolded x])
  from ex obtain Q where st: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q"
    and y: "Y = ri_config_class G H (ri_nb_target G H T l) c Q" by (elim exE conjE)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have dp: "ri_config_rep J L T d (p \<bullet> P)" by (rule ri_iso_config_rep, fact iso, fact cp, fact d, fact r)
  have ok': "ri_nb_ok J L T (ri_nb_move f g l)" by (rule ri_nb_move_ok, fact iso, fact ok)
  have target_eq: "ri_nb_target J L T (ri_nb_move f g l) = ri_nb_target G H T l"
    by (rule ri_nb_move_target, fact iso, fact ok)
  have moved: "ri_lts k (ri_chart_env J L d) T (p \<bullet> P) (ri_nb_realize d (ri_nb_move f g l)) (p \<bullet> Q)"
    by (rule ri_nb_iso_step, fact iso, fact r, fact c, fact d, fact ok, fact st)
  let ?Y = "ri_config_class J L (ri_nb_target G H T l) d (p \<bullet> Q)"
  have class_moved: "ri_nb_class_step k J L T X' (ri_nb_move f g l) ?Y"
  proof -
    have raw: "ri_nb_class_step k J L T (ri_config_class J L T d (p \<bullet> P)) (ri_nb_move f g l)
      (ri_config_class J L (ri_nb_target J L T (ri_nb_move f g l)) d (p \<bullet> Q))"
      by (rule ri_nb_class_step_intro, fact dp, fact ok', fact moved)
    show ?thesis unfolding x' by (fact raw[unfolded target_eq])
  qed
  have cq: "ri_config_rep G H (ri_nb_target G H T l) c Q" by (rule ri_nb_endpoint, fact cp, fact ok, fact st)
  have action_target: "ri_world_action G H (ri_nb_target G H T l) J L f g Y ?Y"
    unfolding y by (rule ri_world_action_intro, fact iso, fact cq, fact d, fact r)
  show ?thesis by (rule exI[where x="?Y"], rule conjI, fact class_moved, fact action_target)
qed

text \<open>Reflection uses the inverse isomorphism and the very same
transport theorem. Target worlds agree by literal equality, including
for demand. This is not an assumption of operational equivariance.\<close>
lemma ri_nb_class_step_world_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_nb_ok G H T l"
    and src: "ri_world_action G H T J L f g X X'"
    and tgt: "ri_world_action G H (ri_nb_target G H T l) J L f g Y Y'"
  shows "ri_nb_class_step k G H T X l Y \<longleftrightarrow> ri_nb_class_step k J L T X' (ri_nb_move f g l) Y'"
proof (rule iffI)
  assume st: "ri_nb_class_step k G H T X l Y"
  have ex: "\<exists>Z. ri_nb_class_step k J L T X' (ri_nb_move f g l) Z \<and>
    ri_world_action G H (ri_nb_target G H T l) J L f g Y Z"
    by (rule ri_nb_class_step_world, fact src, fact st)
  from ex obtain Z where z: "ri_nb_class_step k J L T X' (ri_nb_move f g l) Z"
    and za: "ri_world_action G H (ri_nb_target G H T l) J L f g Y Z" by (elim exE conjE)
  have eq: "Z = Y'" by (rule ri_world_action_unique, fact za, fact tgt)
  show "ri_nb_class_step k J L T X' (ri_nb_move f g l) Y'" by (fact z[unfolded eq])
next
  assume st: "ri_nb_class_step k J L T X' (ri_nb_move f g l) Y'"
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  have src_inv: "ri_world_action J L T G H ?f ?g X' X" by (rule ri_world_action_inverse, fact src)
  have tgt_inv: "ri_world_action J L (ri_nb_target G H T l) G H ?f ?g Y' Y"
    by (rule ri_world_action_inverse, fact tgt)
  have target_eq: "ri_nb_target J L T (ri_nb_move f g l) = ri_nb_target G H T l"
    by (rule ri_nb_move_target, fact iso, fact ok)
  have label_eq: "ri_nb_move ?f ?g (ri_nb_move f g l) = l" by (rule ri_nb_move_inverse, fact iso, fact ok)
  have ex_raw: "\<exists>Z. ri_nb_class_step k G H T X (ri_nb_move ?f ?g (ri_nb_move f g l)) Z \<and>
    ri_world_action J L (ri_nb_target J L T (ri_nb_move f g l)) G H ?f ?g Y' Z"
    by (rule ri_nb_class_step_world, fact src_inv, fact st)
  have ex: "\<exists>Z. ri_nb_class_step k G H T X l Z \<and> ri_world_action J L (ri_nb_target G H T l) G H ?f ?g Y' Z"
    by (fact ex_raw[unfolded label_eq target_eq])
  from ex obtain Z where z: "ri_nb_class_step k G H T X l Z"
    and za: "ri_world_action J L (ri_nb_target G H T l) G H ?f ?g Y' Z" by (elim exE conjE)
  have eq: "Z = Y" by (rule ri_world_action_unique, fact za, fact tgt_inv)
  show "ri_nb_class_step k G H T X l Y" by (fact z[unfolded eq])
qed

end
