theory RI_Residual_Coordinates
  imports RI_World_Demand_Action
begin

section \<open>Semantic NB Action\<close>

(* Source theory: RI_Semantic_NB_Action (v1.1.0). Original body follows. *)

text \<open>The four A-NB forms of FV157. Demand is included here in
its fixed-binder presentation only: it changes the value context and
will be quotiented jointly with its derivative at the DRes layer.\<close>
datatype ri_sem_nb = RISNTau
  | RISNVOut ri_reference ri_value_expression
  | RISNNOut ri_reference ri_reference
  | RISNDemand ri_sem_demand

fun ri_nb_ok :: "'d::ab_group_add ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_nb \<Rightarrow> bool" where
  "ri_nb_ok G H T RISNTau = True"
| "ri_nb_ok G H T (RISNVOut u v) = (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T v D)"
| "ri_nb_ok G H T (RISNNOut u w) = (ri_ref_kind G H u = Some RINameKind \<and> w \<in> ri_refs G H)"
| "ri_nb_ok G H T (RISNDemand delta) = ri_sem_demand_ok G H T delta"

fun ri_nb_realize :: "ri_chart \<Rightarrow> ri_sem_nb \<Rightarrow> 'd ri_action" where
  "ri_nb_realize c RISNTau = RITau"
| "ri_nb_realize c (RISNVOut u v) = RIAVOut (ri_realize_ref c u) v"
| "ri_nb_realize c (RISNNOut u w) = RIANOut (ri_realize_ref c u) (ri_realize_ref c w)"
| "ri_nb_realize c (RISNDemand delta) = RIADemand (ri_realize_demand c delta)"

fun ri_nb_target :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_nb \<Rightarrow> 'd ri_vctx" where
  "ri_nb_target G H T (RISNDemand delta) = ri_sem_demand_target G H T delta"
| "ri_nb_target G H T _ = T"

fun ri_nb_move :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow> ri_sem_nb \<Rightarrow> ri_sem_nb" where
  "ri_nb_move f g RISNTau = RISNTau"
| "ri_nb_move f g (RISNVOut u v) = RISNVOut (ri_iso_ref f g u) v"
| "ri_nb_move f g (RISNNOut u w) = RISNNOut (ri_iso_ref f g u) (ri_iso_ref f g w)"
| "ri_nb_move f g (RISNDemand delta) = RISNDemand (ri_iso_demand f g delta)"

lemma ri_nb_move_id: "ri_nb_move id id l = l"
  by (cases l) (simp_all only: ri_nb_move.simps ri_iso_ref_id ri_iso_demand_id)

lemma ri_nb_vout_mem:
  assumes ok: "ri_nb_ok G H T (RISNVOut u v)"
  shows "u \<in> ri_refs G H"
proof -
  from ok obtain D where decl: "ri_ref_kind G H u = Some (RIValueKind D)"
    unfolding ri_nb_ok.simps by (elim exE conjE)
  show ?thesis unfolding ri_refs_declared decl by simp
qed

lemma ri_nb_nout_mem:
  assumes ok: "ri_nb_ok G H T (RISNNOut u w)"
  shows "u \<in> ri_refs G H" and "w \<in> ri_refs G H"
proof -
  note decl = ok[unfolded ri_nb_ok.simps, THEN conjunct1]
  show "u \<in> ri_refs G H" unfolding ri_refs_declared decl by simp
  show "w \<in> ri_refs G H" by (fact ok[unfolded ri_nb_ok.simps, THEN conjunct2])
qed

lemma ri_nb_move_ok:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_nb_ok G H T l"
  shows "ri_nb_ok J L T (ri_nb_move f g l)"
proof (cases l)
  case RISNTau
  show ?thesis unfolding RISNTau ri_nb_move.simps ri_nb_ok.simps by (rule TrueI)
next
  case (RISNVOut u v)
  have src: "ri_nb_ok G H T (RISNVOut u v)" by (fact ok[unfolded RISNVOut])
  from src obtain D where decl: "ri_ref_kind G H u = Some (RIValueKind D)" and adm: "ri_value_adm T v D"
    unfolding ri_nb_ok.simps by (elim exE conjE)
  have mem: "u \<in> ri_refs G H" by (rule ri_nb_vout_mem, fact src)
  have kind: "ri_ref_kind J L (ri_iso_ref f g u) = ri_ref_kind G H u" by (rule ri_iso_ref_kind, fact iso, fact mem)
  show ?thesis unfolding RISNVOut ri_nb_move.simps ri_nb_ok.simps kind
    by (rule exI[where x=D], rule conjI, fact decl, fact adm)
next
  case (RISNNOut u w)
  have src: "ri_nb_ok G H T (RISNNOut u w)" by (fact ok[unfolded RISNNOut])
  have mem: "u \<in> ri_refs G H" by (rule ri_nb_nout_mem(1), fact src)
  have kind: "ri_ref_kind J L (ri_iso_ref f g u) = ri_ref_kind G H u" by (rule ri_iso_ref_kind, fact iso, fact mem)
  show ?thesis unfolding RISNNOut ri_nb_move.simps ri_nb_ok.simps kind
    by (rule conjI, fact src[unfolded ri_nb_ok.simps, THEN conjunct1], rule ri_iso_ref_mem, fact iso, rule ri_nb_nout_mem(2), fact src)
next
  case (RISNDemand delta)
  show ?thesis unfolding RISNDemand ri_nb_move.simps ri_nb_ok.simps
    by (rule ri_iso_demand_ok, fact iso, fact ok[unfolded RISNDemand ri_nb_ok.simps])
qed

lemma ri_nb_move_target:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_nb_ok G H T l"
  shows "ri_nb_target J L T (ri_nb_move f g l) = ri_nb_target G H T l"
proof (cases l)
  case RISNTau
  show ?thesis unfolding RISNTau ri_nb_move.simps ri_nb_target.simps by (rule refl)
next
  case (RISNVOut u v)
  show ?thesis unfolding RISNVOut ri_nb_move.simps ri_nb_target.simps by (rule refl)
next
  case (RISNNOut u w)
  show ?thesis unfolding RISNNOut ri_nb_move.simps ri_nb_target.simps by (rule refl)
next
  case (RISNDemand delta)
  show ?thesis unfolding RISNDemand ri_nb_move.simps ri_nb_target.simps
    by (rule ri_iso_demand_target, fact iso, fact ok[unfolded RISNDemand ri_nb_ok.simps])
qed

lemma ri_nb_move_inverse:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_nb_ok G H T l"
  shows "ri_nb_move (inv_into (dom G) f) (inv_into (dom H) g) (ri_nb_move f g l) = l"
proof (cases l)
  case RISNTau
  show ?thesis unfolding RISNTau ri_nb_move.simps by (rule refl)
next
  case (RISNVOut u v)
  have mem: "u \<in> ri_refs G H" by (rule ri_nb_vout_mem, fact ok[unfolded RISNVOut])
  have inv: "ri_iso_ref (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_ref f g u) = u"
    by (rule ri_iso_ref_inverse, fact iso, fact mem)
  show ?thesis unfolding RISNVOut ri_nb_move.simps inv by (rule refl)
next
  case (RISNNOut u w)
  have mem_u: "u \<in> ri_refs G H" and mem_w: "w \<in> ri_refs G H"
    by (rule ri_nb_nout_mem(1), fact ok[unfolded RISNNOut], rule ri_nb_nout_mem(2), fact ok[unfolded RISNNOut])
  have inv_u: "ri_iso_ref (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_ref f g u) = u"
    by (rule ri_iso_ref_inverse, fact iso, fact mem_u)
  have inv_w: "ri_iso_ref (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_ref f g w) = w"
    by (rule ri_iso_ref_inverse, fact iso, fact mem_w)
  show ?thesis unfolding RISNNOut ri_nb_move.simps inv_u inv_w by (rule refl)
next
  case (RISNDemand delta)
  have inv: "ri_iso_demand (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_demand f g delta) = delta"
    by (rule ri_iso_demand_inverse, fact iso, fact ok[unfolded RISNDemand ri_nb_ok.simps])
  show ?thesis unfolding RISNDemand ri_nb_move.simps inv by (rule refl)
qed

lemma ri_nb_realize_move:
  assumes r: "ri_iso_realizes G H f g c d p" and ok: "ri_nb_ok G H T l"
  shows "ri_action_move p (ri_nb_realize c l) = ri_nb_realize d (ri_nb_move f g l)"
proof (cases l)
  case RISNTau
  show ?thesis unfolding RISNTau ri_nb_realize.simps ri_nb_move.simps ri_action_move.simps by (rule refl)
next
  case (RISNVOut u v)
  have mem: "u \<in> ri_refs G H" by (rule ri_nb_vout_mem, fact ok[unfolded RISNVOut])
  have ref_eq: "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u)"
    by (rule ri_iso_realizes_at, fact r, fact mem)
  have val_eq: "p \<bullet> v = v" by (rule ri_name_only_expr, rule ri_iso_realizes_only, fact r)
  show ?thesis unfolding RISNVOut ri_nb_realize.simps ri_nb_move.simps ri_action_move.simps ref_eq val_eq by (rule refl)
next
  case (RISNNOut u w)
  have mem_u: "u \<in> ri_refs G H" and mem_w: "w \<in> ri_refs G H"
    by (rule ri_nb_nout_mem(1), fact ok[unfolded RISNNOut], rule ri_nb_nout_mem(2), fact ok[unfolded RISNNOut])
  have eq_u: "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u)"
    by (rule ri_iso_realizes_at, fact r, fact mem_u)
  have eq_w: "p \<bullet> ri_realize_ref c w = ri_realize_ref d (ri_iso_ref f g w)"
    by (rule ri_iso_realizes_at, fact r, fact mem_w)
  show ?thesis unfolding RISNNOut ri_nb_realize.simps ri_nb_move.simps ri_action_move.simps eq_u eq_w by (rule refl)
next
  case (RISNDemand delta)
  have eq: "ri_demand_move p (ri_realize_demand c delta) = ri_realize_demand d (ri_iso_demand f g delta)"
    by (rule ri_iso_realize_demand, fact r, fact ok[unfolded RISNDemand ri_nb_ok.simps])
  show ?thesis unfolding RISNDemand ri_nb_realize.simps ri_nb_move.simps ri_action_move.simps eq by (rule refl)
qed

lemma ri_nb_realize_nctx:
  "ri_action_nctx E (ri_nb_realize c l) = E"
  by (cases l) (simp_all only: ri_nb_realize.simps ri_action_nctx.simps)

lemma ri_nb_realize_vctx:
  assumes chart: "ri_chart_ok G H c" and ok: "ri_nb_ok G H T l"
  shows "ri_action_vctx (ri_chart_env G H c) T (ri_nb_realize c l) = ri_nb_target G H T l"
proof (cases l)
  case RISNTau
  show ?thesis unfolding RISNTau ri_nb_realize.simps ri_action_vctx.simps ri_nb_target.simps by (rule refl)
next
  case (RISNVOut u v)
  show ?thesis unfolding RISNVOut ri_nb_realize.simps ri_action_vctx.simps ri_nb_target.simps by (rule refl)
next
  case (RISNNOut u w)
  show ?thesis unfolding RISNNOut ri_nb_realize.simps ri_action_vctx.simps ri_nb_target.simps by (rule refl)
next
  case (RISNDemand delta)
  show ?thesis unfolding RISNDemand ri_nb_realize.simps ri_action_vctx.simps ri_nb_target.simps
    by (rule ri_sem_demand_target_realize, fact chart, fact ok[unfolded RISNDemand ri_nb_ok.simps])
qed

lemma ri_nb_endpoint:
  assumes rep: "ri_config_rep G H T c P" and ok: "ri_nb_ok G H T l"
    and step: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q"
  shows "ri_config_rep G H (ri_nb_target G H T l) c Q"
proof (cases l)
  case RISNTau
  have body: "ri_proc_wf (ri_chart_env G H c) T Q"
    by (fact ri_lts_subject[OF step, unfolded RISNTau ri_nb_realize.simps ri_action_nctx.simps ri_action_vctx.simps])
  show ?thesis unfolding RISNTau ri_nb_target.simps ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact rep, rule conjI, rule ri_config_rep_chart, fact rep, fact body)
next
  case (RISNVOut u v)
  have body: "ri_proc_wf (ri_chart_env G H c) T Q"
    by (fact ri_lts_subject[OF step, unfolded RISNVOut ri_nb_realize.simps ri_action_nctx.simps ri_action_vctx.simps])
  show ?thesis unfolding RISNVOut ri_nb_target.simps ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact rep, rule conjI, rule ri_config_rep_chart, fact rep, fact body)
next
  case (RISNNOut u w)
  have body: "ri_proc_wf (ri_chart_env G H c) T Q"
    by (fact ri_lts_subject[OF step, unfolded RISNNOut ri_nb_realize.simps ri_action_nctx.simps ri_action_vctx.simps])
  show ?thesis unfolding RISNNOut ri_nb_target.simps ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact rep, rule conjI, rule ri_config_rep_chart, fact rep, fact body)
next
  case (RISNDemand delta)
  show ?thesis unfolding RISNDemand ri_nb_target.simps
    by (rule ri_sem_demand_endpoint, fact rep, fact ok[unfolded RISNDemand ri_nb_ok.simps], fact step[unfolded RISNDemand ri_nb_realize.simps])
qed


section \<open>Semantic NB Transport\<close>

(* Source theory: RI_Semantic_NB_Transport (v1.1.0). Original body follows. *)

lemma ri_nb_iso_step:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
definition ri_nb_class_step :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Residual Coordinates\<close>

(* Source theory: RI_Residual_Coordinates (v1.1.0). Original body follows. *)

text \<open>Only the declared coordinate is renamed. Values outside the
extended domain do not affect the world action. This map is not required
to be injective on the entire atom sort.\<close>
definition ri_single_move :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" where
  "ri_single_move a b x = (if x = a then b else x)"

lemma ri_single_move_at [simp]: "ri_single_move a b a = b"
  by (simp add: ri_single_move_def)

lemma ri_single_move_other:
  "x \<noteq> a \<Longrightarrow> ri_single_move a b x = x"
  by (simp add: ri_single_move_def)

lemma ri_single_move_id: "ri_single_move a a = id"
  by (rule ext) (simp add: ri_single_move_def)

lemma ri_single_move_bij:
  assumes a: "a \<notin> A" and b: "b \<notin> A"
  shows "bij_betw (ri_single_move a b) (insert a A) (insert b A)"
proof -
  have fixed: "\<And>x. x \<in> A \<Longrightarrow> ri_single_move a b x = x"
  proof -
    fix x assume x: "x \<in> A"
    have ne: "x \<noteq> a" using a x by auto
    show "ri_single_move a b x = x" by (rule ri_single_move_other, fact ne)
  qed
  have im0: "ri_single_move a b ` A = id ` A"
  proof (rule image_cong, rule refl)
    fix x assume x: "x \<in> A"
    show "ri_single_move a b x = id x" unfolding id_apply by (rule fixed, fact x)
  qed
  have im: "ri_single_move a b ` A = A" using im0 by simp
  have inj: "inj_on (ri_single_move a b) (insert a A)"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> insert a A" and y: "y \<in> insert a A"
      and eq: "ri_single_move a b x = ri_single_move a b y"
    show "x = y"
    proof (cases "x = a")
      case True
      note xa = True
      show ?thesis
      proof (cases "y = a")
        case True
        show ?thesis unfolding xa True by (rule refl)
      next
        case False
        have ym: "y \<in> A" using y False by auto
        have yy: "ri_single_move a b y = y" by (rule fixed, fact ym)
        have by_eq: "b = y" by (fact eq[unfolded xa ri_single_move_at yy])
        have bad: "b \<in> A" by (fact ym[unfolded by_eq[symmetric]])
        from b bad show ?thesis by contradiction
      qed
    next
      case False
      have xm: "x \<in> A" using x False by auto
      have xx: "ri_single_move a b x = x" by (rule fixed, fact xm)
      show ?thesis
      proof (cases "y = a")
        case True
        have xb: "x = b" by (fact eq[unfolded True ri_single_move_at xx])
        have bad: "b \<in> A" by (fact xm[unfolded xb])
        from b bad show ?thesis by contradiction
      next
        case False
        have ym: "y \<in> A" using y False by auto
        have yy: "ri_single_move a b y = y" by (rule fixed, fact ym)
        show ?thesis by (fact eq[unfolded xx yy])
      qed
    qed
  qed
  show ?thesis unfolding bij_betw_def
    by (rule conjI, fact inj, simp only: image_insert ri_single_move_at im)
qed

lemma ri_single_move_comp_on:
  assumes a: "a \<notin> A" and b: "b \<notin> A" and x: "x \<in> insert a A"
  shows "(ri_single_move b c \<circ> ri_single_move a b) x = ri_single_move a c x"
  using a b x unfolding comp_apply ri_single_move_def by auto

lemma ri_single_move_declarations:
  assumes a: "a \<notin> dom C" and b: "b \<notin> dom C"
  shows "\<forall>x\<in>dom (C(a := Some K)). (C(b := Some K)) (ri_single_move a b x) = (C(a := Some K)) x"
  unfolding ri_scope_dom_update
proof (rule ballI)
  fix x assume x: "x \<in> insert a (dom C)"
  show "(C(b := Some K)) (ri_single_move a b x) = (C(a := Some K)) x"
  proof (cases "x = a")
    case True
    show ?thesis unfolding True ri_single_move_at by (simp only: fun_upd_same)
  next
    case False
    have m: "x \<in> dom C" using x False by (elim insertE) auto
    have xb: "x \<noteq> b" using m b by auto
    show ?thesis by (simp add: ri_single_move_def False xb)
  qed
qed

lemma ri_world_action_agree:
  assumes act: "ri_world_action G H T J L f g X Y"
    and iso: "ri_world_iso G H J L f' g'"
    and pub: "\<And>a. a \<in> dom G \<Longrightarrow> f a = f' a"
    and han: "\<And>h. h \<in> dom H \<Longrightarrow> g h = g' h"
  shows "ri_world_action G H T J L f' g' X Y"
proof -
  from act obtain c P d p where cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p"
    and X: "X = ri_config_class G H T c P" and Y: "Y = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have r: "ri_iso_realizes G H f' g' c d p"
  proof (unfold ri_iso_realizes_def, rule conjI)
    show "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact p)
    show "\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f' g' u)"
    proof (rule ballI)
      fix u assume u: "u \<in> ri_refs G H"
      have eq: "ri_iso_ref f g u = ri_iso_ref f' g' u"
      proof (cases u)
        case (RIPublic a)
        have a: "a \<in> dom G" using u unfolding RIPublic ri_refs_def by auto
        show ?thesis unfolding RIPublic ri_iso_ref.simps pub[OF a] by (rule refl)
      next
        case (RIHandle h)
        have h: "h \<in> dom H" using u unfolding RIHandle ri_refs_def by auto
        show ?thesis unfolding RIHandle ri_iso_ref.simps han[OF h] by (rule refl)
      qed
      have at: "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u)"
        by (rule ri_iso_realizes_at, fact p, fact u)
      show "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f' g' u)" by (fact at[unfolded eq])
    qed
  qed
  show ?thesis unfolding X Y by (rule ri_world_action_intro, fact iso, fact cp, fact d, fact r)
qed

end
