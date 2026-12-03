theory RI_Semantic_NB_Action
  imports RI_World_Demand_Action
begin

text \<open>The four A-NB forms of FV157. Demand is included here in
its fixed-binder presentation only: it changes the value context and
will be quotiented jointly with its derivative at the DRes layer.\<close>
datatype ri_sem_nb = RISNTau
  | RISNVOut ri_reference ri_value_expression
  | RISNNOut ri_reference ri_reference
  | RISNDemand ri_sem_demand

fun ri_nb_ok :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_nb \<Rightarrow> bool" where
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

end
