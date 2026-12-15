theory RI_Process_LTS
  imports RI_Process_Actions
begin

text \<open>FV157 Fig. Process labelled transition system, on raw action
representatives. Each rule has an explicit typed endpoint premise. The
paper already requires typed endpoints at Action-Target; this is a
formation check, not an extra transition rule. Par uses the displayed
orientation; the other orientation is via Cong. V-Fill uses exactly a
nonempty proper subset and an actual capture-avoiding substitution graph.
The full residual alpha quotient, rule equivariance and general demand
completion/decomposition are not asserted here.\<close>
definition ri_lts_ok where
  "ri_lts_ok G T P l Q \<longleftrightarrow>
    ri_proc_wf G T P \<and> ri_action_wf G T l \<and>
    ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) Q"

lemma ri_lts_ok_source:
  "ri_lts_ok G T P l Q \<Longrightarrow> ri_proc_wf G T P"
  unfolding ri_lts_ok_def by (rule conjunct1)
lemma ri_lts_ok_label:
  "ri_lts_ok G T P l Q \<Longrightarrow> ri_action_wf G T l"
  unfolding ri_lts_ok_def by (rule conjunct2[THEN conjunct1])
lemma ri_lts_ok_target:
  "ri_lts_ok G T P l Q \<Longrightarrow> ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) Q"
  unfolding ri_lts_ok_def by (rule conjunct2[THEN conjunct2])

inductive ri_lts :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_action \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  LNIn: "G a = Some RINameKind \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P \<Longrightarrow>
    ri_lts k G T (RIPNIn a n K P) (RIANIn a n K) P"
| LVIn: "ri_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow>
    inj_on z (ri_resources k e) \<Longrightarrow> z ` ri_resources k e \<inter> insert x (dom T) = {} \<Longrightarrow>
    ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q \<Longrightarrow>
    ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q \<Longrightarrow>
    ri_lts k G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q"
| LVOut: "G a = Some (RIValueKind D) \<Longrightarrow> ri_value_adm T v D \<Longrightarrow>
    ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero \<Longrightarrow>
    ri_lts k G T (RIPVOut a v) (RIAVOut a v) RIPZero"
| LNOut: "G a = Some RINameKind \<Longrightarrow> G b = Some K \<Longrightarrow>
    ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero \<Longrightarrow>
    ri_lts k G T (RIPNOut a b) (RIANOut a b) RIPZero"
| LPar: "ri_lts k G T P l P' \<Longrightarrow> ri_proc_wf G T Q \<Longrightarrow>
    ri_action_bn l \<inter> ri_proc_names Q = {} \<Longrightarrow>
    ri_action_bv l \<inter> ri_proc_vars Q = {} \<Longrightarrow>
    ri_lts_ok G T (RIPPar P Q) l (RIPPar P' Q) \<Longrightarrow>
    ri_lts k G T (RIPPar P Q) l (RIPPar P' Q)"
| LRes: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    ri_lts k (G(n := Some K)) T P l P' \<Longrightarrow> n \<notin> ri_action_names l \<Longrightarrow>
    ri_lts_ok G T (RIPNew n K P) l (RIPNew n K P') \<Longrightarrow>
    ri_lts k G T (RIPNew n K P) l (RIPNew n K P')"
| LOpen: "n \<notin> dom G \<Longrightarrow> a \<noteq> n \<Longrightarrow>
    ri_lts k (G(n := Some K)) T P (RIANOut a n) P' \<Longrightarrow>
    ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) P' \<Longrightarrow>
    ri_lts k G T (RIPNew n K P) (RIABOut a n K) P'"
| LCong: "ri_sc G T P P0 \<Longrightarrow> ri_lts k G T P0 l P1 \<Longrightarrow>
    ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) P1 Q \<Longrightarrow>
    ri_lts_ok G T P l Q \<Longrightarrow> ri_lts k G T P l Q"
| LTau: "ri_red k G T P Q \<Longrightarrow> ri_lts_ok G T P RITau Q \<Longrightarrow> ri_lts k G T P RITau Q"
| LVFill: "ri_lts k G T P (RIADemand d) P' \<Longrightarrow>
    distinct js \<Longrightarrow> set js \<noteq> {} \<Longrightarrow> set js \<subset> dom d \<Longrightarrow>
    ri_demand_assignment G T (ri_demand_restrict d (set js)) u \<Longrightarrow>
    ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q') \<Longrightarrow>
    ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R \<Longrightarrow>
    ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') \<Longrightarrow>
    ri_lts k G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"

lemma ri_lts_formation:
  assumes s: "ri_lts k G T P l Q"
  shows "ri_lts_ok G T P l Q"
  using s by (induction rule: ri_lts.induct) assumption+

lemma ri_lts_source:
  "ri_lts k G T P l Q \<Longrightarrow> ri_proc_wf G T P"
  by (rule ri_lts_ok_source, rule ri_lts_formation, assumption)
lemma ri_lts_label:
  "ri_lts k G T P l Q \<Longrightarrow> ri_action_wf G T l"
  by (rule ri_lts_ok_label, rule ri_lts_formation, assumption)
lemma ri_lts_subject:
  "ri_lts k G T P l Q \<Longrightarrow> ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) Q"
  by (rule ri_lts_ok_target, rule ri_lts_formation, assumption)

lemma ri_red_lts_tau:
  assumes r: "ri_red k G T P Q"
  shows "ri_lts k G T P RITau Q"
proof -
  have p: "ri_proc_wf G T P" by (rule ri_red_source, rule r)
  have q: "ri_proc_wf G T Q" by (rule ri_red_subject, rule r)
  have ok: "ri_lts_ok G T P RITau Q" unfolding ri_lts_ok_def by (simp add: p q)
  show ?thesis by (rule ri_lts.LTau, rule r, rule ok)
qed

lemma ri_lts_tau_reflection_aux:
  assumes step: "ri_lts k G T P l Q"
  shows "l = RITau \<longrightarrow> ri_red k G T P Q"
  using step
proof (induction rule: ri_lts.induct)
  case LNIn show ?case by simp
next
  case LVIn show ?case by simp
next
  case LVOut show ?case by simp
next
  case LNOut show ?case by simp
next
  case LPar then show ?case by (auto intro: ri_red.ActLeft)
next
  case (LRes G0 T0 n0 k0 K0 P0 l0 P1)
  show ?case
  proof (rule impI)
    assume eq: "l0 = RITau"
    have body: "ri_red k0 (G0(n0 := Some K0)) T0 P0 P1"
      by (rule mp, rule LRes.IH, rule eq)
    show "ri_red k0 G0 T0 (RIPNew n0 K0 P0) (RIPNew n0 K0 P1)"
      by (rule ri_red.ActNew, rule LRes.hyps(1), rule LRes.hyps(2), rule LRes.hyps(3), rule body)
  qed
next
  case LOpen show ?case by simp
next
  case LCong then show ?case by (auto intro: ri_red.RedCong)
next
  case LTau then show ?case by simp
next
  case LVFill show ?case by simp
qed

lemma ri_lts_tau_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  shows "ri_lts k G T P RITau Q \<longleftrightarrow> ri_red k G T P Q"
proof (rule iffI)
  assume s: "ri_lts k G T P RITau Q"
  have h: "(RITau :: 'd ri_action) = RITau \<longrightarrow> ri_red k G T P Q"
    by (rule ri_lts_tau_reflection_aux[where k=k and G=G and T=T and P=P and Q=Q and l="RITau :: 'd ri_action"], rule s)
  show "ri_red k G T P Q" by (rule mp, rule h, rule refl)
next
  assume r: "ri_red k G T P Q"
  show "ri_lts k G T P RITau Q" by (rule ri_red_lts_tau, rule r)
qed

lemma ri_lts_canonical_vin_exists:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and dim: "ri_input_dim G e D"
    and x: "x \<notin> dom T" and wf: "ri_proc_wf G (T(x := Some D)) P"
  shows "\<exists>z Q. inj_on z (ri_resources k e) \<and> z ` ri_resources k e \<inter> insert x (dom T) = {} \<and>
    ri_lts k G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q"
proof -
  obtain z where inj: "inj_on z (ri_resources k e)" and fresh: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    using ri_canonical_demand_fresh_exists[where k=k and e=e and x=x and T=T, OF ft] by (elim exE conjE)
  let ?d = "ri_canonical_demand k e z"
  have ex: "\<exists>Q. ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T ?d) id
    (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
    by (rule ri_canonical_receive_exists, rule dim, rule ft, rule inj, rule fresh, rule wf)
  obtain Q where sub: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T ?d) id
    (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q" using ex by (elim exE)
  have fr: "z ` ri_resources k e \<inter> dom T = {}" using fresh by auto
  have ok: "ri_demand_ok G T ?d" by (rule ri_canonical_demand_ok, rule dim, rule inj, rule fr)
  have ne: "dom ?d \<noteq> {}" by (rule ri_canonical_demand_nonempty)
  have src: "ri_proc_wf G T (RIPVIn e x P)"
    by (rule ri_proc_wf.WFVIn, rule fg, rule ft, rule dim, rule x, rule wf)
  have dst: "ri_proc_wf G (ri_demand_target G T ?d) Q" by (rule ri_proc_subst_target, rule sub)
  have form: "ri_lts_ok G T (RIPVIn e x P) (RIADemand ?d) Q"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, rule src, rule conjI, rule conjI, rule ok, rule ne, rule dst)
  have step: "ri_lts k G T (RIPVIn e x P) (RIADemand ?d) Q"
    by (rule ri_lts.LVIn, rule dim, rule x, rule inj, rule fresh, rule sub, rule form)
  show ?thesis by (rule exI[where x=z], rule exI[where x=Q], rule conjI, rule inj, rule conjI, rule fresh, rule step)
qed

end
