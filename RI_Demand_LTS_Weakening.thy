theory RI_Demand_LTS_Weakening
  imports RI_Demand_Name_Extension
begin

text \<open>A finite derivation admits extension outside a finite set of
restriction representatives. The final theorem removes this avoidance
set by a name-only swap fixing the entire demand and both endpoints.\<close>
definition ri_demand_finite_extension :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_demand \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_demand_finite_extension k G T P d Q \<longleftrightarrow>
    (\<exists>F. finite F \<and> dom G \<subseteq> F \<and>
      (\<forall>n K. n \<notin> F \<longrightarrow> ri_lts k (G(n := Some K)) T P (RIADemand d) Q))"

lemma ri_demand_finite_extensionI:
  assumes fin: "finite F" and sub: "dom G \<subseteq> F"
    and at: "\<And>n K. n \<notin> F \<Longrightarrow> ri_lts k (G(n := Some K)) T P (RIADemand d) Q"
  shows "ri_demand_finite_extension k G T P d Q"
  unfolding ri_demand_finite_extension_def
  by (rule exI[where x=F], rule conjI, fact fin, rule conjI, fact sub, intro allI impI, rule at, assumption)

lemma ri_demand_finite_extension_vin:
  fixes G :: "'d::fs ri_nctx"
  assumes dim: "ri_input_dim G e D" and xf: "x \<notin> dom T" and inj: "inj_on z (ri_resources k e)"
    and fresh: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and graph: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
    and form: "ri_lts_ok G T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q"
  shows "ri_demand_finite_extension k G T (RIPVIn e x P) (ri_canonical_demand k e z) Q"
proof (rule ri_demand_finite_extensionI[where F="dom G"])
  show "finite (dom G)" by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_lts_ok_source, fact form)
  show "dom G \<subseteq> dom G" by (rule subset_refl)
  fix n K assume nf: "n \<notin> dom G"
  show "ri_lts k (G(n := Some K)) T (RIPVIn e x P) (RIADemand (ri_canonical_demand k e z)) Q"
    by (rule ri_demand_extend_vin, fact dim, fact xf, fact inj, fact fresh, fact graph, fact form, fact nf)
qed

lemma ri_demand_finite_extension_par:
  fixes G :: "'d::fs ri_nctx"
  assumes child: "ri_demand_finite_extension k G T P d A" and qw: "ri_proc_wf G T Q"
    and bn: "ri_action_bn (RIADemand d :: 'd ri_action) \<inter> ri_proc_names Q = {}"
    and bv: "ri_action_bv (RIADemand d :: 'd ri_action) \<inter> ri_proc_vars Q = {}"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand d) (RIPPar A Q)"
  shows "ri_demand_finite_extension k G T (RIPPar P Q) d (RIPPar A Q)"
proof -
  from child obtain F where fin: "finite F" and sub: "dom G \<subseteq> F"
    and all_at: "\<forall>n K. n \<notin> F \<longrightarrow> ri_lts k (G(n := Some K)) T P (RIADemand d) A"
    unfolding ri_demand_finite_extension_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_demand_finite_extensionI[OF fin sub])
    fix n K assume out_at: "n \<notin> F"
    have nf: "n \<notin> dom G" using sub out_at by blast
    have st: "ri_lts k (G(n := Some K)) T P (RIADemand d) A" using all_at out_at by blast
    show "ri_lts k (G(n := Some K)) T (RIPPar P Q) (RIADemand d) (RIPPar A Q)"
      by (rule ri_lts.LPar, fact st, rule ri_owner_weaken_one, fact qw, fact nf,
          fact bn, fact bv, rule ri_demand_formation_extend_name, fact form, fact nf)
  qed
qed

lemma ri_demand_finite_extension_res:
  fixes G :: "'d::fs ri_nctx"
  assumes child: "ri_demand_finite_extension k (G(m := Some L)) T P d A"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and mf: "m \<notin> dom G"
    and no: "m \<notin> ri_action_names (RIADemand d :: 'd ri_action)"
    and form: "ri_lts_ok G T (RIPNew m L P) (RIADemand d) (RIPNew m L A)"
  shows "ri_demand_finite_extension k G T (RIPNew m L P) d (RIPNew m L A)"
proof -
  from child obtain F where fin: "finite F" and sub: "dom (G(m := Some L)) \<subseteq> F"
    and all_at: "\<forall>n K. n \<notin> F \<longrightarrow> ri_lts k ((G(m := Some L))(n := Some K)) T P (RIADemand d) A"
    unfolding ri_demand_finite_extension_def by (elim exE conjE)
  have sub_small: "dom G \<subseteq> F" using sub unfolding ri_scope_dom_update by blast
  have mF: "m \<in> F" by (rule subsetD[OF sub], unfold ri_scope_dom_update, rule insertI1)
  show ?thesis
  proof (rule ri_demand_finite_extensionI[OF fin sub_small])
    fix n K assume out_at: "n \<notin> F"
    have nf: "n \<notin> dom G" using sub_small out_at by blast
    have mn: "m \<noteq> n" using mF out_at by auto
    have mf_big: "m \<notin> dom (G(n := Some K))" using mf mn unfolding ri_scope_dom_update by simp
    have comm_at: "(G(m := Some L))(n := Some K) = (G(n := Some K))(m := Some L)"
      by (rule ri_sc_update_comm, fact mn)
    have st: "ri_lts k ((G(m := Some L))(n := Some K)) T P (RIADemand d) A" using all_at out_at by blast
    show "ri_lts k (G(n := Some K)) T (RIPNew m L P) (RIADemand d) (RIPNew m L A)"
      by (rule ri_lts.LRes, rule ri_ctx_update_finite, fact fg, fact ft, fact mf_big, fact st[unfolded comm_at],
          fact no, rule ri_demand_formation_extend_name, fact form, fact nf)
  qed
qed

lemma ri_demand_finite_extension_cong:
  fixes G :: "'d::fs ri_nctx"
  assumes child: "ri_demand_finite_extension k G T P0 d Q0"
    and pre: "ri_sc G T P P0" and post: "ri_sc G (ri_demand_target G T d) Q0 Q"
    and form: "ri_lts_ok G T P (RIADemand d) Q"
  shows "ri_demand_finite_extension k G T P d Q"
proof -
  from child obtain F where fin: "finite F" and sub: "dom G \<subseteq> F"
    and all_at: "\<forall>n K. n \<notin> F \<longrightarrow> ri_lts k (G(n := Some K)) T P0 (RIADemand d) Q0"
    unfolding ri_demand_finite_extension_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_demand_finite_extensionI[OF fin sub])
    fix n K assume out_at: "n \<notin> F"
    have nf: "n \<notin> dom G" using sub out_at by blast
    have st: "ri_lts k (G(n := Some K)) T P0 (RIADemand d) Q0" using all_at out_at by blast
    have tgt_eq: "ri_demand_target (G(n := Some K)) T d = ri_demand_target G T d"
      by (rule ri_demand_target_extend_name, rule ri_lts_ok_demand_ok, fact form, fact nf)
    have post_big: "ri_sc (G(n := Some K)) (ri_demand_target (G(n := Some K)) T d) Q0 Q"
      unfolding tgt_eq by (rule ri_demand_sc_extend_name, fact post, fact nf)
    show "ri_lts k (G(n := Some K)) T P (RIADemand d) Q"
      by (rule ri_lts.LCong, rule ri_demand_sc_extend_name, fact pre, fact nf, fact st,
          unfold ri_action_nctx.simps ri_action_vctx.simps, fact post_big,
          rule ri_demand_formation_extend_name, fact form, fact nf)
  qed
qed

lemma ri_demand_finite_extension_fill:
  fixes G :: "'d::fs ri_nctx"
  assumes child: "ri_demand_finite_extension k G T P d A"
    and st: "ri_lts k G T P (RIADemand d) A"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc_at: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) A R"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
  shows "ri_demand_finite_extension k G T (RIPPar P Q) (ri_demand_restrict d (dom d - set js)) (RIPPar R Q')"
proof -
  from child obtain F where fin: "finite F" and sub: "dom G \<subseteq> F"
    and all_at: "\<forall>n K. n \<notin> F \<longrightarrow> ri_lts k (G(n := Some K)) T P (RIADemand d) A"
    unfolding ri_demand_finite_extension_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_demand_finite_extensionI[OF fin sub])
    fix n K assume out_at: "n \<notin> F"
    have nf: "n \<notin> dom G" using sub out_at by blast
    have child_big: "ri_lts k (G(n := Some K)) T P (RIADemand d) A" using all_at out_at by blast
    show "ri_lts k (G(n := Some K)) T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
      by (rule ri_demand_extend_fill, fact st, fact child_big, fact dist, fact ne, fact proper,
          fact pay, fact sc_at, fact graph, fact form, fact nf)
  qed
qed

lemma ri_lts_demand_finite_extension_aux:
  assumes st: "ri_lts k G T P l Q" and eq_at: "l = RIADemand d"
  shows "ri_demand_finite_extension k G T P d Q"
  using st eq_at
proof (induction arbitrary: d rule: ri_lts.induct)
  case LNIn then show ?case by simp
next
  case LVIn
  note child = ri_demand_finite_extension_vin[OF LVIn.hyps]
  note deq = LVIn.prems[unfolded ri_action.inject]
  show ?case by (fact child[unfolded deq])
next
  case LVOut then show ?case by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  show ?case by (rule ri_demand_finite_extension_par, rule LPar.IH, fact LPar.prems,
      fact LPar.hyps(2), fact LPar.hyps(3)[unfolded LPar.prems], fact LPar.hyps(4)[unfolded LPar.prems], fact LPar.hyps(5)[unfolded LPar.prems])
next
  case LRes
  show ?case by (rule ri_demand_finite_extension_res, rule LRes.IH, fact LRes.prems,
      fact LRes.hyps(1), fact LRes.hyps(2), fact LRes.hyps(3), fact LRes.hyps(5)[unfolded LRes.prems], fact LRes.hyps(6)[unfolded LRes.prems])
next
  case LOpen then show ?case by simp
next
  case LCong
  show ?case by (rule ri_demand_finite_extension_cong, rule LCong.IH, fact LCong.prems,
      fact LCong.hyps(1), fact LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps], fact LCong.hyps(4)[unfolded LCong.prems])
next
  case LTau then show ?case by simp
next
  case LVFill
  note child = ri_demand_finite_extension_fill[OF LVFill.IH[OF refl] LVFill.hyps]
  note deq = LVFill.prems[unfolded ri_action.inject]
  show ?case by (fact child[unfolded deq])
qed

lemma ri_demand_swap_fixed:
  assumes ok: "ri_demand_ok G T d" and af: "a \<notin> dom G" and bf: "b \<notin> dom G"
  shows "ri_demand_move (atom a \<rightleftharpoons> atom b) d = d"
proof (rule ext)
  fix z :: ri_vvar
  let ?p = "(atom a \<rightleftharpoons> atom b)"
  have pz: "?p \<bullet> z = z" using ri_name_only_swap[where a=a and b=b] unfolding ri_name_only_perm_def by blast
  have eq_at: "ri_demand_move ?p d z = map_option (\<lambda>c. ?p \<bullet> c) (d z)"
    by (fact ri_demand_move_at[where p="?p" and d=d and z=z, unfolded pz])
  show "ri_demand_move ?p d z = d z"
  proof (cases "d z")
    case None
    show ?thesis by (simp add: eq_at None)
  next
    case (Some c)
    have mem: "c \<in> ri_demand_subjects d" unfolding ri_demand_subjects_def
      by (rule CollectI, rule exI[where x=z], fact Some)
    have hit: "c \<in> dom G" by (rule subsetD[OF ri_demand_subjects_declared[OF ok] mem])
    have ca: "c \<noteq> a" using hit af by auto
    have cb: "c \<noteq> b" using hit bf by auto
    have pc: "?p \<bullet> c = c" by (rule ri_public_name_swap_fixed, fact ca, fact cb)
    show ?thesis by (simp add: eq_at Some pc)
  qed
qed

lemma ri_lts_demand_weaken_one:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_lts k G T P (RIADemand d) Q" and nf: "n \<notin> dom G"
  shows "ri_lts k (G(n := Some K)) T P (RIADemand d) Q"
proof -
  have ext_at: "ri_demand_finite_extension k G T P d Q" by (rule ri_lts_demand_finite_extension_aux, fact st, rule refl)
  from ext_at obtain F where fin: "finite F" and sub: "dom G \<subseteq> F"
    and all_at: "\<forall>e L. e \<notin> F \<longrightarrow> ri_lts k (G(e := Some L)) T P (RIADemand d) Q"
    unfolding ri_demand_finite_extension_def by (elim exE conjE)
  have fin_atoms: "finite (atom ` (insert n F))" using fin by simp
  obtain e :: ri_name where outside_at: "atom e \<notin> atom ` (insert n F)" by (rule obtain_at_base[OF fin_atoms])
  have eF: "e \<notin> F" using outside_at by auto
  have ef: "e \<notin> dom G" using sub eF by blast
  have child: "ri_lts k (G(e := Some K)) T P (RIADemand d) Q" using all_at eF by blast
  let ?p = "(atom e \<rightleftharpoons> atom n)"
  note pw = ri_lts_source[OF st]
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps]
  note fin_at = ri_proc_wf_finite[OF pw]
  note fixed_at = ri_name_swap_outer[OF fin_at[THEN conjunct1] fin_at[THEN conjunct2] ef nf]
  have pe: "?p \<bullet> e = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env_eq: "?p \<bullet> (G(e := Some K)) = G(n := Some K)" by (simp only: ri_ctx_update_perm fixed_at(1) pe)
  have pfix: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, fact pw, fact ef, fact nf)
  have qfix: "?p \<bullet> Q = Q" by (rule ri_name_swap_proc_fixed, fact qw, fact ef, fact nf)
  have dfix: "ri_demand_move ?p d = d" by (rule ri_demand_swap_fixed, rule ri_lts_demand_ok, fact st, fact ef, fact nf)
  have moved: "ri_lts k (?p \<bullet> (G(e := Some K))) (?p \<bullet> T) (?p \<bullet> P)
      (ri_action_move ?p (RIADemand d)) (?p \<bullet> Q)"
    by (rule ri_lts_move_forward, fact child)
  show ?thesis by (fact moved[unfolded env_eq fixed_at(2) pfix qfix ri_action_move.simps dfix])
qed

end
