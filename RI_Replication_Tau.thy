theory RI_Replication_Tau
  imports RI_Guard_Prefix_Compatibility
begin

text \<open>Localize the actual primitive using its original selected slots.
The inactive replication template is never a provider or receiver.\<close>
lemma ri_rep_raw_split:
  assumes raw: "ri_red k G T (RIPPar (RIPRep P) F) V"
  shows "(\<exists>Y. ri_red k G T F Y \<and> ri_sc G T (RIPPar (RIPRep P) Y) V) \<or>
    ri_sc G T (RIPPar (RIPRep P) (RIPPar P F)) V"
proof -
  from ri_red_cert_iff[THEN iffD1, OF raw] obtain r where red: "ri_red_cert k G T (RIPPar (RIPRep P) F) V r" by (elim exE)
  from ri_red_cert_normalize[OF red] obtain J U L W p d q where leaf: "ri_red_leaf r = (J,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by (elim exE conjE)
  have split: "(\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j) \<or>
    (\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j)"
  proof -
    have side: "\<And>t i. (t,i) \<in> set (ri_primitive_slots p) \<Longrightarrow>
      (\<exists>j. ri_record_prefix_origin r t i = RIBRight # j) \<or>
      (t = RITagRep \<and> ri_record_prefix_origin r t i = [RIBLeft])"
    proof -
      fix t i
      assume selected: "(t,i) \<in> set (ri_primitive_slots p)"
      let ?o = "ri_record_prefix_origin r t i"
      have pos: "?o \<in> ri_prefix_positions t (RIPPar (RIPRep P) F)"
        by (rule ri_record_prefix_slot_pair(3)[OF red leaf selected])
      from ri_cpar_prefix_partition[OF pos] show
        "(\<exists>j. ?o = RIBRight # j) \<or> (t = RITagRep \<and> ?o = [RIBLeft])"
      proof (elim disjE)
        assume l: "\<exists>j. ?o = RIBLeft # j \<and> j \<in> ri_prefix_positions t (RIPRep P)"
        from l obtain j where origin: "?o = RIBLeft # j"
          and mem: "j \<in> ri_prefix_positions t (RIPRep P)" by (elim exE conjE)
        have tag: "t = RITagRep"
        proof (rule ccontr)
          assume neq: "t \<noteq> RITagRep"
          from mem neq show False by simp
        qed
        have root: "j = []" using mem tag by simp
        have left_root: "?o = [RIBLeft]" by (simp only: origin root)
        show ?thesis by (rule disjI2, rule conjI, fact tag, fact left_root)
      next
        assume rgt: "\<exists>j. ?o = RIBRight # j \<and> j \<in> ri_prefix_positions t F"
        from rgt obtain j where origin: "?o = RIBRight # j" by (elim exE conjE)
        show ?thesis by (rule disjI1, rule exI[where x=j], fact origin)
      qed
    qed
    show ?thesis using side by (cases p) auto
  qed
  from split show ?thesis
  proof (elim disjE)
    assume right: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
    show ?thesis using ri_cpar_actual_internal_right[OF red leaf right] by blast
  next
    assume left: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j"
    from ri_cpar_swap_record[OF red leaf] obtain s where sw: "ri_red_cert k G T (RIPPar F (RIPRep P)) V s"
      and sl: "ri_red_leaf s = ri_red_leaf r"
      and sides: "\<forall>t i j. (t,i) \<in> set (ri_primitive_slots p) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin s t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin s t i = RIBLeft # j)" by (elim exE conjE)
    have sl': "ri_red_leaf s = (J,U,L,W,p)" by (fact sl[unfolded leaf])
    have right: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin s t i = RIBRight # j" using sides left by auto
    from ri_cpar_actual_internal_right[OF sw sl' right] obtain C Y where rr: "ri_red k G T (RIPRep P) Y"
      and terminal: "ri_sc G T (RIPPar F Y) V" by (elim exE conjE)
    note wf = ri_completion_wf_par_components[OF ri_red_source[OF raw]]
    have wp: "ri_proc_wf G T P" by (rule ri_control_rep_body, fact wf[THEN conjunct1])
    have a: "ri_sc G T (RIPPar (RIPRep P) (RIPPar P F)) (RIPPar P (RIPPar (RIPRep P) F))"
      by (rule ri_sc_par_swap_heads, fact wf[THEN conjunct1], fact wp, fact wf[THEN conjunct2])
    have b: "ri_sc G T (RIPPar P (RIPPar (RIPRep P) F)) (RIPPar (RIPPar P (RIPRep P)) F)"
      by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact wp, fact wf[THEN conjunct1], fact wf[THEN conjunct2])
    have c: "ri_sc G T (RIPPar (RIPPar P (RIPRep P)) F) (RIPPar Y F)"
      by (rule ri_sc_par_left, rule ri_control_rep_red, fact rr, fact wf[THEN conjunct2])
    have d: "ri_sc G T (RIPPar Y F) (RIPPar F Y)"
      by (rule ri_sc_par_comm_wf, rule ri_red_subject, fact rr, fact wf[THEN conjunct2])
    show ?thesis by (rule disjI2, rule ri_sc.SCTrans, fact a, rule ri_sc.SCTrans, fact b,
      rule ri_sc.SCTrans, fact c, rule ri_sc.SCTrans, fact d, fact terminal)
  qed
qed

lemma ri_rep_config:
  assumes cp: "ri_config_rep G H T c P"
  shows "ri_config_rep G H T c (RIPRep P)"
proof -
  note wf = ri_config_rep_proc[OF cp]
  note fin = ri_proc_wf_finite[OF wf]
  show ?thesis by (rule ri_causal_rep_from_wf, fact cp, rule ri_proc_wf.WFRep, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact wf)
qed

lemma ri_rep_spawn_step:
  assumes cp: "ri_config_rep G H T c P" and cf: "ri_config_rep G H T c F"
  shows "ri_red k (ri_chart_env G H c) T (RIPPar (RIPRep P) F) (RIPPar (RIPRep P) (RIPPar P F))"
proof -
  let ?E = "ri_chart_env G H c"
  note wp = ri_config_rep_proc[OF cp]
  note wf = ri_config_rep_proc[OF cf]
  note wr = ri_config_rep_proc[OF ri_rep_config[OF cp]]
  have st: "ri_red k ?E T (RIPPar (RIPRep P) F) (RIPPar (RIPPar P (RIPRep P)) F)"
    by (rule ri_red.ActLeft, rule ri_red.Prim, rule ri_prim.Spawn, fact wp, fact wf)
  have a: "ri_sc ?E T (RIPPar (RIPPar P (RIPRep P)) F) (RIPPar P (RIPPar (RIPRep P) F))"
    by (rule ri_sc_par_assoc_wf, fact wp, fact wr, fact wf)
  have b: "ri_sc ?E T (RIPPar P (RIPPar (RIPRep P) F)) (RIPPar (RIPRep P) (RIPPar P F))"
    by (rule ri_sc_par_swap_heads, fact wp, fact wr, fact wf)
  show ?thesis by (rule ri_red.RedCong, rule ri_sc.SCRef, rule ri_config_rep_proc, rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf,
      fact st, rule ri_sc.SCTrans, fact a, fact b)
qed

lemma ri_rep_front_pair:
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPPar P F)) (ri_config_class G H T c (RIPPar Q L))"
proof -
  have a: "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPPar P F)) (ri_config_class G H T c (RIPPar P L))"
    by (rule ri_nwss_equiv_common_par, fact cf, fact cl, fact cp, fact fronts)
  have b: "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPPar L P)) (ri_config_class G H T c (RIPPar L Q))"
    by (rule ri_nwss_equiv_common_par, fact cp, fact cq, fact cl, fact bodies)
  have e1: "ri_config_class G H T c (RIPPar L P) = ri_config_class G H T c (RIPPar P L)"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cl, fact cp, rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cl, rule ri_config_rep_proc, fact cp)
  have e2: "ri_config_class G H T c (RIPPar L Q) = ri_config_class G H T c (RIPPar Q L)"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cl, fact cq, rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cl, rule ri_config_rep_proc, fact cq)
  show ?thesis by (rule ri_nwss_equiv_trans, fact a, fact b[unfolded e1 e2])
qed

text \<open>Strong endpoint theorem: the same replication templates remain
at both endpoints. This is needed when a fresh-input challenge is closed.\<close>
theorem ri_rep_tau_match_components:
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) A"
  shows "\<exists>F' L'. ri_config_rep G H T c F' \<and> ri_config_rep G H T c L' \<and>
    ri_nwss_equiv k G H T (ri_config_class G H T c F') (ri_config_class G H T c L') \<and>
    A = ri_config_class G H T c (RIPPar (RIPRep P) F') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) (ri_config_class G H T c (RIPPar (RIPRep Q) L'))"
proof -
  let ?E = "ri_chart_env G H c"
  note rp = ri_rep_config[OF cp]
  note rq = ri_rep_config[OF cq]
  from ri_sem_tau_rep[OF ri_cpar_rep[OF rp cf], THEN iffD1, OF attack] obtain V where raw: "ri_red k ?E T (RIPPar (RIPRep P) F) V"
    and ae: "A = ri_config_class G H T c V" by (elim exE conjE)
  from ri_rep_raw_split[OF raw] show ?thesis
  proof (elim disjE)
    assume ex: "\<exists>Y. ri_red k ?E T F Y \<and> ri_sc ?E T (RIPPar (RIPRep P) Y) V"
    from ex obtain Y where edge: "ri_red k ?E T F Y" and terminal: "ri_sc ?E T (RIPPar (RIPRep P) Y) V" by (elim exE conjE)
    have cy: "ri_config_rep G H T c Y" by (rule ri_cpar_red_rep, fact cf, fact edge)
    have at: "ri_sem_tau k G H T (ri_config_class G H T c F) (ri_config_class G H T c Y)"
      by (rule ri_sem_tau_rep[THEN iffD2], fact cf, rule exI[where x=Y], rule conjI, fact edge, rule refl)
    from ri_nwss_tau_match[OF ri_nwss_equiv_is_nwss fronts at] obtain Z where run: "ri_sem_tau_star k G H T (ri_config_class G H T c L) Z"
      and rel: "ri_nwss_equiv k G H T (ri_config_class G H T c Y) Z" by (elim exE conjE)
    from ri_sem_tau_star_rep[OF cl, THEN iffD1, OF run] obtain L' where path: "ri_red_star k ?E T L L'"
      and ze: "Z = ri_config_class G H T c L'" by (elim exE conjE)
    have cl': "ri_config_rep G H T c L'" by (rule ri_cpar_star_rep, fact cl, fact path)
    have a: "A = ri_config_class G H T c (RIPPar (RIPRep P) Y)" unfolding ae
      by (rule sym, rule ri_cpar_sc_class, rule ri_cpar_rep, fact rp, fact cy, fact terminal)
    have lifted: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) (ri_config_class G H T c (RIPPar (RIPRep Q) L'))"
      by (rule ri_causal_sem_star_par, fact rq, fact cl, fact cl', fact run[unfolded ze])
    show ?thesis by (rule exI[where x=Y], rule exI[where x=L'], rule conjI, fact cy, rule conjI, fact cl',
      rule conjI, fact rel[unfolded ze], rule conjI, fact a, fact lifted)
  next
    assume sc: "ri_sc ?E T (RIPPar (RIPRep P) (RIPPar P F)) V"
    note cf' = ri_cpar_rep[OF cp cf]
    note cl' = ri_cpar_rep[OF cq cl]
    have rel: "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPPar P F)) (ri_config_class G H T c (RIPPar Q L))"
      by (rule ri_rep_front_pair, fact cp, fact cq, fact cf, fact cl, fact bodies, fact fronts)
    have a: "A = ri_config_class G H T c (RIPPar (RIPRep P) (RIPPar P F))" unfolding ae
      by (rule sym, rule ri_cpar_sc_class, rule ri_cpar_rep, fact rp, fact cf', fact sc)
    have step: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) (ri_config_class G H T c (RIPPar (RIPRep Q) (RIPPar Q L)))"
      by (rule ri_sem_tau_rep[THEN iffD2], rule ri_cpar_rep, fact rq, fact cl,
        rule exI[where x="RIPPar (RIPRep Q) (RIPPar Q L)"], rule conjI, rule ri_rep_spawn_step, fact cq, fact cl, rule refl)
    show ?thesis by (rule exI[where x="RIPPar P F"], rule exI[where x="RIPPar Q L"], rule conjI, fact cf', rule conjI, fact cl',
      rule conjI, fact rel, rule conjI, fact a, rule ri_sem_tau_star_one, fact step)
  qed
qed

end
