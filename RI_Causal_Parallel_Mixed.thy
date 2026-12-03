theory RI_Causal_Parallel_Mixed
  imports RI_Causal_Admin_Closure
begin

text \<open>Selected crossing challenges on a fixed shared chart. The
selected provider packet Packet and the unconsumed common spectator S are
separate. The theorem works with the actual discharge/receive endpoint,
not an arbitrary same-labelled residual. It does not yet invert an
arbitrary routed reduction of F | P into such a selected packet.\<close>
lemma ri_cpar_red_star_right:
  assumes wf: "ri_proc_wf G T F" and run: "ri_red_star k G T P Q"
  shows "ri_red_star k G T (RIPPar F P) (RIPPar F Q)"
  using run
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step A B)
  have edge: "ri_red k G T (RIPPar F A) (RIPPar F B)" by (rule ri_red.ActRight, fact wf, fact step.hyps(2))
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, fact step.IH, fact edge)
qed

lemma ri_cpar_red_star_left:
  assumes wf: "ri_proc_wf G T F" and run: "ri_red_star k G T P Q"
  shows "ri_red_star k G T (RIPPar P F) (RIPPar Q F)"
  using run
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step A B)
  have edge: "ri_red k G T (RIPPar A F) (RIPPar B F)" by (rule ri_red.ActLeft, fact step.hyps(2), fact wf)
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, fact step.IH, fact edge)
qed

lemma ri_cpar_sc_class:
  assumes cp: "ri_config_rep G H T c P" and sc: "ri_sc (ri_chart_env G H c) T P Q"
  shows "ri_config_class G H T c P = ri_config_class G H T c Q"
proof -
  have orb: "ri_config_orbit G H T c P c Q" by (rule ri_config_orbit_sc, fact cp, fact sc)
  show ?thesis by (rule ri_config_class_eq[THEN iffD2], fact cp,
      rule ri_config_orbit_rep(2), fact orb, fact orb)
qed

lemma ri_cpar_red_rep:
  assumes cp: "ri_config_rep G H T c P" and red: "ri_red k (ri_chart_env G H c) T P Q"
  shows "ri_config_rep G H T c Q"
  unfolding ri_config_rep_def
  by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI,
      rule ri_config_rep_chart, fact cp, rule ri_red_subject, fact red)

lemma ri_cpar_star_rep:
  assumes cp: "ri_config_rep G H T c P" and run: "ri_red_star k (ri_chart_env G H c) T P Q"
  shows "ri_config_rep G H T c Q"
  unfolding ri_config_rep_def
  by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI,
      rule ri_config_rep_chart, fact cp, rule ri_red_star_subject,
      rule ri_config_rep_proc, fact cp, fact run)

lemma ri_cpar_selected_source:
  assumes exposed: "ri_sc G T F (RIPPar Packet S)" and p: "ri_proc_wf G T P"
  shows "ri_sc G T (RIPPar F P) (RIPPar S (RIPPar Packet P))"
proof -
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF exposed]]
  have o: "ri_proc_wf G T Packet" by (fact parts[THEN conjunct1])
  have s: "ri_proc_wf G T S" by (fact parts[THEN conjunct2])
  have e: "ri_sc G T F (RIPPar S Packet)"
    by (rule ri_sc.SCTrans, fact exposed, rule ri_sc_par_comm_wf, fact o, fact s)
  have a: "ri_sc G T (RIPPar F P) (RIPPar (RIPPar S Packet) P)" by (rule ri_sc_par_left, fact e, fact p)
  have b: "ri_sc G T (RIPPar (RIPPar S Packet) P) (RIPPar S (RIPPar Packet P))"
    by (rule ri_sc_par_assoc_wf, fact s, fact o, fact p)
  show ?thesis by (rule ri_sc.SCTrans, fact a, fact b)
qed

text \<open>Common reconstruction used by known NIn and VIn. The attacker
completion is a genuine single reduction. The defender is a finite
path, possibly empty. In the empty case the source SC is accounted for
by configuration equality, not counted as an artificial tau.\<close>
lemma ri_cpar_selected_challenge:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and co: "ri_config_rep G H T c Packet" and cs: "ri_config_rep G H T c S"
    and exposed: "ri_sc (ri_chart_env G H c) T F (RIPPar Packet S)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar Packet P)) A"
    and defend: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar Packet Q)) B"
    and related: "R G H T A B"
  shows "\<exists>P' Q'. A = ri_config_class G H T c P' \<and> B = ri_config_class G H T c Q' \<and>
    ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar S Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P')) (ri_config_class G H T c (RIPPar S Q'))"
proof -
  have op: "ri_config_rep G H T c (RIPPar Packet P)" by (rule ri_cpar_rep, fact co, fact cp)
  have oq: "ri_config_rep G H T c (RIPPar Packet Q)" by (rule ri_cpar_rep, fact co, fact cq)
  from ri_sem_tau_rep[OF op, THEN iffD1, OF attack] obtain P' where rp: "ri_red k (ri_chart_env G H c) T (RIPPar Packet P) P'"
    and ae: "A = ri_config_class G H T c P'" by (elim exE conjE)
  from ri_sem_tau_star_rep[OF oq, THEN iffD1, OF defend] obtain Q' where rq: "ri_red_star k (ri_chart_env G H c) T (RIPPar Packet Q) Q'"
    and be: "B = ri_config_class G H T c Q'" by (elim exE conjE)
  have pp: "ri_config_rep G H T c P'" by (rule ri_cpar_red_rep, fact op, fact rp)
  have qq: "ri_config_rep G H T c Q'" by (rule ri_cpar_star_rep, fact oq, fact rq)
  have pre_p: "ri_sc (ri_chart_env G H c) T (RIPPar F P) (RIPPar S (RIPPar Packet P))"
    by (rule ri_cpar_selected_source, fact exposed, rule ri_config_rep_proc, fact cp)
  have pre_q: "ri_sc (ri_chart_env G H c) T (RIPPar F Q) (RIPPar S (RIPPar Packet Q))"
    by (rule ri_cpar_selected_source, fact exposed, rule ri_config_rep_proc, fact cq)
  have ar: "ri_red k (ri_chart_env G H c) T (RIPPar S (RIPPar Packet P)) (RIPPar S P')"
    by (rule ri_red.ActRight, rule ri_config_rep_proc, fact cs, fact rp)
  have attack_end: "ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P')"
    by (rule ri_red.RedCong, fact pre_p, fact ar, rule ri_sc.SCRef, rule ri_red_subject, fact ar)
  have dr: "ri_red_star k (ri_chart_env G H c) T (RIPPar S (RIPPar Packet Q)) (RIPPar S Q')"
    by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cs, fact rq)
  have eq: "ri_config_class G H T c (RIPPar F Q) = ri_config_class G H T c (RIPPar S (RIPPar Packet Q))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cq, fact pre_q)
  have defend_end: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar S Q'))"
    unfolding eq by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact cs, fact oq, fact dr)
  have rel_end: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P')) (ri_config_class G H T c (RIPPar S Q'))"
    by (rule ri_cpar_imageI, fact cs, fact pp, fact qq, fact related[unfolded ae be])
  show ?thesis by (rule exI[where x=P'], rule exI[where x=Q'], rule conjI, fact ae,
      rule conjI, fact be, rule conjI, fact attack_end, rule conjI, fact defend_end, fact rel_end)
qed

text \<open>Known name: the spectator contains the actual selected name
provider, not just a provider with the same subject. The residual class
A is fixed before selecting the defender. No CP premise.\<close>
lemma ri_cpar_mixed_known_input:
  fixes G :: "'d::fs ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cs: "ri_config_rep G H T c S"
    and exposed: "ri_sc (ri_chart_env G H c) T F (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) S)"
    and input: "ri_nin_res_step k G H T (ri_config_class G H T c P) u K C"
    and decl: "ri_ref_kind G H w = Some K" and recv: "ri_known_receive_res G H T K w C A"
    and field: "ri_nwss_nin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>P' Q'. A = ri_config_class G H T c P' \<and>
    ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar S Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P')) (ri_config_class G H T c (RIPPar S Q'))"
proof -
  let ?Packet = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c w) :: 'd ri_proc"
  have wo: "ri_proc_wf (ri_chart_env G H c) T ?Packet"
    by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_target, fact exposed)
  have co: "ri_config_rep G H T c ?Packet" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cf, rule conjI, rule ri_config_rep_chart, fact cf, fact wo)
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact input)
  have cha: "ri_known_challenge G H T u w K (ri_config_class G H T c P) (ri_config_class G H T c (RIPPar ?Packet P))"
    by (rule ri_known_challengeI, fact cp, fact chan, fact decl)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?Packet P)) A"
    by (rule ri_known_challenge_completion, fact input, fact recv, fact cha)
  have ex: "\<exists>A0 B Z. ri_known_receive_res G H T K w C A0 \<and>
    ri_known_challenge G H T u w K (ri_config_class G H T c Q) B \<and>
    ri_sem_tau_star k G H T B Z \<and> R G H T A0 Z"
    using field input decl unfolding ri_nwss_nin_at_def by blast
  from ex obtain A0 B Z where recv0: "ri_known_receive_res G H T K w C A0"
    and chb: "ri_known_challenge G H T u w K (ri_config_class G H T c Q) B"
    and run: "ri_sem_tau_star k G H T B Z" and rel0: "R G H T A0 Z" by (elim exE conjE)
  have eq_a: "A0 = A" by (rule ri_known_receive_res_unique, fact recv0, fact recv)
  have eq_b: "B = ri_config_class G H T c (RIPPar ?Packet Q)"
    by (rule ri_known_challenge_rep, fact chb, fact cq, rule refl)
  have defend: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?Packet Q)) Z" by (fact run[unfolded eq_b])
  have related: "R G H T A Z" by (fact rel0[unfolded eq_a])
  have selected:
    "\<exists>P' Q'. A = ri_config_class G H T c P' \<and>
      Z = ri_config_class G H T c Q' \<and>
      ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P') \<and>
      ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
        (ri_config_class G H T c (RIPPar S Q')) \<and>
      ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P'))
        (ri_config_class G H T c (RIPPar S Q'))"
    by (rule ri_cpar_selected_challenge[where R=R and G=G and H=H and T=T and c=c
          and F=F and P=P and Q=Q and Packet="?Packet" and S=S and k=k and A=A and B=Z],
        fact cf, fact cp, fact cq, fact co, fact cs, fact exposed, fact attack, fact defend, fact related)
  from selected obtain P' Q' where ae: "A = ri_config_class G H T c P'"
    and ze: "Z = ri_config_class G H T c Q'"
    and ar: "ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P')"
    and dr: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar S Q'))"
    and rel_end: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P'))
      (ri_config_class G H T c (RIPPar S Q'))"
    by (elim exE conjE)
  show ?thesis
    by (rule exI[where x=P'], rule exI[where x=Q'], rule conjI, fact ae,
        rule conjI, fact ar, rule conjI, fact dr, fact rel_end)
qed

text \<open>Value input: a fixed indexed demand and its admissible supply.
All packet occurrences are retained (including equal subjects or
payloads); no set of output subjects is used in place of the list.
This proves the positive selected-packet consumer, not its general
provenance from arbitrary SC/Prim/Act/RedCong.\<close>
lemma ri_cpar_mixed_value_input:
  fixes G :: "'d::fs ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cs: "ri_config_rep G H T c S"
    and enum: "distinct zs" "set zs = dom d"
    and exposed: "ri_sc (ri_chart_env G H c) T F (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) S)"
    and input: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d C"
    and supply_ok: "ri_sem_supply_ok G H T d v" and recv: "ri_sem_discharge G H T d v C A"
    and field: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>P' Q'. A = ri_config_class G H T c P' \<and>
    ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar S Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P')) (ri_config_class G H T c (RIPPar S Q'))"
proof -
  let ?Packet = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  have ok: "ri_sem_demand_ok G H T d" by (fact input[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have co: "ri_config_rep G H T c ?Packet"
    by (rule ri_sem_provider_rep, rule ri_config_rep_world, fact cf, rule ri_config_rep_chart, fact cf,
      fact ok, fact supply_ok, fact enum(2))
  have cha: "ri_demand_challenge G H T d v (ri_config_class G H T c P) (ri_config_class G H T c (RIPPar ?Packet P))"
    by (rule ri_demand_challengeI, fact cp, fact ok, fact supply_ok, fact enum(1), fact enum(2))
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?Packet P)) A"
    by (rule ri_demand_challenge_completion, fact input, fact recv, fact cha)
  have ex: "\<exists>A0 B Z. ri_sem_discharge G H T d v C A0 \<and>
    ri_demand_challenge G H T d v (ri_config_class G H T c Q) B \<and>
    ri_sem_tau_star k G H T B Z \<and> R G H T A0 Z"
    using field input supply_ok unfolding ri_nwss_vin_at_def by blast
  from ex obtain A0 B Z where recv0: "ri_sem_discharge G H T d v C A0"
    and chb: "ri_demand_challenge G H T d v (ri_config_class G H T c Q) B"
    and run: "ri_sem_tau_star k G H T B Z" and rel0: "R G H T A0 Z" by (elim exE conjE)
  have eq_a: "A0 = A" by (rule ri_sem_discharge_unique, fact recv0, fact recv)
  have eq_b: "B = ri_config_class G H T c (RIPPar ?Packet Q)"
    by (rule ri_demand_challenge_rep, fact chb, fact cq, rule refl, fact enum(1), fact enum(2))
  have defend: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?Packet Q)) Z" by (fact run[unfolded eq_b])
  have related: "R G H T A Z" by (fact rel0[unfolded eq_a])
  have selected:
    "\<exists>P' Q'. A = ri_config_class G H T c P' \<and>
      Z = ri_config_class G H T c Q' \<and>
      ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P') \<and>
      ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
        (ri_config_class G H T c (RIPPar S Q')) \<and>
      ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P'))
        (ri_config_class G H T c (RIPPar S Q'))"
    by (rule ri_cpar_selected_challenge[where R=R and G=G and H=H and T=T and c=c
          and F=F and P=P and Q=Q and Packet="?Packet" and S=S and k=k and A=A and B=Z],
        fact cf, fact cp, fact cq, fact co, fact cs, fact exposed, fact attack, fact defend, fact related)
  from selected obtain P' Q' where ae: "A = ri_config_class G H T c P'"
    and ze: "Z = ri_config_class G H T c Q'"
    and ar: "ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P')"
    and dr: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar S Q'))"
    and rel_end: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P'))
      (ri_config_class G H T c (RIPPar S Q'))"
    by (elim exE conjE)
  show ?thesis
    by (rule exI[where x=P'], rule exI[where x=Q'], rule conjI, fact ae,
        rule conjI, fact ar, rule conjI, fact dr, fact rel_end)
qed


text \<open>Terminal SC is not an additional transition. If the selected
child residual is represented in two ways, retain the prescribed final
raw endpoint of the original reduction.\<close>
lemma ri_cpar_selected_red_target:
  assumes cs: "ri_config_rep G H T c S" and c0: "ri_config_rep G H T c P0"
    and c1: "ri_config_rep G H T c P1"
    and eq: "ri_config_class G H T c P1 = ri_config_class G H T c P0"
    and red: "ri_red k (ri_chart_env G H c) T U (RIPPar S P1)"
    and post: "ri_sc (ri_chart_env G H c) T (RIPPar S P0) V"
  shows "ri_red k (ri_chart_env G H c) T U V"
    and "ri_config_class G H T c (RIPPar S P1) = ri_config_class G H T c V"
proof -
  have orb: "ri_config_orbit G H T c P1 c P0"
    by (rule ri_config_class_eq[THEN iffD1], fact c1, fact c0, fact eq)
  have sc: "ri_sc (ri_chart_env G H c) T P1 P0"
    by (rule ri_config_orbit_same_chart, fact orb)
  have join: "ri_sc (ri_chart_env G H c) T (RIPPar S P1) (RIPPar S P0)"
    by (rule ri_sc_par_right, rule ri_config_rep_proc, fact cs, fact sc)
  have terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S P1) V"
    by (rule ri_sc.SCTrans, fact join, fact post)
  show "ri_red k (ri_chart_env G H c) T U V"
    by (rule ri_red.RedCong, rule ri_sc.SCRef, rule ri_red_source, fact red, fact red, fact terminal)
  show "ri_config_class G H T c (RIPPar S P1) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cs, fact c1, fact terminal)
qed

end
