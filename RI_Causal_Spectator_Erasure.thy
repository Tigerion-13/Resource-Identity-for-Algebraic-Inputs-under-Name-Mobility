theory RI_Causal_Spectator_Erasure
  imports RI_Causal_All_Residual
begin

text \<open>Erasure of a complete spectator, keeping every other
  occurrence and the prescribed route on the surviving occurrences.
  The erasure is auxiliary, not a reduction or an LTS action.\<close>
lemma ri_all_finite_list:
  assumes "finite A"
  shows "\<exists>xs. distinct xs \<and> set xs = A"
  using assms
proof (induction rule: finite_induct)
  case empty
  show ?case by (rule exI[where x="[]"], simp)
next
  case (insert a A)
  from insert.IH obtain xs where d: "distinct xs" and e: "set xs = A" by (elim exE conjE)
  show ?case by (rule exI[where x="a # xs"], use d e insert.hyps in auto)
qed

lemma ri_all_cuts_left:
  assumes h: "ri_all_cuts G T F ps F0" and wf: "ri_proc_wf G T P"
  shows "ri_all_cuts G T (RIPPar F P) (map (Cons RIBLeft) ps) (RIPPar F0 P)"
  using h
proof (induction ps arbitrary: F F0)
  case Nil
  have eq: "F = F0" by (rule ri_all_cuts_nil_inv[OF Nil.prems])
  have left_wf: "ri_proc_wf G T F0" by (rule ri_all_cuts_typed[OF Nil.prems])
  note fin = ri_proc_wf_finite[OF wf]
  show ?case unfolding eq list.map
    by (rule ri_all_cuts.BCNil,
        rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] left_wf wf])
next
  case (Cons i ps)
  from ri_all_cuts_cons_inv[OF Cons.prems] obtain A where
    first_cut: "ri_all_cut G T F i A" and rest: "ri_all_cuts G T A ps F0"
    by (elim exE conjE)
  have lifted: "ri_all_cut G T (RIPPar F P) (RIBLeft # i) (RIPPar A P)"
    by (rule ri_all_cut_left[OF first_cut wf])
  have tail_cuts: "ri_all_cuts G T (RIPPar A P) (map (Cons RIBLeft) ps) (RIPPar F0 P)"
    by (rule Cons.IH[OF rest])
  show ?case by (simp only: list.map, rule ri_all_cuts.BCCons[OF lifted tail_cuts])
qed

lemma ri_all_spectator_erase:
  assumes h: "ri_all_sc_route G T (RIPPar F P) X c M"
  shows "\<exists>F0 X0 d ps.
    distinct ps \<and> set ps = ri_all_positions F \<and>
    ri_all_cuts G T F ps F0 \<and> ri_sc G T F0 RIPZero \<and>
    ri_all_cuts G T X (map (ri_route_at M \<circ> Cons RIBLeft) ps) X0 \<and>
    ri_all_sc_route G T (RIPPar F0 P) X0 d
      (M - set (map (\<lambda>i. (RIBLeft # i, ri_route_at M (RIBLeft # i))) ps)) \<and>
    ri_sc G T P X0"
proof -
  note wf = ri_completion_wf_par_components[OF ri_sc_source[OF ri_all_sc_route_forget[OF h]]]
  have fp: "finite (ri_all_positions F)" by (rule ri_all_positions_finite, fact wf[THEN conjunct1])
  from ri_all_finite_list[OF fp] obtain ps where dis: "distinct ps" and sp: "set ps = ri_all_positions F" by (elim exE conjE)
  have sub0: "set ps \<subseteq> ri_all_positions F" unfolding sp by (rule subset_refl)
  from ri_all_cuts_total[OF wf[THEN conjunct1] dis sub0] obtain F0 where erase: "ri_all_cuts G T F ps F0"
    by (elim exE)
  have wf0: "ri_proc_wf G T F0" by (rule ri_all_cuts_typed, fact erase)
  have empty: "ri_all_positions F0 = {}" unfolding ri_all_cuts_positions[OF erase] sp by simp
  have zsc: "ri_sc G T F0 RIPZero" by (rule ri_all_positions_empty_sc, fact wf0, fact empty)
  let ?pair = "\<lambda>i. (RIBLeft # i, ri_route_at M (RIBLeft # i))"
  let ?ps = "map ?pair ps"
  have di: "distinct ?ps" using dis by (subst distinct_map) (auto simp: inj_on_def)
  note bij = ri_all_sc_route_bij[OF h]
  have sub: "set ?ps \<subseteq> M"
  proof (rule subsetI)
    fix p assume p: "p \<in> set ?ps"
    from p obtain i where i: "i \<in> set ps" and eq: "p = ?pair i" by auto
    have at: "RIBLeft # i \<in> ri_all_positions (RIPPar F P)"
      using i unfolding sp ri_all_positions_par ri_path_prefix_def by auto
    show "p \<in> M" unfolding eq by (rule ri_route_at_pair, fact bij, fact at)
  qed
  from ri_all_sc_route_cuts_exists[OF h di sub] obtain A X0 d where a: "ri_all_cuts G T (RIPPar F P) (map fst ?ps) A"
    and b: "ri_all_cuts G T X (map snd ?ps) X0" and route: "ri_all_sc_route G T A X0 d (M - set ?ps)" by (elim exE conjE)
  have fs: "map fst ?ps = map (Cons RIBLeft) ps" by (simp add: map_map comp_def)
  have ss: "map snd ?ps = map (ri_route_at M \<circ> Cons RIBLeft) ps" by (simp add: map_map comp_def)
  have ca: "ri_all_cuts G T (RIPPar F P) (map (Cons RIBLeft) ps) (RIPPar F0 P)"
    by (rule ri_all_cuts_left, fact erase, fact wf[THEN conjunct2])
  have eq: "A = RIPPar F0 P" by (rule ri_all_cuts_unique, fact a[unfolded fs], fact ca)
  have left_sc: "ri_sc G T P (RIPPar RIPZero P)"
    by (rule ri_sc.SCSym, rule ri_sc.SCTrans,
      rule ri_sc_par_comm_wf, rule ri_sc_target, fact zsc, fact wf[THEN conjunct2],
      rule ri_sc_par_unit, fact wf[THEN conjunct2])
  have middle: "ri_sc G T (RIPPar RIPZero P) (RIPPar F0 P)"
    by (rule ri_sc_par_left, rule ri_sc.SCSym, fact zsc, fact wf[THEN conjunct2])
  have psc: "ri_sc G T P X0" by (rule ri_sc.SCTrans, fact left_sc,
      rule ri_sc.SCTrans, fact middle, rule ri_all_sc_route_forget, fact route[unfolded eq])
  have pack: "distinct ps \<and> set ps = ri_all_positions F \<and>
    ri_all_cuts G T F ps F0 \<and> ri_sc G T F0 RIPZero \<and>
    ri_all_cuts G T X (map (ri_route_at M \<circ> Cons RIBLeft) ps) X0 \<and>
    ri_all_sc_route G T (RIPPar F0 P) X0 d (M - set ?ps) \<and> ri_sc G T P X0"
    by (rule conjI, fact dis, rule conjI, fact sp, rule conjI, fact erase, rule conjI, fact zsc,
        rule conjI, fact b[unfolded ss], rule conjI, fact route[unfolded eq], fact psc)
  show ?thesis by (rule exI[where x=F0], rule exI[where x=X0], rule exI[where x=d], rule exI[where x=ps], fact pack)
qed

end
