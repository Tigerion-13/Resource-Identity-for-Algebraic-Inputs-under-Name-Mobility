theory RI_Causal_Context_Erasure
  imports RI_Causal_Spectator_Erasure
begin

lemma ri_all_plug_positions:
  "ri_all_positions (ri_act_plug C B) = ri_all_positions (ri_act_plug C RIPZero) \<union>
     ri_path_prefix (ri_active_address C) (ri_all_positions B)"
proof (induction C)
  case Nil
  show ?case by (simp add: ri_path_prefix_def)
next
  case (Cons f C)
  show ?case by (cases f) (auto simp: ri_all_positions_par ri_all_positions_new
    ri_path_prefix_def Cons.IH)
qed

lemma ri_all_plug_positions_disjoint:
  "ri_all_positions (ri_act_plug C RIPZero) \<inter>
     ri_path_prefix (ri_active_address C) (ri_all_positions B) = {}"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case using Cons.IH by (cases f) (auto simp: ri_all_positions_par ri_all_positions_new ri_path_prefix_def)
qed

text \<open>The cut is outside the hole. The very same modified context
  works for every well-formed hole, including the receive result.
  Restriction frames, their names and kinds, and the hole environment
  are untouched. No common-context premise is imposed on the SC.\<close>
lemma ri_all_context_cut:
  assumes ctx: "ri_act_wf G T C H U"
    and at: "i \<in> ri_all_positions (ri_act_plug C RIPZero)"
  shows "\<exists>C'. ri_act_wf G T C' H U \<and> ri_active_address C' = ri_active_address C \<and>
    (\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cut G T (ri_act_plug C B) i (ri_act_plug C' B))"
  using ctx at
proof (induction arbitrary: i rule: ri_act_wf.induct)
  case AHole
  show ?case using AHole.prems by simp
next
  case (ALeft G T C H U S)
  have split: "(\<exists>j. i = RIBLeft # j \<and> j \<in> ri_all_positions (ri_act_plug C RIPZero)) \<or>
    (\<exists>j. i = RIBRight # j \<and> j \<in> ri_all_positions S)"
    using ALeft.prems by (auto simp: ri_all_positions_par ri_path_prefix_def)
  from split show ?case
  proof (rule disjE)
    assume ex: "\<exists>j. i = RIBLeft # j \<and> j \<in> ri_all_positions (ri_act_plug C RIPZero)"
    from ex obtain j where ix: "i = RIBLeft # j" and j: "j \<in> ri_all_positions (ri_act_plug C RIPZero)" by (elim exE conjE)
    from ALeft.IH[OF j] obtain D where dc: "ri_act_wf G T D H U" and addr: "ri_active_address D = ri_active_address C"
      and hole_cuts: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cut G T (ri_act_plug C B) j (ri_act_plug D B)" by (elim exE conjE)
    have wf: "ri_act_wf G T (RIAParL S # D) H U" by (rule ri_act_wf.ALeft, fact dc, fact ALeft.hyps(2))
    have lift: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cut G T
      (ri_act_plug (RIAParL S # C) B) i (ri_act_plug (RIAParL S # D) B)"
    proof (intro allI impI)
      fix B assume w: "ri_proc_wf H U B"
      have cut: "ri_all_cut G T (ri_act_plug C B) j (ri_act_plug D B)" by (rule mp, rule hole_cuts[THEN spec], fact w)
      show "ri_all_cut G T (ri_act_plug (RIAParL S # C) B) i (ri_act_plug (RIAParL S # D) B)"
        unfolding ix ri_act_plug.simps by (rule ri_all_cut_left, fact cut, fact ALeft.hyps(2))
    qed
    show ?thesis by (rule exI[where x="RIAParL S # D"], rule conjI, fact wf, rule conjI, simp only: ri_active_address.simps addr, fact lift)
  next
    assume ex: "\<exists>j. i = RIBRight # j \<and> j \<in> ri_all_positions S"
    from ex obtain j where ix: "i = RIBRight # j" and j: "j \<in> ri_all_positions S" by (elim exE conjE)
    from ri_all_cut_exists[OF ALeft.hyps(2) j] obtain S' where cut: "ri_all_cut G T S j S'" by (elim exE)
    have wf: "ri_act_wf G T (RIAParL S' # C) H U" by (rule ri_act_wf.ALeft, fact ALeft.hyps(1), rule ri_all_cut_typed, fact cut)
    have lift: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cut G T
      (ri_act_plug (RIAParL S # C) B) i (ri_act_plug (RIAParL S' # C) B)"
    proof (intro allI impI)
      fix B assume w: "ri_proc_wf H U B"
      have plug: "ri_proc_wf G T (ri_act_plug C B)" by (rule ri_act_plug_wf, fact ALeft.hyps(1), fact w)
      show "ri_all_cut G T (ri_act_plug (RIAParL S # C) B) i (ri_act_plug (RIAParL S' # C) B)"
        unfolding ix ri_act_plug.simps by (rule ri_all_cut_right, fact cut, fact plug)
    qed
    show ?thesis by (rule exI[where x="RIAParL S' # C"], rule conjI, fact wf, rule conjI, simp only: ri_active_address.simps, fact lift)
  qed
next
  case (ARight G T S C H U)
  have split: "(\<exists>j. i = RIBLeft # j \<and> j \<in> ri_all_positions S) \<or>
    (\<exists>j. i = RIBRight # j \<and> j \<in> ri_all_positions (ri_act_plug C RIPZero))"
    using ARight.prems by (auto simp: ri_all_positions_par ri_path_prefix_def)
  from split show ?case
  proof (rule disjE)
    assume ex: "\<exists>j. i = RIBLeft # j \<and> j \<in> ri_all_positions S"
    from ex obtain j where ix: "i = RIBLeft # j" and j: "j \<in> ri_all_positions S" by (elim exE conjE)
    from ri_all_cut_exists[OF ARight.hyps(1) j] obtain S' where cut: "ri_all_cut G T S j S'" by (elim exE)
    have wf: "ri_act_wf G T (RIAParR S' # C) H U" by (rule ri_act_wf.ARight, rule ri_all_cut_typed, fact cut, fact ARight.hyps(2))
    have lift: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cut G T
      (ri_act_plug (RIAParR S # C) B) i (ri_act_plug (RIAParR S' # C) B)"
    proof (intro allI impI)
      fix B assume w: "ri_proc_wf H U B"
      have plug: "ri_proc_wf G T (ri_act_plug C B)" by (rule ri_act_plug_wf, fact ARight.hyps(2), fact w)
      show "ri_all_cut G T (ri_act_plug (RIAParR S # C) B) i (ri_act_plug (RIAParR S' # C) B)"
        unfolding ix ri_act_plug.simps by (rule ri_all_cut_left, fact cut, fact plug)
    qed
    show ?thesis by (rule exI[where x="RIAParR S' # C"], rule conjI, fact wf, rule conjI, simp only: ri_active_address.simps, fact lift)
  next
    assume ex: "\<exists>j. i = RIBRight # j \<and> j \<in> ri_all_positions (ri_act_plug C RIPZero)"
    from ex obtain j where ix: "i = RIBRight # j" and j: "j \<in> ri_all_positions (ri_act_plug C RIPZero)" by (elim exE conjE)
    from ARight.IH[OF j] obtain D where dc: "ri_act_wf G T D H U" and addr: "ri_active_address D = ri_active_address C"
      and hole_cuts: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cut G T (ri_act_plug C B) j (ri_act_plug D B)" by (elim exE conjE)
    have wf: "ri_act_wf G T (RIAParR S # D) H U" by (rule ri_act_wf.ARight, fact ARight.hyps(1), fact dc)
    have lift: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cut G T
      (ri_act_plug (RIAParR S # C) B) i (ri_act_plug (RIAParR S # D) B)"
    proof (intro allI impI)
      fix B assume w: "ri_proc_wf H U B"
      have cut: "ri_all_cut G T (ri_act_plug C B) j (ri_act_plug D B)" by (rule mp, rule hole_cuts[THEN spec], fact w)
      show "ri_all_cut G T (ri_act_plug (RIAParR S # C) B) i (ri_act_plug (RIAParR S # D) B)"
        unfolding ix ri_act_plug.simps by (rule ri_all_cut_right, fact cut, fact ARight.hyps(1))
    qed
    show ?thesis by (rule exI[where x="RIAParR S # D"], rule conjI, fact wf, rule conjI, simp only: ri_active_address.simps addr, fact lift)
  qed
next
  case (ANew G T n K C H U)
  from ANew.prems obtain j where ix: "i = RIBBody # j" and j: "j \<in> ri_all_positions (ri_act_plug C RIPZero)"
    by (auto simp: ri_all_positions_new ri_path_prefix_def)
  from ANew.IH[OF j] obtain D where dc: "ri_act_wf (G(n := Some K)) T D H U"
    and addr: "ri_active_address D = ri_active_address C"
    and hole_cuts: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cut (G(n := Some K)) T (ri_act_plug C B) j (ri_act_plug D B)" by (elim exE conjE)
  have wf: "ri_act_wf G T (RIANew n K # D) H U" by (rule ri_act_wf.ANew, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), fact dc)
  have lift: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cut G T
    (ri_act_plug (RIANew n K # C) B) i (ri_act_plug (RIANew n K # D) B)"
  proof (intro allI impI)
    fix B assume w: "ri_proc_wf H U B"
    have cut: "ri_all_cut (G(n := Some K)) T (ri_act_plug C B) j (ri_act_plug D B)" by (rule mp, rule hole_cuts[THEN spec], fact w)
    show "ri_all_cut G T (ri_act_plug (RIANew n K # C) B) i (ri_act_plug (RIANew n K # D) B)"
      unfolding ix ri_act_plug.simps by (rule ri_all_cut_new, fact cut, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3))
  qed
  show ?case by (rule exI[where x="RIANew n K # D"], rule conjI, fact wf, rule conjI, simp only: ri_active_address.simps addr, fact lift)
qed

lemma ri_all_context_cuts:
  assumes ctx: "ri_act_wf G T C H U" and dis: "distinct ps"
    and sub: "set ps \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
  shows "\<exists>D. ri_act_wf G T D H U \<and> ri_active_address D = ri_active_address C \<and>
    (\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug C B) ps (ri_act_plug D B))"
  using ctx dis sub
proof (induction ps arbitrary: C)
  case Nil
  have hole_cuts: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug C B) [] (ri_act_plug C B)"
  proof (intro allI impI)
    fix B assume w: "ri_proc_wf H U B"
    have plugged_wf: "ri_proc_wf G T (ri_act_plug C B)"
      by (rule ri_act_plug_wf[OF Nil.prems(1) w])
    show "ri_all_cuts G T (ri_act_plug C B) [] (ri_act_plug C B)"
      by (rule ri_all_cuts.BCNil, fact plugged_wf)
  qed
  show ?case by (rule exI[where x=C], rule conjI, fact Nil.prems(1), rule conjI, rule refl, fact hole_cuts)
next
  case (Cons i ps)
  have at: "i \<in> ri_all_positions (ri_act_plug C RIPZero)" using Cons.prems(3) by auto
  from ri_all_context_cut[OF Cons.prems(1) at] obtain D where dc: "ri_act_wf G T D H U" and addr: "ri_active_address D = ri_active_address C"
    and hole_cuts: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cut G T (ri_act_plug C B) i (ri_act_plug D B)" by (elim exE conjE)
  note fin = ri_act_hole_finite[OF dc]
  have zw: "ri_proc_wf H U RIPZero" by (rule ri_proc_wf.WFZero, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  have cz: "ri_all_cut G T (ri_act_plug C RIPZero) i (ri_act_plug D RIPZero)" by (rule mp, rule hole_cuts[THEN spec], fact zw)
  have tail: "distinct ps" using Cons.prems(2) by simp
  have sub: "set ps \<subseteq> ri_all_positions (ri_act_plug D RIPZero)"
    unfolding ri_all_cut_positions[OF cz] using Cons.prems(2,3) by auto
  from Cons.IH[OF dc tail sub] obtain E where ec: "ri_act_wf G T E H U" and ae: "ri_active_address E = ri_active_address D"
    and rest: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug D B) ps (ri_act_plug E B)" by (elim exE conjE)
  have combine: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug C B) (i # ps) (ri_act_plug E B)"
  proof (intro allI impI)
    fix B assume w: "ri_proc_wf H U B"
    have first: "ri_all_cut G T (ri_act_plug C B) i (ri_act_plug D B)" by (rule mp, rule hole_cuts[THEN spec], fact w)
    have next_cuts: "ri_all_cuts G T (ri_act_plug D B) ps (ri_act_plug E B)" by (rule mp, rule rest[THEN spec], fact w)
    show "ri_all_cuts G T (ri_act_plug C B) (i # ps) (ri_act_plug E B)" by (rule ri_all_cuts.BCCons, fact first, fact next_cuts)
  qed
  show ?case by (rule exI[where x=E], rule conjI, fact ec, rule conjI, rule trans, fact ae, fact addr, fact combine)
qed

end
