theory RI_Causal_Localization
  imports RI_Causal_Context_Erasure
begin

text \<open>General source localization. All active occurrences of the
  selected hole come from the right operand of the SAME SC record.
  The context is obtained by actual erasure of the complete spectator,
  not by a fresh SC search or an assumption of a common context.\<close>
theorem ri_all_spectator_localize:
  assumes route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug C L) c M"
    and ctx: "ri_act_wf G T C H U" and hole: "ri_proc_wf H U L"
    and local_origins: "\<forall>j\<in>ri_path_prefix (ri_active_address C) (ri_all_positions L).
      \<exists>i. (RIBRight # i,j) \<in> M"
  shows "\<exists>D ps. ri_act_wf G T D H U \<and> ri_active_address D = ri_active_address C \<and>
    distinct ps \<and> set ps = ri_all_positions F \<and>
    ri_sc G T P (ri_act_plug D L) \<and>
    (\<forall>B. ri_proc_wf H U B \<longrightarrow>
      ri_all_cuts G T (ri_act_plug C B) (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug D B))"
proof -
  from ri_all_spectator_erase[OF route] obtain F0 X0 d ps where dis: "distinct ps" and sp: "set ps = ri_all_positions F"
    and cut: "ri_all_cuts G T (ri_act_plug C L) (map (ri_route_at M \<circ> Cons RIBLeft) ps) X0"
    and sc: "ri_sc G T P X0" by (elim exE conjE)
  note bij = ri_all_sc_route_bij[OF route]
  note parts = ri_route_bij_parts[OF bij]
  let ?f = "ri_route_at M \<circ> Cons RIBLeft"
  have dom: "\<And>i. i \<in> set ps \<Longrightarrow> RIBLeft # i \<in> ri_all_positions (RIPPar F P)"
    unfolding sp ri_all_positions_par ri_path_prefix_def by auto
  have pair: "\<And>i. i \<in> set ps \<Longrightarrow> (RIBLeft # i, ?f i) \<in> M"
  proof -
    fix i assume mem: "i \<in> set ps"
    have at: "RIBLeft # i \<in> ri_all_positions (RIPPar F P)"
      by (rule dom[OF mem])
    have routed: "(RIBLeft # i, ri_route_at M (RIBLeft # i)) \<in> M"
      by (rule ri_route_at_pair[OF bij at])
    show "(RIBLeft # i, ?f i) \<in> M"
      by (simp only: comp_apply, fact routed)
  qed
  have inj: "inj_on ?f (set ps)"
  proof (rule inj_onI)
    fix i j assume i: "i \<in> set ps" and j: "j \<in> set ps" and eq: "?f i = ?f j"
    have l: "(?f i,RIBLeft # i) \<in> converse M" by (rule converseI, rule pair, fact i)
    have r: "(?f i,RIBLeft # j) \<in> converse M" unfolding eq by (rule converseI, rule pair, fact j)
    have same: "RIBLeft # i = RIBLeft # j" by (rule ri_route_functional_at[OF parts(4) l r])
    show "i = j" using same by simp
  qed
  have td: "distinct (map ?f ps)" by (subst distinct_map, rule conjI, fact dis, fact inj)
  have sub: "set (map ?f ps) \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
  proof (rule subsetI)
    fix j assume j: "j \<in> set (map ?f ps)"
    from j obtain i where i: "i \<in> set ps" and eq: "j = ?f i" by auto
    have ij: "(RIBLeft # i,j) \<in> M" unfolding eq by (rule pair, fact i)
    have ran: "j \<in> Range M" by (rule RangeI, fact ij)
    have at: "j \<in> ri_all_positions (ri_act_plug C L)" by (fact ran[unfolded parts(2)])
    have outside: "j \<notin> ri_path_prefix (ri_active_address C) (ri_all_positions L)"
    proof
      assume inside: "j \<in> ri_path_prefix (ri_active_address C) (ri_all_positions L)"
      from local_origins inside obtain u where uj: "(RIBRight # u,j) \<in> M" by blast
      have l: "(j,RIBLeft # i) \<in> converse M" by (rule converseI, fact ij)
      have r: "(j,RIBRight # u) \<in> converse M" by (rule converseI, fact uj)
      have "RIBLeft # i = RIBRight # u" by (rule ri_route_functional_at[OF parts(4) l r])
      thus False by simp
    qed
    show "j \<in> ri_all_positions (ri_act_plug C RIPZero)"
      using at outside unfolding ri_all_plug_positions[where C=C and B=L] by blast
  qed
  from ri_all_context_cuts[OF ctx td sub] obtain D where dc: "ri_act_wf G T D H U" and addr: "ri_active_address D = ri_active_address C"
    and cuts: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug C B) (map ?f ps) (ri_act_plug D B)" by (elim exE conjE)
  have cc: "ri_all_cuts G T (ri_act_plug C L) (map ?f ps) (ri_act_plug D L)" by (rule mp, rule cuts[THEN spec], fact hole)
  have eq: "X0 = ri_act_plug D L" by (rule ri_all_cuts_unique, fact cut, fact cc)
  have result: "ri_act_wf G T D H U \<and> ri_active_address D = ri_active_address C \<and>
    distinct ps \<and> set ps = ri_all_positions F \<and> ri_sc G T P (ri_act_plug D L) \<and>
    (\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug C B) (map ?f ps) (ri_act_plug D B))"
    by (rule conjI, fact dc, rule conjI, fact addr, rule conjI, fact dis, rule conjI, fact sp,
        rule conjI, fact sc[unfolded eq], fact cuts)
  show ?thesis by (rule exI[where x=D], rule exI[where x=ps], fact result)
qed

end
