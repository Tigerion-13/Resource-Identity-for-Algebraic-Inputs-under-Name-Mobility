theory RI_Causal_Parallel_Cuts
  imports RI_Causal_Parallel_Mixed
begin

text \<open>Recover the two source residuals of an arbitrary ordered cut of
an actual parallel term. The list is not assumed to consist of a left
packet followed by a right packet. Each cut is inverted at its actual
address, and the interleaving order is preserved within each owner.
This is a statement about output occurrences, not output labels.\<close>

definition ri_cpar_left_paths :: "ri_boundary_path list \<Rightarrow> ri_boundary_path list" where
  "ri_cpar_left_paths ps = map tl (filter (\<lambda>i. hd i = RIBLeft) ps)"

definition ri_cpar_right_paths :: "ri_boundary_path list \<Rightarrow> ri_boundary_path list" where
  "ri_cpar_right_paths ps = map tl (filter (\<lambda>i. hd i = RIBRight) ps)"

lemma ri_cpar_output_position_partition:
  assumes pos: "i \<in> ri_output_positions (RIPPar F P)"
  shows "(\<exists>j. i = RIBLeft # j \<and> j \<in> ri_output_positions F) \<or>
         (\<exists>j. i = RIBRight # j \<and> j \<in> ri_output_positions P)"
  using pos unfolding ri_output_positions_par ri_path_prefix_def by auto

lemma ri_cpar_cut_invert_left:
  assumes cut: "ri_boundary_cut G T (RIPPar F P) (RIBLeft # i) Z"
  shows "\<exists>A. ri_boundary_cut G T F i A \<and> Z = RIPPar A P"
proof -
  have wf: "ri_proc_wf G T (RIPPar F P)" by (rule ri_boundary_cut_source, fact cut)
  note parts = ri_completion_wf_par_components[OF wf]
  have pos: "RIBLeft # i \<in> ri_output_positions (RIPPar F P)"
    by (rule ri_boundary_cut_selected, fact cut)
  have ix: "i \<in> ri_output_positions F"
    using pos unfolding ri_output_positions_par ri_path_prefix_def by auto
  have ex: "\<exists>A. ri_boundary_cut G T F i A"
    by (rule ri_boundary_cut_exists, fact parts[THEN conjunct1], fact ix)
  from ex obtain A where a: "ri_boundary_cut G T F i A" by (elim exE)
  have lift: "ri_boundary_cut G T (RIPPar F P) (RIBLeft # i) (RIPPar A P)"
    by (rule ri_boundary_cut_left, fact a, fact parts[THEN conjunct2])
  have eq: "Z = RIPPar A P" by (rule ri_boundary_cut_unique, fact cut, fact lift)
  show ?thesis by (rule exI[where x=A], rule conjI, fact a, fact eq)
qed

lemma ri_cpar_cut_invert_right:
  assumes cut: "ri_boundary_cut G T (RIPPar F P) (RIBRight # i) Z"
  shows "\<exists>B. ri_boundary_cut G T P i B \<and> Z = RIPPar F B"
proof -
  have wf: "ri_proc_wf G T (RIPPar F P)" by (rule ri_boundary_cut_source, fact cut)
  note parts = ri_completion_wf_par_components[OF wf]
  have pos: "RIBRight # i \<in> ri_output_positions (RIPPar F P)"
    by (rule ri_boundary_cut_selected, fact cut)
  have ix: "i \<in> ri_output_positions P"
    using pos unfolding ri_output_positions_par ri_path_prefix_def by auto
  have ex: "\<exists>B. ri_boundary_cut G T P i B"
    by (rule ri_boundary_cut_exists, fact parts[THEN conjunct2], fact ix)
  from ex obtain B where b: "ri_boundary_cut G T P i B" by (elim exE)
  have lift: "ri_boundary_cut G T (RIPPar F P) (RIBRight # i) (RIPPar F B)"
    by (rule ri_boundary_cut_right, fact b, fact parts[THEN conjunct1])
  have eq: "Z = RIPPar F B" by (rule ri_boundary_cut_unique, fact cut, fact lift)
  show ?thesis by (rule exI[where x=B], rule conjI, fact b, fact eq)
qed

lemma ri_cpar_cuts_invert:
  assumes h: "ri_boundary_cuts G T (RIPPar F P) ps Z"
  shows "\<exists>A B. ri_boundary_cuts G T F (ri_cpar_left_paths ps) A \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths ps) B \<and> Z = RIPPar A B"
  using h
proof (induction ps arbitrary: F P Z)
  case Nil
  have eq: "RIPPar F P = Z" by (rule ri_boundary_cuts_nil_inv, fact Nil.prems)
  have wf: "ri_proc_wf G T (RIPPar F P)" by (rule ri_boundary_cuts_source, fact Nil.prems)
  note parts = ri_completion_wf_par_components[OF wf]
  show ?case unfolding ri_cpar_left_paths_def ri_cpar_right_paths_def
    by (simp only: filter.simps list.map, rule exI[where x=F], rule exI[where x=P],
        rule conjI, rule ri_boundary_cuts.BCNil, fact parts[THEN conjunct1],
        rule conjI, rule ri_boundary_cuts.BCNil, fact parts[THEN conjunct2], rule eq[symmetric])
next
  case (Cons i ps)
  from ri_boundary_cuts_cons_inv[OF Cons.prems] obtain Z0 where
    cut: "ri_boundary_cut G T (RIPPar F P) i Z0" and tail: "ri_boundary_cuts G T Z0 ps Z"
    by (elim exE conjE)
  have pos: "i \<in> ri_output_positions (RIPPar F P)" by (rule ri_boundary_cut_selected, fact cut)
  from ri_cpar_output_position_partition[OF pos] show ?case
  proof (rule disjE)
    assume ex_left: "\<exists>j. i = RIBLeft # j \<and> j \<in> ri_output_positions F"
    from ex_left obtain j where ix: "i = RIBLeft # j" by (elim exE conjE)
    have at: "ri_boundary_cut G T (RIPPar F P) (RIBLeft # j) Z0" by (fact cut[unfolded ix])
    from ri_cpar_cut_invert_left[OF at] obtain F0 where first: "ri_boundary_cut G T F j F0"
      and eq: "Z0 = RIPPar F0 P" by (elim exE conjE)
    have rest: "ri_boundary_cuts G T (RIPPar F0 P) ps Z" by (fact tail[unfolded eq])
    from Cons.IH[OF rest] obtain A B where a: "ri_boundary_cuts G T F0 (ri_cpar_left_paths ps) A"
      and b: "ri_boundary_cuts G T P (ri_cpar_right_paths ps) B" and end_eq: "Z = RIPPar A B"
      by (elim exE conjE)
    have lp: "ri_cpar_left_paths (i # ps) = j # ri_cpar_left_paths ps"
      unfolding ix ri_cpar_left_paths_def by simp
    have rp: "ri_cpar_right_paths (i # ps) = ri_cpar_right_paths ps"
      unfolding ix ri_cpar_right_paths_def by simp
    show ?case unfolding lp rp
      by (rule exI[where x=A], rule exI[where x=B], rule conjI,
          rule ri_boundary_cuts.BCCons, fact first, fact a, rule conjI, fact b, fact end_eq)
  next
    assume ex_right: "\<exists>j. i = RIBRight # j \<and> j \<in> ri_output_positions P"
    from ex_right obtain j where ix: "i = RIBRight # j" by (elim exE conjE)
    have at: "ri_boundary_cut G T (RIPPar F P) (RIBRight # j) Z0" by (fact cut[unfolded ix])
    from ri_cpar_cut_invert_right[OF at] obtain P0 where first: "ri_boundary_cut G T P j P0"
      and eq: "Z0 = RIPPar F P0" by (elim exE conjE)
    have rest: "ri_boundary_cuts G T (RIPPar F P0) ps Z" by (fact tail[unfolded eq])
    from Cons.IH[OF rest] obtain A B where a: "ri_boundary_cuts G T F (ri_cpar_left_paths ps) A"
      and b: "ri_boundary_cuts G T P0 (ri_cpar_right_paths ps) B" and end_eq: "Z = RIPPar A B"
      by (elim exE conjE)
    have lp: "ri_cpar_left_paths (i # ps) = ri_cpar_left_paths ps"
      unfolding ix ri_cpar_left_paths_def by simp
    have rp: "ri_cpar_right_paths (i # ps) = j # ri_cpar_right_paths ps"
      unfolding ix ri_cpar_right_paths_def by simp
    show ?case unfolding lp rp
      by (rule exI[where x=A], rule exI[where x=B], rule conjI, fact a, rule conjI,
          rule ri_boundary_cuts.BCCons, fact first, fact b, fact end_eq)
  qed
qed

text \<open>The inverse image of a selected target slot is determined by
the actual SC route. Neither identical labels nor matching payloads
are used to select an antecedent.\<close>
lemma ri_cpar_route_inverse_pair:
  assumes h: "ri_route_bij A B M" and j: "j \<in> B"
  shows "(ri_route_at (converse M) j, j) \<in> M"
proof -
  have bij: "ri_route_bij B A (converse M)" by (rule ri_route_converse_bij, fact h)
  have p: "(j, ri_route_at (converse M) j) \<in> converse M"
    by (rule ri_route_at_pair, fact bij, fact j)
  show ?thesis using p by (rule converseD)
qed

lemma ri_cpar_route_inverse_unique:
  assumes h: "ri_route_bij A B M" and j: "j \<in> B" and p: "(i,j) \<in> M"
  shows "i = ri_route_at (converse M) j"
proof -
  have inv: "ri_route_bij B A (converse M)" by (rule ri_route_converse_bij, fact h)
  have left_pair: "(j,i) \<in> converse M" by (rule converseI, fact p)
  have right_pair: "(j,ri_route_at (converse M) j) \<in> converse M"
    by (rule ri_route_at_pair, fact inv, fact j)
  show ?thesis by (rule ri_route_functional_at, rule ri_route_bij_parts(3), fact inv,
      fact left_pair, fact right_pair)
qed

text \<open>Given any distinct list of target output positions, pull it back
through a fixed pre-SC certificate of F | P. The residual certificate
has exactly the selected pairs removed, and its source is the parallel
composition of the two actual cuts. No packet or external supply is an
input to this theorem.\<close>
theorem ri_cpar_route_pullback_cuts:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes route: "ri_sc_route G T (RIPPar F P) X c M"
    and dis: "distinct js" and sub: "set js \<subseteq> ri_output_positions X"
  shows "\<exists>A B Z d.
    ri_boundary_cuts G T F (ri_cpar_left_paths (map (ri_route_at (converse M)) js)) A \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (map (ri_route_at (converse M)) js)) B \<and>
    ri_boundary_cuts G T X js Z \<and>
    ri_sc_route G T (RIPPar A B) Z d
      (M - set (map (\<lambda>j. (ri_route_at (converse M) j,j)) js))"
proof -
  let ?f = "ri_route_at (converse M)"
  let ?ps = "map (\<lambda>j. (?f j,j)) js"
  have bij: "ri_route_bij (ri_output_positions (RIPPar F P)) (ri_output_positions X) M"
    by (rule ri_sc_route_bij, fact route)
  have inj: "inj_on (\<lambda>j. (?f j,j)) (set js)" by (rule inj_onI) simp
  have dp: "distinct ?ps" using dis inj by (simp add: distinct_map)
  have sp: "set ?ps \<subseteq> M"
  proof (rule subsetI)
    fix pair assume mem: "pair \<in> set ?ps"
    from mem obtain j where j: "j \<in> set js" and eq: "pair = (?f j,j)" by auto
    have pos: "j \<in> ri_output_positions X" by (rule subsetD, fact sub, fact j)
    show "pair \<in> M" unfolding eq by (rule ri_cpar_route_inverse_pair, fact bij, fact pos)
  qed
  have ex: "\<exists>U Z d. ri_boundary_cuts G T (RIPPar F P) (map fst ?ps) U \<and>
    ri_boundary_cuts G T X (map snd ?ps) Z \<and> ri_sc_route G T U Z d (M - set ?ps)"
    by (rule ri_sc_route_cuts_exists, fact route, fact dp, fact sp)
  from ex obtain U Z d where l: "ri_boundary_cuts G T (RIPPar F P) (map fst ?ps) U"
    and r: "ri_boundary_cuts G T X (map snd ?ps) Z" and sc: "ri_sc_route G T U Z d (M - set ?ps)"
    by (elim exE conjE)
  have fst_eq: "map fst ?ps = map ?f js" by (simp add: map_map comp_def)
  have snd_eq: "map snd ?ps = js" by (simp add: map_map comp_def)
  have lc: "ri_boundary_cuts G T (RIPPar F P) (map ?f js) U" by (fact l[unfolded fst_eq])
  have rc: "ri_boundary_cuts G T X js Z" by (fact r[unfolded snd_eq])
  from ri_cpar_cuts_invert[OF lc] obtain A B where
    a: "ri_boundary_cuts G T F (ri_cpar_left_paths (map ?f js)) A"
    and b: "ri_boundary_cuts G T P (ri_cpar_right_paths (map ?f js)) B"
    and eq: "U = RIPPar A B" by (elim exE conjE)
  have res: "ri_sc_route G T (RIPPar A B) Z d (M - set ?ps)" by (fact sc[unfolded eq])
  show ?thesis by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule exI[where x=d],
      rule conjI, fact a, rule conjI, fact b, rule conjI, fact rc, fact res)
qed

end
