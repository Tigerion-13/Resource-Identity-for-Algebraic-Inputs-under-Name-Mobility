theory RI_Causal_Routed_Recombination
  imports RI_Causal_Colour_Context
begin

definition ri_colour_side where
  "ri_colour_side e M = {j. \<exists>i. (e # i,j) \<in> M}"

lemma ri_colour_side_partition:
  assumes route: "ri_all_sc_route G T (RIPPar F P) X c M"
  shows "ri_colour_side RIBLeft M \<inter> ri_colour_side RIBRight M = {}"
    and "ri_colour_side RIBLeft M \<union> ri_colour_side RIBRight M = ri_all_positions X"
proof -
  note parts = ri_route_bij_parts[OF ri_all_sc_route_bij[OF route]]
  show "ri_colour_side RIBLeft M \<inter> ri_colour_side RIBRight M = {}"
    using parts(4) unfolding ri_colour_side_def ri_route_functional_def by auto
  show "ri_colour_side RIBLeft M \<union> ri_colour_side RIBRight M = ri_all_positions X"
  proof (rule equalityI)
    show "ri_colour_side RIBLeft M \<union> ri_colour_side RIBRight M \<subseteq> ri_all_positions X"
      unfolding ri_colour_side_def parts(2)[symmetric] by auto
    show "ri_all_positions X \<subseteq> ri_colour_side RIBLeft M \<union> ri_colour_side RIBRight M"
    proof (rule subsetI)
      fix j assume j: "j \<in> ri_all_positions X"
      have ran: "j \<in> Range M" by (fact j[folded parts(2)])
      from ran obtain i where ij: "(i,j) \<in> M" by (elim RangeE)
      have dom: "i \<in> Domain M" by (rule DomainI, fact ij)
      have pos: "i \<in> ri_all_positions (RIPPar F P)" by (fact dom[unfolded parts(1)])
      from pos have sh: "(\<exists>u. i = RIBLeft # u) \<or> (\<exists>u. i = RIBRight # u)"
        unfolding ri_all_positions_par ri_path_prefix_def by auto
      show "j \<in> ri_colour_side RIBLeft M \<union> ri_colour_side RIBRight M"
        using sh ij unfolding ri_colour_side_def by blast
    qed
  qed
qed

lemma ri_colour_routed_ok:
  assumes route: "ri_all_sc_route G T (RIPPar F P) X c M"
    and dx: "distinct xs" and dy: "distinct ys"
    and sx: "set xs = ri_colour_side RIBLeft M" and sy: "set ys = ri_colour_side RIBRight M"
  shows "ri_colour_ok X xs ys"
proof -
  have sep: "\<forall>i\<in>set xs. \<forall>j\<in>set ys. \<not> ri_leaf_shared X i j"
  proof (intro ballI)
    fix i j assume i: "i \<in> set xs" and j: "j \<in> set ys"
    from i obtain a where a: "(RIBLeft # a,i) \<in> M" unfolding sx ri_colour_side_def by blast
    from j obtain b where b: "(RIBRight # b,j) \<in> M" unfolding sy ri_colour_side_def by blast
    show "\<not> ri_leaf_shared X i j" by (rule ri_causal_leaf_cross_owner_exclusion, fact route, fact a, fact b)
  qed
  have dis: "set xs \<inter> set ys = {}" unfolding sx sy by (rule ri_colour_side_partition(1), fact route)
  have union: "set xs \<union> set ys = ri_all_positions X" unfolding sx sy by (rule ri_colour_side_partition(2), fact route)
  show ?thesis unfolding ri_colour_ok_def by (rule conjI, fact dx, rule conjI, fact dy,
    rule conjI, fact dis, rule conjI, fact union, fact sep)
qed

lemma ri_colour_left_list:
  assumes route: "ri_all_sc_route G T (RIPPar F P) X c M"
    and dis: "distinct ps" and sp: "set ps = ri_all_positions F"
  shows "distinct (map (ri_route_at M \<circ> Cons RIBLeft) ps)"
    and "set (map (ri_route_at M \<circ> Cons RIBLeft) ps) = ri_colour_side RIBLeft M"
proof -
  note bij = ri_all_sc_route_bij[OF route]
  note parts = ri_route_bij_parts[OF bij]
  let ?f = "ri_route_at M \<circ> Cons RIBLeft"
  have at: "\<And>i. i \<in> set ps \<Longrightarrow> RIBLeft # i \<in> ri_all_positions (RIPPar F P)"
    unfolding sp ri_all_positions_par ri_path_prefix_def by auto
  have pair: "\<And>i. i \<in> set ps \<Longrightarrow> (RIBLeft # i, ?f i) \<in> M"
  proof -
    fix i assume mem: "i \<in> set ps"
    have pos: "RIBLeft # i \<in> ri_all_positions (RIPPar F P)" by (rule at[OF mem])
    have routed: "(RIBLeft # i, ri_route_at M (RIBLeft # i)) \<in> M"
      by (rule ri_route_at_pair[OF bij pos])
    show "(RIBLeft # i, ?f i) \<in> M" by (simp only: comp_apply, fact routed)
  qed
  have inj: "inj_on ?f (set ps)"
  proof (rule inj_onI)
    fix i j assume i: "i \<in> set ps" and j: "j \<in> set ps" and eq: "?f i = ?f j"
    have l: "(?f i,RIBLeft # i) \<in> converse M" by (rule converseI, rule pair, fact i)
    have r: "(?f i,RIBLeft # j) \<in> converse M" unfolding eq by (rule converseI, rule pair, fact j)
    have "RIBLeft # i = RIBLeft # j" by (rule ri_route_functional_at, fact parts(4), fact l, fact r)
    thus "i = j" by simp
  qed
  show "distinct (map ?f ps)" by (subst distinct_map, rule conjI, fact dis, fact inj)
  show "set (map ?f ps) = ri_colour_side RIBLeft M"
  proof (rule equalityI)
    show "set (map ?f ps) \<subseteq> ri_colour_side RIBLeft M"
      using pair unfolding set_map ri_colour_side_def by blast
    show "ri_colour_side RIBLeft M \<subseteq> set (map ?f ps)"
    proof (rule subsetI)
      fix j assume j: "j \<in> ri_colour_side RIBLeft M"
      from j obtain i where ij: "(RIBLeft # i,j) \<in> M" unfolding ri_colour_side_def by blast
      have dm: "RIBLeft # i \<in> Domain M" by (rule DomainI, fact ij)
      have ip: "i \<in> set ps" using dm unfolding parts(1) sp ri_all_positions_par ri_path_prefix_def by auto
      have eq: "j = ?f i" by (rule ri_route_functional_at, fact parts(3), fact ij, rule pair, fact ip)
      show "j \<in> set (map ?f ps)" unfolding eq set_map by (rule imageI, fact ip)
    qed
  qed
qed

text \<open>Erase all and only right-origin leaves at the target in the
caller-specified order. The actual left source is retained, not merely
some equivalent spectator chosen at the target.\<close>
lemma ri_colour_right_erase:
  assumes route: "ri_all_sc_route G T (RIPPar F P) X c M"
    and dy: "distinct ys" and sy: "set ys = ri_colour_side RIBRight M"
    and cut: "ri_all_cuts G T X ys S"
  shows "ri_sc G T F S"
proof -
  note bij = ri_all_sc_route_bij[OF route]
  note parts = ri_route_bij_parts[OF bij]
  note inv_bij = ri_route_converse_bij[OF bij]
  let ?inv = "ri_route_at (converse M)"
  let ?pairs = "map (\<lambda>j. (?inv j,j)) ys"
  let ?is = "map ?inv ys"
  let ?rs = "ri_colour_paths RIBRight ?is"
  have member: "\<And>j. j \<in> set ys \<Longrightarrow> (?inv j,j) \<in> M"
  proof -
    fix j assume j: "j \<in> set ys"
    from j obtain i where ij: "(RIBRight # i,j) \<in> M" unfolding sy ri_colour_side_def by blast
    have ran: "j \<in> Range M" by (rule RangeI, fact ij)
    have pos: "j \<in> ri_all_positions X" by (fact ran[unfolded parts(2)])
    have inv: "(j,?inv j) \<in> converse M" by (rule ri_route_at_pair, fact inv_bij, fact pos)
    show "(?inv j,j) \<in> M" using inv by simp
  qed
  have inverse_right: "\<And>j. j \<in> set ys \<Longrightarrow> \<exists>i. ?inv j = RIBRight # i"
  proof -
    fix j assume j: "j \<in> set ys"
    from j obtain i where ij: "(RIBRight # i,j) \<in> M" unfolding sy ri_colour_side_def by blast
    have l: "(j,?inv j) \<in> converse M" by (rule converseI, rule member, fact j)
    have r: "(j,RIBRight # i) \<in> converse M" by (rule converseI, fact ij)
    have eq: "?inv j = RIBRight # i" by (rule ri_route_functional_at, fact parts(4), fact l, fact r)
    show "\<exists>i. ?inv j = RIBRight # i" by (rule exI[where x=i], fact eq)
  qed
  have sub: "set ?pairs \<subseteq> M" using member by auto
  have di: "distinct ?pairs" by (subst distinct_map, rule conjI, fact dy, simp add: inj_on_def)
  have source_shape: "\<forall>i\<in>set ?is. \<exists>j. i = RIBRight # j" using inverse_right by auto
  have left_set: "set (ri_colour_paths RIBLeft ?is) = {}"
    using source_shape unfolding ri_colour_paths_set by auto
  have left_empty: "ri_colour_paths RIBLeft ?is = []" using left_set by simp
  have range_eq: "set ?rs = ri_all_positions P"
  proof (rule equalityI)
    show "set ?rs \<subseteq> ri_all_positions P"
    proof (rule subsetI)
      fix i assume i: "i \<in> set ?rs"
      from i obtain j where j: "j \<in> set ys" and eq: "RIBRight # i = ?inv j" unfolding ri_colour_paths_set by auto
      have p: "(RIBRight # i,j) \<in> M" unfolding eq by (rule member, fact j)
      have dm: "RIBRight # i \<in> Domain M" by (rule DomainI, fact p)
      show "i \<in> ri_all_positions P" using dm unfolding parts(1) ri_all_positions_par ri_path_prefix_def by auto
    qed
    show "ri_all_positions P \<subseteq> set ?rs"
    proof (rule subsetI)
      fix i assume i: "i \<in> ri_all_positions P"
      have at: "RIBRight # i \<in> ri_all_positions (RIPPar F P)" using i unfolding ri_all_positions_par ri_path_prefix_def by auto
      let ?j = "ri_route_at M (RIBRight # i)"
      have p: "(RIBRight # i,?j) \<in> M" by (rule ri_route_at_pair, fact bij, fact at)
      have j: "?j \<in> set ys" unfolding sy ri_colour_side_def using p by blast
      have l: "(?j,?inv ?j) \<in> converse M" by (rule converseI, rule member, fact j)
      have r: "(?j,RIBRight # i) \<in> converse M" by (rule converseI, fact p)
      have eq: "?inv ?j = RIBRight # i" by (rule ri_route_functional_at, fact parts(4), fact l, fact r)
      have im: "?inv ?j \<in> set ?is" unfolding set_map by (rule imageI, fact j)
      show "i \<in> set ?rs" unfolding ri_colour_paths_set using im eq by simp
    qed
  qed
  have suby: "set ys \<subseteq> ri_all_positions X" using sy ri_colour_side_partition(2)[OF route] by blast
  have inj: "inj_on ?inv (set ys)" by (rule inj_on_subset, rule ri_route_at_inj, fact inv_bij, fact suby)
  have d_is: "distinct ?is" by (subst distinct_map, rule conjI, fact dy, fact inj)
  have d_rs: "distinct ?rs" by (rule ri_colour_paths_distinct, fact d_is)
  note wf = ri_completion_wf_par_components[OF ri_sc_source[OF ri_all_sc_route_forget[OF route]]]
  have subr: "set ?rs \<subseteq> ri_all_positions P" unfolding range_eq by (rule subset_refl)
  from ri_all_cuts_total[OF wf[THEN conjunct2] d_rs subr] obtain P0 where pc: "ri_all_cuts G T P ?rs P0" by (elim exE)
  have fc: "ri_all_cuts G T F (ri_colour_paths RIBLeft ?is) F"
    unfolding left_empty by (rule ri_all_cuts.BCNil, fact wf[THEN conjunct1])
  have shape: "\<forall>i\<in>set ?is. (\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)" using source_shape by blast
  have pre_cut: "ri_all_cuts G T (RIPPar F P) ?is (RIPPar F P0)" by (rule ri_colour_par_cuts, fact shape, fact fc, fact pc)
  have fs: "map fst ?pairs = ?is" by (simp add: map_map comp_def)
  have ss: "map snd ?pairs = ys" by (simp add: map_map comp_def)
  have left_cut: "ri_all_cuts G T (RIPPar F P) (map fst ?pairs) (RIPPar F P0)"
    by (simp only: fs, fact pre_cut)
  have right_cut: "ri_all_cuts G T X (map snd ?pairs) S"
    by (simp only: ss, fact cut)
  have sc: "ri_sc G T (RIPPar F P0) S"
    by (rule ri_all_sc_cuts_residual[where ps="?pairs"], fact route, fact di, fact sub, fact left_cut, fact right_cut)
  have emp: "ri_all_positions P0 = {}" unfolding ri_all_cuts_positions[OF pc] range_eq by simp
  have zs: "ri_sc G T P0 RIPZero" by (rule ri_all_positions_empty_sc, rule ri_all_cuts_typed, fact pc, fact emp)
  have u: "ri_sc G T F (RIPPar F RIPZero)" by (rule ri_sc.SCSym, rule ri_sc_par_unit, fact wf[THEN conjunct1])
  have mid: "ri_sc G T (RIPPar F RIPZero) (RIPPar F P0)"
    by (rule ri_sc_par_right, fact wf[THEN conjunct1], rule ri_sc.SCSym, fact zs)
  show ?thesis by (rule ri_sc.SCTrans, fact u, rule ri_sc.SCTrans, fact mid, fact sc)
qed

text \<open>The exact same spectator is recombined at a replacement
endpoint. The chosen residual context from RI6c31 is aligned by cut
uniqueness. This is a theorem about the original all-SC certificate,
not a factorization postulate or a fresh SC search.\<close>
theorem ri_all_spectator_terminal_recombine:
  assumes route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug C B) c M"
    and ctx: "ri_act_wf G T C H U" and bw: "ri_proc_wf H U B"
    and local_origins: "\<forall>j\<in>ri_path_prefix (ri_active_address C) (ri_all_positions B). \<exists>i. (RIBRight # i,j) \<in> M"
    and dis: "distinct ps" and sp: "set ps = ri_all_positions F"
    and ww: "ri_proc_wf H U W" and ns: "ri_proc_names W \<subseteq> ri_proc_names B"
    and cut: "ri_all_cuts G T (ri_act_plug C W) (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C0 W)"
  shows "ri_sc G T (RIPPar F (ri_act_plug C0 W)) (ri_act_plug C W)"
proof -
  let ?xs = "map (ri_route_at M \<circ> Cons RIBLeft) ps"
  note dx = ri_colour_left_list(1)[OF route dis sp]
  note sx = ri_colour_left_list(2)[OF route dis sp]
  have wf: "ri_proc_wf G T (ri_act_plug C B)" by (rule ri_act_plug_wf, fact ctx, fact bw)
  have fp: "finite (ri_all_positions (ri_act_plug C B))" by (rule ri_all_positions_finite, fact wf)
  have subr: "ri_colour_side RIBRight M \<subseteq> ri_all_positions (ri_act_plug C B)"
    using ri_colour_side_partition(2)[OF route] by blast
  have fr: "finite (ri_colour_side RIBRight M)" by (rule finite_subset, fact subr, fact fp)
  from ri_all_finite_list[OF fr] obtain ys where dy: "distinct ys" and sy: "set ys = ri_colour_side RIBRight M" by (elim exE conjE)
  have ok: "ri_colour_ok (ri_act_plug C B) ?xs ys" by (rule ri_colour_routed_ok, fact route, fact dx, fact dy, fact sx, fact sy)
  have sub: "set ?xs \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
  proof (rule subsetI)
    fix j assume j: "j \<in> set ?xs"
    have jl: "j \<in> ri_colour_side RIBLeft M" by (fact j[unfolded sx])
    have at: "j \<in> ri_all_positions (ri_act_plug C B)" using jl ri_colour_side_partition(2)[OF route] by blast
    have out: "j \<notin> ri_path_prefix (ri_active_address C) (ri_all_positions B)"
    proof
      assume jh: "j \<in> ri_path_prefix (ri_active_address C) (ri_all_positions B)"
      have jr: "j \<in> ri_colour_side RIBRight M" using local_origins jh unfolding ri_colour_side_def by blast
      have both: "j \<in> ri_colour_side RIBLeft M \<inter> ri_colour_side RIBRight M" by (rule IntI, fact jl, fact jr)
      have "j \<in> {}" by (fact both[unfolded ri_colour_side_partition(1)[OF route]])
      thus False by simp
    qed
    show "j \<in> ri_all_positions (ri_act_plug C RIPZero)"
      using at out unfolding ri_all_plug_positions[where C=C and B=B] by blast
  qed
  from ri_colour_context_factor[OF ctx bw ok sub] obtain S D where f: "ri_colour_context G T C H U B ?xs ys S D" by (elim exE)
  note facts = f[unfolded ri_colour_context_def]
  note dc = facts[THEN conjunct1]
  note cf = facts[THEN conjunct2, THEN conjunct2, THEN conjunct1, unfolded ri_colour_fact_def]
  note cuts = facts[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = facts[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have fs: "ri_sc G T F S" by (rule ri_colour_right_erase, fact route, fact dy, fact sy, fact cf[THEN conjunct1])
  have cw: "ri_all_cuts G T (ri_act_plug C W) ?xs (ri_act_plug D W)"
    by (rule mp, rule cuts[THEN spec], fact ww)
  have eq: "ri_act_plug C0 W = ri_act_plug D W" by (rule ri_all_cuts_unique, fact cut, fact cw)
  have dw: "ri_proc_wf G T (ri_act_plug D W)" by (rule ri_act_plug_wf, fact dc, fact ww)
  have sc1: "ri_sc G T (RIPPar F (ri_act_plug D W)) (RIPPar S (ri_act_plug D W))"
    by (rule ri_sc_par_left, fact fs, fact dw)
  have sc2: "ri_sc G T (ri_act_plug C W) (RIPPar S (ri_act_plug D W))"
    by (rule mp, rule mp, rule uniform[THEN spec], fact ww, fact ns)
  show ?thesis unfolding eq by (rule ri_sc.SCTrans, fact sc1, rule ri_sc.SCSym, fact sc2)
qed

end
