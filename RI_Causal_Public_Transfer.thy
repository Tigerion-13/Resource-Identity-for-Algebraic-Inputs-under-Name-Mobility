theory RI_Causal_Public_Transfer
  imports RI_Causal_Name_Cut
begin

text \<open>Move precisely one public sender from the left colour into the
right colour. We retain the full redex as the anchor for the uniform
factorization, even though the sender has already been erased for
receiver localization. Thus a received name need not have been free in
the input prefix itself. No private owner may be split by this move.\<close>
lemma ri_causal_recolour_sender:
  assumes route: "ri_all_sc_route G T (RIPPar F P) X c M"
    and pair: "(RIBLeft # i,j) \<in> M"
    and no: "\<not> ri_leaf_shared X j j"
    and residual: "ri_all_sc_route G T (RIPPar F0 P) X0 d (M - {(RIBLeft # i,j)})"
    and cut: "ri_all_cut G T X j X0"
    and dx: "distinct xs" and sx: "set xs = ri_colour_side RIBLeft (M - {(RIBLeft # i,j)})"
    and dy: "distinct ys" and sy: "set ys = ri_colour_side RIBRight (M - {(RIBLeft # i,j)})"
  shows "ri_colour_ok X xs (j # ys)"
proof -
  let ?N = "M - {(RIBLeft # i,j)}"
  note bij = ri_all_sc_route_bij[OF route]
  note parts = ri_route_bij_parts[OF bij]
  have no_j: "j \<notin> Range ?N"
  proof
    assume at: "j \<in> Range ?N"
    from at obtain h where h: "(h,j) \<in> ?N" by (elim RangeE)
    have hh: "(h,j) \<in> M" using h by simp
    have eq: "h = RIBLeft # i"
      by (rule ri_route_functional_at[OF parts(4)], rule converseI, fact hh, rule converseI, fact pair)
    show False using h unfolding eq by simp
  qed
  have not_x: "j \<notin> set xs" using no_j unfolding sx ri_colour_side_def by blast
  have not_y: "j \<notin> set ys" using no_j unfolding sy ri_colour_side_def by blast
  have dis0: "set xs \<inter> set ys = {}" unfolding sx sy
    by (rule ri_colour_side_partition(1), fact residual)
  have union0: "set xs \<union> set ys = ri_all_positions X0" unfolding sx sy
    by (rule ri_colour_side_partition(2), fact residual)
  have pos: "j \<in> ri_all_positions X" by (rule ri_all_cut_selected, fact cut)
  have union: "set xs \<union> set (j # ys) = ri_all_positions X"
    using union0[unfolded ri_all_cut_positions[OF cut]] pos by auto
  have sep: "\<forall>u\<in>set xs. \<forall>v\<in>set (j # ys). \<not> ri_leaf_shared X u v"
  proof (intro ballI)
    fix u v assume u: "u \<in> set xs" and v: "v \<in> set (j # ys)"
    show "\<not> ri_leaf_shared X u v"
    proof (cases "v = j")
      case True
      show ?thesis
      proof
        assume h: "ri_leaf_shared X u v"
        have bad: "ri_leaf_shared X j j" by (rule ri_leaf_shared_second_self, fact h[unfolded True])
        show False by (rule notE[OF no bad])
      qed
    next
      case False
      have vy: "v \<in> set ys" using v False by simp
      from u obtain a where a: "(RIBLeft # a,u) \<in> ?N" unfolding sx ri_colour_side_def by blast
      from vy obtain b where b: "(RIBRight # b,v) \<in> ?N" unfolding sy ri_colour_side_def by blast
      have am: "(RIBLeft # a,u) \<in> M" using a by simp
      have bm: "(RIBRight # b,v) \<in> M" using b by simp
      show ?thesis by (rule ri_causal_leaf_cross_owner_exclusion, fact route, fact am, fact bm)
    qed
  qed
  have dy': "distinct (j # ys)" using dy not_y by simp
  have dis: "set xs \<inter> set (j # ys) = {}" using dis0 not_x by auto
  show ?thesis unfolding ri_colour_ok_def
    by (rule conjI, fact dx, rule conjI, fact dy', rule conjI, fact dis, rule conjI, fact union, fact sep)
qed

text \<open>Uniform terminal recombination after transferring an actual
public sender. The residual context D was selected on the cut redex L0.
Use the original full redex L as the name bound in the factorization.
The sender is cut FIRST when constructing the fixed left projection.\<close>
theorem ri_causal_public_transfer_recombine:
  assumes route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug C L) c M"
    and ctx: "ri_act_wf G T C J U" and lw: "ri_proc_wf J U L"
    and pair: "(RIBLeft # i,j) \<in> M"
    and no: "\<not> ri_leaf_shared (ri_act_plug C L) j j"
    and cut: "ri_all_cut G T (ri_act_plug C L) j (ri_act_plug C L0)"
    and residual: "ri_all_sc_route G T (RIPPar F0 P) (ri_act_plug C L0) d (M - {(RIBLeft # i,j)})"
    and dis: "distinct ps" and sp: "set ps = ri_all_positions F0"
    and out: "set (map (ri_route_at (M - {(RIBLeft # i,j)}) \<circ> Cons RIBLeft) ps) \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
    and ww: "ri_proc_wf J U W" and ns: "ri_proc_names W \<subseteq> ri_proc_names L"
    and wc: "ri_all_cuts G T (ri_act_plug C W) (map (ri_route_at (M - {(RIBLeft # i,j)}) \<circ> Cons RIBLeft) ps) (ri_act_plug D W)"
  shows "ri_sc G T (RIPPar F0 (ri_act_plug D W)) (ri_act_plug C W)"
proof -
  let ?N = "M - {(RIBLeft # i,j)}"
  let ?xs = "map (ri_route_at ?N \<circ> Cons RIBLeft) ps"
  note dx = ri_colour_left_list(1)[OF residual dis sp]
  note sx = ri_colour_left_list(2)[OF residual dis sp]
  have wf0: "ri_proc_wf G T (ri_act_plug C L0)" by (rule ri_all_cut_typed, fact cut)
  have fin: "finite (ri_all_positions (ri_act_plug C L0))" by (rule ri_all_positions_finite, fact wf0)
  have sub: "ri_colour_side RIBRight ?N \<subseteq> ri_all_positions (ri_act_plug C L0)"
    using ri_colour_side_partition(2)[OF residual] by blast
  have fr: "finite (ri_colour_side RIBRight ?N)" by (rule finite_subset, fact sub, fact fin)
  from ri_all_finite_list[OF fr] obtain ys where dy: "distinct ys" and sy: "set ys = ri_colour_side RIBRight ?N" by (elim exE conjE)
  have ok: "ri_colour_ok (ri_act_plug C L) ?xs (j # ys)"
    by (rule ri_causal_recolour_sender, fact route, fact pair, fact no, fact residual, fact cut, fact dx, fact sx, fact dy, fact sy)
  from ri_colour_context_factor[OF ctx lw ok out] obtain S E where f: "ri_colour_context G T C J U L ?xs (j # ys) S E" by (elim exE)
  note facts = f[unfolded ri_colour_context_def]
  note ec = facts[THEN conjunct1]
  note cf = facts[THEN conjunct2, THEN conjunct2, THEN conjunct1, unfolded ri_colour_fact_def]
  note cuts = facts[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = facts[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  from ri_all_cuts_cons_inv[OF cf[THEN conjunct1]] obtain X0 where first: "ri_all_cut G T (ri_act_plug C L) j X0"
    and tail: "ri_all_cuts G T X0 ys S" by (elim exE conjE)
  have eq0: "X0 = ri_act_plug C L0" by (rule ri_all_cut_unique, fact first, fact cut)
  have fs: "ri_sc G T F0 S" by (rule ri_colour_right_erase, fact residual, fact dy, fact sy, fact tail[unfolded eq0])
  have ew: "ri_all_cuts G T (ri_act_plug C W) ?xs (ri_act_plug E W)"
    by (rule mp, rule cuts[THEN spec], fact ww)
  have eq: "ri_act_plug D W = ri_act_plug E W" by (rule ri_all_cuts_unique, fact wc, fact ew)
  have wf: "ri_proc_wf G T (ri_act_plug E W)" by (rule ri_act_plug_wf, fact ec, fact ww)
  have l: "ri_sc G T (RIPPar F0 (ri_act_plug E W)) (RIPPar S (ri_act_plug E W))"
    by (rule ri_sc_par_left, fact fs, fact wf)
  have r: "ri_sc G T (ri_act_plug C W) (RIPPar S (ri_act_plug E W))"
    by (rule mp, rule mp, rule uniform[THEN spec], fact ww, fact ns)
  show ?thesis unfolding eq by (rule ri_sc.SCTrans, fact l, rule ri_sc.SCSym, fact r)
qed

end
