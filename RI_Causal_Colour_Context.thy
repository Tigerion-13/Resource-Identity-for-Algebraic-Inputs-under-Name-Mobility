theory RI_Causal_Colour_Context
  imports RI_Causal_Colour_Factor
begin

lemma ri_colour_plug_names_mono:
  assumes sub: "ri_proc_names W \<subseteq> ri_proc_names B"
  shows "ri_proc_names (ri_act_plug C W) \<subseteq> ri_proc_names (ri_act_plug C B)"
proof (induction C)
  case Nil
  show ?case using sub by simp
next
  case (Cons f C)
  show ?case using Cons.IH by (cases f) (auto simp: ri_names_par ri_names_new)
qed

text \<open>S is the EXACT left projection of the old source; it is not
recomputed for a new hole. D is the right projection context. The
uniform clause permits any typed replacement with no additional free
names, including a continuation whose number of active leaves changes.\<close>
definition ri_colour_context where
  "ri_colour_context G T C H U B xs ys S D \<longleftrightarrow>
    ri_act_wf G T D H U \<and> ri_active_address D = ri_active_address C \<and>
    ri_colour_fact G T (ri_act_plug C B) xs ys S (ri_act_plug D B) \<and>
    (\<forall>W. ri_proc_wf H U W \<longrightarrow>
      ri_all_cuts G T (ri_act_plug C W) xs (ri_act_plug D W)) \<and>
    (\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_proc_names W \<subseteq> ri_proc_names B \<longrightarrow>
      ri_sc G T (ri_act_plug C W) (RIPPar S (ri_act_plug D W)))"

lemma ri_colour_context_empty:
  assumes wf: "ri_proc_wf G T B" and ok: "ri_colour_ok B xs ys" and empty: "set xs = {}"
  shows "\<exists>S D. ri_colour_context G T [] G T B xs ys S D"
proof -
  have x: "xs = []" using empty by simp
  from ri_colour_factor[OF wf ok] obtain S R where f: "ri_colour_fact G T B xs ys S R" by (elim exE)
  note fc = f[unfolded ri_colour_fact_def]
  note cutS = fc[THEN conjunct1]
  have eq: "B = R" by (rule ri_all_cuts_nil_inv, fact fc[THEN conjunct2, THEN conjunct1, unfolded x])
  have all: "set ys = ri_all_positions B" using ok empty unfolding ri_colour_ok_def by simp
  have emp: "ri_all_positions S = {}" unfolding ri_all_cuts_positions[OF cutS] all by simp
  have sz: "ri_sc G T S RIPZero" by (rule ri_all_positions_empty_sc, rule ri_all_cuts_typed, fact cutS, fact emp)
  note fin = ri_proc_wf_finite[OF wf]
  have dc: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  have sf: "ri_colour_fact G T (ri_act_plug [] B) xs ys S (ri_act_plug [] B)"
    by (simp only: ri_act_plug.simps, fact f[unfolded eq[symmetric]])
  have cut: "\<forall>W. ri_proc_wf G T W \<longrightarrow> ri_all_cuts G T (ri_act_plug [] W) xs (ri_act_plug [] W)"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf G T W"
    show "ri_all_cuts G T (ri_act_plug [] W) xs (ri_act_plug [] W)"
      by (simp only: x ri_act_plug.simps, rule ri_all_cuts.BCNil, fact w)
  qed
  have uniform: "\<forall>W. ri_proc_wf G T W \<longrightarrow> ri_proc_names W \<subseteq> ri_proc_names B \<longrightarrow>
    ri_sc G T (ri_act_plug [] W) (RIPPar S (ri_act_plug [] W))"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf G T W" and ns: "ri_proc_names W \<subseteq> ri_proc_names B"
    show "ri_sc G T (ri_act_plug [] W) (RIPPar S (ri_act_plug [] W))"
      by (simp only: ri_act_plug.simps, rule ri_sc.SCTrans, rule ri_colour_left_unit, fact w,
        rule ri_sc_par_left, rule ri_sc.SCSym, fact sz, fact w)
  qed
  have res: "ri_colour_context G T [] G T B xs ys S []"
    unfolding ri_colour_context_def by (rule conjI, fact dc, rule conjI, rule refl,
      rule conjI, fact sf, rule conjI, fact cut, fact uniform)
  show ?thesis by (rule exI[where x=S], rule exI[where x="[]"], fact res)
qed

lemma ri_colour_context_Left:
  assumes ok: "ri_colour_ok (ri_act_plug (RIAParL Q # C) B) xs ys"
    and cf: "ri_colour_context G T C H U B (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) S D"
    and sf: "ri_colour_fact G T Q (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) A R"
  shows "ri_colour_context G T (RIAParL Q # C) H U B xs ys (RIPPar S A) (RIAParL R # D)"
proof -
  note c = cf[unfolded ri_colour_context_def]
  note dc = c[THEN conjunct1]
  note addr = c[THEN conjunct2, THEN conjunct1]
  note f = c[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note cuts = c[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = c[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note sfacts = sf[unfolded ri_colour_fact_def]
  note sibling_cut = sfacts[THEN conjunct2, THEN conjunct1]
  note ssc = sfacts[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  have aw: "ri_proc_wf G T A" by (rule ri_all_cuts_typed, fact sfacts[THEN conjunct1])
  have rw: "ri_proc_wf G T R" by (rule ri_all_cuts_typed, fact sibling_cut)
  have d: "ri_act_wf G T (RIAParL R # D) H U"
    by (rule ri_act_wf.ALeft, fact dc, fact rw)
  have adr: "ri_active_address (RIAParL R # D) = ri_active_address (RIAParL Q # C)"
    by (simp only: ri_active_address.simps addr)
  have f0: "ri_colour_ok (RIPPar (ri_act_plug C B) Q) xs ys" using ok by (simp only: ri_act_plug.simps)
  have fact0: "ri_colour_fact G T (ri_act_plug (RIAParL Q # C) B) xs ys (RIPPar S A) (ri_act_plug (RIAParL R # D) B)"
    by (simp only: ri_act_plug.simps, rule ri_colour_par_fact, fact f0, fact f, fact sf)
  have shape: "\<forall>i\<in>set xs. (\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)"
    using f0 unfolding ri_colour_ok_def ri_all_positions_par ri_path_prefix_def by auto
  have cut: "\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_all_cuts G T (ri_act_plug (RIAParL Q # C) W) xs (ri_act_plug (RIAParL R # D) W)"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf H U W"
    have hc: "ri_all_cuts G T (ri_act_plug C W) (ri_colour_paths RIBLeft xs) (ri_act_plug D W)"
      by (rule mp, rule cuts[THEN spec], fact w)
    show "ri_all_cuts G T (ri_act_plug (RIAParL Q # C) W) xs (ri_act_plug (RIAParL R # D) W)"
      by (simp only: ri_act_plug.simps, rule ri_colour_par_cuts, fact shape, fact hc, fact sibling_cut)
  qed
  have unif: "\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_proc_names W \<subseteq> ri_proc_names B \<longrightarrow>
    ri_sc G T (ri_act_plug (RIAParL Q # C) W) (RIPPar (RIPPar S A) (ri_act_plug (RIAParL R # D) W))"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf H U W" and ns: "ri_proc_names W \<subseteq> ri_proc_names B"
    have hsc: "ri_sc G T (ri_act_plug C W) (RIPPar S (ri_act_plug D W))"
      by (rule mp, rule mp, rule uniform[THEN spec], fact w, fact ns)
    have sw: "ri_proc_wf G T S" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_target, fact hsc)
    have dw: "ri_proc_wf G T (ri_act_plug D W)" by (rule ri_act_plug_wf, fact dc, fact w)
    have first: "ri_sc G T (RIPPar (ri_act_plug C W) Q) (RIPPar (RIPPar S (ri_act_plug D W)) (RIPPar A R))"
      by (rule ri_sc.SCPar, fact hsc, fact ssc)
    have second: "ri_sc G T (RIPPar (RIPPar S (ri_act_plug D W)) (RIPPar A R)) (RIPPar (RIPPar S A) (RIPPar (ri_act_plug D W) R))"
      by (rule ri_colour_par_shuffle, fact sw, fact dw, fact aw, fact rw)
    show "ri_sc G T (ri_act_plug (RIAParL Q # C) W) (RIPPar (RIPPar S A) (ri_act_plug (RIAParL R # D) W))"
      by (simp only: ri_act_plug.simps, rule ri_sc.SCTrans, fact first, fact second)
  qed
  show ?thesis unfolding ri_colour_context_def
    by (rule conjI, fact d, rule conjI, fact adr, rule conjI, fact fact0, rule conjI, fact cut, fact unif)
qed

lemma ri_colour_context_Right:
  assumes ok: "ri_colour_ok (ri_act_plug (RIAParR Q # C) B) xs ys"
    and cf: "ri_colour_context G T C H U B (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) S D"
    and sf: "ri_colour_fact G T Q (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) A R"
  shows "ri_colour_context G T (RIAParR Q # C) H U B xs ys (RIPPar A S) (RIAParR R # D)"
proof -
  note c = cf[unfolded ri_colour_context_def]
  note dc = c[THEN conjunct1]
  note addr = c[THEN conjunct2, THEN conjunct1]
  note f = c[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note cuts = c[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = c[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note sfacts = sf[unfolded ri_colour_fact_def]
  note sibling_cut = sfacts[THEN conjunct2, THEN conjunct1]
  note ssc = sfacts[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  have aw: "ri_proc_wf G T A" by (rule ri_all_cuts_typed, fact sfacts[THEN conjunct1])
  have rw: "ri_proc_wf G T R" by (rule ri_all_cuts_typed, fact sibling_cut)
  have d: "ri_act_wf G T (RIAParR R # D) H U"
    by (rule ri_act_wf.ARight, fact rw, fact dc)
  have adr: "ri_active_address (RIAParR R # D) = ri_active_address (RIAParR Q # C)"
    by (simp only: ri_active_address.simps addr)
  have f0: "ri_colour_ok (RIPPar Q (ri_act_plug C B)) xs ys" using ok by (simp only: ri_act_plug.simps)
  have fact0: "ri_colour_fact G T (ri_act_plug (RIAParR Q # C) B) xs ys (RIPPar A S) (ri_act_plug (RIAParR R # D) B)"
    by (simp only: ri_act_plug.simps, rule ri_colour_par_fact, fact f0, fact sf, fact f)
  have shape: "\<forall>i\<in>set xs. (\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)"
    using f0 unfolding ri_colour_ok_def ri_all_positions_par ri_path_prefix_def by auto
  have cut: "\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_all_cuts G T (ri_act_plug (RIAParR Q # C) W) xs (ri_act_plug (RIAParR R # D) W)"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf H U W"
    have hc: "ri_all_cuts G T (ri_act_plug C W) (ri_colour_paths RIBRight xs) (ri_act_plug D W)"
      by (rule mp, rule cuts[THEN spec], fact w)
    show "ri_all_cuts G T (ri_act_plug (RIAParR Q # C) W) xs (ri_act_plug (RIAParR R # D) W)"
      by (simp only: ri_act_plug.simps, rule ri_colour_par_cuts, fact shape, fact sibling_cut, fact hc)
  qed
  have unif: "\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_proc_names W \<subseteq> ri_proc_names B \<longrightarrow>
    ri_sc G T (ri_act_plug (RIAParR Q # C) W) (RIPPar (RIPPar A S) (ri_act_plug (RIAParR R # D) W))"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf H U W" and ns: "ri_proc_names W \<subseteq> ri_proc_names B"
    have hsc: "ri_sc G T (ri_act_plug C W) (RIPPar S (ri_act_plug D W))"
      by (rule mp, rule mp, rule uniform[THEN spec], fact w, fact ns)
    have sw: "ri_proc_wf G T S" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_target, fact hsc)
    have dw: "ri_proc_wf G T (ri_act_plug D W)" by (rule ri_act_plug_wf, fact dc, fact w)
    have first: "ri_sc G T (RIPPar Q (ri_act_plug C W)) (RIPPar (RIPPar A R) (RIPPar S (ri_act_plug D W)))"
      by (rule ri_sc.SCPar, fact ssc, fact hsc)
    have second: "ri_sc G T (RIPPar (RIPPar A R) (RIPPar S (ri_act_plug D W))) (RIPPar (RIPPar A S) (RIPPar R (ri_act_plug D W)))"
      by (rule ri_colour_par_shuffle, fact aw, fact rw, fact sw, fact dw)
    show "ri_sc G T (ri_act_plug (RIAParR Q # C) W) (RIPPar (RIPPar A S) (ri_act_plug (RIAParR R # D) W))"
      by (simp only: ri_act_plug.simps, rule ri_sc.SCTrans, fact first, fact second)
  qed
  show ?thesis unfolding ri_colour_context_def
    by (rule conjI, fact d, rule conjI, fact adr, rule conjI, fact fact0, rule conjI, fact cut, fact unif)
qed

lemma ri_colour_context_New:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and ok: "ri_colour_ok (ri_act_plug (RIANew n K # C) B) xs ys"
    and cf: "ri_colour_context (G(n := Some K)) T C H U B (ri_colour_paths RIBBody xs) (ri_colour_paths RIBBody ys) S D"
  shows "ri_colour_context G T (RIANew n K # C) H U B xs ys (RIPNew n K S) (RIANew n K # D)"
proof -
  let ?J = "G(n := Some K)"
  note c = cf[unfolded ri_colour_context_def]
  note dc = c[THEN conjunct1]
  note addr = c[THEN conjunct2, THEN conjunct1]
  note f = c[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note cuts = c[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = c[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note fc = f[unfolded ri_colour_fact_def]
  note an = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note bn = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have f0: "ri_colour_ok (RIPNew n K (ri_act_plug C B)) xs ys" using ok by (simp only: ri_act_plug.simps)
  have sep: "n \<notin> ri_proc_names S \<or> n \<notin> ri_proc_names (ri_act_plug D B)"
    by (rule ri_colour_new_separation, fact f0, fact an, fact bn)
  have d: "ri_act_wf G T (RIANew n K # D) H U"
    by (rule ri_act_wf.ANew, fact fg, fact ft, fact fr, fact dc)
  have adr: "ri_active_address (RIANew n K # D) = ri_active_address (RIANew n K # C)"
    by (simp only: ri_active_address.simps addr)
  have fact0: "ri_colour_fact G T (ri_act_plug (RIANew n K # C) B) xs ys
    (RIPNew n K S) (ri_act_plug (RIANew n K # D) B)"
    by (simp only: ri_act_plug.simps, rule ri_colour_new_fact, fact fg, fact ft, fact fr, fact f0, fact f)
  have shape: "\<forall>i\<in>set xs. \<exists>j. i = RIBBody # j"
    using f0 unfolding ri_colour_ok_def ri_all_positions_new ri_path_prefix_def by auto
  have cut: "\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_all_cuts G T (ri_act_plug (RIANew n K # C) W) xs (ri_act_plug (RIANew n K # D) W)"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf H U W"
    have hc: "ri_all_cuts ?J T (ri_act_plug C W) (ri_colour_paths RIBBody xs) (ri_act_plug D W)"
      by (rule mp, rule cuts[THEN spec], fact w)
    show "ri_all_cuts G T (ri_act_plug (RIANew n K # C) W) xs (ri_act_plug (RIANew n K # D) W)"
      by (simp only: ri_act_plug.simps, rule ri_colour_new_cuts, fact fg, fact ft, fact fr, fact shape, fact hc)
  qed
  have unif: "\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_proc_names W \<subseteq> ri_proc_names B \<longrightarrow>
    ri_sc G T (ri_act_plug (RIANew n K # C) W) (RIPPar (RIPNew n K S) (ri_act_plug (RIANew n K # D) W))"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf H U W" and ns: "ri_proc_names W \<subseteq> ri_proc_names B"
    have hsc: "ri_sc ?J T (ri_act_plug C W) (RIPPar S (ri_act_plug D W))"
      by (rule mp, rule mp, rule uniform[THEN spec], fact w, fact ns)
    have sw: "ri_proc_wf ?J T S" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_target, fact hsc)
    have dw: "ri_proc_wf ?J T (ri_act_plug D W)" by (rule ri_act_plug_wf, fact dc, fact w)
    have shrink: "ri_proc_names (ri_act_plug D W) \<subseteq> ri_proc_names (ri_act_plug D B)"
      by (rule ri_colour_plug_names_mono, fact ns)
    have sepW: "n \<notin> ri_proc_names S \<or> n \<notin> ri_proc_names (ri_act_plug D W)"
      using sep shrink by blast
    have first: "ri_sc G T (RIPNew n K (ri_act_plug C W)) (RIPNew n K (RIPPar S (ri_act_plug D W)))"
      by (rule ri_sc.SCNew, fact fg, fact ft, fact fr, fact hsc)
    have second: "ri_sc G T (RIPNew n K (RIPPar S (ri_act_plug D W)))
      (RIPPar (RIPNew n K S) (RIPNew n K (ri_act_plug D W)))"
      by (rule ri_colour_new_split, fact fg, fact ft, fact fr, fact sw, fact dw, fact sepW)
    show "ri_sc G T (ri_act_plug (RIANew n K # C) W) (RIPPar (RIPNew n K S) (ri_act_plug (RIANew n K # D) W))"
      by (simp only: ri_act_plug.simps, rule ri_sc.SCTrans, fact first, fact second)
  qed
  show ?thesis unfolding ri_colour_context_def
    by (rule conjI, fact d, rule conjI, fact adr, rule conjI, fact fact0, rule conjI, fact cut, fact unif)
qed

text \<open>Uniform terminal factorization, driven by the actual two-colour
partition of the source. The spectator S is kept fixed, and the same
right context D works for every well-typed name-shrinking replacement.\<close>
theorem ri_colour_context_factor:
  assumes ctx: "ri_act_wf G T C H U" and w: "ri_proc_wf H U B"
    and ok: "ri_colour_ok (ri_act_plug C B) xs ys"
    and outside: "set xs \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
  shows "\<exists>S D. ri_colour_context G T C H U B xs ys S D"
  using ctx ok outside w
proof (induction arbitrary: xs ys rule: ri_act_wf.induct)
  case AHole
  have ok: "ri_colour_ok B xs ys" using AHole.prems(1) by (simp only: ri_act_plug.simps)
  have em: "set xs = {}" using AHole.prems(2) by simp
  show ?case by (rule ri_colour_context_empty, fact AHole.prems(3), fact ok, fact em)
next
  case (ALeft G T C H U Q)
  have ok: "ri_colour_ok (RIPPar (ri_act_plug C B) Q) xs ys" using ALeft.prems(1) by (simp only: ri_act_plug.simps)
  have hok: "ri_colour_ok (ri_act_plug C B) (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys)"
    by (rule ri_colour_par_ok(1), fact ok)
  have sok: "ri_colour_ok Q (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys)"
    by (rule ri_colour_par_ok(2), fact ok)
  have sub: "set (ri_colour_paths RIBLeft xs) \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
    using ALeft.prems(2) unfolding ri_act_plug.simps ri_colour_paths_set ri_all_positions_par ri_path_prefix_def by auto
  from ALeft.IH[OF hok sub ALeft.prems(3)] obtain S D where cf: "ri_colour_context G T C H U B
    (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) S D" by (elim exE)
  from ri_colour_factor[OF ALeft.hyps(2) sok] obtain A R where sf: "ri_colour_fact G T Q
    (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) A R" by (elim exE)
  have f: "ri_colour_context G T (RIAParL Q # C) H U B xs ys (RIPPar S A) (RIAParL R # D)"
    by (rule ri_colour_context_Left, fact ALeft.prems(1), fact cf, fact sf)
  show ?case by (rule exI[where x="RIPPar S A"], rule exI[where x="RIAParL R # D"], fact f)
next
  case (ARight G T Q C H U)
  have ok: "ri_colour_ok (RIPPar Q (ri_act_plug C B)) xs ys" using ARight.prems(1) by (simp only: ri_act_plug.simps)
  have hok: "ri_colour_ok (ri_act_plug C B) (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys)"
    by (rule ri_colour_par_ok(2), fact ok)
  have sok: "ri_colour_ok Q (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys)"
    by (rule ri_colour_par_ok(1), fact ok)
  have sub: "set (ri_colour_paths RIBRight xs) \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
    using ARight.prems(2) unfolding ri_act_plug.simps ri_colour_paths_set ri_all_positions_par ri_path_prefix_def by auto
  from ARight.IH[OF hok sub ARight.prems(3)] obtain S D where cf: "ri_colour_context G T C H U B
    (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) S D" by (elim exE)
  from ri_colour_factor[OF ARight.hyps(1) sok] obtain A R where sf: "ri_colour_fact G T Q
    (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) A R" by (elim exE)
  have f: "ri_colour_context G T (RIAParR Q # C) H U B xs ys (RIPPar A S) (RIAParR R # D)"
    by (rule ri_colour_context_Right, fact ARight.prems(1), fact cf, fact sf)
  show ?case by (rule exI[where x="RIPPar A S"], rule exI[where x="RIAParR R # D"], fact f)
next
  case (ANew G T n K C H U)
  have ok: "ri_colour_ok (RIPNew n K (ri_act_plug C B)) xs ys" using ANew.prems(1) by (simp only: ri_act_plug.simps)
  have hok: "ri_colour_ok (ri_act_plug C B) (ri_colour_paths RIBBody xs) (ri_colour_paths RIBBody ys)"
    by (rule ri_colour_new_ok, fact ok)
  have sub: "set (ri_colour_paths RIBBody xs) \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
    using ANew.prems(2) unfolding ri_act_plug.simps ri_colour_paths_set ri_all_positions_new ri_path_prefix_def by auto
  from ANew.IH[OF hok sub ANew.prems(3)] obtain S D where cf: "ri_colour_context (G(n := Some K)) T C H U B
    (ri_colour_paths RIBBody xs) (ri_colour_paths RIBBody ys) S D" by (elim exE)
  have f: "ri_colour_context G T (RIANew n K # C) H U B xs ys (RIPNew n K S) (RIANew n K # D)"
    by (rule ri_colour_context_New, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), fact ANew.prems(1), fact cf)
  show ?case by (rule exI[where x="RIPNew n K S"], rule exI[where x="RIANew n K # D"], fact f)
qed

end
