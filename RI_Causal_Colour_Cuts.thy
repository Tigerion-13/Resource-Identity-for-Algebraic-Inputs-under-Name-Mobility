theory RI_Causal_Colour_Cuts
  imports RI_Causal_Leaf_Owner_Routes
begin

text \<open>Ordered projections of a cut list. No permutation or choice
of a new cut schedule is required at a binary node.\<close>
definition ri_colour_paths :: "ri_boundary_edge \<Rightarrow> ri_boundary_path list \<Rightarrow> ri_boundary_path list" where
  "ri_colour_paths e ps = map tl (filter (\<lambda>i. \<exists>j. i = e # j) ps)"

lemma ri_colour_paths_Nil [simp]: "ri_colour_paths e [] = []"
  by (simp add: ri_colour_paths_def)
lemma ri_colour_paths_Cons [simp]:
  "ri_colour_paths e ((f # i) # ps) = (if e = f then i # ri_colour_paths e ps else ri_colour_paths e ps)"
  by (simp add: ri_colour_paths_def)
lemma ri_colour_paths_set:
  "set (ri_colour_paths e ps) = {i. e # i \<in> set ps}"
  unfolding ri_colour_paths_def set_map set_filter
proof (rule equalityI)
  show "tl ` {p \<in> set ps. \<exists>j. p = e # j} \<subseteq> {i. e # i \<in> set ps}"
    by auto
  show "{i. e # i \<in> set ps} \<subseteq> tl ` {p \<in> set ps. \<exists>j. p = e # j}"
  proof (rule subsetI)
    fix i assume h: "i \<in> {i. e # i \<in> set ps}"
    have mem: "e # i \<in> set ps" using h by simp
    have chosen: "e # i \<in> {p \<in> set ps. \<exists>j. p = e # j}"
      using mem by blast
    have tail_eq: "i = tl (e # i)" by simp
    show "i \<in> tl ` {p \<in> set ps. \<exists>j. p = e # j}"
      by (rule image_eqI[where x="e # i"], fact tail_eq, fact chosen)
  qed
qed
lemma ri_colour_paths_distinct:
  assumes "distinct ps"
  shows "distinct (ri_colour_paths e ps)"
proof -
  let ?ps = "filter (\<lambda>i. \<exists>j. i = e # j) ps"
  have d: "distinct ?ps" using assms by simp
  have inj: "inj_on tl (set ?ps)" unfolding inj_on_def by auto
  show ?thesis unfolding ri_colour_paths_def by (subst distinct_map, rule conjI, fact d, fact inj)
qed

lemma ri_colour_par_cuts:
  assumes shape: "\<forall>i\<in>set ps. (\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)"
    and lc: "ri_all_cuts G T P (ri_colour_paths RIBLeft ps) A"
    and rc: "ri_all_cuts G T Q (ri_colour_paths RIBRight ps) B"
  shows "ri_all_cuts G T (RIPPar P Q) ps (RIPPar A B)"
  using shape lc rc
proof (induction ps arbitrary: P Q)
  case Nil
  have l: "ri_all_cuts G T P [] A" using Nil.prems(2) by simp
  have r: "ri_all_cuts G T Q [] B" using Nil.prems(3) by simp
  have p: "P = A" by (rule ri_all_cuts_nil_inv, fact l)
  have q: "Q = B" by (rule ri_all_cuts_nil_inv, fact r)
  note pw = ri_all_cuts_typed[OF l]
  note qw = ri_all_cuts_typed[OF r]
  note fin = ri_proc_wf_finite[OF pw]
  show ?case unfolding p q by (rule ri_all_cuts.BCNil, rule ri_proc_wf.WFPar,
    fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact pw, fact qw)
next
  case (Cons i ps)
  have tail: "\<forall>j\<in>set ps. (\<exists>u. j = RIBLeft # u) \<or> (\<exists>u. j = RIBRight # u)"
    using Cons.prems(1) by simp
  have shape: "(\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)"
    using Cons.prems(1) by simp
  from shape show ?case
  proof (rule disjE)
    assume ex: "\<exists>j. i = RIBLeft # j"
    from ex obtain j where ix: "i = RIBLeft # j" by (elim exE)
    have left: "ri_all_cuts G T P (j # ri_colour_paths RIBLeft ps) A" using Cons.prems(2) unfolding ix by simp
    have right: "ri_all_cuts G T Q (ri_colour_paths RIBRight ps) B" using Cons.prems(3) unfolding ix by simp
    from ri_all_cuts_cons_inv[OF left] obtain P' where cut: "ri_all_cut G T P j P'"
      and rest: "ri_all_cuts G T P' (ri_colour_paths RIBLeft ps) A" by (elim exE conjE)
    have first: "ri_all_cut G T (RIPPar P Q) i (RIPPar P' Q)"
      unfolding ix by (rule ri_all_cut_left, fact cut, rule ri_all_cuts_source, fact right)
    have rem: "ri_all_cuts G T (RIPPar P' Q) ps (RIPPar A B)"
      by (rule Cons.IH, fact tail, fact rest, fact right)
    show ?thesis by (rule ri_all_cuts.BCCons, fact first, fact rem)
  next
    assume ex: "\<exists>j. i = RIBRight # j"
    from ex obtain j where ix: "i = RIBRight # j" by (elim exE)
    have left: "ri_all_cuts G T P (ri_colour_paths RIBLeft ps) A" using Cons.prems(2) unfolding ix by simp
    have right: "ri_all_cuts G T Q (j # ri_colour_paths RIBRight ps) B" using Cons.prems(3) unfolding ix by simp
    from ri_all_cuts_cons_inv[OF right] obtain Q' where cut: "ri_all_cut G T Q j Q'"
      and rest: "ri_all_cuts G T Q' (ri_colour_paths RIBRight ps) B" by (elim exE conjE)
    have first: "ri_all_cut G T (RIPPar P Q) i (RIPPar P Q')"
      unfolding ix by (rule ri_all_cut_right, fact cut, rule ri_all_cuts_source, fact left)
    have rem: "ri_all_cuts G T (RIPPar P Q') ps (RIPPar A B)"
      by (rule Cons.IH, fact tail, fact left, fact rest)
    show ?thesis by (rule ri_all_cuts.BCCons, fact first, fact rem)
  qed
qed

lemma ri_colour_new_cuts:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and shape: "\<forall>i\<in>set ps. \<exists>j. i = RIBBody # j"
    and cut: "ri_all_cuts (G(n := Some K)) T P (ri_colour_paths RIBBody ps) A"
  shows "ri_all_cuts G T (RIPNew n K P) ps (RIPNew n K A)"
  using shape cut
proof (induction ps arbitrary: P)
  case Nil
  have c: "ri_all_cuts (G(n := Some K)) T P [] A"
    using Nil.prems(2) by (simp only: ri_colour_paths_Nil fun_upd_def)
  have eq: "P = A" by (rule ri_all_cuts_nil_inv, fact c)
  show ?case unfolding eq by (rule ri_all_cuts.BCNil, rule ri_proc_wf.WFNew,
    fact fg, fact ft, fact fr, rule ri_all_cuts_typed, fact c)
next
  case (Cons i ps)
  from Cons.prems(1) obtain j where ix: "i = RIBBody # j" by auto
  have path_eq: "ri_colour_paths RIBBody (i # ps) = j # ri_colour_paths RIBBody ps"
    unfolding ix by simp
  have c: "ri_all_cuts (G(n := Some K)) T P (j # ri_colour_paths RIBBody ps) A"
    using Cons.prems(2) by (simp only: path_eq fun_upd_def)
  from ri_all_cuts_cons_inv[OF c] obtain P' where first: "ri_all_cut (G(n := Some K)) T P j P'"
    and rest: "ri_all_cuts (G(n := Some K)) T P' (ri_colour_paths RIBBody ps) A" by (elim exE conjE)
  have lifted: "ri_all_cut G T (RIPNew n K P) i (RIPNew n K P')"
    unfolding ix by (rule ri_all_cut_new, fact first, fact fg, fact ft, fact fr)
  have tail: "\<forall>i\<in>set ps. \<exists>j. i = RIBBody # j" using Cons.prems(1) by simp
  have rem: "ri_all_cuts G T (RIPNew n K P') ps (RIPNew n K A)"
    by (rule Cons.IH, fact tail, fact rest)
  show ?case by (rule ri_all_cuts.BCCons, fact lifted, fact rem)
qed

end
