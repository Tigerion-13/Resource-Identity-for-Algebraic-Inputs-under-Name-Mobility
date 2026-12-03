theory RI_Causal_Prefix_Exposure
  imports RI_Causal_Prefix_Routes
begin

text \<open>Recover a typed representative at the prescribed address, with
  all lexical restriction frames retained. No SC search is used.\<close>

definition ri_prefix_exposed_at where
  "ri_prefix_exposed_at t G T P i \<longleftrightarrow>
    (\<exists>C H U B. ri_act_wf G T C H U \<and> ri_proc_wf H U B \<and>
      [] \<in> ri_prefix_positions t B \<and> P = ri_act_plug C B \<and> i = ri_active_address C)"

lemma ri_prefix_exposed_root:
  assumes wf: "ri_proc_wf G T P" and root: "[] \<in> ri_prefix_positions t P"
  shows "ri_prefix_exposed_at t G T P []"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have ctx: "ri_act_wf G T [] G T"
    by (rule ri_act_wf.AHole, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  show ?thesis unfolding ri_prefix_exposed_at_def
    by (rule exI[where x="[]"], rule exI[where x=G], rule exI[where x=T],
        rule exI[where x=P], rule conjI, fact ctx, rule conjI, fact wf,
        rule conjI, fact root, simp)
qed

lemma ri_prefix_exposed_left:
  assumes h: "ri_prefix_exposed_at t G T P i" and w: "ri_proc_wf G T Q"
  shows "ri_prefix_exposed_at t G T (RIPPar P Q) (RIBLeft # i)"
proof -
  obtain C H U B where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U B"
    and root: "[] \<in> ri_prefix_positions t B"
    and p: "P = ri_act_plug C B" and ix: "i = ri_active_address C"
    using h unfolding ri_prefix_exposed_at_def by (elim exE conjE)
  have cc: "ri_act_wf G T (RIAParL Q # C) H U" by (rule ri_act_wf.ALeft[OF c w])
  have pp: "RIPPar P Q = ri_act_plug (RIAParL Q # C) B" unfolding p by simp
  have ii: "RIBLeft # i = ri_active_address (RIAParL Q # C)" unfolding ix by simp
  show ?thesis unfolding ri_prefix_exposed_at_def
    by (rule exI[where x="RIAParL Q # C"], rule exI[where x=H], rule exI[where x=U],
        rule exI[where x=B], rule conjI, rule cc, rule conjI, rule o, rule conjI, fact root, rule conjI, rule pp, rule ii)
qed

lemma ri_prefix_exposed_right:
  assumes h: "ri_prefix_exposed_at t G T Q i" and w: "ri_proc_wf G T P"
  shows "ri_prefix_exposed_at t G T (RIPPar P Q) (RIBRight # i)"
proof -
  obtain C H U B where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U B"
    and root: "[] \<in> ri_prefix_positions t B"
    and q: "Q = ri_act_plug C B" and ix: "i = ri_active_address C"
    using h unfolding ri_prefix_exposed_at_def by (elim exE conjE)
  have cc: "ri_act_wf G T (RIAParR P # C) H U" by (rule ri_act_wf.ARight[OF w c])
  have pp: "RIPPar P Q = ri_act_plug (RIAParR P # C) B" unfolding q by simp
  have ii: "RIBRight # i = ri_active_address (RIAParR P # C)" unfolding ix by simp
  show ?thesis unfolding ri_prefix_exposed_at_def
    by (rule exI[where x="RIAParR P # C"], rule exI[where x=H], rule exI[where x=U],
        rule exI[where x=B], rule conjI, rule cc, rule conjI, rule o, rule conjI, fact root, rule conjI, rule pp, rule ii)
qed

lemma ri_prefix_exposed_new:
  assumes h: "ri_prefix_exposed_at t (G(n := Some K)) T P i"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
  shows "ri_prefix_exposed_at t G T (RIPNew n K P) (RIBBody # i)"
proof -
  obtain C H U B where c: "ri_act_wf (G(n := Some K)) T C H U" and o: "ri_proc_wf H U B"
    and root: "[] \<in> ri_prefix_positions t B"
    and p: "P = ri_act_plug C B" and ix: "i = ri_active_address C"
    using h unfolding ri_prefix_exposed_at_def by (elim exE conjE)
  have cc: "ri_act_wf G T (RIANew n K # C) H U" by (rule ri_act_wf.ANew[OF fg ft fr c])
  have pp: "RIPNew n K P = ri_act_plug (RIANew n K # C) B" unfolding p by simp
  have ii: "RIBBody # i = ri_active_address (RIANew n K # C)" unfolding ix by simp
  show ?thesis unfolding ri_prefix_exposed_at_def
    by (rule exI[where x="RIANew n K # C"], rule exI[where x=H], rule exI[where x=U],
        rule exI[where x=B], rule conjI, rule cc, rule conjI, rule o, rule conjI, fact root, rule conjI, rule pp, rule ii)
qed

lemma ri_prefix_exposed_total:
  assumes wf: "ri_proc_wf G T P" and pos: "i \<in> ri_prefix_positions t P"
  shows "ri_prefix_exposed_at t G T P i"
  using wf pos
proof (induction arbitrary: i rule: ri_proc_wf.induct)
  case WFZero
  show ?case using WFZero.prems by simp
next
  case (WFPar G T P Q)
  have split: "(\<exists>j. i = RIBLeft # j \<and> j \<in> ri_prefix_positions t P) \<or>
      (\<exists>j. i = RIBRight # j \<and> j \<in> ri_prefix_positions t Q)"
    using WFPar.prems unfolding ri_prefix_positions_par ri_path_prefix_def by auto
  from split show ?case
  proof (rule disjE)
    assume ex: "\<exists>j. i = RIBLeft # j \<and> j \<in> ri_prefix_positions t P"
    from ex obtain j where eq: "i = RIBLeft # j" and j: "j \<in> ri_prefix_positions t P" by (elim exE conjE)
    have h: "ri_prefix_exposed_at t G T P j" by (rule WFPar.IH(1), fact j)
    show ?thesis unfolding eq by (rule ri_prefix_exposed_left, fact h, fact WFPar.hyps(4))
  next
    assume ex: "\<exists>j. i = RIBRight # j \<and> j \<in> ri_prefix_positions t Q"
    from ex obtain j where eq: "i = RIBRight # j" and j: "j \<in> ri_prefix_positions t Q" by (elim exE conjE)
    have h: "ri_prefix_exposed_at t G T Q j" by (rule WFPar.IH(2), fact j)
    show ?thesis unfolding eq by (rule ri_prefix_exposed_right, fact h, fact WFPar.hyps(3))
  qed
next
  case (WFRep G T P)
  have ix: "i = []" using WFRep.prems by (simp split: if_splits)
  have root: "[] \<in> ri_prefix_positions t (RIPRep P)" by (fact WFRep.prems[unfolded ix])
  have w: "ri_proc_wf G T (RIPRep P)"
    by (rule ri_proc_wf.WFRep, fact WFRep.hyps(1), fact WFRep.hyps(2), fact WFRep.hyps(3))
  show ?case unfolding ix by (rule ri_prefix_exposed_root, fact w, fact root)
next
  case (WFNew G T n K P)
  obtain j where eq: "i = RIBBody # j" and j: "j \<in> ri_prefix_positions t P"
    using WFNew.prems unfolding ri_prefix_positions_new ri_path_prefix_def by (elim imageE) simp
  have h: "ri_prefix_exposed_at t (G(n := Some K)) T P j" by (rule WFNew.IH, fact j)
  show ?case unfolding eq by (rule ri_prefix_exposed_new, fact h, fact WFNew.hyps(1), fact WFNew.hyps(2), fact WFNew.hyps(3))
next
  case (WFNIn G T a n K P)
  have ix: "i = []" using WFNIn.prems by (simp split: if_splits)
  have root: "[] \<in> ri_prefix_positions t (RIPNIn a n K P)" by (fact WFNIn.prems[unfolded ix])
  have w: "ri_proc_wf G T (RIPNIn a n K P)"
    by (rule ri_proc_wf.WFNIn, fact WFNIn.hyps(1), fact WFNIn.hyps(2), fact WFNIn.hyps(3), fact WFNIn.hyps(4), fact WFNIn.hyps(5))
  show ?case unfolding ix by (rule ri_prefix_exposed_root, fact w, fact root)
next
  case (WFNOut G T a n K)
  have ix: "i = []" using WFNOut.prems by (simp split: if_splits)
  have w: "ri_proc_wf G T (RIPNOut a n)"
    by (rule ri_proc_wf.WFNOut, fact WFNOut.hyps(1), fact WFNOut.hyps(2), fact WFNOut.hyps(3), fact WFNOut.hyps(4))
  show ?case unfolding ix
    by (rule ri_prefix_exposed_root, fact w, fact WFNOut.prems[unfolded ix])
next
  case (WFVIn G T e D x P)
  have ix: "i = []" using WFVIn.prems by (simp split: if_splits)
  have root: "[] \<in> ri_prefix_positions t (RIPVIn e x P)" by (fact WFVIn.prems[unfolded ix])
  have w: "ri_proc_wf G T (RIPVIn e x P)"
    by (rule ri_proc_wf.WFVIn, fact WFVIn.hyps(1), fact WFVIn.hyps(2), fact WFVIn.hyps(3), fact WFVIn.hyps(4), fact WFVIn.hyps(5))
  show ?case unfolding ix by (rule ri_prefix_exposed_root, fact w, fact root)
next
  case (WFVOut G T a D v)
  have ix: "i = []" using WFVOut.prems by (simp split: if_splits)
  have w: "ri_proc_wf G T (RIPVOut a v)"
    by (rule ri_proc_wf.WFVOut, fact WFVOut.hyps(1), fact WFVOut.hyps(2), fact WFVOut.hyps(3), fact WFVOut.hyps(4))
  show ?case unfolding ix
    by (rule ri_prefix_exposed_root, fact w, fact WFVOut.prems[unfolded ix])
next
  case (WFNGuard G T c P)
  have ix: "i = []" using WFNGuard.prems by (simp split: if_splits)
  have root: "[] \<in> ri_prefix_positions t (RIPNGuard c P)" by (fact WFNGuard.prems[unfolded ix])
  have w: "ri_proc_wf G T (RIPNGuard c P)"
    by (rule ri_proc_wf.WFNGuard, fact WFNGuard.hyps(1), fact WFNGuard.hyps(2), fact WFNGuard.hyps(3), fact WFNGuard.hyps(4))
  show ?case unfolding ix by (rule ri_prefix_exposed_root, fact w, fact root)
next
  case (WFVGuard G T c P)
  have ix: "i = []" using WFVGuard.prems by (simp split: if_splits)
  have root: "[] \<in> ri_prefix_positions t (RIPVGuard c P)" by (fact WFVGuard.prems[unfolded ix])
  have w: "ri_proc_wf G T (RIPVGuard c P)"
    by (rule ri_proc_wf.WFVGuard, fact WFVGuard.hyps(1), fact WFVGuard.hyps(2), fact WFVGuard.hyps(3), fact WFVGuard.hyps(4))
  show ?case unfolding ix by (rule ri_prefix_exposed_root, fact w, fact root)
qed

text \<open>Lexical context accounting. The actual path determines the
  extra declarations. A private name of the hole is bound on this path,
  not merely some name chosen fresh for a different representative.\<close>

lemma ri_prefix_context_dom:
  assumes ctx: "ri_act_wf G T C H U"
  shows "dom H = dom G \<union> ri_boundary_binders C"
  using ctx
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case by simp
next
  case ALeft
  show ?case unfolding ri_boundary_binders.simps by (rule ALeft.IH)
next
  case ARight
  show ?case unfolding ri_boundary_binders.simps by (rule ARight.IH)
next
  case (ANew G T n K C H U)
  have step: "dom H = dom (G(n := Some K)) \<union> ri_boundary_binders C" by (rule ANew.IH)
  have upd: "dom (G(n := Some K)) = insert n (dom G)" by (rule ri_scope_dom_update)
  show ?case unfolding step upd ri_boundary_binders.simps by auto
qed

lemma ri_prefix_context_binders_disjoint:
  assumes ctx: "ri_act_wf G T C H U"
  shows "dom G \<inter> ri_boundary_binders C = {}"
  using ctx
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case by simp
next
  case ALeft
  show ?case unfolding ri_boundary_binders.simps by (rule ALeft.IH)
next
  case ARight
  show ?case unfolding ri_boundary_binders.simps by (rule ARight.IH)
next
  case (ANew G T n K C H U)
  have upd: "dom (G(n := Some K)) = insert n (dom G)" by (rule ri_scope_dom_update)
  have dis: "insert n (dom G) \<inter> ri_boundary_binders C = {}"
    by (fact ANew.IH[unfolded upd])
  show ?case unfolding ri_boundary_binders.simps using dis ANew.hyps(3) by auto
qed

fun ri_prefix_binder_list :: "('p,'k) ri_act_frame list \<Rightarrow> ri_name list" where
  "ri_prefix_binder_list [] = []"
| "ri_prefix_binder_list (RIAParL P # C) = ri_prefix_binder_list C"
| "ri_prefix_binder_list (RIAParR P # C) = ri_prefix_binder_list C"
| "ri_prefix_binder_list (RIANew n K # C) = n # ri_prefix_binder_list C"

lemma ri_prefix_binder_list_set:
  "set (ri_prefix_binder_list C) = ri_boundary_binders C"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH)
qed

lemma ri_prefix_binder_list_distinct:
  assumes ctx: "ri_act_wf G T C H U"
  shows "distinct (ri_prefix_binder_list C)"
  using ctx
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case by simp
next
  case ALeft
  show ?case unfolding ri_prefix_binder_list.simps by (rule ALeft.IH)
next
  case ARight
  show ?case unfolding ri_prefix_binder_list.simps by (rule ARight.IH)
next
  case (ANew G T n K C H U)
  have dis: "dom (G(n := Some K)) \<inter> ri_boundary_binders C = {}"
    by (rule ri_prefix_context_binders_disjoint, fact ANew.hyps(4))
  have upd: "dom (G(n := Some K)) = insert n (dom G)" by (rule ri_scope_dom_update)
  have absent: "n \<notin> ri_boundary_binders C" using dis[unfolded upd] by auto
  show ?case using absent ANew.IH by (simp add: ri_prefix_binder_list_set)
qed

lemma ri_prefix_private_binder_unique:
  assumes ctx: "ri_act_wf G T C H U" and local_decl: "H a = Some K" and fresh_outer: "a \<notin> dom G"
  shows "\<exists>!j. j < length (ri_prefix_binder_list C) \<and> ri_prefix_binder_list C ! j = a"
proof -
  let ?ns = "ri_prefix_binder_list C"
  have dom: "dom H = dom G \<union> ri_boundary_binders C" by (rule ri_prefix_context_dom, fact ctx)
  have a: "a \<in> dom H" using local_decl by (simp add: dom_def)
  have bound: "a \<in> ri_boundary_binders C" using a[unfolded dom] fresh_outer by auto
  have mem: "a \<in> set ?ns" unfolding ri_prefix_binder_list_set by (fact bound)
  have ex: "\<exists>j<length ?ns. ?ns ! j = a" using mem unfolding in_set_conv_nth by auto
  from ex obtain j where j: "j < length ?ns" and at: "?ns ! j = a" by (elim exE conjE)
  have dist: "distinct ?ns" by (rule ri_prefix_binder_list_distinct, fact ctx)
  have inj: "inj_on ((!) ?ns) {i. i < length ?ns}" by (rule ri_boundary_nth_inj, fact dist)
  show ?thesis
  proof (rule ex1I[where a=j])
    show "j < length ?ns \<and> ?ns ! j = a" by (rule conjI, fact j, fact at)
    fix l assume l: "l < length ?ns \<and> ?ns ! l = a"
    have le: "l \<in> {i. i < length ?ns}" using l by simp
    have je: "j \<in> {i. i < length ?ns}" using j by simp
    have eq: "?ns ! l = ?ns ! j" using l at by simp
    show "l = j" by (rule inj_onD, fact inj, fact eq, fact le, fact je)
  qed
qed

end
