theory RI_Boundary_Typed_Cut
  imports RI_Boundary_Semantic_Routes
begin

text \<open>Typed exposure of a specified position, without any SC search.
  The context is an existing active context and the address is fixed.
  The following construction neither identifies equal outputs nor selects
  a different occurrence.\<close>

definition ri_boundary_exposed_at where
  "ri_boundary_exposed_at G T P i \<longleftrightarrow>
    (\<exists>C H U a v. ri_act_wf G T C H U \<and> ri_proc_wf H U (RIPVOut a v) \<and>
      P = ri_act_plug C (RIPVOut a v) \<and> i = ri_active_address C)"

lemma ri_boundary_exposed_left:
  assumes h: "ri_boundary_exposed_at G T P i" and w: "ri_proc_wf G T Q"
  shows "ri_boundary_exposed_at G T (RIPPar P Q) (RIBLeft # i)"
proof -
  obtain C H U a v where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U (RIPVOut a v)"
    and p: "P = ri_act_plug C (RIPVOut a v)" and ix: "i = ri_active_address C"
    using h unfolding ri_boundary_exposed_at_def by (elim exE conjE)
  have cc: "ri_act_wf G T (RIAParL Q # C) H U" by (rule ri_act_wf.ALeft[OF c w])
  have pp: "RIPPar P Q = ri_act_plug (RIAParL Q # C) (RIPVOut a v)" unfolding p by simp
  have ii: "RIBLeft # i = ri_active_address (RIAParL Q # C)" unfolding ix by simp
  show ?thesis unfolding ri_boundary_exposed_at_def
    by (rule exI[where x="RIAParL Q # C"], rule exI[where x=H], rule exI[where x=U],
        rule exI[where x=a], rule exI[where x=v], rule conjI, rule cc, rule conjI, rule o, rule conjI, rule pp, rule ii)
qed

lemma ri_boundary_exposed_right:
  assumes h: "ri_boundary_exposed_at G T Q i" and w: "ri_proc_wf G T P"
  shows "ri_boundary_exposed_at G T (RIPPar P Q) (RIBRight # i)"
proof -
  obtain C H U a v where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U (RIPVOut a v)"
    and q: "Q = ri_act_plug C (RIPVOut a v)" and ix: "i = ri_active_address C"
    using h unfolding ri_boundary_exposed_at_def by (elim exE conjE)
  have cc: "ri_act_wf G T (RIAParR P # C) H U" by (rule ri_act_wf.ARight[OF w c])
  have pp: "RIPPar P Q = ri_act_plug (RIAParR P # C) (RIPVOut a v)" unfolding q by simp
  have ii: "RIBRight # i = ri_active_address (RIAParR P # C)" unfolding ix by simp
  show ?thesis unfolding ri_boundary_exposed_at_def
    by (rule exI[where x="RIAParR P # C"], rule exI[where x=H], rule exI[where x=U],
        rule exI[where x=a], rule exI[where x=v], rule conjI, rule cc, rule conjI, rule o, rule conjI, rule pp, rule ii)
qed

lemma ri_boundary_exposed_new:
  assumes h: "ri_boundary_exposed_at (G(n := Some K)) T P i"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
  shows "ri_boundary_exposed_at G T (RIPNew n K P) (RIBBody # i)"
proof -
  obtain C H U a v where c: "ri_act_wf (G(n := Some K)) T C H U" and o: "ri_proc_wf H U (RIPVOut a v)"
    and p: "P = ri_act_plug C (RIPVOut a v)" and ix: "i = ri_active_address C"
    using h unfolding ri_boundary_exposed_at_def by (elim exE conjE)
  have cc: "ri_act_wf G T (RIANew n K # C) H U" by (rule ri_act_wf.ANew[OF fg ft fr c])
  have pp: "RIPNew n K P = ri_act_plug (RIANew n K # C) (RIPVOut a v)" unfolding p by simp
  have ii: "RIBBody # i = ri_active_address (RIANew n K # C)" unfolding ix by simp
  show ?thesis unfolding ri_boundary_exposed_at_def
    by (rule exI[where x="RIANew n K # C"], rule exI[where x=H], rule exI[where x=U],
        rule exI[where x=a], rule exI[where x=v], rule conjI, rule cc, rule conjI, rule o, rule conjI, rule pp, rule ii)
qed

lemma ri_boundary_exposed_out:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPVOut a v)"
  shows "ri_boundary_exposed_at G T (RIPVOut a v) []"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have c: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have p: "(RIPVOut a v :: 'd ri_proc) = ri_act_plug [] (RIPVOut a v)" by simp
  show ?thesis unfolding ri_boundary_exposed_at_def
    by (rule exI[where x="[]"], rule exI[where x=G], rule exI[where x=T],
        rule exI[where x=a], rule exI[where x=v], rule conjI, rule c, rule conjI, rule wf, rule conjI, rule p, simp)
qed

lemma ri_boundary_exposed_total:
  assumes wf: "ri_proc_wf G T P" and pos: "i \<in> ri_output_positions P"
  shows "ri_boundary_exposed_at G T P i"
  using wf pos
proof (induction arbitrary: i rule: ri_proc_wf.induct)
  case WFZero
  show ?case using WFZero.prems by simp
next
  case (WFPar G T P Q)
  have split: "(\<exists>j. i = RIBLeft # j \<and> j \<in> ri_output_positions P) \<or>
      (\<exists>j. i = RIBRight # j \<and> j \<in> ri_output_positions Q)"
    using WFPar.prems unfolding ri_output_positions_par ri_path_prefix_def by auto
  from split show ?case
  proof (rule disjE)
    assume ex: "\<exists>j. i = RIBLeft # j \<and> j \<in> ri_output_positions P"
    from ex obtain j where eq: "i = RIBLeft # j" and j: "j \<in> ri_output_positions P" by (elim exE conjE)
    have h: "ri_boundary_exposed_at G T P j" by (rule WFPar.IH(1)[OF j])
    show ?thesis unfolding eq by (rule ri_boundary_exposed_left[OF h WFPar.hyps(4)])
  next
    assume ex: "\<exists>j. i = RIBRight # j \<and> j \<in> ri_output_positions Q"
    from ex obtain j where eq: "i = RIBRight # j" and j: "j \<in> ri_output_positions Q" by (elim exE conjE)
    have h: "ri_boundary_exposed_at G T Q j" by (rule WFPar.IH(2)[OF j])
    show ?thesis unfolding eq by (rule ri_boundary_exposed_right[OF h WFPar.hyps(3)])
  qed
next
  case WFRep
  show ?case using WFRep.prems by simp
next
  case (WFNew G T n K P)
  obtain j where eq: "i = RIBBody # j" and j: "j \<in> ri_output_positions P"
    using WFNew.prems unfolding ri_output_positions_new ri_path_prefix_def by (elim imageE) simp
  have h: "ri_boundary_exposed_at (G(n := Some K)) T P j" by (rule WFNew.IH[OF j])
  show ?case unfolding eq by (rule ri_boundary_exposed_new[OF h WFNew.hyps(1,2,3)])
next
  case WFNIn
  show ?case using WFNIn.prems by simp
next
  case WFNOut
  show ?case using WFNOut.prems by simp
next
  case WFVIn
  show ?case using WFVIn.prems by simp
next
  case (WFVOut G T a D v)
  have ix: "i = []" using WFVOut.prems by simp
  have w: "ri_proc_wf G T (RIPVOut a v)" by (rule ri_proc_wf.WFVOut, rule WFVOut.hyps(1), rule WFVOut.hyps(2), rule WFVOut.hyps(3), rule WFVOut.hyps(4))
  show ?case unfolding ix by (rule ri_boundary_exposed_out[OF w])
next
  case WFNGuard
  show ?case using WFNGuard.prems by simp
next
  case WFVGuard
  show ?case using WFVGuard.prems by simp
qed

text \<open>Cut replaces just the indicated output by zero in its actual
  typed context. It deliberately does not simplify the surrounding tree,
  so addresses of every other active output stay unchanged.\<close>

definition ri_boundary_cut where
  "ri_boundary_cut G T P i Q \<longleftrightarrow>
    (\<exists>C H U a v. ri_act_wf G T C H U \<and> ri_proc_wf H U (RIPVOut a v) \<and>
      P = ri_act_plug C (RIPVOut a v) \<and> i = ri_active_address C \<and> Q = ri_act_plug C RIPZero)"

lemma ri_boundary_cut_exists:
  assumes wf: "ri_proc_wf G T P" and i: "i \<in> ri_output_positions P"
  shows "\<exists>Q. ri_boundary_cut G T P i Q"
proof -
  have ex: "ri_boundary_exposed_at G T P i" by (rule ri_boundary_exposed_total[OF wf i])
  obtain C H U a v where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U (RIPVOut a v)"
    and p: "P = ri_act_plug C (RIPVOut a v)" and ix: "i = ri_active_address C"
    using ex unfolding ri_boundary_exposed_at_def by (elim exE conjE)
  show ?thesis unfolding ri_boundary_cut_def
    by (rule exI[where x="ri_act_plug C RIPZero"], rule exI[where x=C], rule exI[where x=H], rule exI[where x=U],
        rule exI[where x=a], rule exI[where x=v], rule conjI, rule c, rule conjI, rule o, rule conjI, rule p, rule conjI, rule ix, rule refl)
qed

lemma ri_boundary_cut_typed:
  assumes h: "ri_boundary_cut G T P i Q"
  shows "ri_proc_wf G T Q"
proof -
  obtain C H U a v where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U (RIPVOut a v)"
    and q: "Q = ri_act_plug C RIPZero" using h unfolding ri_boundary_cut_def by (elim exE conjE)
  note fin = ri_act_hole_finite[OF c]
  have z: "ri_proc_wf H U RIPZero" by (rule ri_proc_wf.WFZero, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  show ?thesis unfolding q by (rule ri_act_plug_wf[OF c z])
qed

lemma ri_boundary_cut_source:
  assumes h: "ri_boundary_cut G T P i Q"
  shows "ri_proc_wf G T P"
proof -
  obtain C H U a v where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U (RIPVOut a v)"
    and p: "P = ri_act_plug C (RIPVOut a v)" using h unfolding ri_boundary_cut_def by (elim exE conjE)
  show ?thesis unfolding p by (rule ri_act_plug_wf[OF c o])
qed

lemma ri_boundary_plug_insert_positions:
  "ri_output_positions (ri_act_plug C (RIPVOut a v)) =
    insert (ri_active_address C) (ri_output_positions (ri_act_plug C RIPZero))"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: ri_output_positions_par ri_output_positions_new ri_path_prefix_def Cons.IH image_insert insert_absorb)
qed

lemma ri_boundary_plug_cut_absent:
  "ri_active_address C \<notin> ri_output_positions (ri_act_plug C RIPZero)"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (auto simp: ri_output_positions_par ri_output_positions_new ri_path_prefix_def Cons.IH)
qed

lemma ri_boundary_plug_cut_support:
  "supp (ri_act_plug C RIPZero) \<subseteq> supp (ri_act_plug C (RIPVOut a v))"
proof (induction C)
  case Nil
  show ?case by (simp add: ri_proc_supp_zero)
next
  case (Cons f C)
  show ?case using Cons.IH
    by (cases f) (auto simp: ri_proc_supp_par ri_proc_supp_new)
qed

lemma ri_boundary_cut_positions:
  assumes h: "ri_boundary_cut G T P i Q"
  shows "ri_output_positions Q = ri_output_positions P - {i}"
proof -
  obtain C H U a v where c: "ri_act_wf G T C H U" and p: "P = ri_act_plug C (RIPVOut a v)"
    and ix: "i = ri_active_address C" and q: "Q = ri_act_plug C RIPZero"
    using h unfolding ri_boundary_cut_def by (elim exE conjE)
  show ?thesis unfolding p q ix ri_boundary_plug_insert_positions
    using ri_boundary_plug_cut_absent[where C=C] by auto
qed

lemma ri_boundary_cut_support:
  assumes h: "ri_boundary_cut G T P i Q"
  shows "supp Q \<subseteq> supp P"
proof -
  obtain C H U a v where c: "ri_act_wf G T C H U" and p: "P = ri_act_plug C (RIPVOut a v)"
    and q: "Q = ri_act_plug C RIPZero" using h unfolding ri_boundary_cut_def by (elim exE conjE)
  show ?thesis unfolding p q by (rule ri_boundary_plug_cut_support)
qed

lemma ri_boundary_cut_selected:
  assumes h: "ri_boundary_cut G T P i Q"
  shows "i \<in> ri_output_positions P"
proof -
  obtain C H U a v where c: "ri_act_wf G T C H U" and p: "P = ri_act_plug C (RIPVOut a v)"
    and ix: "i = ri_active_address C" using h unfolding ri_boundary_cut_def by (elim exE conjE)
  show ?thesis unfolding p ix ri_boundary_plug_insert_positions by (rule insertI1)
qed

end
