theory RI_Boundary_Cut_Lifting
  imports RI_Boundary_Public_Lookup
begin

section \<open>Boundary Semantic Routes\<close>

(* Source theory: RI_Boundary_Semantic_Routes (v1.1.0). Original body follows. *)

text \<open>Public semantic signatures are sets of (subject, equivalent
  expression) pairs. Saturation uses the original polynomial equality,
  not syntax equality. We use sets instead of choosing a representative
  polynomial; equality of signatures composes along the very same
  certificate and route. Bound subjects are intentionally not exposed.\<close>

definition ri_boundary_label :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> (ri_name \<times> ri_value_expression) set" where
  "ri_boundary_label P i = {(a,v). \<exists>w. ri_public_output_at P i a w \<and> ri_poly_eq w v}"

definition ri_label_hide :: "ri_name \<Rightarrow> (ri_name \<times> ri_value_expression) set \<Rightarrow> (ri_name \<times> ri_value_expression) set" where
  "ri_label_hide n A = {av \<in> A. fst av \<noteq> n}"

lemma ri_boundary_label_left [simp]:
  "ri_boundary_label (RIPPar P Q) (RIBLeft # i) = ri_boundary_label P i"
  unfolding ri_boundary_label_def by simp
lemma ri_boundary_label_right [simp]:
  "ri_boundary_label (RIPPar P Q) (RIBRight # i) = ri_boundary_label Q i"
  unfolding ri_boundary_label_def by simp
lemma ri_boundary_label_new [simp]:
  "ri_boundary_label (RIPNew n K P) (RIBBody # i) = ri_label_hide n (ri_boundary_label P i)"
  unfolding ri_boundary_label_def ri_label_hide_def by auto
lemma ri_boundary_label_out:
  "ri_boundary_label (RIPVOut a v :: 'd::fs ri_proc) [] = {(b,w). b = a \<and> ri_poly_eq v w}"
  unfolding ri_boundary_label_def by simp

lemma ri_boundary_label_hide_fresh:
  assumes fr: "n \<notin> ri_proc_names P"
  shows "ri_label_hide n (ri_boundary_label P i) = ri_boundary_label P i"
proof (rule equalityI)
  show "ri_label_hide n (ri_boundary_label P i) \<subseteq> ri_boundary_label P i"
    unfolding ri_label_hide_def by auto
next
  show "ri_boundary_label P i \<subseteq> ri_label_hide n (ri_boundary_label P i)"
  proof (rule subsetI)
    fix av assume av: "av \<in> ri_boundary_label P i"
    obtain a v where pair: "av = (a,v)" by (cases av) simp
    have mem: "(a,v) \<in> ri_boundary_label P i" by (fact av[unfolded pair])
    obtain w where out: "ri_public_output_at P i a w" and eq: "ri_poly_eq w v"
      using mem unfolding ri_boundary_label_def by auto
    have free_mem: "a \<in> ri_proc_names P" by (rule ri_public_output_names[OF out])
    have ne: "a \<noteq> n" using free_mem fr by auto
    show "av \<in> ri_label_hide n (ri_boundary_label P i)"
      unfolding pair ri_label_hide_def using mem ne by simp
  qed
qed

lemma ri_label_hide_comm:
  "ri_label_hide a (ri_label_hide b A) = ri_label_hide b (ri_label_hide a A)"
  unfolding ri_label_hide_def by auto

lemma ri_boundary_label_algout:
  fixes v w :: ri_value_expression
  assumes eq: "ri_poly_eq v w"
  shows "ri_boundary_label (RIPVOut a v :: 'd::fs ri_proc) [] = ri_boundary_label (RIPVOut a w :: 'd ri_proc) []"
proof -
  have equiv: "\<And>u. ri_poly_eq v u \<longleftrightarrow> ri_poly_eq w u"
  proof
    fix u assume h: "ri_poly_eq v u"
    show "ri_poly_eq w u" by (rule ri_poly_eq_trans[OF ri_poly_eq_sym[OF eq] h])
  next
    fix u assume h: "ri_poly_eq w u"
    show "ri_poly_eq v u" by (rule ri_poly_eq_trans[OF eq h])
  qed
  show ?thesis unfolding ri_boundary_label_out by (simp only: equiv)
qed

text \<open>General relational transport of labels. Prefixing does not
  assume that a path in the new relation is chosen arbitrarily. The
  witness must come from the given relation.\<close>
definition ri_route_labels :: "(ri_boundary_path \<Rightarrow> 'a) \<Rightarrow> (ri_boundary_path \<Rightarrow> 'a) \<Rightarrow> ri_boundary_route \<Rightarrow> bool" where
  "ri_route_labels f g M \<longleftrightarrow> (\<forall>i j. (i,j) \<in> M \<longrightarrow> f i = g j)"

lemma ri_route_labels_at:
  assumes h: "ri_route_labels f g M" and ij: "(i,j) \<in> M"
  shows "f i = g j"
proof -
  note point = h[unfolded ri_route_labels_def, THEN spec[where x=i], THEN spec[where x=j]]
  show ?thesis by (rule mp, rule point, rule ij)
qed

lemma ri_route_labels_empty: "ri_route_labels f g {}"
  unfolding ri_route_labels_def by simp
lemma ri_route_labels_id:
  assumes eq: "\<And>i. i \<in> A \<Longrightarrow> f i = g i"
  shows "ri_route_labels f g (ri_route_id A)"
proof (unfold ri_route_labels_def, intro allI impI)
  fix i j assume ij: "(i,j) \<in> ri_route_id A"
  have i: "i \<in> A" and j: "j = i" using ij unfolding ri_route_id_def by auto
  show "f i = g j" unfolding j by (rule eq[OF i])
qed

lemma ri_route_labels_converse:
  assumes h: "ri_route_labels f g M"
  shows "ri_route_labels g f (converse M)"
proof (unfold ri_route_labels_def, intro allI impI)
  fix i j assume ij: "(i,j) \<in> converse M"
  have ji: "(j,i) \<in> M" using ij by simp
  show "g i = f j" by (rule sym, rule ri_route_labels_at[OF h ji])
qed

lemma ri_route_labels_comp:
  assumes h: "ri_route_labels f g M" and k: "ri_route_labels g h N"
  shows "ri_route_labels f h (ri_route_comp M N)"
proof (unfold ri_route_labels_def, intro allI impI)
  fix i j assume ij: "(i,j) \<in> ri_route_comp M N"
  obtain t where l: "(i,t) \<in> M" and r: "(t,j) \<in> N"
    using ij unfolding ri_route_comp_def by auto
  show "f i = h j" by (rule trans[OF ri_route_labels_at[OF h l] ri_route_labels_at[OF k r]])
qed

lemma ri_route_labels_union:
  assumes h: "ri_route_labels f g M" and k: "ri_route_labels f g N"
  shows "ri_route_labels f g (M \<union> N)"
proof (unfold ri_route_labels_def, intro allI impI)
  fix i j assume ij: "(i,j) \<in> M \<union> N"
  from ij show "f i = g j"
  proof (rule UnE)
    assume mem: "(i,j) \<in> M"
    show ?thesis by (rule ri_route_labels_at[OF h mem])
  next
    assume mem: "(i,j) \<in> N"
    show ?thesis by (rule ri_route_labels_at[OF k mem])
  qed
qed

lemma ri_route_labels_prefix:
  assumes h: "ri_route_labels f g M"
    and l: "\<And>i. F (xs @ i) = f i" and r: "\<And>j. H (ys @ j) = g j"
  shows "ri_route_labels F H (ri_route_prefix xs ys M)"
proof (unfold ri_route_labels_def, intro allI impI)
  fix i j assume ij: "(i,j) \<in> ri_route_prefix xs ys M"
  obtain s t where st: "(s,t) \<in> M" and left_path: "i = xs @ s" and jt: "j = ys @ t"
    using ij unfolding ri_route_prefix_def by (elim imageE) auto
  have eq: "f s = g t" by (rule ri_route_labels_at[OF h st])
  show "F i = H j" unfolding left_path jt by (rule trans, rule l, rule trans, rule eq, rule sym, rule r)
qed

lemma ri_route_labels_map:
  assumes h: "ri_route_labels f g M"
  shows "ri_route_labels (\<lambda>i. F (f i)) (\<lambda>j. F (g j)) M"
proof (unfold ri_route_labels_def, intro allI impI)
  fix i j assume ij: "(i,j) \<in> M"
  show "F (f i) = F (g j)" by (rule arg_cong, rule ri_route_labels_at[OF h ij])
qed

text \<open>All nineteen generators. The extrusion case uses actual
  freshness for the branch that leaves the scope; NewComm commutes two
  filters, and AlgOut uses the original algebraic equality premise.\<close>
theorem ri_sc_route_public_labels:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes h: "ri_sc_route G T P Q c M"
  shows "ri_route_labels (ri_boundary_label P) (ri_boundary_label Q) M"
  using h
proof (induction rule: ri_sc_route.induct)
  case SCRef
  show ?case by (rule ri_route_labels_id, rule refl)
next
  case SCSym
  show ?case by (rule ri_route_labels_converse, rule SCSym.IH)
next
  case SCTrans
  show ?case by (rule ri_route_labels_comp, rule SCTrans.IH(1), rule SCTrans.IH(2))
next
  case (SCParUnit G T P)
  show ?case by (rule ri_route_labels_prefix[where f="ri_boundary_label P" and g="ri_boundary_label P"],
      rule ri_route_labels_id, rule refl, simp, simp)
next
  case (SCParComm G T P Q)
  show ?case
    by (rule ri_route_labels_union,
        rule ri_route_labels_prefix[where f="ri_boundary_label P" and g="ri_boundary_label P"], rule ri_route_labels_id, rule refl, simp, simp,
        rule ri_route_labels_prefix[where f="ri_boundary_label Q" and g="ri_boundary_label Q"], rule ri_route_labels_id, rule refl, simp, simp)
next
  case (SCParAssoc G T P Q R)
  show ?case
    by (rule ri_route_labels_union,
        rule ri_route_labels_prefix[where f="ri_boundary_label P" and g="ri_boundary_label P"], rule ri_route_labels_id, rule refl, simp, simp,
        rule ri_route_labels_union,
        rule ri_route_labels_prefix[where f="ri_boundary_label Q" and g="ri_boundary_label Q"], rule ri_route_labels_id, rule refl, simp, simp,
        rule ri_route_labels_prefix[where f="ri_boundary_label R" and g="ri_boundary_label R"], rule ri_route_labels_id, rule refl, simp, simp)
next
  case SCNewUnit
  show ?case by (rule ri_route_labels_empty)
next
  case SCNewComm
  show ?case
    unfolding ri_route_labels_def ri_route_prefix_def ri_route_id_def
    by (auto simp: ri_label_hide_comm)
next
  case SCExtr
  show ?case
    unfolding ri_route_labels_def ri_route_prefix_def ri_route_id_def
    by (auto simp: ri_boundary_label_hide_fresh[OF SCExtr.hyps(2)])
next
  case (SCAlgOut G a D T v w)
  have eq: "ri_poly_eq v w" using SCAlgOut.hyps(2) unfolding ri_value_eq_def by (elim conjE) assumption
  show ?case
  proof (rule ri_route_labels_id)
    fix i :: ri_boundary_path
    assume i: "i \<in> {[]}"
    have nil: "i = []" using i by simp
    show "ri_boundary_label (RIPVOut a v :: 'd ri_proc) i = ri_boundary_label (RIPVOut a w :: 'd ri_proc) i"
      unfolding nil by (rule ri_boundary_label_algout[OF eq])
  qed
next
  case SCAlgNGuard
  show ?case by (rule ri_route_labels_empty)
next
  case SCAlgVGuard
  show ?case by (rule ri_route_labels_empty)
next
  case SCPar
  show ?case
    by (rule ri_route_labels_union, rule ri_route_labels_prefix, rule SCPar.IH(1), simp, simp,
        rule ri_route_labels_prefix, rule SCPar.IH(2), simp, simp)
next
  case SCRep
  show ?case by (rule ri_route_labels_empty)
next
  case (SCNew G T a K P Q c1 m1)
  show ?case by (rule ri_route_labels_prefix, rule ri_route_labels_map[where F="ri_label_hide a"], rule SCNew.IH, simp, simp)
next
  case SCNIn
  show ?case by (rule ri_route_labels_empty)
next
  case SCVIn
  show ?case by (rule ri_route_labels_empty)
next
  case SCNGuard
  show ?case by (rule ri_route_labels_empty)
next
  case SCVGuard
  show ?case by (rule ri_route_labels_empty)
qed

lemma ri_sc_route_public_payload:
  assumes h: "ri_sc_route G T P Q c M" and ij: "(i,j) \<in> M"
    and out: "ri_public_output_at P i a v"
  shows "\<exists>w. ri_public_output_at Q j a w \<and> ri_poly_eq v w"
proof -
  have eq: "ri_boundary_label P i = ri_boundary_label Q j"
    by (rule ri_route_labels_at[OF ri_sc_route_public_labels[OF h] ij])
  have l: "(a,v) \<in> ri_boundary_label P i" unfolding ri_boundary_label_def
    using out by auto
  have r: "(a,v) \<in> ri_boundary_label Q j" by (fact l[unfolded eq])
  obtain w where o: "ri_public_output_at Q j a w" and e: "ri_poly_eq w v"
    using r unfolding ri_boundary_label_def by auto
  show ?thesis by (rule exI[where x=w], rule conjI, rule o, rule ri_poly_eq_sym[OF e])
qed

lemma ri_sc_route_public_pair:
  assumes h: "ri_sc_route G T P Q c M" and ij: "(i,j) \<in> M"
    and l: "ri_public_output_at P i a v" and r: "ri_public_output_at Q j b w"
  shows "a = b \<and> ri_poly_eq v w"
proof -
  obtain u where out: "ri_public_output_at Q j a u" and eq: "ri_poly_eq v u"
    using ri_sc_route_public_payload[OF h ij l] by (elim exE conjE)
  note same = ri_public_output_unique[OF out r]
  have ab: "a = b" by (rule conjunct1[OF same])
  have uw: "u = w" by (rule conjunct2[OF same])
  show ?thesis by (rule conjI, rule ab, rule eq[unfolded uw])
qed


section \<open>Boundary Typed Cut\<close>

(* Source theory: RI_Boundary_Typed_Cut (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Boundary Typed Provenance\<close>

(* Source theory: RI_Boundary_Typed_Provenance (v1.1.0). Original body follows. *)

text \<open>Public lookup through an actual typed active context. Only
  name restrictions can occur on this path; no value binder changes
  the value environment. A public subject must avoid every restriction
  on its own path, not just belong to the free-name set of the process.\<close>

fun ri_boundary_binders :: "('p,'k) ri_act_frame list \<Rightarrow> ri_name set" where
  "ri_boundary_binders [] = {}"
| "ri_boundary_binders (RIAParL Q # C) = ri_boundary_binders C"
| "ri_boundary_binders (RIAParR Q # C) = ri_boundary_binders C"
| "ri_boundary_binders (RIANew n K # C) = insert n (ri_boundary_binders C)"

lemma ri_public_output_plug_iff:
  "ri_public_output_at (ri_act_plug C P) (ri_active_address C @ i) a v \<longleftrightarrow>
    ri_public_output_at P i a v \<and> a \<notin> ri_boundary_binders C"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH conj_commute conj_left_commute)
qed

lemma ri_boundary_context_decl:
  assumes c: "ri_act_wf G T C H U" and fr: "a \<notin> ri_boundary_binders C"
  shows "H a = G a"
  using c fr
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case by (rule refl)
next
  case ALeft
  show ?case by (rule ALeft.IH, use ALeft.prems in simp)
next
  case ARight
  show ?case by (rule ARight.IH, use ARight.prems in simp)
next
  case (ANew G T n K C H U)
  have ne: "a \<noteq> n" using ANew.prems by simp
  have tail: "a \<notin> ri_boundary_binders C" using ANew.prems by simp
  have step: "H a = (G(n := Some K)) a" by (rule ANew.IH[OF tail])
  have same: "(G(n := Some K)) a = G a" using ne by simp
  show ?case by (rule trans[OF step same])
qed

lemma ri_boundary_wf_output_dim:
  assumes wf: "ri_proc_wf G T (RIPVOut a v)"
  shows "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T v D"
  using wf by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)

lemma ri_public_output_typed:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T P" and out: "ri_public_output_at P i a v"
  shows "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T v D"
proof -
  have pos: "i \<in> ri_output_positions P" by (rule ri_public_output_position[OF out])
  have ex: "ri_boundary_exposed_at G T P i" by (rule ri_boundary_exposed_total[OF wf pos])
  obtain C H U b w where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U (RIPVOut b w)"
    and p: "P = ri_act_plug C (RIPVOut b w)" and ix: "i = ri_active_address C"
    using ex unfolding ri_boundary_exposed_at_def by (elim exE conjE)
  have addr: "ri_active_address C @ [] = ri_active_address C" by simp
  have look: "ri_public_output_at (ri_act_plug C (RIPVOut b w)) (ri_active_address C @ []) a v"
    unfolding addr by (fact out[unfolded p ix])
  have inside: "ri_public_output_at (RIPVOut b w :: 'd ri_proc) [] a v \<and> a \<notin> ri_boundary_binders C"
    by (rule ri_public_output_plug_iff[THEN iffD1, OF look])
  have fr: "a \<notin> ri_boundary_binders C" by (rule conjunct2[OF inside])
  have leaf: "a = b \<and> v = w" using inside by simp
  have ab: "a = b" by (rule conjunct1[OF leaf])
  have vw: "v = w" by (rule conjunct2[OF leaf])
  obtain D where dec: "H b = Some (RIValueKind D)" and adm: "ri_value_adm U w D"
    using ri_boundary_wf_output_dim[OF o] by (elim exE conjE)
  have old: "H a = G a" by (rule ri_boundary_context_decl[OF c fr])
  have d: "G a = Some (RIValueKind D)" by (rule trans, rule sym, rule old, rule dec[folded ab])
  have tu: "T = U" by (rule ri_act_same_values[OF c])
  have val: "ri_value_adm T v D" by (fact adm[folded tu vw])
  show ?thesis by (rule exI[where x=D], rule conjI, rule d, rule val)
qed

lemma ri_sc_route_public_typed:
  assumes route: "ri_sc_route G T P Q c M" and ij: "(i,j) \<in> M"
    and out: "ri_public_output_at P i a v"
  shows "\<exists>w D. ri_public_output_at Q j a w \<and> G a = Some (RIValueKind D) \<and> ri_value_eq T D v w"
proof -
  note sc = ri_sc_route_forget[OF route]
  have p: "ri_proc_wf G T P" by (rule ri_sc_source[OF sc])
  have q: "ri_proc_wf G T Q" by (rule ri_sc_target[OF sc])
  obtain w where r: "ri_public_output_at Q j a w" and poly: "ri_poly_eq v w"
    using ri_sc_route_public_payload[OF route ij out] by (elim exE conjE)
  obtain D where d: "G a = Some (RIValueKind D)" and v: "ri_value_adm T v D"
    using ri_public_output_typed[OF p out] by (elim exE conjE)
  obtain E where e: "G a = Some (RIValueKind E)" and w: "ri_value_adm T w E"
    using ri_public_output_typed[OF q r] by (elim exE conjE)
  have same: "E = D" using d e by simp
  have val_eq: "ri_value_eq T D v w" unfolding ri_value_eq_def
    by (rule conjI, rule v, rule conjI, rule w[unfolded same], rule poly)
  show ?thesis by (rule exI[where x=w], rule exI[where x=D], rule conjI, rule r, rule conjI, rule d, rule val_eq)
qed

lemma ri_provider_list_as_test:
  "(ri_provider_list e u rs :: 'd::fs ri_proc) = ri_test_list (\<lambda>r. RIPVOut (ri_rho e r) (u r)) rs"
  by (induction rs) (simp_all add: ri_provider_list.simps ri_test_list.simps)

lemma ri_test_output_slot_lookup:
  fixes subj :: "'i \<Rightarrow> ri_name" and pay :: "'i \<Rightarrow> ri_value_expression"
  assumes idx: "j < length rs"
  shows "ri_public_output_at (ri_test_list (\<lambda>r. RIPVOut (subj r) (pay r)) rs :: 'd::fs ri_proc)
      (ri_provider_address j) a v \<longleftrightarrow> a = subj (rs ! j) \<and> v = pay (rs ! j)"
  using idx
proof (induction rs arbitrary: j)
  case Nil
  show ?case using Nil.prems by simp
next
  case (Cons r rs)
  show ?case
  proof (cases j)
    case 0
    then show ?thesis by simp
  next
    case (Suc k)
    have k: "k < length rs" using Cons.prems unfolding Suc by simp
    note ih = Cons.IH[OF k]
    show ?thesis unfolding Suc by (simp only: ri_test_list.simps ri_provider_address.simps ri_public_output_par_right nth_Cons_Suc ih)
  qed
qed

lemma ri_demand_slot_lookup:
  fixes S :: "'d::fs ri_proc"
  assumes idx: "i < length zs"
  shows "ri_public_output_at (RIPPar (ri_demand_providers delta nu zs) S) (ri_boundary_slot i) a v
    \<longleftrightarrow> a = the (delta (zs ! i)) \<and> v = nu (zs ! i)"
  unfolding ri_boundary_slot_def ri_demand_providers_def ri_public_output_par_left
  by (rule ri_test_output_slot_lookup[OF idx])

lemma ri_vsync_slot_lookup_inner:
  fixes P :: "'d::fs ri_proc"
  assumes idx: "j < length rs"
    and out: "ri_public_output_at (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) (ri_vsync_slot C j) a w"
  shows "a = ri_rho e (rs ! j) \<and> w = v (rs ! j)"
proof -
  have inside: "ri_public_output_at (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)) (ri_boundary_slot j) a w"
    using out unfolding ri_vsync_slot_def ri_public_output_plug_iff by (rule conjunct1)
  have slot: "ri_public_output_at (ri_provider_list e v rs :: 'd ri_proc) (ri_provider_address j) a w"
    by (fact inside[unfolded ri_boundary_slot_def ri_public_output_par_left])
  have lookup: "ri_public_output_at (ri_test_list (\<lambda>r. RIPVOut (ri_rho e r) (v r)) rs :: 'd ri_proc)
      (ri_provider_address j) a w \<longleftrightarrow> a = ri_rho e (rs ! j) \<and> w = v (rs ! j)"
    by (rule ri_test_output_slot_lookup[OF idx])
  show ?thesis by (rule iffD1[OF lookup slot[unfolded ri_provider_list_as_test]])
qed

text \<open>The positional covering premise is exactly the one in the
  earlier slot theorem. The conclusion now also identifies the actual
  subjects and typed payloads of the corresponding slots. Syntactic
  payload equality is not claimed, since SCAlgOut can change it.\<close>
theorem ri_boundary_slot_typed_transfer:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
    (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) c M"
    and cover: "\<And>i. i < length zs \<Longrightarrow>
      ri_route_at M (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}"
  shows "\<exists>f. inj_on f {i. i < length zs} \<and>
    (\<forall>i<length zs. f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M \<and>
      the (delta (zs ! i)) = ri_rho e (rs ! f i) \<and>
      (\<exists>D. G (the (delta (zs ! i))) = Some (RIValueKind D) \<and> ri_value_eq T D (nu (zs ! i)) (v (rs ! f i))))"
proof -
  have ex: "\<exists>f. inj_on f {i. i < length zs} \<and>
    (\<forall>i<length zs. f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M)"
  proof (rule ri_boundary_slot_transfer[OF route])
    fix i assume i: "i < length zs"
    show "ri_route_at M (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}" by (rule cover[OF i])
  qed
  from ex obtain f where inj: "inj_on f {i. i < length zs}" and point: "\<forall>i<length zs. f i < length rs \<and>
    (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M" by (elim exE conjE)
  show ?thesis
  proof (rule exI[where x=f], rule conjI, rule inj, intro allI impI)
    fix i assume i: "i < length zs"
    have facts: "f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M"
      by (rule mp, rule point[THEN spec[where x=i]], rule i)
    have j: "f i < length rs" by (rule conjunct1[OF facts])
    have ij: "(ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M" by (rule conjunct2[OF facts])
    let ?a = "the (delta (zs ! i))"
    let ?u = "nu (zs ! i)"
    have out: "ri_public_output_at (RIPPar (ri_demand_providers delta nu zs) S) (ri_boundary_slot i) ?a ?u"
      by (rule ri_demand_slot_lookup[OF i, THEN iffD2], rule conjI, rule refl, rule refl)
    obtain w D where look: "ri_public_output_at (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)))
      (ri_vsync_slot C (f i)) ?a w" and dec: "G ?a = Some (RIValueKind D)" and sem: "ri_value_eq T D ?u w"
      using ri_sc_route_public_typed[OF route ij out] by (elim exE conjE)
    note match = ri_vsync_slot_lookup_inner[OF j look]
    have a: "?a = ri_rho e (rs ! f i)" by (rule conjunct1[OF match])
    have w: "w = v (rs ! f i)" by (rule conjunct2[OF match])
    show "f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M \<and>
      ?a = ri_rho e (rs ! f i) \<and> (\<exists>D. G ?a = Some (RIValueKind D) \<and> ri_value_eq T D ?u (v (rs ! f i)))"
      by (rule conjI, rule j, rule conjI, rule ij, rule conjI, rule a, rule exI[where x=D], rule conjI, rule dec, rule sem[unfolded w])
  qed
qed


section \<open>Boundary Cut Alignment\<close>

(* Source theory: RI_Boundary_Cut_Alignment (v1.1.0). Original body follows. *)

text \<open>Two presentations of the same active occurrence may choose
  different representatives of a restriction. Align the actual bodies
  before comparing the erased bodies. Support shrinkage is essential:
  freshness for the original body implies freshness for the erased one.\<close>

lemma ri_active_address_transport:
  "ri_active_address (ri_act_transport p C) = ri_active_address C"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all only: ri_act_transport.simps ri_active_address.simps Cons.IH)
qed

lemma ri_boundary_cut_new_align:
  fixes C D :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list"
  assumes src_eq: "RIPNew n K (ri_act_plug C (RIPVOut a v)) = RIPNew m L (ri_act_plug D (RIPVOut b w))"
    and path_eq: "ri_active_address C = ri_active_address D"
    and ih: "\<And>E b' w'. ri_act_plug C (RIPVOut a v) = ri_act_plug E (RIPVOut b' w') \<Longrightarrow>
      ri_active_address C = ri_active_address E \<Longrightarrow> ri_act_plug C RIPZero = ri_act_plug E RIPZero"
  shows "RIPNew n K (ri_act_plug C RIPZero) = RIPNew m L (ri_act_plug D RIPZero)"
proof -
  have kind: "L = K" using src_eq by (simp add: ri_proc.eq_iff)
  show ?thesis
  proof (cases "n = m")
    case True
    have body: "ri_act_plug C (RIPVOut a v) = ri_act_plug D (RIPVOut b w)"
      using src_eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    have cut: "ri_act_plug C RIPZero = ri_act_plug D RIPZero" by (rule ih[OF body path_eq])
    show ?thesis by (simp only: cut True kind)
  next
    case False
    let ?p = "(atom m \<rightleftharpoons> atom n)"
    let ?B = "ri_act_plug D (RIPVOut b w)"
    have fresh: "atom n \<sharp> RIPNew n K (ri_act_plug C (RIPVOut a v))"
      by (simp add: fresh_def ri_proc_supp_new)
    have fresh': "atom n \<sharp> RIPNew m L ?B" by (fact fresh[unfolded src_eq])
    have fb: "atom n \<sharp> ?B" using fresh' False by (auto simp: fresh_def ri_proc_supp_new)
    have alpha: "RIPNew m L ?B = RIPNew n L (?p \<bullet> ?B)" by (rule ri_proc_new_alpha[OF fb])
    have aligned: "RIPNew n K (ri_act_plug C (RIPVOut a v)) = RIPNew n L (?p \<bullet> ?B)"
      by (rule trans[OF src_eq alpha])
    have body0: "ri_act_plug C (RIPVOut a v) = ?p \<bullet> ?B"
      using aligned by (simp add: ri_proc.eq_iff Abs1_eq)
    have moved: "ri_act_plug (ri_act_transport ?p D) (RIPVOut (?p \<bullet> b) (?p \<bullet> w)) = ?p \<bullet> ?B"
      using ri_act_plug_perm[where p="?p" and A=D and P="RIPVOut b w :: 'd ri_proc"]
      by (simp only: ri_proc.perm_simps)
    have body: "ri_act_plug C (RIPVOut a v) = ri_act_plug (ri_act_transport ?p D) (RIPVOut (?p \<bullet> b) (?p \<bullet> w))"
      by (rule trans[OF body0 moved[symmetric]])
    have path': "ri_active_address C = ri_active_address (ri_act_transport ?p D)"
      by (simp only: ri_active_address_transport path_eq)
    have cut: "ri_act_plug C RIPZero = ri_act_plug (ri_act_transport ?p D) RIPZero"
      by (rule ih[OF body path'])
    have move0: "ri_act_plug (ri_act_transport ?p D) RIPZero = ?p \<bullet> ri_act_plug D RIPZero"
      using ri_act_plug_perm[where p="?p" and A=D and P="RIPZero :: 'd ri_proc"]
      by (simp only: ri_proc.perm_simps)
    have cut0: "ri_act_plug C RIPZero = ?p \<bullet> ri_act_plug D RIPZero" by (rule trans[OF cut move0])
    have shrink: "supp (ri_act_plug D RIPZero) \<subseteq> supp ?B" by (rule ri_boundary_plug_cut_support)
    have fz: "atom n \<sharp> ri_act_plug D RIPZero" using fb shrink unfolding fresh_def by auto
    have alpha0: "RIPNew m L (ri_act_plug D RIPZero) = RIPNew n L (?p \<bullet> ri_act_plug D RIPZero)"
      by (rule ri_proc_new_alpha[OF fz])
    have lhs: "RIPNew n K (ri_act_plug C RIPZero) = RIPNew n L (?p \<bullet> ri_act_plug D RIPZero)"
      by (simp only: cut0 kind)
    show ?thesis by (rule trans[OF lhs alpha0[symmetric]])
  qed
qed

lemma ri_boundary_cut_context_unique:
  fixes C D :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list"
  assumes src_eq: "ri_act_plug C (RIPVOut a v) = ri_act_plug D (RIPVOut b w)"
    and path_eq: "ri_active_address C = ri_active_address D"
  shows "ri_act_plug C RIPZero = ri_act_plug D RIPZero"
  using src_eq path_eq
proof (induction C arbitrary: D b w)
  case Nil
  note addr_eq = Nil.prems(2)
  show ?case
  proof (cases D)
    case Nil
    show ?thesis unfolding Nil by (rule refl)
  next
    case (Cons g E)
    show ?thesis using addr_eq unfolding Cons by (cases g) simp_all
  qed
next
  case (Cons f C)
  note ih = Cons.IH
  note src = Cons.prems(1)
  note addr_eq = Cons.prems(2)
  show ?case
  proof (cases D)
    case Nil
    show ?thesis using addr_eq unfolding Nil by (cases f) simp_all
  next
    case (Cons g E)
    note ds = Cons
    show ?thesis
    proof (cases f)
      case (RIAParL R)
      note lf = RIAParL
      show ?thesis
      proof (cases g)
        case (RIAParL S)
        have se: "RIPPar (ri_act_plug C (RIPVOut a v)) R = RIPPar (ri_act_plug E (RIPVOut b w)) S"
          using src by (simp only: lf ds RIAParL ri_act_plug.simps)
        have body: "ri_act_plug C (RIPVOut a v) = ri_act_plug E (RIPVOut b w)"
          using se by (simp add: ri_proc.eq_iff)
        have sib: "R = S" using se by (simp add: ri_proc.eq_iff)
        have addr: "ri_active_address C = ri_active_address E" using addr_eq by (simp add: lf ds RIAParL)
        have cut: "ri_act_plug C RIPZero = ri_act_plug E RIPZero" by (rule ih[OF body addr])
        show ?thesis by (simp only: lf ds RIAParL ri_act_plug.simps cut sib)
      next
        case (RIAParR S)
        show ?thesis using addr_eq by (simp add: lf ds RIAParR)
      next
        case (RIANew n K)
        show ?thesis using addr_eq by (simp add: lf ds RIANew)
      qed
    next
      case (RIAParR R)
      note lf = RIAParR
      show ?thesis
      proof (cases g)
        case (RIAParL S)
        show ?thesis using addr_eq by (simp add: lf ds RIAParL)
      next
        case (RIAParR S)
        have se: "RIPPar R (ri_act_plug C (RIPVOut a v)) = RIPPar S (ri_act_plug E (RIPVOut b w))"
          using src by (simp only: lf ds RIAParR ri_act_plug.simps)
        have body: "ri_act_plug C (RIPVOut a v) = ri_act_plug E (RIPVOut b w)" using se by (simp add: ri_proc.eq_iff)
        have sib: "R = S" using se by (simp add: ri_proc.eq_iff)
        have addr: "ri_active_address C = ri_active_address E" using addr_eq by (simp add: lf ds RIAParR)
        have cut: "ri_act_plug C RIPZero = ri_act_plug E RIPZero" by (rule ih[OF body addr])
        show ?thesis by (simp only: lf ds RIAParR ri_act_plug.simps cut sib)
      next
        case (RIANew n K)
        show ?thesis using addr_eq by (simp add: lf ds RIANew)
      qed
    next
      case (RIANew n K)
      note lf = RIANew
      show ?thesis
      proof (cases g)
        case (RIAParL S)
        show ?thesis using addr_eq by (simp add: lf ds RIAParL)
      next
        case (RIAParR S)
        show ?thesis using addr_eq by (simp add: lf ds RIAParR)
      next
        case (RIANew m L)
        have se: "RIPNew n K (ri_act_plug C (RIPVOut a v)) = RIPNew m L (ri_act_plug E (RIPVOut b w))"
          using src by (simp only: lf ds RIANew ri_act_plug.simps)
        have addr: "ri_active_address C = ri_active_address E" using addr_eq by (simp add: lf ds RIANew)
        have cut: "RIPNew n K (ri_act_plug C RIPZero) = RIPNew m L (ri_act_plug E RIPZero)"
        proof (rule ri_boundary_cut_new_align[OF se addr])
          fix F b' w'
          assume e: "ri_act_plug C (RIPVOut a v) = ri_act_plug F (RIPVOut b' w')"
            and p: "ri_active_address C = ri_active_address F"
          show "ri_act_plug C RIPZero = ri_act_plug F RIPZero" by (rule ih[OF e p])
        qed
        show ?thesis by (simp only: lf ds RIANew ri_act_plug.simps cut)
      qed
    qed
  qed
qed

lemma ri_boundary_cut_unique:
  assumes h: "ri_boundary_cut G T P i Q" and k: "ri_boundary_cut H U P i R"
  shows "Q = R"
proof -
  obtain C a v where p: "P = ri_act_plug C (RIPVOut a v)" and i: "i = ri_active_address C"
    and q: "Q = ri_act_plug C RIPZero" using h unfolding ri_boundary_cut_def by (elim exE conjE)
  obtain D b w where p': "P = ri_act_plug D (RIPVOut b w)" and i': "i = ri_active_address D"
    and r: "R = ri_act_plug D RIPZero" using k unfolding ri_boundary_cut_def by (elim exE conjE)
  have eq: "ri_act_plug C (RIPVOut a v) = ri_act_plug D (RIPVOut b w)" by (rule trans[OF p[symmetric] p'])
  have addr: "ri_active_address C = ri_active_address D" by (rule trans[OF i[symmetric] i'])
  show ?thesis unfolding q r by (rule ri_boundary_cut_context_unique[OF eq addr])
qed


section \<open>Boundary Cut Sequence\<close>

(* Source theory: RI_Boundary_Cut_Sequence (v1.1.0). Original body follows. *)

text \<open>Consume a fixed list of distinct physical addresses by zero
  replacement, without any intermediate SC or replication. Each step
  is a typed cut and the next address is still the original address.
  The ordered result is unique on the alpha quotient. Permutation of
  the list and transport of cuts through SC are separate obligations.\<close>

inductive ri_boundary_cuts :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_boundary_path list \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  BCNil: "ri_proc_wf G T P \<Longrightarrow> ri_boundary_cuts G T P [] P"
| BCCons: "ri_boundary_cut G T P i Q \<Longrightarrow> ri_boundary_cuts G T Q ps R \<Longrightarrow>
    ri_boundary_cuts G T P (i # ps) R"

lemma ri_boundary_cuts_typed:
  assumes h: "ri_boundary_cuts G T P ps Q"
  shows "ri_proc_wf G T Q"
  using h
proof (induction rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by (rule BCNil.hyps)
next
  case BCCons
  show ?case by (rule BCCons.IH)
qed

lemma ri_boundary_cuts_source:
  assumes h: "ri_boundary_cuts G T P ps Q"
  shows "ri_proc_wf G T P"
  using h
proof (induction rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by (rule BCNil.hyps)
next
  case BCCons
  show ?case by (rule ri_boundary_cut_source[OF BCCons.hyps(1)])
qed

lemma ri_boundary_cuts_positions:
  assumes h: "ri_boundary_cuts G T P ps Q"
  shows "ri_output_positions Q = ri_output_positions P - set ps"
  using h
proof (induction rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by simp
next
  case (BCCons G T P i Q ps R)
  note cut = ri_boundary_cut_positions[OF BCCons.hyps(1)]
  show ?case unfolding BCCons.IH cut by auto
qed

lemma ri_boundary_cuts_support:
  assumes h: "ri_boundary_cuts G T P ps Q"
  shows "supp Q \<subseteq> supp P"
  using h
proof (induction rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by (rule subset_refl)
next
  case BCCons
  show ?case by (rule subset_trans, rule BCCons.IH, rule ri_boundary_cut_support[OF BCCons.hyps(1)])
qed

lemma ri_boundary_cuts_total:
  assumes wf: "ri_proc_wf G T P" and dis: "distinct ps" and sub: "set ps \<subseteq> ri_output_positions P"
  shows "\<exists>Q. ri_boundary_cuts G T P ps Q"
  using wf dis sub
proof (induction ps arbitrary: P)
  case Nil
  show ?case by (rule exI[where x=P], rule ri_boundary_cuts.BCNil, rule Nil.prems(1))
next
  case (Cons i ps)
  have pos: "i \<in> ri_output_positions P" using Cons.prems(3) by auto
  obtain Q where cut: "ri_boundary_cut G T P i Q" using ri_boundary_cut_exists[OF Cons.prems(1) pos] by (elim exE)
  have wf: "ri_proc_wf G T Q" by (rule ri_boundary_cut_typed[OF cut])
  have di_tail: "distinct ps" using Cons.prems(2) by simp
  have no: "i \<notin> set ps" using Cons.prems(2) by simp
  have sub: "set ps \<subseteq> ri_output_positions P" using Cons.prems(3) by auto
  have sub': "set ps \<subseteq> ri_output_positions Q" unfolding ri_boundary_cut_positions[OF cut] using sub no by auto
  obtain R where tail: "ri_boundary_cuts G T Q ps R" using Cons.IH[OF wf di_tail sub'] by (elim exE)
  show ?case by (rule exI[where x=R], rule ri_boundary_cuts.BCCons[OF cut tail])
qed

lemma ri_boundary_cuts_nil_inv:
  assumes h: "ri_boundary_cuts G T P [] Q"
  shows "P = Q"
  using h by (cases rule: ri_boundary_cuts.cases) simp_all

lemma ri_boundary_cuts_cons_inv:
  assumes h: "ri_boundary_cuts G T P (i # ps) R"
  shows "\<exists>Q. ri_boundary_cut G T P i Q \<and> ri_boundary_cuts G T Q ps R"
  using h by (cases rule: ri_boundary_cuts.cases) auto

lemma ri_boundary_cuts_unique:
  assumes h: "ri_boundary_cuts G T P ps Q" and k: "ri_boundary_cuts H U P ps R"
  shows "Q = R"
  using h k
proof (induction arbitrary: R rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by (rule ri_boundary_cuts_nil_inv[OF BCNil.prems])
next
  case (BCCons G T P i Q ps S)
  obtain B where c: "ri_boundary_cut H U P i B" and r: "ri_boundary_cuts H U B ps R"
    using ri_boundary_cuts_cons_inv[OF BCCons.prems] by (elim exE conjE)
  have same: "B = Q" by (rule ri_boundary_cut_unique[OF c BCCons.hyps(1)])
  have r': "ri_boundary_cuts H U Q ps R" by (fact r[unfolded same])
  show ?case by (rule BCCons.IH[OF r'])
qed

lemma ri_boundary_cuts_exists_unique:
  assumes wf: "ri_proc_wf G T P" and di: "distinct ps" and sub: "set ps \<subseteq> ri_output_positions P"
  shows "\<exists>!Q. ri_boundary_cuts G T P ps Q"
proof -
  obtain Q where q: "ri_boundary_cuts G T P ps Q" using ri_boundary_cuts_total[OF wf di sub] by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Q])
    show "ri_boundary_cuts G T P ps Q" by (rule q)
    fix R assume r: "ri_boundary_cuts G T P ps R"
    show "R = Q" by (rule ri_boundary_cuts_unique[OF r q])
  qed
qed

text \<open>Small but actual SC residual at an algebraic output generator.
  It uses the same output slot on each side; no fresh output is chosen.
  The generic certificate induction (especially Trans and scope
  extrusion) is not claimed by this lemma.\<close>
lemma ri_boundary_cut_root:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPVOut a v)"
  shows "ri_boundary_cut G T (RIPVOut a v) [] RIPZero"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have c: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have p: "(RIPVOut a v :: 'd ri_proc) = ri_act_plug [] (RIPVOut a v)" by simp
  have z: "(RIPZero :: 'd ri_proc) = ri_act_plug [] RIPZero" by simp
  show ?thesis unfolding ri_boundary_cut_def
    by (rule exI[where x="[]"], rule exI[where x=G], rule exI[where x=T], rule exI[where x=a], rule exI[where x=v],
        rule conjI, rule c, rule conjI, rule wf, rule conjI, rule p, rule conjI, simp, rule z)
qed

lemma ri_boundary_algout_cut_residual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPVOut a v)" "ri_proc_wf G T (RIPVOut a w)"
    and left: "ri_boundary_cut G T (RIPVOut a v) [] A" and right: "ri_boundary_cut G T (RIPVOut a w) [] B"
  shows "ri_sc G T A B"
proof -
  have l: "A = RIPZero" by (rule ri_boundary_cut_unique[OF left ri_boundary_cut_root[OF wf(1)]])
  have r: "B = RIPZero" by (rule ri_boundary_cut_unique[OF right ri_boundary_cut_root[OF wf(2)]])
  have z: "ri_proc_wf G T RIPZero" by (rule ri_boundary_cut_typed[OF ri_boundary_cut_root[OF wf(1)]])
  show ?thesis unfolding l r by (rule ri_sc.SCRef[OF z])
qed


text \<open>Regression: removing one of two identical outputs preserves
  the other physical slot; their erased alpha classes are different
  even though a subsequent SC can exchange them.\<close>
lemma ri_boundary_equal_outputs_distinct_cuts:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPVOut a v)"
  shows "ri_boundary_cut G T (RIPPar (RIPVOut a v) (RIPVOut a v)) [RIBLeft]
      (RIPPar RIPZero (RIPVOut a v)) \<and>
    ri_boundary_cut G T (RIPPar (RIPVOut a v) (RIPVOut a v)) [RIBRight]
      (RIPPar (RIPVOut a v) RIPZero) \<and>
    (RIPPar RIPZero (RIPVOut a v) :: 'd ri_proc) \<noteq> RIPPar (RIPVOut a v) RIPZero"
proof -
  let ?O = "(RIPVOut a v :: 'd ri_proc)"
  let ?L = "[RIAParL ?O]"
  let ?R = "[RIAParR ?O]"
  note fin = ri_proc_wf_finite[OF wf]
  have hole: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have lc: "ri_act_wf G T ?L G T" by (rule ri_act_wf.ALeft[OF hole wf])
  have rc: "ri_act_wf G T ?R G T" by (rule ri_act_wf.ARight[OF wf hole])
  have l: "ri_boundary_cut G T (RIPPar ?O ?O) [RIBLeft] (RIPPar RIPZero ?O)"
    unfolding ri_boundary_cut_def
    by (rule exI[where x="?L"], rule exI[where x=G], rule exI[where x=T], rule exI[where x=a], rule exI[where x=v],
      rule conjI, rule lc, rule conjI, rule wf, simp)
  have r: "ri_boundary_cut G T (RIPPar ?O ?O) [RIBRight] (RIPPar ?O RIPZero)"
    unfolding ri_boundary_cut_def
    by (rule exI[where x="?R"], rule exI[where x=G], rule exI[where x=T], rule exI[where x=a], rule exI[where x=v],
      rule conjI, rule rc, rule conjI, rule wf, simp)
  have ne: "RIPPar RIPZero ?O \<noteq> RIPPar ?O RIPZero" by (simp add: ri_proc.eq_iff)
  show ?thesis by (rule conjI, rule l, rule conjI, rule r, rule ne)
qed


section \<open>Boundary Cut Lifting\<close>

(* Source theory: RI_Boundary_Cut_Lifting (v1.1.0). Original body follows. *)

text \<open>Lift a concrete cut without changing its chosen address. Retyping
  is justified by totality and the existing alpha-quotient uniqueness,
  not by a new weakening principle.\<close>
lemma ri_boundary_cut_retype:
  assumes cut: "ri_boundary_cut G T P i A" and wf: "ri_proc_wf H U P"
  shows "ri_boundary_cut H U P i A"
proof -
  have pos: "i \<in> ri_output_positions P" by (rule ri_boundary_cut_selected[OF cut])
  obtain B where b: "ri_boundary_cut H U P i B"
    using ri_boundary_cut_exists[OF wf pos] by (elim exE)
  have eq: "B = A" by (rule ri_boundary_cut_unique[OF b cut])
  show ?thesis by (fact b[unfolded eq])
qed

lemma ri_boundary_cut_fresh_name:
  assumes cut: "ri_boundary_cut G T P i A" and fresh: "n \<notin> ri_proc_names P"
  shows "n \<notin> ri_proc_names A"
  using ri_boundary_cut_support[OF cut] fresh unfolding ri_proc_names_def by auto

lemma ri_boundary_wf_new_body:
  assumes wf: "ri_proc_wf G T (RIPNew a K P)" and fresh: "a \<notin> dom G"
  shows "ri_proc_wf (G(a := Some K)) T P"
proof -
  have s: "ri_proc_subst G T G T id RI_X (RIPNew a K P) (RIPNew a K P)"
    by (rule ri_proc_subst_identity[OF wf])
  obtain A where "RIPNew a K P = RIPNew a K A"
    and body: "ri_proc_subst (G(a := Some K)) T (G(a := Some K)) T (id(a := a)) RI_X P A"
    by (rule ri_subst_new_at[where a=a and b=a, OF s fresh fresh])
  show ?thesis by (rule ri_proc_subst_source[OF body])
qed

lemma ri_boundary_cut_frame:
  assumes cut: "ri_boundary_cut H U P i A" and ctx: "ri_act_wf G T [f] H U"
  shows "ri_boundary_cut G T (ri_act_plug [f] P) (ri_active_address [f] @ i) (ri_act_plug [f] A)"
proof -
  obtain C I V a v where c: "ri_act_wf H U C I V" and out: "ri_proc_wf I V (RIPVOut a v)"
    and p: "P = ri_act_plug C (RIPVOut a v)" and ix: "i = ri_active_address C"
    and q: "A = ri_act_plug C RIPZero" using cut unfolding ri_boundary_cut_def by (elim exE conjE)
  have cc: "ri_act_wf G T (f # C) I V"
    using ri_act_append[OF ctx c] by (simp only: append_Cons append_Nil)
  have pp: "ri_act_plug [f] P = ri_act_plug (f # C) (RIPVOut a v)" unfolding p by (cases f) simp_all
  have qq: "ri_act_plug [f] A = ri_act_plug (f # C) RIPZero" unfolding q by (cases f) simp_all
  have ii: "ri_active_address [f] @ i = ri_active_address (f # C)" unfolding ix by (cases f) simp_all
  show ?thesis unfolding ri_boundary_cut_def
    by (rule exI[where x="f # C"], rule exI[where x=I], rule exI[where x=V],
        rule exI[where x=a], rule exI[where x=v], rule conjI, rule cc, rule conjI, rule out,
        rule conjI, rule pp, rule conjI, rule ii, rule qq)
qed

lemma ri_boundary_cut_left:
  assumes cut: "ri_boundary_cut G T P i A" and wf: "ri_proc_wf G T Q"
  shows "ri_boundary_cut G T (RIPPar P Q) (RIBLeft # i) (RIPPar A Q)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have h: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have c: "ri_act_wf G T [RIAParL Q] G T" by (rule ri_act_wf.ALeft[OF h wf])
  show ?thesis using ri_boundary_cut_frame[OF cut c] by simp
qed
lemma ri_boundary_cut_right:
  assumes cut: "ri_boundary_cut G T Q i B" and wf: "ri_proc_wf G T P"
  shows "ri_boundary_cut G T (RIPPar P Q) (RIBRight # i) (RIPPar P B)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have h: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have c: "ri_act_wf G T [RIAParR P] G T" by (rule ri_act_wf.ARight[OF wf h])
  show ?thesis using ri_boundary_cut_frame[OF cut c] by simp
qed
lemma ri_boundary_cut_new:
  assumes cut: "ri_boundary_cut (G(a := Some K)) T P i A"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fresh: "a \<notin> dom G"
  shows "ri_boundary_cut G T (RIPNew a K P) (RIBBody # i) (RIPNew a K A)"
proof -
  have h: "ri_act_wf (G(a := Some K)) T [] (G(a := Some K)) T"
    by (rule ri_act_wf.AHole, rule ri_ctx_update_finite[OF fg], rule ft)
  have c: "ri_act_wf G T [RIANew a K] (G(a := Some K)) T"
    by (rule ri_act_wf.ANew[OF fg ft fresh h])
  show ?thesis using ri_boundary_cut_frame[OF cut c] by simp
qed

end
