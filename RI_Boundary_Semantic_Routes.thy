theory RI_Boundary_Semantic_Routes
  imports RI_Boundary_Public_Lookup
begin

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
  fixes G :: "'d::fs ri_nctx"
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

end
