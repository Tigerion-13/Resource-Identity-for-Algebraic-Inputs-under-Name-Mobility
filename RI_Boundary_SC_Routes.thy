theory RI_Boundary_SC_Routes
  imports RI_Boundary_SC_Certificate
begin

text \<open>For every fixed SC certificate the computed route is a genuine
  bijection between active output addresses. The result is independent of
  how many outputs have identical subjects or payloads. This is positional
  provenance; equality of typed subjects and semantic payloads along the
  route, and erasure of selected outputs, are separate proof obligations.\<close>

lemma ri_route_comm_bij:
  "ri_route_bij
    (ri_path_prefix [RIBLeft] A \<union> ri_path_prefix [RIBRight] B)
    (ri_path_prefix [RIBLeft] B \<union> ri_path_prefix [RIBRight] A)
    (ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id A) \<union>
      ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id B))"
proof -
  have l: "ri_route_bij (ri_path_prefix [RIBLeft] A) (ri_path_prefix [RIBRight] A)
      (ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id A))"
    by (rule ri_route_prefix_bij, rule ri_route_id_bij)
  have r: "ri_route_bij (ri_path_prefix [RIBRight] B) (ri_path_prefix [RIBLeft] B)
      (ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id B))"
    by (rule ri_route_prefix_bij, rule ri_route_id_bij)
  have ld: "ri_path_prefix [RIBLeft] A \<inter> ri_path_prefix [RIBRight] B = {}"
    by (rule ri_path_prefix_head_disjoint, simp)
  have rd: "ri_path_prefix [RIBRight] A \<inter> ri_path_prefix [RIBLeft] B = {}"
    by (rule ri_path_prefix_head_disjoint, simp)
  have h: "ri_route_bij (ri_path_prefix [RIBLeft] A \<union> ri_path_prefix [RIBRight] B)
      (ri_path_prefix [RIBRight] A \<union> ri_path_prefix [RIBLeft] B)
      (ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id A) \<union>
       ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id B))"
    by (rule ri_route_union_bij[OF l r ld rd])
  have eq: "ri_path_prefix [RIBRight] A \<union> ri_path_prefix [RIBLeft] B =
      ri_path_prefix [RIBLeft] B \<union> ri_path_prefix [RIBRight] A"
    by (rule Un_commute)
  show ?thesis by (fact h[unfolded eq])
qed

lemma ri_route_assoc_bij:
  "ri_route_bij
    ((ri_path_prefix [RIBLeft,RIBLeft] A \<union> ri_path_prefix [RIBLeft,RIBRight] B) \<union>
      ri_path_prefix [RIBRight] C)
    (ri_path_prefix [RIBLeft] A \<union>
      (ri_path_prefix [RIBRight,RIBLeft] B \<union> ri_path_prefix [RIBRight,RIBRight] C))
    (ri_route_prefix [RIBLeft,RIBLeft] [RIBLeft] (ri_route_id A) \<union>
      (ri_route_prefix [RIBLeft,RIBRight] [RIBRight,RIBLeft] (ri_route_id B) \<union>
        ri_route_prefix [RIBRight] [RIBRight,RIBRight] (ri_route_id C)))"
proof -
  have a: "ri_route_bij (ri_path_prefix [RIBLeft,RIBLeft] A) (ri_path_prefix [RIBLeft] A)
    (ri_route_prefix [RIBLeft,RIBLeft] [RIBLeft] (ri_route_id A))"
    by (rule ri_route_prefix_bij, rule ri_route_id_bij)
  have b: "ri_route_bij (ri_path_prefix [RIBLeft,RIBRight] B) (ri_path_prefix [RIBRight,RIBLeft] B)
    (ri_route_prefix [RIBLeft,RIBRight] [RIBRight,RIBLeft] (ri_route_id B))"
    by (rule ri_route_prefix_bij, rule ri_route_id_bij)
  have c: "ri_route_bij (ri_path_prefix [RIBRight] C) (ri_path_prefix [RIBRight,RIBRight] C)
    (ri_route_prefix [RIBRight] [RIBRight,RIBRight] (ri_route_id C))"
    by (rule ri_route_prefix_bij, rule ri_route_id_bij)
  have bc_l: "ri_path_prefix [RIBLeft,RIBRight] B \<inter> ri_path_prefix [RIBRight] C = {}"
    by (rule ri_path_prefix_head_disjoint, simp)
  have bc_r: "ri_path_prefix [RIBRight,RIBLeft] B \<inter> ri_path_prefix [RIBRight,RIBRight] C = {}"
    unfolding ri_path_prefix_def by auto
  note bc = ri_route_union_bij[OF b c bc_l bc_r]
  have abc_l: "ri_path_prefix [RIBLeft,RIBLeft] A \<inter>
      (ri_path_prefix [RIBLeft,RIBRight] B \<union> ri_path_prefix [RIBRight] C) = {}"
    unfolding ri_path_prefix_def by auto
  have abc_r: "ri_path_prefix [RIBLeft] A \<inter>
      (ri_path_prefix [RIBRight,RIBLeft] B \<union> ri_path_prefix [RIBRight,RIBRight] C) = {}"
    unfolding ri_path_prefix_def by auto
  note abc = ri_route_union_bij[OF a bc abc_l abc_r]
  show ?thesis by (simp only: Un_assoc, rule abc)
qed

lemma ri_route_extr_bij:
  "ri_route_bij
    (ri_path_prefix [RIBBody,RIBLeft] A \<union> ri_path_prefix [RIBBody,RIBRight] B)
    (ri_path_prefix [RIBLeft] A \<union> ri_path_prefix [RIBRight,RIBBody] B)
    (ri_route_prefix [RIBBody,RIBLeft] [RIBLeft] (ri_route_id A) \<union>
      ri_route_prefix [RIBBody,RIBRight] [RIBRight,RIBBody] (ri_route_id B))"
proof (rule ri_route_union_bij)
  show "ri_route_bij (ri_path_prefix [RIBBody,RIBLeft] A) (ri_path_prefix [RIBLeft] A)
      (ri_route_prefix [RIBBody,RIBLeft] [RIBLeft] (ri_route_id A))"
    by (rule ri_route_prefix_bij, rule ri_route_id_bij)
  show "ri_route_bij (ri_path_prefix [RIBBody,RIBRight] B) (ri_path_prefix [RIBRight,RIBBody] B)
      (ri_route_prefix [RIBBody,RIBRight] [RIBRight,RIBBody] (ri_route_id B))"
    by (rule ri_route_prefix_bij, rule ri_route_id_bij)
  show "ri_path_prefix [RIBBody,RIBLeft] A \<inter> ri_path_prefix [RIBBody,RIBRight] B = {}"
    unfolding ri_path_prefix_def by auto
  show "ri_path_prefix [RIBLeft] A \<inter> ri_path_prefix [RIBRight,RIBBody] B = {}"
    by (rule ri_path_prefix_head_disjoint, simp)
qed

lemma ri_route_parallel_bij:
  assumes l: "ri_route_bij A B R" and r: "ri_route_bij C D S"
  shows "ri_route_bij (ri_path_prefix [RIBLeft] A \<union> ri_path_prefix [RIBRight] C)
    (ri_path_prefix [RIBLeft] B \<union> ri_path_prefix [RIBRight] D)
    (ri_route_prefix [RIBLeft] [RIBLeft] R \<union> ri_route_prefix [RIBRight] [RIBRight] S)"
  by (rule ri_route_union_bij, rule ri_route_prefix_bij, rule l,
      rule ri_route_prefix_bij, rule r, rule ri_path_prefix_head_disjoint, simp,
      rule ri_path_prefix_head_disjoint, simp)

theorem ri_sc_route_bij:
  assumes h: "ri_sc_route G T P Q c m"
  shows "ri_route_bij (ri_output_positions P) (ri_output_positions Q) m"
  using h
proof (induction rule: ri_sc_route.induct)
  case SCRef
  show ?case by (rule ri_route_id_bij)
next
  case SCSym
  show ?case by (rule ri_route_converse_bij, rule SCSym.IH)
next
  case SCTrans
  show ?case by (rule ri_route_comp_bij, rule SCTrans.IH(1), rule SCTrans.IH(2))
next
  case SCParUnit
  show ?case
    by (simp only: ri_output_positions_par ri_output_positions_zero ri_path_prefix_empty Un_empty_right,
        rule ri_route_prefix_bij[OF ri_route_id_bij, where ys="[]", unfolded ri_path_prefix_nil])
next
  case SCParComm
  show ?case unfolding ri_output_positions_par by (rule ri_route_comm_bij)
next
  case SCParAssoc
  show ?case
    by (simp only: ri_output_positions_par ri_path_prefix_union ri_path_prefix_append append_Cons append_Nil,
        rule ri_route_assoc_bij)
next
  case SCNewUnit
  show ?case unfolding ri_output_positions_new ri_output_positions_zero ri_path_prefix_empty
    by (rule ri_route_empty_bij)
next
  case SCNewComm
  show ?case
    by (simp only: ri_output_positions_new ri_path_prefix_append append_Cons append_Nil,
        rule ri_route_prefix_bij, rule ri_route_id_bij)
next
  case SCExtr
  show ?case
    by (simp only: ri_output_positions_par ri_output_positions_new ri_path_prefix_union ri_path_prefix_append append_Cons append_Nil,
        rule ri_route_extr_bij)
next
  case SCAlgOut
  show ?case unfolding ri_output_positions_out by (rule ri_route_id_bij)
next
  case SCAlgNGuard
  show ?case unfolding ri_output_positions_inactive by (rule ri_route_empty_bij)
next
  case SCAlgVGuard
  show ?case unfolding ri_output_positions_inactive by (rule ri_route_empty_bij)
next
  case SCPar
  show ?case unfolding ri_output_positions_par
    by (rule ri_route_parallel_bij, rule SCPar.IH(1), rule SCPar.IH(2))
next
  case SCRep
  show ?case unfolding ri_output_positions_inactive by (rule ri_route_empty_bij)
next
  case SCNew
  show ?case unfolding ri_output_positions_new by (rule ri_route_prefix_bij, rule SCNew.IH)
next
  case SCNIn
  show ?case unfolding ri_output_positions_inactive by (rule ri_route_empty_bij)
next
  case SCVIn
  show ?case unfolding ri_output_positions_inactive by (rule ri_route_empty_bij)
next
  case SCNGuard
  show ?case unfolding ri_output_positions_inactive by (rule ri_route_empty_bij)
next
  case SCVGuard
  show ?case unfolding ri_output_positions_inactive by (rule ri_route_empty_bij)
qed

lemma ri_route_pair_at:
  assumes h: "ri_route_bij A B R" and x: "i \<in> A"
  shows "\<exists>!j. (i,j) \<in> R"
proof -
  note parts = ri_route_bij_parts[OF h]
  have at: "i \<in> Domain R" by (fact x[folded parts(1)])
  from at obtain j where j: "(i,j) \<in> R" by (elim DomainE)
  show ?thesis
  proof (rule ex1I[where a=j])
    show "(i,j) \<in> R" by (rule j)
    fix y assume y: "(i,y) \<in> R"
    show "y = j" by (rule ri_route_functional_at[OF parts(3) y j])
  qed
qed

definition ri_route_at where
  "ri_route_at R i = (THE j. (i,j) \<in> R)"

lemma ri_route_at_pair:
  assumes h: "ri_route_bij A B R" and x: "i \<in> A"
  shows "(i, ri_route_at R i) \<in> R"
proof -
  note parts = ri_route_bij_parts[OF h]
  have at: "i \<in> Domain R" by (fact x[folded parts(1)])
  from at obtain j where j: "(i,j) \<in> R" by (elim DomainE)
  have eq: "ri_route_at R i = j"
    unfolding ri_route_at_def
  proof (rule the_equality)
    show "(i,j) \<in> R" by (rule j)
    fix y assume y: "(i,y) \<in> R"
    show "y = j" by (rule ri_route_functional_at[OF parts(3) y j])
  qed
  show ?thesis unfolding eq by (rule j)
qed

lemma ri_route_at_inj:
  assumes h: "ri_route_bij A B R"
  shows "inj_on (ri_route_at R) A"
proof (rule inj_onI)
  fix i j assume i: "i \<in> A" and j: "j \<in> A" and eq: "ri_route_at R i = ri_route_at R j"
  have l: "(ri_route_at R i,i) \<in> converse R" by (rule converseI, rule ri_route_at_pair[OF h i])
  have r: "(ri_route_at R i,j) \<in> converse R" unfolding eq by (rule converseI, rule ri_route_at_pair[OF h j])
  show "i = j" by (rule ri_route_functional_at[OF ri_route_bij_parts(4)[OF h] l r])
qed

lemma ri_route_at_image:
  assumes h: "ri_route_bij A B R"
  shows "ri_route_at R ` A = B"
proof (rule equalityI)
  show "ri_route_at R ` A \<subseteq> B"
  proof (rule subsetI)
    fix j assume "j \<in> ri_route_at R ` A"
    then obtain i where i: "i \<in> A" and j: "j = ri_route_at R i" by (elim imageE) simp
    have m: "ri_route_at R i \<in> Range R" by (rule RangeI, rule ri_route_at_pair[OF h i])
    show "j \<in> B" unfolding j by (fact m[unfolded ri_route_bij_parts(2)[OF h]])
  qed
next
  show "B \<subseteq> ri_route_at R ` A"
  proof (rule subsetI)
    fix j assume j: "j \<in> B"
    have jr: "j \<in> Range R" by (fact j[folded ri_route_bij_parts(2)[OF h]])
    from jr obtain i where pair: "(i,j) \<in> R" by (elim RangeE)
    have idom: "i \<in> Domain R" by (rule DomainI, rule pair)
    have i: "i \<in> A" by (fact idom[unfolded ri_route_bij_parts(1)[OF h]])
    have eq: "j = ri_route_at R i" by (rule ri_route_functional_at[OF ri_route_bij_parts(3)[OF h] pair ri_route_at_pair[OF h i]])
    show "j \<in> ri_route_at R ` A" unfolding eq by (rule imageI, rule i)
  qed
qed

lemma ri_sc_route_at_bij:
  assumes h: "ri_sc_route G T P Q c m"
  shows "bij_betw (ri_route_at m) (ri_output_positions P) (ri_output_positions Q)"
  unfolding bij_betw_def by (rule conjI, rule ri_route_at_inj, rule ri_sc_route_bij, rule h,
    rule ri_route_at_image, rule ri_sc_route_bij, rule h)


text \<open>Regression: equal endpoints do not determine occurrence
  transport. For two identical outputs the reflexive proof and the
  commutativity proof have different routes.\<close>
lemma ri_equal_output_routes_distinct:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPPar (RIPVOut a v) (RIPVOut a v))"
  shows "\<exists>c1 c2 m1 m2.
    ri_sc_route G T (RIPPar (RIPVOut a v) (RIPVOut a v))
      (RIPPar (RIPVOut a v) (RIPVOut a v)) c1 m1 \<and>
    ri_sc_route G T (RIPPar (RIPVOut a v) (RIPVOut a v))
      (RIPPar (RIPVOut a v) (RIPVOut a v)) c2 m2 \<and>
    ([RIBLeft], [RIBLeft]) \<in> m1 \<and> ([RIBLeft], [RIBRight]) \<in> m2 \<and> m1 \<noteq> m2"
proof -
  let ?O = "(RIPVOut a v :: 'd ri_proc)"
  let ?P = "RIPPar ?O ?O"
  let ?r = "ri_route_id (ri_output_positions ?P)"
  let ?s = "ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions ?O)) \<union>
      ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions ?O))"
  have h: "ri_sc_route G T ?P ?P (RIBCRef G T ?P) ?r"
    by (rule ri_sc_route.SCRef, rule wf)
  have k: "ri_sc_route G T ?P ?P (RIBCParComm G T ?O ?O) ?s"
    by (rule ri_sc_route.SCParComm, rule wf, rule wf)
  have same: "([RIBLeft], [RIBLeft]) \<in> ?r"
    by (simp add: ri_route_id_def ri_output_positions_par ri_path_prefix_def)
  have root: "([], []) \<in> ri_route_id (ri_output_positions ?O)"
    unfolding ri_output_positions_out ri_route_id_def by auto
  have im: "(\<lambda>(i,j). ([RIBLeft] @ i, [RIBRight] @ j)) ([], []) \<in>
      ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions ?O))"
    unfolding ri_route_prefix_def by (rule imageI, rule root)
  have left_cross: "([RIBLeft], [RIBRight]) \<in>
      ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions ?O))"
    using im by simp
  have cross: "([RIBLeft], [RIBRight]) \<in> ?s" by (rule UnI1, rule left_cross)
  have notcross: "([RIBLeft], [RIBRight]) \<notin> ?r"
    by (simp add: ri_route_id_def)
  have neq: "?r \<noteq> ?s"
  proof (rule notI)
    assume eq: "?r = ?s"
    have no: "([RIBLeft], [RIBRight]) \<notin> ?s" by (fact notcross[unfolded eq])
    show False by (rule notE[OF no cross])
  qed
  show ?thesis by (rule exI, rule exI, rule exI, rule exI, rule conjI, rule h,
    rule conjI, rule k, rule conjI, rule same, rule conjI, rule cross, rule neq)
qed

end
