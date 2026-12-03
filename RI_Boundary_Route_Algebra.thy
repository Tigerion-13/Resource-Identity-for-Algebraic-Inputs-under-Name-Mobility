theory RI_Boundary_Route_Algebra
  imports RI_Boundary_Output_Positions
begin

type_synonym ri_boundary_route = "(ri_boundary_path \<times> ri_boundary_path) set"

definition ri_route_id :: "ri_boundary_path set \<Rightarrow> ri_boundary_route" where
  "ri_route_id A = {(i,i) |i. i \<in> A}"
definition ri_route_prefix :: "ri_boundary_path \<Rightarrow> ri_boundary_path \<Rightarrow> ri_boundary_route \<Rightarrow> ri_boundary_route" where
  "ri_route_prefix xs ys R = (\<lambda>(i,j). (xs @ i, ys @ j)) ` R"
definition ri_route_comp :: "ri_boundary_route \<Rightarrow> ri_boundary_route \<Rightarrow> ri_boundary_route" where
  "ri_route_comp R S = {(i,k). \<exists>j. (i,j) \<in> R \<and> (j,k) \<in> S}"
definition ri_route_functional :: "ri_boundary_route \<Rightarrow> bool" where
  "ri_route_functional R \<longleftrightarrow> (\<forall>i j k. (i,j) \<in> R \<longrightarrow> (i,k) \<in> R \<longrightarrow> j = k)"
definition ri_route_bij :: "ri_boundary_path set \<Rightarrow> ri_boundary_path set \<Rightarrow> ri_boundary_route \<Rightarrow> bool" where
  "ri_route_bij A B R \<longleftrightarrow> Domain R = A \<and> Range R = B \<and>
    ri_route_functional R \<and> ri_route_functional (converse R)"

lemma ri_route_bij_parts:
  assumes h: "ri_route_bij A B R"
  shows "Domain R = A" "Range R = B" "ri_route_functional R" "ri_route_functional (converse R)"
  using h unfolding ri_route_bij_def by auto

lemma ri_route_id_bij: "ri_route_bij A A (ri_route_id A)"
  unfolding ri_route_bij_def ri_route_id_def ri_route_functional_def
  by auto
lemma ri_route_empty_bij: "ri_route_bij {} {} {}"
  unfolding ri_route_bij_def ri_route_functional_def by simp

lemma ri_route_converse_bij:
  assumes h: "ri_route_bij A B R"
  shows "ri_route_bij B A (converse R)"
  using ri_route_bij_parts[OF h] unfolding ri_route_bij_def by simp

lemma ri_route_functional_at:
  assumes f: "ri_route_functional R" and a: "(i,j) \<in> R" and b: "(i,k) \<in> R"
  shows "j = k"
proof -
  note point = f[unfolded ri_route_functional_def, THEN spec[where x=i], THEN spec[where x=j], THEN spec[where x=k]]
  show ?thesis by (rule mp, rule mp, rule point, rule a, rule b)
qed

lemma ri_route_prefix_domain:
  "Domain (ri_route_prefix xs ys R) = ri_path_prefix xs (Domain R)"
  unfolding ri_route_prefix_def ri_path_prefix_def by auto
lemma ri_route_prefix_range:
  "Range (ri_route_prefix xs ys R) = ri_path_prefix ys (Range R)"
  unfolding ri_route_prefix_def ri_path_prefix_def by auto
lemma ri_route_prefix_converse:
  "converse (ri_route_prefix xs ys R) = ri_route_prefix ys xs (converse R)"
  unfolding ri_route_prefix_def by auto
lemma ri_route_prefix_functional:
  assumes f: "ri_route_functional R"
  shows "ri_route_functional (ri_route_prefix xs ys R)"
  unfolding ri_route_functional_def
proof (intro allI impI)
  fix i j k
  assume l: "(i,j) \<in> ri_route_prefix xs ys R" and r: "(i,k) \<in> ri_route_prefix xs ys R"
  obtain a b where ab: "(a,b) \<in> R" and ia: "i = xs @ a" and jb: "j = ys @ b"
    using l unfolding ri_route_prefix_def by (elim imageE) auto
  obtain c d where cd: "(c,d) \<in> R" and ic: "i = xs @ c" and kd: "k = ys @ d"
    using r unfolding ri_route_prefix_def by (elim imageE) auto
  have ac: "a = c" using ia ic by simp
  have cd': "(a,d) \<in> R" using cd by (simp only: ac)
  have bd: "b = d" by (rule ri_route_functional_at[OF f ab cd']) 
  show "j = k" unfolding jb kd bd by (rule refl)
qed

lemma ri_route_prefix_bij:
  assumes h: "ri_route_bij A B R"
  shows "ri_route_bij (ri_path_prefix xs A) (ri_path_prefix ys B) (ri_route_prefix xs ys R)"
proof -
  note parts = ri_route_bij_parts[OF h]
  have dom: "Domain (ri_route_prefix xs ys R) = ri_path_prefix xs A"
    unfolding ri_route_prefix_domain parts(1) by (rule refl)
  have ran: "Range (ri_route_prefix xs ys R) = ri_path_prefix ys B"
    unfolding ri_route_prefix_range parts(2) by (rule refl)
  have f: "ri_route_functional (ri_route_prefix xs ys R)" by (rule ri_route_prefix_functional, rule parts(3))
  have g: "ri_route_functional (converse (ri_route_prefix xs ys R))"
    unfolding ri_route_prefix_converse by (rule ri_route_prefix_functional, rule parts(4))
  show ?thesis unfolding ri_route_bij_def by (rule conjI, rule dom, rule conjI, rule ran, rule conjI, rule f, rule g)
qed

lemma ri_route_union_functional:
  assumes f: "ri_route_functional R" and g: "ri_route_functional S"
    and dis: "Domain R \<inter> Domain S = {}"
  shows "ri_route_functional (R \<union> S)"
proof (unfold ri_route_functional_def, intro allI impI)
  fix i j k assume l: "(i,j) \<in> R \<union> S" and r: "(i,k) \<in> R \<union> S"
  from l show "j = k"
  proof (rule UnE)
    assume lr: "(i,j) \<in> R"
    from r show "j = k"
    proof (rule UnE)
      assume rr: "(i,k) \<in> R"
      show "j = k" by (rule ri_route_functional_at[OF f lr rr])
    next
      assume rs: "(i,k) \<in> S"
      have m: "i \<in> Domain R \<inter> Domain S" by (rule IntI, rule DomainI, rule lr, rule DomainI, rule rs)
      have no: "i \<in> {}" by (fact m[unfolded dis])
      show "j = k" by (rule emptyE[OF no])
    qed
  next
    assume ls: "(i,j) \<in> S"
    from r show "j = k"
    proof (rule UnE)
      assume rr: "(i,k) \<in> R"
      have m: "i \<in> Domain R \<inter> Domain S" by (rule IntI, rule DomainI, rule rr, rule DomainI, rule ls)
      have no: "i \<in> {}" by (fact m[unfolded dis])
      show "j = k" by (rule emptyE[OF no])
    next
      assume rs: "(i,k) \<in> S"
      show "j = k" by (rule ri_route_functional_at[OF g ls rs])
    qed
  qed
qed

lemma ri_route_union_bij:
  assumes r: "ri_route_bij A B R" and s: "ri_route_bij C D S"
    and l: "A \<inter> C = {}" and m: "B \<inter> D = {}"
  shows "ri_route_bij (A \<union> C) (B \<union> D) (R \<union> S)"
proof -
  note rp = ri_route_bij_parts[OF r]
  note sp = ri_route_bij_parts[OF s]
  have dr: "Domain (R \<union> S) = A \<union> C" using rp(1) sp(1) by auto
  have rr: "Range (R \<union> S) = B \<union> D" using rp(2) sp(2) by auto
  have d: "Domain R \<inter> Domain S = {}" unfolding rp(1) sp(1) by (rule l)
  have f: "ri_route_functional (R \<union> S)" by (rule ri_route_union_functional, rule rp(3), rule sp(3), rule d)
  have dc: "Domain (converse R) \<inter> Domain (converse S) = {}" using rp(2) sp(2) m by simp
  have fc: "ri_route_functional (converse R \<union> converse S)"
    by (rule ri_route_union_functional, rule rp(4), rule sp(4), rule dc)
  have cv: "converse (R \<union> S) = converse R \<union> converse S" by auto
  show ?thesis unfolding ri_route_bij_def cv
    by (rule conjI, rule dr, rule conjI, rule rr, rule conjI, rule f, rule fc)
qed

lemma ri_route_comp_domain:
  assumes m: "Range R = Domain S"
  shows "Domain (ri_route_comp R S) = Domain R"
proof (rule equalityI)
  show "Domain (ri_route_comp R S) \<subseteq> Domain R" unfolding ri_route_comp_def by auto
next
  show "Domain R \<subseteq> Domain (ri_route_comp R S)"
  proof (rule subsetI)
    fix i assume "i \<in> Domain R"
    then obtain j where ij: "(i,j) \<in> R" by (elim DomainE)
    have j: "j \<in> Range R" by (rule RangeI, rule ij)
    from j[unfolded m] obtain k where jk: "(j,k) \<in> S" by (elim DomainE)
    have "(i,k) \<in> ri_route_comp R S" unfolding ri_route_comp_def using ij jk by auto
    then show "i \<in> Domain (ri_route_comp R S)" by (rule DomainI)
  qed
qed
lemma ri_route_comp_converse:
  "converse (ri_route_comp R S) = ri_route_comp (converse S) (converse R)"
  unfolding ri_route_comp_def by auto
lemma ri_route_comp_range:
  assumes m: "Range R = Domain S"
  shows "Range (ri_route_comp R S) = Range S"
proof -
  have m': "Range (converse S) = Domain (converse R)" using m by simp
  have h: "Domain (ri_route_comp (converse S) (converse R)) = Domain (converse S)"
    by (rule ri_route_comp_domain, rule m')
  have h': "Domain (converse (ri_route_comp R S)) = Domain (converse S)"
    unfolding ri_route_comp_converse by (rule h)
  show ?thesis using h' by simp
qed

lemma ri_route_comp_functional:
  assumes f: "ri_route_functional R" and g: "ri_route_functional S"
  shows "ri_route_functional (ri_route_comp R S)"
proof (unfold ri_route_functional_def, intro allI impI)
  fix i j k assume l: "(i,j) \<in> ri_route_comp R S" and r: "(i,k) \<in> ri_route_comp R S"
  have exl: "\<exists>a. (i,a) \<in> R \<and> (a,j) \<in> S" using l by (simp add: ri_route_comp_def)
  from exl obtain a where ia: "(i,a) \<in> R" and aj: "(a,j) \<in> S" by (elim exE conjE)
  have exr: "\<exists>b. (i,b) \<in> R \<and> (b,k) \<in> S" using r by (simp add: ri_route_comp_def)
  from exr obtain b where ib: "(i,b) \<in> R" and bk: "(b,k) \<in> S" by (elim exE conjE)
  have eq: "a = b" by (rule ri_route_functional_at[OF f ia ib])
  have ak: "(a,k) \<in> S" using bk by (simp only: eq)
  show "j = k" by (rule ri_route_functional_at[OF g aj ak])
qed

lemma ri_route_comp_bij:
  assumes r: "ri_route_bij A B R" and s: "ri_route_bij B C S"
  shows "ri_route_bij A C (ri_route_comp R S)"
proof -
  note rp = ri_route_bij_parts[OF r]
  note sp = ri_route_bij_parts[OF s]
  have m: "Range R = Domain S" unfolding rp(2) sp(1) by (rule refl)
  have d: "Domain (ri_route_comp R S) = A" unfolding ri_route_comp_domain[OF m] by (rule rp(1))
  have b: "Range (ri_route_comp R S) = C" unfolding ri_route_comp_range[OF m] by (rule sp(2))
  have f: "ri_route_functional (ri_route_comp R S)" by (rule ri_route_comp_functional, rule rp(3), rule sp(3))
  have g: "ri_route_functional (converse (ri_route_comp R S))"
    unfolding ri_route_comp_converse by (rule ri_route_comp_functional, rule sp(4), rule rp(4))
  show ?thesis unfolding ri_route_bij_def by (rule conjI, rule d, rule conjI, rule b, rule conjI, rule f, rule g)
qed

lemma ri_path_prefix_head_disjoint:
  assumes neq: "a \<noteq> b"
  shows "ri_path_prefix (a # xs) A \<inter> ri_path_prefix (b # ys) B = {}"
  using neq unfolding ri_path_prefix_def by auto
lemma ri_path_prefix_inner_disjoint:
  assumes dis: "A \<inter> B = {}"
  shows "ri_path_prefix xs A \<inter> ri_path_prefix xs B = {}"
  using dis unfolding ri_path_prefix_def by auto

end
