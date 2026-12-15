theory RI_RW6_D4_Flatten
  imports "RI_RW6_D3_B05.RI_RW6_Occurrence_Typed"
begin

text \<open>True selects addition, False selects multiplication. No new equation
  rules are introduced. Nonempty lists are represented by a head and a tail.
  Factor addresses count binary branches only, as in ri_roles. Negation is
  not traversed by the input flattener; for maximal graph blocks use NNF.\<close>

(* ri_input is a Nominal2 datatype. Define the recursive graph inductively,
   establish totality and functionality, then derive the four computation rules.
   This does not require the ordinary datatype constructor-pattern compiler. *)
inductive rw4_flat_rel :: "bool \<Rightarrow> ri_input \<Rightarrow> (bool list \<times> ri_input) list \<Rightarrow> bool"
  for b where
  Leaf: "rw4_flat_rel b (RILeaf a) [([], RILeaf a)]"
| Neg: "rw4_flat_rel b (RINeg e) [([], RINeg e)]"
| Add: "rw4_flat_rel b e xs \<Longrightarrow> rw4_flat_rel b f ys \<Longrightarrow>
    rw4_flat_rel b (RIAdd e f) (if b then
      map (\<lambda>(p,t). (False#p,t)) xs @
      map (\<lambda>(p,t). (True#p,t)) ys
      else [([], RIAdd e f)])"
| Mul: "rw4_flat_rel b e xs \<Longrightarrow> rw4_flat_rel b f ys \<Longrightarrow>
    rw4_flat_rel b (RIMul e f) (if b then [([], RIMul e f)] else
      map (\<lambda>(p,t). (False#p,t)) xs @
      map (\<lambda>(p,t). (True#p,t)) ys)"

lemma rw4_flat_rel_total: "\<exists>xs. rw4_flat_rel b e xs"
  by (nominal_induct e rule: ri_input.strong_induct)
     (blast intro: rw4_flat_rel.intros)+

lemma rw4_flat_rel_unique:
  assumes "rw4_flat_rel b e xs" and "rw4_flat_rel b e ys"
  shows "xs=ys"
  using assms
proof (induction arbitrary: ys rule: rw4_flat_rel.induct)
  case Leaf
  from Leaf.prems show ?case
    by (cases rule: rw4_flat_rel.cases) auto
next
  case Neg
  from Neg.prems show ?case
    by (cases rule: rw4_flat_rel.cases) auto
next
  case Add
  from Add.prems show ?case
    by (cases rule: rw4_flat_rel.cases) (auto dest: Add.IH)
next
  case Mul
  from Mul.prems show ?case
    by (cases rule: rw4_flat_rel.cases) (auto dest: Mul.IH)
qed

definition rw4_flat :: "bool \<Rightarrow> ri_input \<Rightarrow> (bool list \<times> ri_input) list" where
  "rw4_flat b e = (THE xs. rw4_flat_rel b e xs)"

lemma rw4_flat_rel_value:
  assumes a: "rw4_flat_rel b e xs"
  shows "rw4_flat b e = xs"
  unfolding rw4_flat_def
proof (rule the_equality)
  show "rw4_flat_rel b e xs" by (fact a)
  fix ys
  assume y: "rw4_flat_rel b e ys"
  show "ys=xs" by (rule rw4_flat_rel_unique[OF y a])
qed

lemma rw4_flat_rel_compute: "rw4_flat_rel b e (rw4_flat b e)"
proof -
  obtain xs where a: "rw4_flat_rel b e xs"
    using rw4_flat_rel_total[where b=b and e=e] by blast
  have v: "rw4_flat b e = xs" by (rule rw4_flat_rel_value[OF a])
  show ?thesis unfolding v by (fact a)
qed

lemma rw4_flat_simps:
  "rw4_flat b (RILeaf a) = [([], RILeaf a)]"
  "rw4_flat b (RINeg e) = [([], RINeg e)]"
  "rw4_flat b (RIAdd e f) = (if b then
    map (\<lambda>(p,t). (False#p,t)) (rw4_flat b e) @
    map (\<lambda>(p,t). (True#p,t)) (rw4_flat b f)
    else [([],RIAdd e f)])"
  "rw4_flat b (RIMul e f) = (if b then [([],RIMul e f)] else
    map (\<lambda>(p,t). (False#p,t)) (rw4_flat b e) @
    map (\<lambda>(p,t). (True#p,t)) (rw4_flat b f))"
proof -
  show "rw4_flat b (RILeaf a) = [([], RILeaf a)]"
    by (rule rw4_flat_rel_value, rule rw4_flat_rel.Leaf)
  show "rw4_flat b (RINeg e) = [([], RINeg e)]"
    by (rule rw4_flat_rel_value, rule rw4_flat_rel.Neg)
  show "rw4_flat b (RIAdd e f) = (if b then
    map (\<lambda>(p,t). (False#p,t)) (rw4_flat b e) @
    map (\<lambda>(p,t). (True#p,t)) (rw4_flat b f)
    else [([],RIAdd e f)])"
    by (rule rw4_flat_rel_value, rule rw4_flat_rel.Add,
        rule rw4_flat_rel_compute, rule rw4_flat_rel_compute)
  show "rw4_flat b (RIMul e f) = (if b then [([],RIMul e f)] else
    map (\<lambda>(p,t). (False#p,t)) (rw4_flat b e) @
    map (\<lambda>(p,t). (True#p,t)) (rw4_flat b f))"
    by (rule rw4_flat_rel_value, rule rw4_flat_rel.Mul,
        rule rw4_flat_rel_compute, rule rw4_flat_rel_compute)
qed

declare rw4_flat_simps [simp]

lemma rw4_flat_nonempty: "rw4_flat b e \<noteq> []"
  by (nominal_induct e rule: ri_input.strong_induct) auto

lemma rw4_flat_distinct_paths: "distinct (map fst (rw4_flat b e))"
proof -
  have paths:
    "map fst (map (\<lambda>(p,t). (c#p,t)) xs) = map ((#) c) (map fst xs)"
    for c :: bool and xs :: "(bool list \<times> ri_input) list"
  proof (induction xs)
    case Nil
    show ?case by simp
  next
    case (Cons x xs)
    then show ?case by (cases x) simp
  qed
  have prefix_distinct:
    "distinct (map ((#) c) (map fst xs)) = distinct (map fst xs)"
    for c :: bool and xs :: "(bool list \<times> ri_input) list"
    by (simp add: distinct_map inj_on_def)
  have apart:
    "set (map ((#) False) (map fst xs)) \<inter>
      set (map ((#) True) (map fst ys)) = {}"
    for xs ys :: "(bool list \<times> ri_input) list"
    by auto
  have combine:
    "distinct (map fst (map (\<lambda>(p,t). (False#p,t)) xs @
                        map (\<lambda>(p,t). (True#p,t)) ys)) =
       (distinct (map fst xs) \<and> distinct (map fst ys))"
    for xs ys :: "(bool list \<times> ri_input) list"
    by (simp only: map_append paths distinct_append prefix_distinct apart; simp)
  show ?thesis
    by (nominal_induct e rule: ri_input.strong_induct)
       (case_tac b; simp add: combine del: map_append map_map)+
qed

lemma rw4_flat_roles:
  "ri_roles e = \<Union>{(\<lambda>r. p@r) ` ri_roles t |p t. (p,t) \<in> set (rw4_flat b e)}"
proof -
  let ?U = "\<lambda>xs::(bool list \<times> ri_input) list.
    \<Union>{(\<lambda>r. p@r) ` ri_roles t |p t. (p,t) \<in> set xs}"
  have mem: "z \<in> ?U xs \<longleftrightarrow>
    (\<exists>p t r. (p,t) \<in> set xs \<and> r \<in> ri_roles t \<and> z=p@r)"
    for z :: "bool list" and xs :: "(bool list \<times> ri_input) list"
  proof
    assume z: "z \<in> ?U xs"
    from z obtain B where B: "B \<in> {(\<lambda>r. p@r) ` ri_roles t |p t. (p,t) \<in> set xs}"
      and zb: "z \<in> B" by (elim UnionE) (rule that; assumption)
    from B obtain p t where eq: "B=(\<lambda>r. p@r) ` ri_roles t"
      and pt: "(p,t) \<in> set xs" by blast
    from zb[unfolded eq] obtain r where r: "r \<in> ri_roles t" and zr: "z=p@r"
      by (elim imageE) auto
    show "\<exists>p t r. (p,t) \<in> set xs \<and> r \<in> ri_roles t \<and> z=p@r"
      by (rule exI[where x=p], rule exI[where x=t], rule exI[where x=r],
          rule conjI[OF pt], rule conjI[OF r zr])
  next
    assume "\<exists>p t r. (p,t) \<in> set xs \<and> r \<in> ri_roles t \<and> z=p@r"
    then obtain p t r where pt: "(p,t) \<in> set xs" and r: "r \<in> ri_roles t"
      and zr: "z=p@r" by blast
    have block: "(\<lambda>s. p@s) ` ri_roles t \<in>
      {(\<lambda>r. p@r) ` ri_roles t |p t. (p,t) \<in> set xs}"
    proof (rule CollectI)
      show "\<exists>q u. (\<lambda>s. p@s) ` ri_roles t = (\<lambda>r. q@r) ` ri_roles u \<and>
        (q,u) \<in> set xs"
        by (rule exI[where x=p], rule exI[where x=t], rule conjI, rule refl, rule pt)
    qed
    have inside: "z \<in> (\<lambda>s. p@s) ` ri_roles t"
      unfolding zr by (rule imageI[OF r])
    show "z \<in> ?U xs" by (rule UnionI[OF block inside])
  qed
  have pref_mem: "(p,t) \<in> set (map (\<lambda>(q,u). (c#q,u)) xs) \<longleftrightarrow>
      (\<exists>q. p=c#q \<and> (q,t) \<in> set xs)"
    for p :: "bool list" and t :: ri_input and c :: bool
      and xs :: "(bool list \<times> ri_input) list"
  proof
    assume a: "(p,t) \<in> set (map (\<lambda>(q,u). (c#q,u)) xs)"
    from a[unfolded set_map] obtain x where x: "x \<in> set xs"
      and px: "(p,t)=(\<lambda>(q,u). (c#q,u)) x" by (elim imageE) auto
    obtain q u where xu: "x=(q,u)" by (cases x) auto
    have pt: "p=c#q" "t=u" using px unfolding xu by simp_all
    have qt: "(q,t) \<in> set xs" using x unfolding xu pt(2) by assumption
    show "\<exists>q. p=c#q \<and> (q,t) \<in> set xs"
      by (rule exI[where x=q], rule conjI[OF pt(1) qt])
  next
    assume "\<exists>q. p=c#q \<and> (q,t) \<in> set xs"
    then obtain q where pq: "p=c#q" and qt: "(q,t) \<in> set xs" by blast
    have "(\<lambda>(q,u). (c#q,u)) (q,t) \<in> (\<lambda>(q,u). (c#q,u)) ` set xs"
      by (rule imageI[OF qt])
    then show "(p,t) \<in> set (map (\<lambda>(q,u). (c#q,u)) xs)"
      unfolding set_map pq by (simp only: case_prod_conv)
  qed
  have prefix: "?U (map (\<lambda>(p,t). (c#p,t)) xs) = Cons c ` ?U xs"
    for c :: bool and xs :: "(bool list \<times> ri_input) list"
  proof (rule set_eqI, rule iffI)
    fix z
    assume z: "z \<in> ?U (map (\<lambda>(p,t). (c#p,t)) xs)"
    from z[THEN mem[THEN iffD1]] obtain p t r
      where pt: "(p,t) \<in> set (map (\<lambda>(p,t). (c#p,t)) xs)"
        and r: "r \<in> ri_roles t" and zr: "z=p@r" by blast
    from pt[THEN pref_mem[THEN iffD1]] obtain q where pq: "p=c#q"
      and qt: "(q,t) \<in> set xs" by blast
    have "q@r \<in> ?U xs" unfolding mem
      by (rule exI[where x=q], rule exI[where x=t], rule exI[where x=r],
          rule conjI[OF qt], rule conjI[OF r], rule refl)
    then have "c#(q@r) \<in> Cons c ` ?U xs" by (rule imageI)
    then show "z \<in> Cons c ` ?U xs" unfolding zr pq by simp
  next
    fix z
    assume "z \<in> Cons c ` ?U xs"
    then obtain y where y: "y \<in> ?U xs" and zy: "z=c#y" by (elim imageE) auto
    from y[THEN mem[THEN iffD1]] obtain q t r where qt: "(q,t) \<in> set xs"
      and r: "r \<in> ri_roles t" and yr: "y=q@r" by blast
    have pt: "(c#q,t) \<in> set (map (\<lambda>(p,t). (c#p,t)) xs)"
      unfolding pref_mem by (rule exI[where x=q], rule conjI, rule refl, rule qt)
    have zr: "z=(c#q)@r" unfolding zy yr by simp
    show "z \<in> ?U (map (\<lambda>(p,t). (c#p,t)) xs)" unfolding mem
      by (rule exI[where x="c#q"], rule exI[where x=t], rule exI[where x=r],
          rule conjI[OF pt], rule conjI[OF r zr])
  qed
  have join: "?U (xs@ys) = ?U xs \<union> ?U ys"
    for xs ys :: "(bool list \<times> ri_input) list"
    by (rule set_eqI) (simp only: mem set_append Un_iff; blast)
  have single: "?U [([],t)] = ri_roles t" for t :: ri_input
    by (rule set_eqI) (simp only: mem; simp)
  have combine: "?U (map (\<lambda>(p,t). (False#p,t)) xs @
                         map (\<lambda>(p,t). (True#p,t)) ys) =
                  Cons False ` ?U xs \<union> Cons True ` ?U ys"
    for xs ys :: "(bool list \<times> ri_input) list"
    by (simp only: join prefix)
  show ?thesis
    by (nominal_induct e rule: ri_input.strong_induct)
       (case_tac b; simp only: rw4_flat_simps if_True if_False
         ri_roles_Add ri_roles_Mul combine single)+
qed

lemma rw4_flat_incidence:
  assumes "(p,t) \<in> set (rw4_flat b e)" "r \<in> ri_roles t"
  shows "p@r \<in> ri_roles e \<and> ri_incidence e (p@r)=ri_incidence t r"
  using assms
  by (nominal_induct e arbitrary: p t r rule: ri_input.strong_induct)
     (auto simp: ri_roles_Add ri_roles_Mul ri_incidence_Add_left ri_incidence_Add_right
       ri_incidence_Mul_left ri_incidence_Mul_right split: if_splits)

lemma rw4_flat_disjoint:
  assumes "(p,t) \<in> set (rw4_flat b e)" "(q,u) \<in> set (rw4_flat b e)" "p\<noteq>q"
  shows "((\<lambda>r. p@r) ` ri_roles t) \<inter> ((\<lambda>r. q@r) ` ri_roles u) = {}"
proof -
  have overlap_path:
    "p=q"
    if dis: "p\<noteq>q \<Longrightarrow>
        ((\<lambda>r. p@r) ` ri_roles t) \<inter> ((\<lambda>r. q@r) ` ri_roles u) = {}"
      and r: "r \<in> ri_roles t" and s: "s \<in> ri_roles u"
      and eq: "p@r=q@s"
    for p q :: "bool list" and t u :: ri_input and r s :: "bool list"
  proof (rule ccontr)
    assume neq: "p\<noteq>q"
    have empty: "((\<lambda>v. p@v) ` ri_roles t) \<inter>
        ((\<lambda>v. q@v) ` ri_roles u) = {}"
      by (rule dis[OF neq])
    have l: "p@r \<in> (\<lambda>v. p@v) ` ri_roles t" by (rule imageI[OF r])
    have rr: "q@s \<in> (\<lambda>v. q@v) ` ri_roles u" by (rule imageI[OF s])
    have right: "p@r \<in> (\<lambda>v. q@v) ` ri_roles u" unfolding eq by (fact rr)
    have both: "p@r \<in> ((\<lambda>v. p@v) ` ri_roles t) \<inter>
        ((\<lambda>v. q@v) ` ri_roles u)"
      by (rule IntI[OF l right])
    from both show False unfolding empty by (rule emptyE)
  qed
  show ?thesis using assms
    apply (nominal_induct e arbitrary: p t q u rule: ri_input.strong_induct)
    apply (auto split: if_splits)
    (* The remaining cases are the overlaps within one binary child.
       Instantiate overlap_path with the actual intersection witness. *)
    subgoal premises ps for l r xa xb a ba aa baa
      by (rule overlap_path[where t=baa and u=ba and r=xa and s=xb],
          rule ps(1)[OF ps(8) ps(7)], assumption, fact ps(4), fact ps(6), fact ps(5))
    subgoal premises ps for l r xa xb a ba aa baa
      by (rule overlap_path[where t=baa and u=ba and r=xa and s=xb],
          rule ps(2)[OF ps(8) ps(7)], assumption, fact ps(4), fact ps(6), fact ps(5))
    subgoal premises ps for l r xa xb a ba aa baa
      by (rule overlap_path[where t=baa and u=ba and r=xa and s=xb],
          rule ps(1)[OF ps(8) ps(7)], assumption, fact ps(4), fact ps(6), fact ps(5))
    subgoal premises ps for l r xa xb a ba aa baa
      by (rule overlap_path[where t=baa and u=ba and r=xa and s=xb],
          rule ps(2)[OF ps(8) ps(7)], assumption, fact ps(4), fact ps(6), fact ps(5))
    done
qed

lemma rw4_role_block_nonempty:
  "(\<lambda>r. p@r) ` ri_roles t \<noteq> {}"
  using rw3_linear_vars_nonempty[OF rw3_occ_linear[of t]]
  by (simp add: ri_occ_vars)

lemma rw4_flat_factor_typed:
  assumes "ri_input_dim G e D" "(p,t) \<in> set (rw4_flat b e)"
  shows "\<exists>E. ri_input_dim G t E \<and> (b \<longrightarrow> E=D)"
  using assms
  by (induction arbitrary: p t rule: ri_input_dim.induct)
     (auto intro: ri_input_dim.intros split: if_splits)

fun rw4_op :: "bool \<Rightarrow> ri_input \<Rightarrow> ri_input \<Rightarrow> ri_input" where
  "rw4_op True e f = RIAdd e f"
| "rw4_op False e f = RIMul e f"

fun rw4_chain :: "bool \<Rightarrow> ri_input \<Rightarrow> ri_input list \<Rightarrow> ri_input" where
  "rw4_chain b x [] = x"
| "rw4_chain b x (y#ys) = rw4_op b x (rw4_chain b y ys)"

abbreviation rw4_list_input where
  "rw4_list_input b xs \<equiv> rw4_chain b (hd xs) (tl xs)"

lemma rw4_typed_add_assoc:
  assumes x: "ri_input_dim G x D" and y: "ri_input_dim G y D" and z: "ri_input_dim G z D"
  shows "rw6_eq G (RIAdd (RIAdd x y) z) (RIAdd x (RIAdd y z)) D"
  by (rule rw6_eq.Ax, rule rw6_schema.AddAssoc,
      rule ri_input_dim.Add, rule ri_input_dim.Add[OF x y], rule z,
      rule ri_input_dim.Add, rule x, rule ri_input_dim.Add[OF y z])

lemma rw4_typed_add_comm:
  assumes x: "ri_input_dim G x D" and y: "ri_input_dim G y D"
  shows "rw6_eq G (RIAdd x y) (RIAdd y x) D"
  by (rule rw6_eq.Ax, rule rw6_schema.AddComm,
      rule ri_input_dim.Add[OF x y], rule ri_input_dim.Add[OF y x])

lemma rw4_add_inv:
  assumes "ri_input_dim G (RIAdd x y) D"
  shows "ri_input_dim G x D \<and> ri_input_dim G y D"
  using assms by (cases rule: ri_input_dim.cases) auto

lemma rw4_mul_inv:
  assumes "ri_input_dim G (RIMul x y) D"
  shows "\<exists>A B. ri_input_dim G x A \<and> ri_input_dim G y B \<and> D=ri_dim_mul A B"
  using assms by (cases rule: ri_input_dim.cases) auto

lemma rw4_op_cong:
  assumes x: "rw6_eq G x x' A" and y: "rw6_eq G y y' B"
    and t: "ri_input_dim G (rw4_op b x y) D"
  shows "rw6_eq G (rw4_op b x y) (rw4_op b x' y') D"
proof (cases b)
  case True
  have ty: "ri_input_dim G (RIAdd x y) D" using t True by simp
  have dx: "ri_input_dim G x D" and dy: "ri_input_dim G y D" using rw4_add_inv[OF ty] by auto
  have a: "A=D" using rw6_eq_typed[OF x] dx by (meson ri_input_dim_unique)
  have bb: "B=D" using rw6_eq_typed[OF y] dy by (meson ri_input_dim_unique)
  have xx: "rw6_eq G x x' D" by (fact x[unfolded a])
  have yy: "rw6_eq G y y' D" by (fact y[unfolded bb])
  have eq: "rw6_eq G (RIAdd x y) (RIAdd x' y') D"
    by (rule rw6_eq.Add[OF xx yy])
  show ?thesis using eq True by simp
next
  case False
  have ty: "ri_input_dim G (RIMul x y) D" using t False by simp
  obtain C E where dx: "ri_input_dim G x C" and dy: "ri_input_dim G y E" and d: "D=ri_dim_mul C E"
    using rw4_mul_inv[OF ty] by blast
  have a: "A=C" using rw6_eq_typed[OF x] dx by (meson ri_input_dim_unique)
  have bb: "B=E" using rw6_eq_typed[OF y] dy by (meson ri_input_dim_unique)
  have xx: "rw6_eq G x x' C" by (fact x[unfolded a])
  have yy: "rw6_eq G y y' E" by (fact y[unfolded bb])
  have eq: "rw6_eq G (RIMul x y) (RIMul x' y') (ri_dim_mul C E)"
    by (rule rw6_eq.Mul[OF xx yy])
  show ?thesis using eq False by (simp add: d)
qed

lemma rw4_op_assoc:
  assumes t: "ri_input_dim G (rw4_op b (rw4_op b x y) z) D"
  shows "rw6_eq G (rw4_op b (rw4_op b x y) z) (rw4_op b x (rw4_op b y z)) D"
proof (cases b)
  case True
  have ty: "ri_input_dim G (RIAdd (RIAdd x y) z) D" using t True by simp
  have l: "ri_input_dim G (RIAdd x y) D" and z: "ri_input_dim G z D" using rw4_add_inv[OF ty] by auto
  have x: "ri_input_dim G x D" and y: "ri_input_dim G y D" using rw4_add_inv[OF l] by auto
  have eq: "rw6_eq G (RIAdd (RIAdd x y) z) (RIAdd x (RIAdd y z)) D"
    by (rule rw4_typed_add_assoc[OF x y z])
  show ?thesis using eq True by simp
next
  case False
  have ty: "ri_input_dim G (RIMul (RIMul x y) z) D" using t False by simp
  obtain A B where l: "ri_input_dim G (RIMul x y) A" and z: "ri_input_dim G z B" and d: "D=ri_dim_mul A B"
    using rw4_mul_inv[OF ty] by blast
  obtain C E where x: "ri_input_dim G x C" and y: "ri_input_dim G y E" and a: "A=ri_dim_mul C E"
    using rw4_mul_inv[OF l] by blast
  have eq: "rw6_eq G (RIMul (RIMul x y) z) (RIMul x (RIMul y z))
      (ri_dim_mul (ri_dim_mul C E) B)"
    by (rule rw3_typed_mulassoc[OF x y z])
  show ?thesis using eq False by (simp add: d a)
qed

lemma rw4_op_assoc_rev:
  assumes t: "ri_input_dim G (rw4_op b x (rw4_op b y z)) D"
  shows "rw6_eq G (rw4_op b x (rw4_op b y z)) (rw4_op b (rw4_op b x y) z) D"
proof (cases b)
  case True
  have ty: "ri_input_dim G (RIAdd x (RIAdd y z)) D" using t True by simp
  have x: "ri_input_dim G x D" and r: "ri_input_dim G (RIAdd y z) D" using rw4_add_inv[OF ty] by auto
  have y: "ri_input_dim G y D" and z: "ri_input_dim G z D" using rw4_add_inv[OF r] by auto
  have eq: "rw6_eq G (RIAdd x (RIAdd y z)) (RIAdd (RIAdd x y) z) D"
    by (rule rw6_eq.Sym, rule rw4_typed_add_assoc[OF x y z])
  show ?thesis using eq True by simp
next
  case False
  have ty: "ri_input_dim G (RIMul x (RIMul y z)) D" using t False by simp
  obtain A B where x: "ri_input_dim G x A" and r: "ri_input_dim G (RIMul y z) B" and d: "D=ri_dim_mul A B"
    using rw4_mul_inv[OF ty] by blast
  obtain C E where y: "ri_input_dim G y C" and z: "ri_input_dim G z E" and bb: "B=ri_dim_mul C E"
    using rw4_mul_inv[OF r] by blast
  have eq: "rw6_eq G (RIMul x (RIMul y z)) (RIMul (RIMul x y) z) (ri_dim_mul (ri_dim_mul A C) E)"
    by (rule rw6_eq.Sym, rule rw3_typed_mulassoc[OF x y z])
  show ?thesis using eq False by (simp add: d bb ri_dim_mul_assoc)
qed

lemma rw4_op_comm:
  assumes t: "ri_input_dim G (rw4_op b x y) D"
  shows "rw6_eq G (rw4_op b x y) (rw4_op b y x) D"
proof (cases b)
  case True
  have ty: "ri_input_dim G (RIAdd x y) D" using t True by simp
  have x: "ri_input_dim G x D" and y: "ri_input_dim G y D" using rw4_add_inv[OF ty] by auto
  have eq: "rw6_eq G (RIAdd x y) (RIAdd y x) D"
    by (rule rw4_typed_add_comm[OF x y])
  show ?thesis using eq True by simp
next
  case False
  have ty: "ri_input_dim G (RIMul x y) D" using t False by simp
  obtain A B where x: "ri_input_dim G x A" and y: "ri_input_dim G y B" and d: "D=ri_dim_mul A B"
    using rw4_mul_inv[OF ty] by blast
  have eq: "rw6_eq G (RIMul x y) (RIMul y x) (ri_dim_mul A B)"
    by (rule rw3_typed_mulcomm[OF x y])
  show ?thesis using eq False by (simp add: d)
qed

lemma rw4_op_children:
  assumes "ri_input_dim G (rw4_op b x y) D"
  shows "\<exists>A B. ri_input_dim G x A \<and> ri_input_dim G y B"
  using assms by (cases b) (auto dest: rw4_add_inv rw4_mul_inv)

lemma rw4_op_exchange:
  assumes t: "ri_input_dim G (rw4_op b x (rw4_op b y z)) D"
  shows "rw6_eq G (rw4_op b x (rw4_op b y z)) (rw4_op b y (rw4_op b x z)) D"
proof -
  have a: "rw6_eq G (rw4_op b x (rw4_op b y z)) (rw4_op b (rw4_op b x y) z) D"
    by (rule rw4_op_assoc_rev[OF t])
  have ty: "ri_input_dim G (rw4_op b (rw4_op b x y) z) D" by (rule conjunct2[OF rw6_eq_typed[OF a]])
  obtain A B where l: "ri_input_dim G (rw4_op b x y) A" and r: "ri_input_dim G z B"
    using rw4_op_children[OF ty] by blast
  have mid: "rw6_eq G (rw4_op b (rw4_op b x y) z) (rw4_op b (rw4_op b y x) z) D"
    by (rule rw4_op_cong[OF rw4_op_comm[OF l] rw6_eq.Refl[OF r] ty])
  have ty': "ri_input_dim G (rw4_op b (rw4_op b y x) z) D" by (rule conjunct2[OF rw6_eq_typed[OF mid]])
  have last: "rw6_eq G (rw4_op b (rw4_op b y x) z) (rw4_op b y (rw4_op b x z)) D"
    by (rule rw4_op_assoc[OF ty'])
  show ?thesis by (rule rw6_eq.Trans[OF a rw6_eq.Trans[OF mid last]])
qed

lemma rw4_chain_append:
  assumes t: "ri_input_dim G (rw4_op b (rw4_chain b x xs) (rw4_chain b y ys)) D"
  shows "rw6_eq G (rw4_op b (rw4_chain b x xs) (rw4_chain b y ys))
    (rw4_chain b x (xs @ y#ys)) D"
  using t
proof (induction xs arbitrary: x D)
  case Nil
  then show ?case by (simp only: rw4_chain.simps append_Nil) (rule rw6_eq.Refl)
next
  case (Cons z zs)
  let ?r = "rw4_chain b z zs"
  let ?s = "rw4_chain b y ys"
  have assoc: "rw6_eq G (rw4_op b (rw4_op b x ?r) ?s)
      (rw4_op b x (rw4_op b ?r ?s)) D"
  proof (rule rw4_op_assoc)
    show "ri_input_dim G (rw4_op b (rw4_op b x ?r) ?s) D"
      by (fact Cons.prems[unfolded rw4_chain.simps])
  qed
  have typed: "ri_input_dim G (rw4_op b x (rw4_op b ?r ?s)) D"
    by (rule conjunct2[OF rw6_eq_typed[OF assoc]])
  obtain A B where a: "ri_input_dim G x A" and bb: "ri_input_dim G (rw4_op b ?r ?s) B"
    using rw4_op_children[OF typed] by blast
  have tail: "rw6_eq G (rw4_op b ?r ?s) (rw4_chain b z (zs @ y#ys)) B"
    by (rule Cons.IH[OF bb])
  have cong: "rw6_eq G (rw4_op b x (rw4_op b ?r ?s))
      (rw4_op b x (rw4_chain b z (zs @ y#ys))) D"
    by (rule rw4_op_cong[OF rw6_eq.Refl[OF a] tail typed])
  show ?case using rw6_eq.Trans[OF assoc cong] by (simp only: rw4_chain.simps append_Cons)
qed

lemma rw4_list_append:
  assumes n: "xs\<noteq>[]" "ys\<noteq>[]"
    and t: "ri_input_dim G (rw4_op b (rw4_list_input b xs) (rw4_list_input b ys)) D"
  shows "rw6_eq G (rw4_op b (rw4_list_input b xs) (rw4_list_input b ys))
      (rw4_list_input b (xs@ys)) D"
  using n t by (cases xs; cases ys) (simp_all add: rw4_chain_append)

lemma rw4_flat_snd_append:
  "map snd (map (\<lambda>(p,t). (a#p,t)) xs) = map snd xs"
  by (induction xs) (auto split: prod.splits)

lemma rw4_flatten_eq:
  assumes "ri_input_dim G e D"
  shows "rw6_eq G e (rw4_list_input b (map snd (rw4_flat b e))) D"
  using assms
proof (induction rule: ri_input_dim.induct)
  case (Leaf G a D)
  then show ?case by (simp add: rw6_eq.Refl ri_input_dim.Leaf)
next
  case (Neg G e D)
  then show ?case by (simp add: rw6_eq.Refl ri_input_dim.Neg)
next
  case (Add G e D f)
  let ?xs = "map snd (rw4_flat b e)"
  let ?ys = "map snd (rw4_flat b f)"
  let ?x = "rw4_list_input b ?xs"
  let ?y = "rw4_list_input b ?ys"
  show ?case
  proof (cases b)
    case False
    then show ?thesis using Add.hyps by (simp add: rw6_eq.Refl ri_input_dim.Add)
  next
    case True
    have eq: "rw6_eq G (RIAdd e f) (RIAdd ?x ?y) D" by (rule rw6_eq.Add[OF Add.IH])
    have ty: "ri_input_dim G (RIAdd ?x ?y) D" by (rule conjunct2[OF rw6_eq_typed[OF eq]])
    have ty': "ri_input_dim G (rw4_op b ?x ?y) D" using ty True by simp
    have ne: "?xs\<noteq>[]" "?ys\<noteq>[]" by (simp_all add: rw4_flat_nonempty)
    have ap: "rw6_eq G (rw4_op b ?x ?y) (rw4_list_input b (?xs@?ys)) D"
      by (rule rw4_list_append[OF ne ty'])
    have ap': "rw6_eq G (RIAdd ?x ?y) (rw4_list_input b (?xs@?ys)) D" using ap True by simp
    show ?thesis using rw6_eq.Trans[OF eq ap'] True by (simp only: rw4_flat_simps if_True map_append rw4_flat_snd_append)
  qed
next
  case (Mul G e D f E)
  let ?xs = "map snd (rw4_flat b e)"
  let ?ys = "map snd (rw4_flat b f)"
  let ?x = "rw4_list_input b ?xs"
  let ?y = "rw4_list_input b ?ys"
  show ?case
  proof (cases b)
    case True
    then show ?thesis using Mul.hyps by (simp add: rw6_eq.Refl ri_input_dim.Mul)
  next
    case False
    have eq: "rw6_eq G (RIMul e f) (RIMul ?x ?y) (ri_dim_mul D E)" by (rule rw6_eq.Mul[OF Mul.IH])
    have ty: "ri_input_dim G (RIMul ?x ?y) (ri_dim_mul D E)" by (rule conjunct2[OF rw6_eq_typed[OF eq]])
    have ty': "ri_input_dim G (rw4_op b ?x ?y) (ri_dim_mul D E)" using ty False by simp
    have ne: "?xs\<noteq>[]" "?ys\<noteq>[]" by (simp_all add: rw4_flat_nonempty)
    have ap: "rw6_eq G (rw4_op b ?x ?y) (rw4_list_input b (?xs@?ys)) (ri_dim_mul D E)"
      by (rule rw4_list_append[OF ne ty'])
    have ap': "rw6_eq G (RIMul ?x ?y) (rw4_list_input b (?xs@?ys)) (ri_dim_mul D E)" using ap False by simp
    show ?thesis using rw6_eq.Trans[OF eq ap'] False by (simp only: rw4_flat_simps if_False map_append rw4_flat_snd_append)
  qed
qed


lemma rw4_list_input_cons:
  assumes "xs\<noteq>[]"
  shows "rw4_list_input b (x#xs) = rw4_op b x (rw4_list_input b xs)"
  using assms by (cases xs) simp_all

lemma rw4_move_front:
  assumes t: "ri_input_dim G (rw4_list_input b (xs @ x#ys)) D"
  shows "rw6_eq G (rw4_list_input b (xs @ x#ys)) (rw4_list_input b (x#(xs@ys))) D"
  using t
proof (induction xs arbitrary: D)
  case Nil
  then show ?case by (simp add: rw6_eq.Refl)
next
  case (Cons y xs)
  let ?l = "rw4_list_input b (xs@x#ys)"
  let ?r = "rw4_list_input b (x#(xs@ys))"
  have ne: "xs@x#ys\<noteq>[]" by simp
  have src: "rw4_list_input b (y#(xs@x#ys)) = rw4_op b y ?l"
    by (rule rw4_list_input_cons[OF ne])
  have ty_src: "ri_input_dim G (rw4_list_input b (y#(xs@x#ys))) D"
    by (fact Cons.prems[unfolded append_Cons])
  have ty: "ri_input_dim G (rw4_op b y ?l) D"
    by (fact ty_src[unfolded src])
  obtain A B where a: "ri_input_dim G y A" and bb: "ri_input_dim G ?l B"
    using rw4_op_children[OF ty] by blast
  have tail: "rw6_eq G ?l ?r B" by (rule Cons.IH[OF bb])
  have step: "rw6_eq G (rw4_op b y ?l) (rw4_op b y ?r) D"
    by (rule rw4_op_cong[OF rw6_eq.Refl[OF a] tail ty])
  have ty': "ri_input_dim G (rw4_op b y ?r) D" by (rule conjunct2[OF rw6_eq_typed[OF step]])
  have sw: "rw6_eq G (rw4_op b y ?r) (rw4_list_input b (x#y#(xs@ys))) D"
  proof (cases "xs@ys=[]")
    case True
    have ty0: "ri_input_dim G (rw4_op b y x) D" using ty' True by simp
    show ?thesis using rw4_op_comm[OF ty0] True by simp
  next
    case False
    let ?z = "rw4_list_input b (xs@ys)"
    have r: "?r=rw4_op b x ?z" by (rule rw4_list_input_cons[OF False])
    have ty0: "ri_input_dim G (rw4_op b y (rw4_op b x ?z)) D" by (fact ty'[unfolded r])
    have out_tail: "rw4_list_input b (y#(xs@ys)) = rw4_op b y ?z"
      by (rule rw4_list_input_cons[OF False])
    have ne_out: "y#(xs@ys)\<noteq>[]" by simp
    have out: "rw4_list_input b (x#y#(xs@ys)) =
        rw4_op b x (rw4_list_input b (y#(xs@ys)))"
      by (rule rw4_list_input_cons[OF ne_out])
    show ?thesis unfolding r out out_tail
      by (rule rw4_op_exchange[OF ty0])
  qed
  show ?case unfolding append_Cons src
    by (rule rw6_eq.Trans[OF step sw])
qed

lemma rw4_list_permutation:
  assumes ne: "xs\<noteq>[]" and m: "mset xs=mset ys"
    and ty: "ri_input_dim G (rw4_list_input b xs) D"
  shows "rw6_eq G (rw4_list_input b xs) (rw4_list_input b ys) D"
  using ne m ty
proof (induction ys arbitrary: xs D)
  case Nil
  then show ?case by simp
next
  case (Cons y ys)
  have sets: "set xs=set (y#ys)" using Cons.prems(2) by (metis set_mset_mset)
  have mem: "y\<in>set xs" unfolding sets by simp
  obtain as bs where xs: "xs=as@y#bs" using split_list[OF mem] by blast
  have m: "mset (as@bs)=mset ys" using Cons.prems(2) by (simp add: xs)
  let ?rest = "as@bs"
  have ty0: "ri_input_dim G (rw4_list_input b (as@y#bs)) D" by (fact Cons.prems(3)[unfolded xs])
  have step: "rw6_eq G (rw4_list_input b xs) (rw4_list_input b (y#?rest)) D"
    using rw4_move_front[OF ty0] by (simp only: xs)
  have ty': "ri_input_dim G (rw4_list_input b (y#?rest)) D" by (rule conjunct2[OF rw6_eq_typed[OF step]])
  show ?case
  proof (cases "ys=[]")
    case True
    have rest: "?rest=[]" using m True by simp
    show ?thesis using step True rest by simp
  next
    case False
    have rne: "?rest\<noteq>[]" using m False by auto
    have ty1: "ri_input_dim G (rw4_op b y (rw4_list_input b ?rest)) D"
      by (fact ty'[unfolded rw4_list_input_cons[OF rne]])
    obtain A B where a: "ri_input_dim G y A" and bb: "ri_input_dim G (rw4_list_input b ?rest) B"
      using rw4_op_children[OF ty1] by blast
    have ih: "rw6_eq G (rw4_list_input b ?rest) (rw4_list_input b ys) B"
      by (rule Cons.IH[OF rne m bb])
    have cong: "rw6_eq G (rw4_op b y (rw4_list_input b ?rest)) (rw4_op b y (rw4_list_input b ys)) D"
      by (rule rw4_op_cong[OF rw6_eq.Refl[OF a] ih ty1])
    have cong': "rw6_eq G (rw4_list_input b (y#?rest)) (rw4_list_input b (y#ys)) D"
      unfolding rw4_list_input_cons[OF rne] rw4_list_input_cons[OF False] by (fact cong)
    show ?thesis by (rule rw6_eq.Trans[OF step cong'])
  qed
qed

end
