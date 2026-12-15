theory RI_Boundary_Provider_Positions
  imports RI_Boundary_Prescribed_Matching
begin

section \<open>Boundary Output Positions\<close>

(* Source theory: RI_Boundary_Output_Positions (v1.1.0). Original body follows. *)

text \<open>Addresses of active value-output occurrences, not signatures of
  output terms. A restriction contributes a body edge independently of
  its alpha representative. Guarded, input and replicated continuations
  are not traversed. Distinct equal outputs in parallel have different
  addresses.\<close>

datatype ri_boundary_edge = RIBLeft | RIBRight | RIBBody
type_synonym ri_boundary_path = "ri_boundary_edge list"

inductive ri_output_position :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> bool" where
  OPOut: "ri_output_position (RIPVOut a v) []"
| OPLeft: "ri_output_position P i \<Longrightarrow> ri_output_position (RIPPar P Q) (RIBLeft # i)"
| OPRight: "ri_output_position Q i \<Longrightarrow> ri_output_position (RIPPar P Q) (RIBRight # i)"
| OPNew: "ri_output_position P i \<Longrightarrow> ri_output_position (RIPNew a K P) (RIBBody # i)"

lemma ri_output_position_perm:
  assumes pos: "ri_output_position P i"
  shows "ri_output_position (p \<bullet> P) i"
  using pos
proof (induction rule: ri_output_position.induct)
  case OPOut
  show ?case unfolding ri_proc.perm_simps by (rule ri_output_position.OPOut)
next
  case OPLeft
  show ?case unfolding ri_proc.perm_simps by (rule ri_output_position.OPLeft, rule OPLeft.IH)
next
  case OPRight
  show ?case unfolding ri_proc.perm_simps by (rule ri_output_position.OPRight, rule OPRight.IH)
next
  case OPNew
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_output_position.OPNew, rule OPNew.IH)
qed

lemma ri_output_position_new_raw:
  assumes pos: "ri_output_position S i"
  shows "(\<exists>a K P. S = RIPNew a K P) \<longrightarrow>
    (\<exists>b L Q j. S = RIPNew b L Q \<and> i = RIBBody # j \<and> ri_output_position Q j)"
  using pos
proof (induction rule: ri_output_position.induct)
  case OPOut
  show ?case by (simp add: ri_proc.eq_iff)
next
  case OPLeft
  show ?case by (simp add: ri_proc.eq_iff)
next
  case OPRight
  show ?case by (simp add: ri_proc.eq_iff)
next
  case (OPNew P i a K)
  show ?case by (rule impI, rule exI[where x=a], rule exI[where x=K],
    rule exI[where x=P], rule exI[where x=i], rule conjI, rule refl,
    rule conjI, rule refl, rule OPNew.hyps)
qed

lemma ri_output_position_new_inv:
  assumes pos: "ri_output_position (RIPNew a K P) i"
  shows "\<exists>j. i = RIBBody # j \<and> ri_output_position P j"
proof -
  have shape: "\<exists>b L Q. RIPNew a K P = RIPNew b L Q"
    by (rule exI[where x=a], rule exI[where x=K], rule exI[where x=P], rule refl)
  have raw: "\<exists>b L Q j. RIPNew a K P = RIPNew b L Q \<and>
      i = RIBBody # j \<and> ri_output_position Q j"
    by (rule mp, rule ri_output_position_new_raw, rule pos, rule shape)
  from raw obtain b L Q j where eq: "RIPNew a K P = RIPNew b L Q"
    and ij: "i = RIBBody # j" and q: "ri_output_position Q j"
    by (elim exE conjE)
  have pp: "ri_output_position P j"
  proof (cases "a = b")
    case True
    have body: "P = Q" using eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    show ?thesis unfolding body by (rule q)
  next
    case False
    have fr: "atom a \<sharp> RIPNew a K P" by (simp add: fresh_def ri_proc_supp_new)
    have fr': "atom a \<sharp> RIPNew b L Q" by (fact fr[unfolded eq])
    have fq: "atom a \<sharp> Q" using fr' False by (auto simp: fresh_def ri_proc_supp_new)
    let ?p = "(atom b \<rightleftharpoons> atom a)"
    have alpha: "RIPNew b L Q = RIPNew a L (?p \<bullet> Q)"
      by (rule ri_proc_new_alpha, rule fq)
    have same: "RIPNew a K P = RIPNew a L (?p \<bullet> Q)" by (rule trans[OF eq alpha])
    have body: "?p \<bullet> Q = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
    have moved: "ri_output_position (?p \<bullet> Q) j" by (rule ri_output_position_perm, rule q)
    show ?thesis by (fact moved[unfolded body])
  qed
  show ?thesis by (rule exI[where x=j], rule conjI, rule ij, rule pp)
qed

definition ri_output_positions :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path set" where
  "ri_output_positions P = {i. ri_output_position P i}"

definition ri_path_prefix :: "ri_boundary_path \<Rightarrow> ri_boundary_path set \<Rightarrow> ri_boundary_path set" where
  "ri_path_prefix xs A = (\<lambda>i. xs @ i) ` A"

lemma ri_path_prefix_empty [simp]: "ri_path_prefix xs {} = {}"
  by (simp add: ri_path_prefix_def)
lemma ri_path_prefix_nil [simp]: "ri_path_prefix [] A = A"
  by (simp add: ri_path_prefix_def)
lemma ri_path_prefix_union:
  "ri_path_prefix xs (A \<union> B) = ri_path_prefix xs A \<union> ri_path_prefix xs B"
  by (simp add: ri_path_prefix_def image_Un)
lemma ri_path_prefix_append:
  "ri_path_prefix xs (ri_path_prefix ys A) = ri_path_prefix (xs @ ys) A"
  by (simp add: ri_path_prefix_def image_image append_assoc)

lemma ri_output_positions_zero [simp]: "ri_output_positions (RIPZero :: 'd::fs ri_proc) = {}"
  unfolding ri_output_positions_def by (auto elim: ri_output_position.cases simp: ri_proc.eq_iff)
lemma ri_output_positions_out [simp]: "ri_output_positions (RIPVOut a v :: 'd::fs ri_proc) = {[]}"
  unfolding ri_output_positions_def by (auto elim: ri_output_position.cases intro: ri_output_position.OPOut simp: ri_proc.eq_iff)
lemma ri_output_positions_inactive [simp]:
  "ri_output_positions (RIPRep P) = {}"
  "ri_output_positions (RIPNIn a n K P) = {}"
  "ri_output_positions (RIPNOut a n :: 'd::fs ri_proc) = {}"
  "ri_output_positions (RIPVIn e x P) = {}"
  "ri_output_positions (RIPNGuard c P) = {}"
  "ri_output_positions (RIPVGuard d P) = {}"
  unfolding ri_output_positions_def by (auto elim: ri_output_position.cases simp: ri_proc.eq_iff)

lemma ri_output_positions_par:
  "ri_output_positions (RIPPar P Q) =
   ri_path_prefix [RIBLeft] (ri_output_positions P) \<union> ri_path_prefix [RIBRight] (ri_output_positions Q)"
  unfolding ri_output_positions_def ri_path_prefix_def
  by (auto elim: ri_output_position.cases intro: ri_output_position.OPLeft ri_output_position.OPRight simp: ri_proc.eq_iff)

lemma ri_output_positions_new:
  "ri_output_positions (RIPNew a K P) = ri_path_prefix [RIBBody] (ri_output_positions P)"
proof (rule equalityI)
  show "ri_output_positions (RIPNew a K P) \<subseteq> ri_path_prefix [RIBBody] (ri_output_positions P)"
  proof (rule subsetI)
    fix i assume mem: "i \<in> ri_output_positions (RIPNew a K P)"
    have pos: "ri_output_position (RIPNew a K P) i" using mem unfolding ri_output_positions_def by simp
    obtain j where ij: "i = RIBBody # j" and p: "ri_output_position P j"
      using ri_output_position_new_inv[OF pos] by (elim exE conjE)
    have m: "j \<in> ri_output_positions P" unfolding ri_output_positions_def using p by simp
    have im: "[RIBBody] @ j \<in> ri_path_prefix [RIBBody] (ri_output_positions P)"
      unfolding ri_path_prefix_def by (rule imageI, rule m)
    show "i \<in> ri_path_prefix [RIBBody] (ri_output_positions P)" unfolding ij using im by simp
  qed
next
  show "ri_path_prefix [RIBBody] (ri_output_positions P) \<subseteq> ri_output_positions (RIPNew a K P)"
  proof (rule subsetI)
    fix i assume mem: "i \<in> ri_path_prefix [RIBBody] (ri_output_positions P)"
    obtain j where j: "j \<in> ri_output_positions P" and ij: "i = [RIBBody] @ j"
      using mem unfolding ri_path_prefix_def by (elim imageE) simp
    have pos: "ri_output_position P j" using j unfolding ri_output_positions_def by simp
    have q: "ri_output_position (RIPNew a K P) (RIBBody # j)" by (rule ri_output_position.OPNew, rule pos)
    show "i \<in> ri_output_positions (RIPNew a K P)" unfolding ij ri_output_positions_def using q by simp
  qed
qed


section \<open>Boundary Route Algebra\<close>

(* Source theory: RI_Boundary_Route_Algebra (v1.1.0). Original body follows. *)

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


section \<open>Boundary SC Certificate\<close>

(* Source theory: RI_Boundary_SC_Certificate (v1.1.0). Original body follows. *)

text \<open>Proof-relevant refinement of the nineteen original SC rules.
  The certificate stores raw representative data at each binding generator,
  and the route is a relation between active value-output addresses.
  In particular, Sym reverses the actual premise route and Trans composes
  the two actual premise routes. No quotient by output signature is used.
  This is an auxiliary proof judgement, not a new structural rule.\<close>

datatype ('p,'g,'t,'k,'dim) ri_sc_certificate =
    RIBCRef "'g" "'t" "'p"
  | RIBCSym "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCTrans "('p,'g,'t,'k,'dim) ri_sc_certificate" "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCParUnit "'g" "'t" "'p"
  | RIBCParComm "'g" "'t" "'p" "'p"
  | RIBCParAssoc "'g" "'t" "'p" "'p" "'p"
  | RIBCNewUnit "'g" "'t" "ri_name" "'k"
  | RIBCNewComm "'g" "'t" "ri_name" "ri_name" "'k" "'k" "'p"
  | RIBCExtr "'g" "'t" "ri_name" "'k" "'p" "'p"
  | RIBCAlgOut "'g" "'t" "ri_name" "'dim" "ri_value_expression" "ri_value_expression"
  | RIBCAlgNGuard "'g" "'t" "ri_ncond" "ri_ncond" "'p"
  | RIBCAlgVGuard "'g" "'t" "ri_vcond" "ri_vcond" "'p"
  | RIBCPar "('p,'g,'t,'k,'dim) ri_sc_certificate" "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCRep "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCNew "'g" "'t" "ri_name" "'k" "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCNIn "'g" "'t" "ri_name" "ri_name" "'k" "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCVIn "'g" "'t" "ri_input" "'dim" "ri_vvar" "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCNGuard "'g" "'t" "ri_ncond" "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCVGuard "'g" "'t" "ri_vcond" "('p,'g,'t,'k,'dim) ri_sc_certificate"

type_synonym 'd ri_sc_record = "('d ri_proc, 'd ri_nctx, 'd ri_vctx, 'd ri_kind, 'd ri_dim) ri_sc_certificate"

inductive ri_sc_route :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_sc_record \<Rightarrow> ri_boundary_route \<Rightarrow> bool" where
  SCRef: "ri_proc_wf G T P \<Longrightarrow>
    ri_sc_route G T P P (RIBCRef G T P) (ri_route_id (ri_output_positions P))"
| SCSym: "ri_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T Q P (RIBCSym c1) (converse m1)"
| SCTrans: "ri_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T Q R c2 m2 \<Longrightarrow>
    ri_sc_route G T P R (RIBCTrans c1 c2) (ri_route_comp m1 m2)"
| SCParUnit: "ri_proc_wf G T (RIPPar P RIPZero) \<Longrightarrow>
    ri_proc_wf G T P \<Longrightarrow>
    ri_sc_route G T (RIPPar P RIPZero) P (RIBCParUnit G T P) (ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions P)))"
| SCParComm: "ri_proc_wf G T (RIPPar P Q) \<Longrightarrow>
    ri_proc_wf G T (RIPPar Q P) \<Longrightarrow>
    ri_sc_route G T (RIPPar P Q) (RIPPar Q P) (RIBCParComm G T P Q) ((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> (ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))"
| SCParAssoc: "ri_proc_wf G T (RIPPar (RIPPar P Q) R) \<Longrightarrow>
    ri_proc_wf G T (RIPPar P (RIPPar Q R)) \<Longrightarrow>
    ri_sc_route G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R)) (RIBCParAssoc G T P Q R) ((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> (ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))"
| SCNewUnit: "n \<notin> dom G \<Longrightarrow>
    ri_proc_wf G T (RIPNew n K RIPZero) \<Longrightarrow>
    ri_proc_wf G T RIPZero \<Longrightarrow>
    ri_sc_route G T (RIPNew n K RIPZero) RIPZero (RIBCNewUnit G T n K) ({})"
| SCNewComm: "a \<notin> dom G \<Longrightarrow>
    b \<notin> dom G \<Longrightarrow>
    a \<noteq> b \<Longrightarrow>
    ri_proc_wf G T (RIPNew a K (RIPNew b L P)) \<Longrightarrow>
    ri_proc_wf G T (RIPNew b L (RIPNew a K P)) \<Longrightarrow>
    ri_sc_route G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P)) (RIBCNewComm G T a b K L P) (ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions P)))"
| SCExtr: "a \<notin> dom G \<Longrightarrow>
    a \<notin> ri_proc_names P \<Longrightarrow>
    ri_proc_wf G T (RIPNew a K (RIPPar P Q)) \<Longrightarrow>
    ri_proc_wf G T (RIPPar P (RIPNew a K Q)) \<Longrightarrow>
    ri_sc_route G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q)) (RIBCExtr G T a K P Q) ((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> (ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))"
| SCAlgOut: "G a = Some (RIValueKind D) \<Longrightarrow>
    ri_value_eq T D v w \<Longrightarrow>
    ri_proc_wf G T (RIPVOut a v) \<Longrightarrow>
    ri_proc_wf G T (RIPVOut a w) \<Longrightarrow>
    ri_sc_route G T (RIPVOut a v) (RIPVOut a w) (RIBCAlgOut G T a D v w) (ri_route_id {[]})"
| SCAlgNGuard: "ri_ncond_eq G c d \<Longrightarrow>
    ri_proc_wf G T (RIPNGuard c P) \<Longrightarrow>
    ri_proc_wf G T (RIPNGuard d P) \<Longrightarrow>
    ri_sc_route G T (RIPNGuard c P) (RIPNGuard d P) (RIBCAlgNGuard G T c d P) ({})"
| SCAlgVGuard: "ri_vcond_eq T c d \<Longrightarrow>
    ri_proc_wf G T (RIPVGuard c P) \<Longrightarrow>
    ri_proc_wf G T (RIPVGuard d P) \<Longrightarrow>
    ri_sc_route G T (RIPVGuard c P) (RIPVGuard d P) (RIBCAlgVGuard G T c d P) ({})"
| SCPar: "ri_sc_route G T P P' c1 m1 \<Longrightarrow>
    ri_sc_route G T Q Q' c2 m2 \<Longrightarrow>
    ri_sc_route G T (RIPPar P Q) (RIPPar P' Q') (RIBCPar c1 c2) ((ri_route_prefix [RIBLeft] [RIBLeft] (m1)) \<union> (ri_route_prefix [RIBRight] [RIBRight] (m2)))"
| SCRep: "ri_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T (RIPRep P) (RIPRep Q) (RIBCRep c1) ({})"
| SCNew: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    a \<notin> dom G \<Longrightarrow>
    ri_sc_route (G(a := Some K)) T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T (RIPNew a K P) (RIPNew a K Q) (RIBCNew G T a K c1) (ri_route_prefix [RIBBody] [RIBBody] (m1))"
| SCNIn: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    G a = Some RINameKind \<Longrightarrow>
    n \<notin> dom G \<Longrightarrow>
    ri_sc_route (G(n := Some K)) T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T (RIPNIn a n K P) (RIPNIn a n K Q) (RIBCNIn G T a n K c1) ({})"
| SCVIn: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    ri_input_dim G e D \<Longrightarrow>
    x \<notin> dom T \<Longrightarrow>
    ri_sc_route G (T(x := Some D)) P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T (RIPVIn e x P) (RIPVIn e x Q) (RIBCVIn G T e D x c1) ({})"
| SCNGuard: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    ri_ncond_wf G c \<Longrightarrow>
    ri_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T (RIPNGuard c P) (RIPNGuard c Q) (RIBCNGuard G T c c1) ({})"
| SCVGuard: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    ri_vcond_wf T c \<Longrightarrow>
    ri_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T (RIPVGuard c P) (RIPVGuard c Q) (RIBCVGuard G T c c1) ({})"

lemma ri_sc_route_forget:
  assumes h: "ri_sc_route G T P Q c m"
  shows "ri_sc G T P Q"
  using h
proof (induction rule: ri_sc_route.induct)
  case SCRef
  show ?case by (rule ri_sc.SCRef, rule SCRef.hyps)
next
  case SCSym
  show ?case by (rule ri_sc.SCSym, rule SCSym.IH)
next
  case SCTrans
  show ?case by (rule ri_sc.SCTrans, rule SCTrans.IH(1), rule SCTrans.IH(2))
next
  case SCParUnit
  show ?case by (rule ri_sc.SCParUnit, rule SCParUnit.hyps(1), rule SCParUnit.hyps(2))
next
  case SCParComm
  show ?case by (rule ri_sc.SCParComm, rule SCParComm.hyps(1), rule SCParComm.hyps(2))
next
  case SCParAssoc
  show ?case by (rule ri_sc.SCParAssoc, rule SCParAssoc.hyps(1), rule SCParAssoc.hyps(2))
next
  case SCNewUnit
  show ?case by (rule ri_sc.SCNewUnit, rule SCNewUnit.hyps(1), rule SCNewUnit.hyps(2), rule SCNewUnit.hyps(3))
next
  case SCNewComm
  show ?case by (rule ri_sc.SCNewComm, rule SCNewComm.hyps(1), rule SCNewComm.hyps(2), rule SCNewComm.hyps(3), rule SCNewComm.hyps(4), rule SCNewComm.hyps(5))
next
  case SCExtr
  show ?case by (rule ri_sc.SCExtr, rule SCExtr.hyps(1), rule SCExtr.hyps(2), rule SCExtr.hyps(3), rule SCExtr.hyps(4))
next
  case SCAlgOut
  show ?case by (rule ri_sc.SCAlgOut, rule SCAlgOut.hyps(1), rule SCAlgOut.hyps(2), rule SCAlgOut.hyps(3), rule SCAlgOut.hyps(4))
next
  case SCAlgNGuard
  show ?case by (rule ri_sc.SCAlgNGuard, rule SCAlgNGuard.hyps(1), rule SCAlgNGuard.hyps(2), rule SCAlgNGuard.hyps(3))
next
  case SCAlgVGuard
  show ?case by (rule ri_sc.SCAlgVGuard, rule SCAlgVGuard.hyps(1), rule SCAlgVGuard.hyps(2), rule SCAlgVGuard.hyps(3))
next
  case SCPar
  show ?case by (rule ri_sc.SCPar, rule SCPar.IH(1), rule SCPar.IH(2))
next
  case SCRep
  show ?case by (rule ri_sc.SCRep, rule SCRep.IH)
next
  case SCNew
  show ?case by (rule ri_sc.SCNew, rule SCNew.hyps(1), rule SCNew.hyps(2), rule SCNew.hyps(3), rule SCNew.IH)
next
  case SCNIn
  show ?case by (rule ri_sc.SCNIn, rule SCNIn.hyps(1), rule SCNIn.hyps(2), rule SCNIn.hyps(3), rule SCNIn.hyps(4), rule SCNIn.IH)
next
  case SCVIn
  show ?case by (rule ri_sc.SCVIn, rule SCVIn.hyps(1), rule SCVIn.hyps(2), rule SCVIn.hyps(3), rule SCVIn.hyps(4), rule SCVIn.IH)
next
  case SCNGuard
  show ?case by (rule ri_sc.SCNGuard, rule SCNGuard.hyps(1), rule SCNGuard.hyps(2), rule SCNGuard.hyps(3), rule SCNGuard.IH)
next
  case SCVGuard
  show ?case by (rule ri_sc.SCVGuard, rule SCVGuard.hyps(1), rule SCVGuard.hyps(2), rule SCVGuard.hyps(3), rule SCVGuard.IH)
qed

lemma ri_sc_route_exists:
  assumes h: "ri_sc G T P Q"
  shows "\<exists>c m. ri_sc_route G T P Q c m"
  using h
proof (induction rule: ri_sc.induct)
  case SCRef
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCRef, rule SCRef.hyps)
next
  case SCSym
  show ?case using SCSym.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCSym, assumption)
next
  case SCTrans
  show ?case using SCTrans.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCTrans, assumption, assumption)
next
  case SCParUnit
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCParUnit, rule SCParUnit.hyps(1), rule SCParUnit.hyps(2))
next
  case SCParComm
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCParComm, rule SCParComm.hyps(1), rule SCParComm.hyps(2))
next
  case SCParAssoc
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCParAssoc, rule SCParAssoc.hyps(1), rule SCParAssoc.hyps(2))
next
  case SCNewUnit
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCNewUnit, rule SCNewUnit.hyps(1), rule SCNewUnit.hyps(2), rule SCNewUnit.hyps(3))
next
  case SCNewComm
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCNewComm, rule SCNewComm.hyps(1), rule SCNewComm.hyps(2), rule SCNewComm.hyps(3), rule SCNewComm.hyps(4), rule SCNewComm.hyps(5))
next
  case SCExtr
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCExtr, rule SCExtr.hyps(1), rule SCExtr.hyps(2), rule SCExtr.hyps(3), rule SCExtr.hyps(4))
next
  case SCAlgOut
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCAlgOut, rule SCAlgOut.hyps(1), rule SCAlgOut.hyps(2), rule SCAlgOut.hyps(3), rule SCAlgOut.hyps(4))
next
  case SCAlgNGuard
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCAlgNGuard, rule SCAlgNGuard.hyps(1), rule SCAlgNGuard.hyps(2), rule SCAlgNGuard.hyps(3))
next
  case SCAlgVGuard
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCAlgVGuard, rule SCAlgVGuard.hyps(1), rule SCAlgVGuard.hyps(2), rule SCAlgVGuard.hyps(3))
next
  case SCPar
  show ?case using SCPar.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCPar, assumption, assumption)
next
  case SCRep
  show ?case using SCRep.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCRep, assumption)
next
  case SCNew
  show ?case using SCNew.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCNew, rule SCNew.hyps(1), rule SCNew.hyps(2), rule SCNew.hyps(3), assumption)
next
  case SCNIn
  show ?case using SCNIn.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCNIn, rule SCNIn.hyps(1), rule SCNIn.hyps(2), rule SCNIn.hyps(3), rule SCNIn.hyps(4), assumption)
next
  case SCVIn
  show ?case using SCVIn.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCVIn, rule SCVIn.hyps(1), rule SCVIn.hyps(2), rule SCVIn.hyps(3), rule SCVIn.hyps(4), assumption)
next
  case SCNGuard
  show ?case using SCNGuard.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCNGuard, rule SCNGuard.hyps(1), rule SCNGuard.hyps(2), rule SCNGuard.hyps(3), assumption)
next
  case SCVGuard
  show ?case using SCVGuard.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCVGuard, rule SCVGuard.hyps(1), rule SCVGuard.hyps(2), rule SCVGuard.hyps(3), assumption)
qed

lemma ri_sc_route_iff:
  "ri_sc G T P Q \<longleftrightarrow> (\<exists>c m. ri_sc_route G T P Q c m)"
proof (rule iffI)
  assume h: "ri_sc G T P Q"
  show "\<exists>c m. ri_sc_route G T P Q c m" by (rule ri_sc_route_exists, rule h)
next
  assume h: "\<exists>c m. ri_sc_route G T P Q c m"
  from h obtain c m where h': "ri_sc_route G T P Q c m" by (elim exE)
  show "ri_sc G T P Q" by (rule ri_sc_route_forget, rule h')
qed


section \<open>Boundary SC Routes\<close>

(* Source theory: RI_Boundary_SC_Routes (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Boundary Provider Positions\<close>

(* Source theory: RI_Boundary_Provider_Positions (v1.1.0). Original body follows. *)

text \<open>Physical provider slots in the actual enumeration of a V-Sync
  redex. The slot index is a list position, not an equality class of
  process terms. A fixed pre-SC certificate can therefore be used to
  transfer a selection of displayed provider slots into the primitive.
  The covering premise is positional consumption, not yet the theorem
  that a selected occurrence has matching semantic payload.\<close>

primrec ri_provider_address :: "nat \<Rightarrow> ri_boundary_path" where
  "ri_provider_address 0 = [RIBLeft]"
| "ri_provider_address (Suc i) = RIBRight # ri_provider_address i"

lemma ri_provider_address_length:
  "length (ri_provider_address i) = Suc i"
  by (induction i) simp_all

lemma ri_provider_address_inj:
  "ri_provider_address i = ri_provider_address j \<Longrightarrow> i = j"
proof -
  assume eq: "ri_provider_address i = ri_provider_address j"
  have len: "length (ri_provider_address i) = length (ri_provider_address j)"
    by (rule arg_cong[OF eq])
  have suc_eq: "Suc i = Suc j"
    by (fact len[unfolded ri_provider_address_length])
  show "i = j" using suc_eq by (simp only: nat.inject)
qed

lemma ri_provider_index_suc:
  "{i::nat. i < Suc n} = insert 0 (Suc ` {i. i < n})"
proof (rule equalityI)
  show "{i. i < Suc n} \<subseteq> insert 0 (Suc ` {i. i < n})"
  proof (rule subsetI)
    fix i assume m: "i \<in> {i. i < Suc n}"
    show "i \<in> insert 0 (Suc ` {i. i < n})"
    proof (cases i)
      case 0
      then show ?thesis by simp
    next
      case (Suc j)
      have j: "j \<in> {i. i < n}" using m unfolding Suc by simp
      have "Suc j \<in> Suc ` {i. i < n}" by (rule imageI, rule j)
      then show ?thesis unfolding Suc by (rule insertI2)
    qed
  qed
next
  show "insert 0 (Suc ` {i. i < n}) \<subseteq> {i. i < Suc n}" by auto
qed

lemma ri_provider_addresses_suc:
  "ri_provider_address ` {i. i < Suc n} =
    {[RIBLeft]} \<union> ri_path_prefix [RIBRight] (ri_provider_address ` {i. i < n})"
  by (simp add: ri_provider_index_suc ri_path_prefix_def image_image)

lemma ri_prefix_single_nil:
  "ri_path_prefix [a] {[]} = {[a]}"
  by (simp add: ri_path_prefix_def)

lemma ri_provider_list_positions:
  "ri_output_positions (ri_provider_list e v rs :: 'd::fs ri_proc) =
    ri_provider_address ` {i. i < length rs}"
proof (induction rs)
  case Nil
  show ?case by (simp add: ri_provider_list.simps)
next
  case (Cons r rs)
  have rhs: "ri_provider_address ` {i. i < length (r # rs)} =
      {[RIBLeft]} \<union> ri_path_prefix [RIBRight] (ri_provider_address ` {i. i < length rs})"
  proof -
    have len: "length (r # rs) = Suc (length rs)" by simp
    show ?thesis unfolding len by (rule ri_provider_addresses_suc)
  qed
  have lhs: "ri_output_positions (ri_provider_list e v (r # rs) :: 'd ri_proc) =
      {[RIBLeft]} \<union> ri_path_prefix [RIBRight] (ri_provider_address ` {i. i < length rs})"
    by (simp only: ri_provider_list.simps ri_output_positions_par ri_output_positions_out Cons.IH ri_prefix_single_nil)
  show ?case by (rule trans, rule lhs, rule sym, rule rhs)
qed

lemma ri_test_list_output_positions:
  fixes F :: "'i \<Rightarrow> 'd::fs ri_proc"
  assumes at: "\<And>i. i \<in> set zs \<Longrightarrow> ri_output_positions (F i) = {[]}"
  shows "ri_output_positions (ri_test_list F zs) = ri_provider_address ` {i. i < length zs}"
  using at
proof (induction zs)
  case Nil
  show ?case by (simp add: ri_test_list.simps)
next
  case (Cons z zs)
  have hd: "ri_output_positions (F z) = {[]}" by (rule Cons.prems, simp)
  have tl: "ri_output_positions (ri_test_list F zs) = ri_provider_address ` {i. i < length zs}"
  proof (rule Cons.IH)
    fix i assume i: "i \<in> set zs"
    show "ri_output_positions (F i) = {[]}" by (rule Cons.prems, simp add: i)
  qed
  have len: "length (z # zs) = Suc (length zs)" by simp
  have rhs: "ri_provider_address ` {i. i < length (z # zs)} =
      {[RIBLeft]} \<union> ri_path_prefix [RIBRight] (ri_provider_address ` {i. i < length zs})"
    unfolding len by (rule ri_provider_addresses_suc)
  have lhs: "ri_output_positions (ri_test_list F (z # zs)) =
      {[RIBLeft]} \<union> ri_path_prefix [RIBRight] (ri_provider_address ` {i. i < length zs})"
    by (simp only: ri_test_list.simps ri_output_positions_par hd tl ri_prefix_single_nil)
  show ?case by (rule trans, rule lhs, rule sym, rule rhs)
qed

lemma ri_demand_provider_positions:
  "ri_output_positions (ri_demand_providers d u zs :: 'd::fs ri_proc) =
    ri_provider_address ` {i. i < length zs}"
proof (unfold ri_demand_providers_def, rule ri_test_list_output_positions)
  fix i assume "i \<in> set zs"
  show "ri_output_positions (RIPVOut (the (d i)) (u i) :: 'd ri_proc) = {[]}"
    by (rule ri_output_positions_out)
qed

fun ri_active_address :: "('p,'k) ri_act_frame list \<Rightarrow> ri_boundary_path" where
  "ri_active_address [] = []"
| "ri_active_address (RIAParL R # C) = RIBLeft # ri_active_address C"
| "ri_active_address (RIAParR R # C) = RIBRight # ri_active_address C"
| "ri_active_address (RIANew n K # C) = RIBBody # ri_active_address C"

lemma ri_active_address_member:
  assumes m: "i \<in> ri_output_positions P"
  shows "ri_active_address C @ i \<in> ri_output_positions (ri_act_plug C P)"
proof (induction C)
  case Nil
  show ?case by (simp add: m)
next
  case (Cons f C)
  show ?case
    by (cases f) (simp_all add: ri_output_positions_par ri_output_positions_new ri_path_prefix_def Cons.IH)
qed

definition ri_boundary_slot where
  "ri_boundary_slot i = RIBLeft # ri_provider_address i"
definition ri_vsync_slot where
  "ri_vsync_slot C i = ri_active_address C @ ri_boundary_slot i"

lemma ri_boundary_slot_inj:
  "inj_on ri_boundary_slot A"
proof (rule inj_onI)
  fix i j assume "i \<in> A" "j \<in> A" and eq: "ri_boundary_slot i = ri_boundary_slot j"
  have e: "ri_provider_address i = ri_provider_address j" using eq unfolding ri_boundary_slot_def by simp
  show "i = j" by (rule ri_provider_address_inj[OF e])
qed
lemma ri_vsync_slot_inj:
  "inj_on (ri_vsync_slot C) A"
proof (rule inj_onI)
  fix i j assume i: "i \<in> A" and j: "j \<in> A" and eq: "ri_vsync_slot C i = ri_vsync_slot C j"
  have e: "ri_boundary_slot i = ri_boundary_slot j" using eq unfolding ri_vsync_slot_def by simp
  show "i = j" by (rule inj_onD[OF ri_boundary_slot_inj e i j])
qed

lemma ri_external_slot_member:
  fixes P :: "'d::fs ri_proc"
  assumes i: "i < length zs"
  shows "ri_boundary_slot i \<in> ri_output_positions (RIPPar (ri_demand_providers d u zs) P)"
proof -
  have mem: "i \<in> {i. i < length zs}" using i by simp
  have m: "ri_provider_address i \<in> ri_output_positions (ri_demand_providers d u zs :: 'd ri_proc)"
    unfolding ri_demand_provider_positions by (rule imageI, rule mem)
  have im: "[RIBLeft] @ ri_provider_address i \<in>
      ri_path_prefix [RIBLeft] (ri_output_positions (ri_demand_providers d u zs :: 'd ri_proc))"
    unfolding ri_path_prefix_def by (rule imageI, rule m)
  show ?thesis unfolding ri_output_positions_par ri_boundary_slot_def using im by simp
qed

lemma ri_vsync_slot_member:
  fixes P :: "'d::fs ri_proc"
  assumes i: "i < length rs"
  shows "ri_vsync_slot C i \<in> ri_output_positions
      (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)))"
proof -
  have mem: "i \<in> {i. i < length rs}" using i by simp
  have m: "ri_provider_address i \<in> ri_output_positions (ri_provider_list e v rs :: 'd ri_proc)"
    unfolding ri_provider_list_positions by (rule imageI, rule mem)
  have im: "[RIBLeft] @ ri_provider_address i \<in>
    ri_path_prefix [RIBLeft] (ri_output_positions (ri_provider_list e v rs :: 'd ri_proc))"
    unfolding ri_path_prefix_def by (rule imageI, rule m)
  have b: "ri_boundary_slot i \<in> ri_output_positions (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))"
    unfolding ri_boundary_slot_def ri_output_positions_par using im by simp
  show ?thesis unfolding ri_vsync_slot_def by (rule ri_active_address_member, rule b)
qed

text \<open>With the selected primitive slots fixed, covering gives an
  injection from displayed positions into those very slots. The premise
  does not permit replacing the actual route with a convenient one.\<close>
lemma ri_boundary_slot_transfer:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
    (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) c m"
    and cover: "\<And>i. i < length zs \<Longrightarrow>
      ri_route_at m (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}"
  shows "\<exists>f. inj_on f {i. i < length zs} \<and>
    (\<forall>i<length zs. f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> m)"
proof -
  let ?A = "ri_output_positions (RIPPar (ri_demand_providers delta nu zs) S :: 'd ri_proc)"
  let ?J = "{j. j < length rs}"
  let ?f = "\<lambda>i. inv_into ?J (ri_vsync_slot C) (ri_route_at m (ri_boundary_slot i))"
  note bij = ri_sc_route_bij[OF route]
  have pair: "\<And>i. i < length zs \<Longrightarrow> (ri_boundary_slot i, ri_vsync_slot C (?f i)) \<in> m"
  proof -
    fix i assume i: "i < length zs"
    have src: "ri_boundary_slot i \<in> ?A" by (rule ri_external_slot_member, rule i)
    have raw: "(ri_boundary_slot i, ri_route_at m (ri_boundary_slot i)) \<in> m"
      by (rule ri_route_at_pair, rule bij, rule src)
    have cv: "ri_route_at m (ri_boundary_slot i) \<in> ri_vsync_slot C ` ?J" by (rule cover, rule i)
    have eq: "ri_vsync_slot C (?f i) = ri_route_at m (ri_boundary_slot i)" by (rule f_inv_into_f, rule cv)
    show "(ri_boundary_slot i, ri_vsync_slot C (?f i)) \<in> m" unfolding eq by (rule raw)
  qed
  have im: "\<And>i. i < length zs \<Longrightarrow> ?f i < length rs"
  proof -
    fix i assume i: "i < length zs"
    have cv: "ri_route_at m (ri_boundary_slot i) \<in> ri_vsync_slot C ` ?J" by (rule cover, rule i)
    have "?f i \<in> ?J" by (rule inv_into_into, rule cv)
    then show "?f i < length rs" by simp
  qed
  have inj: "inj_on ?f {i. i < length zs}"
  proof (rule inj_onI)
    fix i j assume i0: "i \<in> {i. i < length zs}" and j0: "j \<in> {i. i < length zs}"
      and eq: "?f i = ?f j"
    have i: "i < length zs" using i0 by simp
    have j: "j < length zs" using j0 by simp
    have l: "ri_boundary_slot i \<in> ?A" by (rule ri_external_slot_member, rule i)
    have r: "ri_boundary_slot j \<in> ?A" by (rule ri_external_slot_member, rule j)
    have lp: "(ri_vsync_slot C (?f i), ri_boundary_slot i) \<in> converse m" by (rule converseI, rule pair, rule i)
    have rp: "(ri_vsync_slot C (?f i), ri_boundary_slot j) \<in> converse m" unfolding eq by (rule converseI, rule pair, rule j)
    have slots: "ri_boundary_slot i = ri_boundary_slot j"
      by (rule ri_route_functional_at[OF ri_route_bij_parts(4)[OF bij] lp rp])
    show "i = j" by (rule inj_onD[OF ri_boundary_slot_inj slots i0 j0])
  qed
  show ?thesis
  proof (rule exI[where x="?f"], rule conjI, rule inj, intro allI impI)
    fix i assume i: "i < length zs"
    show "?f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (?f i)) \<in> m"
      by (rule conjI, rule im, rule i, rule pair, rule i)
  qed
qed

end
