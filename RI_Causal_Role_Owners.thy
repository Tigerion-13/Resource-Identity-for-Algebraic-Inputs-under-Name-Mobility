theory RI_Causal_Role_Owners
  imports RI_Causal_Selected_Owner RI_Resource_Equivariance
begin

text \<open>Communication uses are indexed by an active address and by a
  leaf role within the input expression. A value output has the single
  role []. The public-use relation crosses only restrictions that do not
  bind its subject. Private sharing is a relation between TWO uses, not
  an equality of displayed binder names. Both definitions are on the
  existing alpha quotient. No physical binder IDs are added.\<close>

inductive ri_role_public :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> ri_role \<Rightarrow> ri_name \<Rightarrow> bool" where
  RPOut: "ri_role_public (RIPVOut a v) [] [] a"
| RPIn: "r \<in> ri_roles e \<Longrightarrow> ri_role_public (RIPVIn e x P) [] r (ri_incidence e r)"
| RPLeft: "ri_role_public P i r a \<Longrightarrow> ri_role_public (RIPPar P Q) (RIBLeft # i) r a"
| RPRight: "ri_role_public Q i r a \<Longrightarrow> ri_role_public (RIPPar P Q) (RIBRight # i) r a"
| RPNew: "ri_role_public P i r a \<Longrightarrow> a \<noteq> n \<Longrightarrow> ri_role_public (RIPNew n K P) (RIBBody # i) r a"

lemma ri_role_public_names:
  assumes h: "ri_role_public P i r a"
  shows "a \<in> ri_proc_names P"
  using h
proof (induction rule: ri_role_public.induct)
  case RPOut
  show ?case by (simp only: ri_names_vout singletonI)
next
  case (RPIn r e x P)
  have mem: "ri_incidence e r \<in> ri_input_names e"
    unfolding ri_input_names_def by (rule imageI, fact RPIn.hyps)
  show ?case unfolding ri_names_vin ri_input_names_support by (rule UnI1, fact mem)
next
  case RPLeft
  show ?case unfolding ri_names_par by (rule UnI1, fact RPLeft.IH)
next
  case RPRight
  show ?case unfolding ri_names_par by (rule UnI2, fact RPRight.IH)
next
  case RPNew
  show ?case unfolding ri_names_new using RPNew.IH RPNew.hyps(2) by simp
qed

lemma ri_role_public_absent:
  assumes h: "a \<notin> ri_proc_names P"
  shows "\<not> ri_role_public P i r a"
proof
  assume q: "ri_role_public P i r a"
  have mem: "a \<in> ri_proc_names P" by (rule ri_role_public_names, fact q)
  from h mem show False by (rule notE)
qed

lemma ri_role_public_perm:
  assumes h: "ri_role_public P i r a"
  shows "ri_role_public (p \<bullet> P) i r (p \<bullet> a)"
  using h
proof (induction rule: ri_role_public.induct)
  case RPOut
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_role_public.RPOut)
next
  case (RPIn r e x P)
  have mem: "r \<in> ri_roles (p \<bullet> e)" unfolding ri_roles_perm_input by (fact RPIn.hyps)
  have eq: "ri_incidence (p \<bullet> e) r = p \<bullet> ri_incidence e r"
    by (rule ri_incidence_perm_input, fact RPIn.hyps)
  have moved: "ri_role_public (RIPVIn (p \<bullet> e) (p \<bullet> x) (p \<bullet> P)) [] r (ri_incidence (p \<bullet> e) r)"
    by (rule ri_role_public.RPIn, fact mem)
  show ?case unfolding ri_proc.perm_simps permute_pure by (fact moved[unfolded eq])
next
  case RPLeft
  show ?case unfolding ri_proc.perm_simps by (rule ri_role_public.RPLeft, fact RPLeft.IH)
next
  case RPRight
  show ?case unfolding ri_proc.perm_simps by (rule ri_role_public.RPRight, fact RPRight.IH)
next
  case (RPNew P i r a n K)
  have ne: "p \<bullet> a \<noteq> p \<bullet> n" using RPNew.hyps(2) by (simp add: ri_boundary_perm_eq)
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_role_public.RPNew, fact RPNew.IH, fact ne)
qed

lemma ri_role_public_perm_iff:
  "ri_role_public (p \<bullet> P) i r (p \<bullet> a) \<longleftrightarrow> ri_role_public P i r a"
proof (rule iffI)
  assume h: "ri_role_public (p \<bullet> P) i r (p \<bullet> a)"
  have inverse_public: "ri_role_public ((-p) \<bullet> (p \<bullet> P)) i r ((-p) \<bullet> (p \<bullet> a))"
    by (rule ri_role_public_perm[where p="-p"], rule h)
  show "ri_role_public P i r a"
    by (rule inverse_public[unfolded permute_minus_cancel])
next
  assume h: "ri_role_public P i r a"
  show "ri_role_public (p \<bullet> P) i r (p \<bullet> a)"
    by (rule ri_role_public_perm[where p=p], rule h)
qed

lemma ri_role_public_new_raw:
  assumes h: "ri_role_public S i r a"
  shows "(\<exists>n K P. S = RIPNew n K P) \<longrightarrow>
    (\<exists>b L Q j. S = RIPNew b L Q \<and> i = RIBBody # j \<and> ri_role_public Q j r a \<and> a \<noteq> b)"
  using h
proof (induction rule: ri_role_public.induct)
  case RPOut show ?case by (simp add: ri_proc.eq_iff)
next
  case RPIn show ?case by (simp add: ri_proc.eq_iff)
next
  case RPLeft show ?case by (simp add: ri_proc.eq_iff)
next
  case RPRight show ?case by (simp add: ri_proc.eq_iff)
next
  case (RPNew P i r a n K)
  have chosen: "RIPNew n K P = RIPNew n K P \<and>
      RIBBody # i = RIBBody # i \<and>
      ri_role_public P i r a \<and> a \<noteq> n"
    by (rule conjI, rule refl, rule conjI, rule refl,
        rule conjI, fact RPNew.hyps(1), fact RPNew.hyps(2))
  show ?case
    using chosen by blast
qed

lemma ri_role_public_new:
  "ri_role_public (RIPNew n K P) (RIBBody # i) r a \<longleftrightarrow> ri_role_public P i r a \<and> a \<noteq> n"
proof
  assume h: "ri_role_public (RIPNew n K P) (RIBBody # i) r a"
  have free_mem: "a \<in> ri_proc_names (RIPNew n K P)" by (rule ri_role_public_names, fact h)
  have an: "a \<noteq> n" using free_mem unfolding ri_names_new by simp
  have shape: "\<exists>b L Q. RIPNew n K P = RIPNew b L Q" by (rule exI[where x=n], rule exI[where x=K], rule exI[where x=P], rule refl)
  have raw: "\<exists>b L Q j. RIPNew n K P = RIPNew b L Q \<and> RIBBody # i = RIBBody # j \<and> ri_role_public Q j r a \<and> a \<noteq> b"
    by (rule mp, rule ri_role_public_new_raw, fact h, fact shape)
  from raw obtain b L Q j where eq: "RIPNew n K P = RIPNew b L Q" and ij: "RIBBody # i = RIBBody # j"
    and q: "ri_role_public Q j r a" and ab: "a \<noteq> b" by (elim exE conjE)
  have ji: "j = i" using ij by simp
  have qq: "ri_role_public Q i r a" by (fact q[unfolded ji])
  have pp: "ri_role_public P i r a"
  proof (cases "n = b")
    case True
    have body: "P = Q" using eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    show ?thesis unfolding body by (fact qq)
  next
    case False
    have fr: "atom n \<sharp> RIPNew n K P" by (simp add: fresh_def ri_proc_supp_new)
    have fr': "atom n \<sharp> RIPNew b L Q" by (fact fr[unfolded eq])
    have fq: "atom n \<sharp> Q" using fr' False by (auto simp: fresh_def ri_proc_supp_new)
    let ?p = "(atom b \<rightleftharpoons> atom n)"
    have alpha: "RIPNew b L Q = RIPNew n L (?p \<bullet> Q)" by (rule ri_proc_new_alpha, fact fq)
    have same: "RIPNew n K P = RIPNew n L (?p \<bullet> Q)" by (rule trans, fact eq, fact alpha)
    have body: "?p \<bullet> Q = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
    have name: "?p \<bullet> a = a" by (rule ri_public_name_swap_fixed, fact ab, fact an)
    have moved: "ri_role_public (?p \<bullet> Q) i r (?p \<bullet> a)" by (rule ri_role_public_perm, fact qq)
    show ?thesis by (fact moved[unfolded body name])
  qed
  show "ri_role_public P i r a \<and> a \<noteq> n" by (rule conjI, fact pp, fact an)
next
  assume h: "ri_role_public P i r a \<and> a \<noteq> n"
  show "ri_role_public (RIPNew n K P) (RIBBody # i) r a"
    by (rule ri_role_public.RPNew, fact h[THEN conjunct1], fact h[THEN conjunct2])
qed

lemma ri_role_public_left [simp]:
  "ri_role_public (RIPPar P Q) (RIBLeft # i) r a \<longleftrightarrow> ri_role_public P i r a"
  by (auto elim: ri_role_public.cases intro: ri_role_public.RPLeft simp: ri_proc.eq_iff)
lemma ri_role_public_right [simp]:
  "ri_role_public (RIPPar P Q) (RIBRight # i) r a \<longleftrightarrow> ri_role_public Q i r a"
  by (auto elim: ri_role_public.cases intro: ri_role_public.RPRight simp: ri_proc.eq_iff)
lemma ri_role_public_out [simp]:
  "ri_role_public (RIPVOut b v :: 'd::fs ri_proc) i r a \<longleftrightarrow> i = [] \<and> r = [] \<and> a = b"
  by (auto elim: ri_role_public.cases intro: ri_role_public.RPOut simp: ri_proc.eq_iff)
lemma ri_role_public_in [simp]:
  "ri_role_public (RIPVIn e x P) i r a \<longleftrightarrow> i = [] \<and> r \<in> ri_roles e \<and> a = ri_incidence e r"
  by (auto elim: ri_role_public.cases intro: ri_role_public.RPIn simp: ri_proc.eq_iff)

text \<open>Two roles have the same private owner iff they are free uses
  of one name in the body of a single active restriction, possibly
  enclosed in further active constructors. Neither role is identified
  with another role of the same name.\<close>
inductive ri_role_shared :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> ri_role \<Rightarrow> ri_boundary_path \<Rightarrow> ri_role \<Rightarrow> bool" where
  RSHere: "ri_role_public P i r n \<Longrightarrow> ri_role_public P j s n \<Longrightarrow>
    ri_role_shared (RIPNew n K P) (RIBBody # i) r (RIBBody # j) s"
| RSLeft: "ri_role_shared P i r j s \<Longrightarrow> ri_role_shared (RIPPar P Q) (RIBLeft # i) r (RIBLeft # j) s"
| RSRight: "ri_role_shared Q i r j s \<Longrightarrow> ri_role_shared (RIPPar P Q) (RIBRight # i) r (RIBRight # j) s"
| RSNew: "ri_role_shared P i r j s \<Longrightarrow> ri_role_shared (RIPNew n K P) (RIBBody # i) r (RIBBody # j) s"

lemma ri_role_shared_perm:
  assumes h: "ri_role_shared P i r j s"
  shows "ri_role_shared (p \<bullet> P) i r j s"
  using h
proof (induction rule: ri_role_shared.induct)
  case RSHere
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_role_shared.RSHere, rule ri_role_public_perm, fact RSHere.hyps(1), rule ri_role_public_perm, fact RSHere.hyps(2))
next
  case RSLeft
  show ?case unfolding ri_proc.perm_simps by (rule ri_role_shared.RSLeft, fact RSLeft.IH)
next
  case RSRight
  show ?case unfolding ri_proc.perm_simps by (rule ri_role_shared.RSRight, fact RSRight.IH)
next
  case RSNew
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_role_shared.RSNew, fact RSNew.IH)
qed

lemma ri_role_shared_new_raw:
  assumes h: "ri_role_shared S i r j s"
  shows "(\<exists>n K P. S = RIPNew n K P) \<longrightarrow>
    (\<exists>b L Q u v. S = RIPNew b L Q \<and> i = RIBBody # u \<and> j = RIBBody # v \<and>
      (ri_role_shared Q u r v s \<or> (ri_role_public Q u r b \<and> ri_role_public Q v s b)))"
  using h
proof (induction rule: ri_role_shared.induct)
  case (RSHere P i r n j s K)
  have owner_choice: "ri_role_shared P i r j s \<or>
      (ri_role_public P i r n \<and> ri_role_public P j s n)"
  proof (rule disjI2, rule conjI)
    show "ri_role_public P i r n" by (rule RSHere.hyps(1))
    show "ri_role_public P j s n" by (rule RSHere.hyps(2))
  qed
  have chosen: "RIPNew n K P = RIPNew n K P \<and>
      RIBBody # i = RIBBody # i \<and> RIBBody # j = RIBBody # j \<and>
      (ri_role_shared P i r j s \<or>
       (ri_role_public P i r n \<and> ri_role_public P j s n))"
    by (rule conjI, rule refl, rule conjI, rule refl,
        rule conjI, rule refl, rule owner_choice)
  show ?case
    using chosen by blast
next
  case RSLeft show ?case by (simp add: ri_proc.eq_iff)
next
  case RSRight show ?case by (simp add: ri_proc.eq_iff)
next
  case (RSNew P i r j s n K)
  have owner_choice: "ri_role_shared P i r j s \<or>
      (ri_role_public P i r n \<and> ri_role_public P j s n)"
    by (rule disjI1, rule RSNew.hyps(1))
  have chosen: "RIPNew n K P = RIPNew n K P \<and>
      RIBBody # i = RIBBody # i \<and> RIBBody # j = RIBBody # j \<and>
      (ri_role_shared P i r j s \<or>
       (ri_role_public P i r n \<and> ri_role_public P j s n))"
    by (rule conjI, rule refl, rule conjI, rule refl,
        rule conjI, rule refl, rule owner_choice)
  show ?case
    using chosen by blast
qed

lemma ri_role_shared_new:
  "ri_role_shared (RIPNew n K P) (RIBBody # i) r (RIBBody # j) s \<longleftrightarrow>
    ri_role_shared P i r j s \<or> (ri_role_public P i r n \<and> ri_role_public P j s n)"
proof
  assume h: "ri_role_shared (RIPNew n K P) (RIBBody # i) r (RIBBody # j) s"
  have shape: "\<exists>b L Q. RIPNew n K P = RIPNew b L Q"
    by (rule exI[where x=n], rule exI[where x=K], rule exI[where x=P], rule refl)
  have raw: "\<exists>b L Q u v. RIPNew n K P = RIPNew b L Q \<and> RIBBody # i = RIBBody # u \<and> RIBBody # j = RIBBody # v \<and>
    (ri_role_shared Q u r v s \<or> (ri_role_public Q u r b \<and> ri_role_public Q v s b))"
    by (rule mp, rule ri_role_shared_new_raw, fact h, fact shape)
  from raw obtain b L Q u v where eq: "RIPNew n K P = RIPNew b L Q"
    and iu: "RIBBody # i = RIBBody # u" and jv: "RIBBody # j = RIBBody # v"
    and alt: "ri_role_shared Q u r v s \<or> (ri_role_public Q u r b \<and> ri_role_public Q v s b)"
    by (elim exE conjE)
  have ui: "u = i" using iu by simp
  have vj: "v = j" using jv by simp
  note at = alt[unfolded ui vj]
  show "ri_role_shared P i r j s \<or> (ri_role_public P i r n \<and> ri_role_public P j s n)"
  proof (cases "n = b")
    case True
    have body: "P = Q" using eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    show ?thesis unfolding body True by (fact at)
  next
    case False
    have fr: "atom n \<sharp> RIPNew n K P" by (simp add: fresh_def ri_proc_supp_new)
    have fr': "atom n \<sharp> RIPNew b L Q" by (fact fr[unfolded eq])
    have fq: "atom n \<sharp> Q" using fr' False by (auto simp: fresh_def ri_proc_supp_new)
    let ?p = "(atom b \<rightleftharpoons> atom n)"
    have alpha: "RIPNew b L Q = RIPNew n L (?p \<bullet> Q)" by (rule ri_proc_new_alpha, fact fq)
    have same: "RIPNew n K P = RIPNew n L (?p \<bullet> Q)" by (rule trans, fact eq, fact alpha)
    have body: "?p \<bullet> Q = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
    have name: "?p \<bullet> b = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    from at show ?thesis
    proof (rule disjE)
      assume q: "ri_role_shared Q i r j s"
      have moved: "ri_role_shared (?p \<bullet> Q) i r j s" by (rule ri_role_shared_perm, fact q)
      show ?thesis by (rule disjI1, fact moved[unfolded body])
    next
      assume q: "ri_role_public Q i r b \<and> ri_role_public Q j s b"
      have l: "ri_role_public (?p \<bullet> Q) i r (?p \<bullet> b)" by (rule ri_role_public_perm, fact q[THEN conjunct1])
      have rr: "ri_role_public (?p \<bullet> Q) j s (?p \<bullet> b)" by (rule ri_role_public_perm, fact q[THEN conjunct2])
      show ?thesis by (rule disjI2, rule conjI, fact l[unfolded body name], fact rr[unfolded body name])
    qed
  qed
next
  assume h: "ri_role_shared P i r j s \<or> (ri_role_public P i r n \<and> ri_role_public P j s n)"
  from h show "ri_role_shared (RIPNew n K P) (RIBBody # i) r (RIBBody # j) s"
  proof (rule disjE)
    assume q: "ri_role_shared P i r j s"
    show ?thesis by (rule ri_role_shared.RSNew, fact q)
  next
    assume q: "ri_role_public P i r n \<and> ri_role_public P j s n"
    show ?thesis by (rule ri_role_shared.RSHere, fact q[THEN conjunct1], fact q[THEN conjunct2])
  qed
qed

lemma ri_role_shared_left [simp]:
  "ri_role_shared (RIPPar P Q) (RIBLeft # i) r (RIBLeft # j) s \<longleftrightarrow> ri_role_shared P i r j s"
  by (auto elim: ri_role_shared.cases intro: ri_role_shared.RSLeft simp: ri_proc.eq_iff)
lemma ri_role_shared_right [simp]:
  "ri_role_shared (RIPPar P Q) (RIBRight # i) r (RIBRight # j) s \<longleftrightarrow> ri_role_shared Q i r j s"
  by (auto elim: ri_role_shared.cases intro: ri_role_shared.RSRight simp: ri_proc.eq_iff)
lemma ri_role_shared_lr [simp]:
  "\<not> ri_role_shared (RIPPar P Q) (RIBLeft # i) r (RIBRight # j) s"
  by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
lemma ri_role_shared_rl [simp]:
  "\<not> ri_role_shared (RIPPar P Q) (RIBRight # i) r (RIBLeft # j) s"
  by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
lemma ri_role_shared_out [simp]:
  "\<not> ri_role_shared (RIPVOut a v :: 'd::fs ri_proc) i r j s"
  by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
lemma ri_role_shared_in [simp]:
  "\<not> ri_role_shared (RIPVIn e x P) i r j s"
  by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)


text \<open>Regression: a single restriction enclosing both uses really
  shares an owner, whereas two restrictions in distinct branches do
  not, even if their displayed names and kinds coincide.\<close>
lemma ri_role_shared_one_owner:
  fixes K :: "'d::fs ri_kind" and P :: "'d ri_proc"
  shows "ri_role_shared (RIPNew a K (RIPPar (RIPVOut a v) (RIPVIn (RILeaf a) x P)))
    [RIBBody,RIBLeft] [] [RIBBody,RIBRight] []"
  by (simp add: ri_role_shared_new)

lemma ri_role_shared_distinct_owners:
  fixes K :: "'d::fs ri_kind" and P :: "'d ri_proc"
  shows "\<not> ri_role_shared (RIPPar (RIPNew a K (RIPVOut a v)) (RIPNew a K (RIPVIn (RILeaf a) x P)))
    [RIBLeft,RIBBody] [] [RIBRight,RIBBody] []"
  by (rule ri_role_shared_lr)

end
