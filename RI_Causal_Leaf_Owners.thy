theory RI_Causal_Leaf_Owners
  imports RI_Causal_Localized_Demand
begin

text \<open>Every free name of an active leaf is tracked, including names in its
 continuation, guard, payload (name output), or replicated body. This is
 stronger than the communication-role relation: it is needed for separation
 of two colours at a restriction.\<close>

lemma ri_leaf_root_perm:
  assumes root: "[] \<in> ri_all_positions P"
  shows "[] \<in> ri_all_positions (p \<bullet> P)"
proof -
  from root obtain t where h: "ri_prefix_position t P []"
    unfolding ri_all_positions_member ri_prefix_positions_def by blast
  have "ri_prefix_position t (p \<bullet> P) []" by (rule ri_prefix_position_perm, fact h)
  thus ?thesis unfolding ri_all_positions_member ri_prefix_positions_def by blast
qed

lemma ri_leaf_name_perm:
  assumes mem: "a \<in> ri_proc_names P"
  shows "p \<bullet> a \<in> ri_proc_names (p \<bullet> P)"
proof (rule ccontr)
  assume no: "p \<bullet> a \<notin> ri_proc_names (p \<bullet> P)"
  have inverse_fresh: "(-p) \<bullet> (p \<bullet> a) \<notin> ri_proc_names ((-p) \<bullet> (p \<bullet> P))"
    by (rule ri_sc_name_fresh_perm, fact no)
  have absent: "a \<notin> ri_proc_names P"
    by (rule inverse_fresh[unfolded permute_minus_cancel])
  show False by (rule notE[OF absent mem])
qed

inductive ri_leaf_public :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> ri_name \<Rightarrow> bool" where
  RPRoot: "[] \<in> ri_all_positions P \<Longrightarrow> a \<in> ri_proc_names P \<Longrightarrow> ri_leaf_public P [] a"
| RPLeft: "ri_leaf_public P i a \<Longrightarrow> ri_leaf_public (RIPPar P Q) (RIBLeft # i) a"
| RPRight: "ri_leaf_public Q i a \<Longrightarrow> ri_leaf_public (RIPPar P Q) (RIBRight # i) a"
| RPNew: "ri_leaf_public P i a \<Longrightarrow> a \<noteq> n \<Longrightarrow> ri_leaf_public (RIPNew n K P) (RIBBody # i) a"

lemma ri_leaf_public_names:
  assumes h: "ri_leaf_public P i a"
  shows "a \<in> ri_proc_names P"
  using h
proof (induction rule: ri_leaf_public.induct)
  case RPRoot
  show ?case by (fact RPRoot.hyps(2))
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

lemma ri_leaf_public_absent:
  assumes h: "a \<notin> ri_proc_names P"
  shows "\<not> ri_leaf_public P i a"
proof
  assume q: "ri_leaf_public P i a"
  have mem: "a \<in> ri_proc_names P" by (rule ri_leaf_public_names, fact q)
  from h mem show False by (rule notE)
qed

lemma ri_leaf_public_perm:
  assumes h: "ri_leaf_public P i a"
  shows "ri_leaf_public (p \<bullet> P) i (p \<bullet> a)"
  using h
proof (induction rule: ri_leaf_public.induct)
  case (RPRoot P a)
  have pos: "[] \<in> ri_all_positions (p \<bullet> P)"
    by (rule ri_leaf_root_perm, fact RPRoot.hyps(1))
  have mem: "p \<bullet> a \<in> ri_proc_names (p \<bullet> P)"
    by (rule ri_leaf_name_perm, fact RPRoot.hyps(2))
  show ?case by (rule ri_leaf_public.RPRoot, fact pos, fact mem)
next
  case RPLeft
  show ?case unfolding ri_proc.perm_simps by (rule ri_leaf_public.RPLeft, fact RPLeft.IH)
next
  case RPRight
  show ?case unfolding ri_proc.perm_simps by (rule ri_leaf_public.RPRight, fact RPRight.IH)
next
  case (RPNew P i a n K)
  have ne: "p \<bullet> a \<noteq> p \<bullet> n" using RPNew.hyps(2) by (simp add: ri_boundary_perm_eq)
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_leaf_public.RPNew, fact RPNew.IH, fact ne)
qed

lemma ri_leaf_public_perm_iff:
  "ri_leaf_public (p \<bullet> P) i (p \<bullet> a) \<longleftrightarrow> ri_leaf_public P i a"
proof (rule iffI)
  assume h: "ri_leaf_public (p \<bullet> P) i (p \<bullet> a)"
  have inverse_public: "ri_leaf_public ((-p) \<bullet> (p \<bullet> P)) i ((-p) \<bullet> (p \<bullet> a))"
    by (rule ri_leaf_public_perm[where p="-p"], rule h)
  show "ri_leaf_public P i a"
    by (rule inverse_public[unfolded permute_minus_cancel])
next
  assume h: "ri_leaf_public P i a"
  show "ri_leaf_public (p \<bullet> P) i (p \<bullet> a)"
    by (rule ri_leaf_public_perm[where p=p], rule h)
qed

lemma ri_leaf_public_new_raw:
  assumes h: "ri_leaf_public S i a"
  shows "(\<exists>n K P. S = RIPNew n K P) \<longrightarrow>
    (\<exists>b L Q j. S = RIPNew b L Q \<and> i = RIBBody # j \<and> ri_leaf_public Q j a \<and> a \<noteq> b)"
  using h
proof (induction rule: ri_leaf_public.induct)
  case RPRoot
  show ?case using RPRoot.hyps(1) by (auto simp: ri_all_positions_new ri_path_prefix_def)
next
  case RPLeft show ?case by (simp add: ri_proc.eq_iff)
next
  case RPRight show ?case by (simp add: ri_proc.eq_iff)
next
  case (RPNew P i a n K)
  have chosen: "RIPNew n K P = RIPNew n K P \<and>
      RIBBody # i = RIBBody # i \<and>
      ri_leaf_public P i a \<and> a \<noteq> n"
    by (rule conjI, rule refl, rule conjI, rule refl,
        rule conjI, fact RPNew.hyps(1), fact RPNew.hyps(2))
  show ?case
    using chosen by blast
qed

lemma ri_leaf_public_new:
  "ri_leaf_public (RIPNew n K P) (RIBBody # i) a \<longleftrightarrow> ri_leaf_public P i a \<and> a \<noteq> n"
proof
  assume h: "ri_leaf_public (RIPNew n K P) (RIBBody # i) a"
  have free_mem: "a \<in> ri_proc_names (RIPNew n K P)" by (rule ri_leaf_public_names, fact h)
  have an: "a \<noteq> n" using free_mem unfolding ri_names_new by simp
  have shape: "\<exists>b L Q. RIPNew n K P = RIPNew b L Q" by (rule exI[where x=n], rule exI[where x=K], rule exI[where x=P], rule refl)
  have raw: "\<exists>b L Q j. RIPNew n K P = RIPNew b L Q \<and> RIBBody # i = RIBBody # j \<and> ri_leaf_public Q j a \<and> a \<noteq> b"
    by (rule mp, rule ri_leaf_public_new_raw, fact h, fact shape)
  from raw obtain b L Q j where eq: "RIPNew n K P = RIPNew b L Q" and ij: "RIBBody # i = RIBBody # j"
    and q: "ri_leaf_public Q j a" and ab: "a \<noteq> b" by (elim exE conjE)
  have ji: "j = i" using ij by simp
  have qq: "ri_leaf_public Q i a" by (fact q[unfolded ji])
  have pp: "ri_leaf_public P i a"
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
    have moved: "ri_leaf_public (?p \<bullet> Q) i (?p \<bullet> a)" by (rule ri_leaf_public_perm, fact qq)
    show ?thesis by (fact moved[unfolded body name])
  qed
  show "ri_leaf_public P i a \<and> a \<noteq> n" by (rule conjI, fact pp, fact an)
next
  assume h: "ri_leaf_public P i a \<and> a \<noteq> n"
  show "ri_leaf_public (RIPNew n K P) (RIBBody # i) a"
    by (rule ri_leaf_public.RPNew, fact h[THEN conjunct1], fact h[THEN conjunct2])
qed

lemma ri_leaf_public_left [simp]:
  "ri_leaf_public (RIPPar P Q) (RIBLeft # i) a \<longleftrightarrow> ri_leaf_public P i a"
  by (auto elim: ri_leaf_public.cases intro: ri_leaf_public.RPLeft simp: ri_proc.eq_iff ri_all_positions_par ri_path_prefix_def)
lemma ri_leaf_public_right [simp]:
  "ri_leaf_public (RIPPar P Q) (RIBRight # i) a \<longleftrightarrow> ri_leaf_public Q i a"
  by (auto elim: ri_leaf_public.cases intro: ri_leaf_public.RPRight simp: ri_proc.eq_iff ri_all_positions_par ri_path_prefix_def)
lemma ri_leaf_public_root:
  assumes root: "[] \<in> ri_all_positions P"
  shows "ri_leaf_public P i a \<longleftrightarrow> i = [] \<and> a \<in> ri_proc_names P"
proof
  assume h: "ri_leaf_public P i a"
  from h root show "i = [] \<and> a \<in> ri_proc_names P"
    by (cases rule: ri_leaf_public.cases) (auto simp: ri_all_positions_par ri_all_positions_new ri_path_prefix_def)
next
  assume h: "i = [] \<and> a \<in> ri_proc_names P"
  show "ri_leaf_public P i a" unfolding h[THEN conjunct1]
    by (rule ri_leaf_public.RPRoot, fact root, fact h[THEN conjunct2])
qed

text \<open>Two active leaves share an owner when at least one free name of each leaf is bound by the same active restriction.\<close>
inductive ri_leaf_shared :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> ri_boundary_path \<Rightarrow> bool" where
  RSHere: "ri_leaf_public P i n \<Longrightarrow> ri_leaf_public P j n \<Longrightarrow>
    ri_leaf_shared (RIPNew n K P) (RIBBody # i) (RIBBody # j)"
| RSLeft: "ri_leaf_shared P i j \<Longrightarrow> ri_leaf_shared (RIPPar P Q) (RIBLeft # i) (RIBLeft # j)"
| RSRight: "ri_leaf_shared Q i j \<Longrightarrow> ri_leaf_shared (RIPPar P Q) (RIBRight # i) (RIBRight # j)"
| RSNew: "ri_leaf_shared P i j \<Longrightarrow> ri_leaf_shared (RIPNew n K P) (RIBBody # i) (RIBBody # j)"

lemma ri_leaf_shared_perm:
  assumes h: "ri_leaf_shared P i j"
  shows "ri_leaf_shared (p \<bullet> P) i j"
  using h
proof (induction rule: ri_leaf_shared.induct)
  case RSHere
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_leaf_shared.RSHere, rule ri_leaf_public_perm, fact RSHere.hyps(1), rule ri_leaf_public_perm, fact RSHere.hyps(2))
next
  case RSLeft
  show ?case unfolding ri_proc.perm_simps by (rule ri_leaf_shared.RSLeft, fact RSLeft.IH)
next
  case RSRight
  show ?case unfolding ri_proc.perm_simps by (rule ri_leaf_shared.RSRight, fact RSRight.IH)
next
  case RSNew
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_leaf_shared.RSNew, fact RSNew.IH)
qed

lemma ri_leaf_shared_new_raw:
  assumes h: "ri_leaf_shared S i j"
  shows "(\<exists>n K P. S = RIPNew n K P) \<longrightarrow>
    (\<exists>b L Q u v. S = RIPNew b L Q \<and> i = RIBBody # u \<and> j = RIBBody # v \<and>
      (ri_leaf_shared Q u v \<or> (ri_leaf_public Q u b \<and> ri_leaf_public Q v b)))"
  using h
proof (induction rule: ri_leaf_shared.induct)
  case (RSHere P i n j K)
  have owner_choice: "ri_leaf_shared P i j \<or>
      (ri_leaf_public P i n \<and> ri_leaf_public P j n)"
  proof (rule disjI2, rule conjI)
    show "ri_leaf_public P i n" by (rule RSHere.hyps(1))
    show "ri_leaf_public P j n" by (rule RSHere.hyps(2))
  qed
  have chosen: "RIPNew n K P = RIPNew n K P \<and>
      RIBBody # i = RIBBody # i \<and> RIBBody # j = RIBBody # j \<and>
      (ri_leaf_shared P i j \<or>
       (ri_leaf_public P i n \<and> ri_leaf_public P j n))"
    by (rule conjI, rule refl, rule conjI, rule refl,
        rule conjI, rule refl, rule owner_choice)
  show ?case
    using chosen by blast
next
  case RSLeft show ?case by (simp add: ri_proc.eq_iff)
next
  case RSRight show ?case by (simp add: ri_proc.eq_iff)
next
  case (RSNew P i j n K)
  have owner_choice: "ri_leaf_shared P i j \<or>
      (ri_leaf_public P i n \<and> ri_leaf_public P j n)"
    by (rule disjI1, rule RSNew.hyps(1))
  have chosen: "RIPNew n K P = RIPNew n K P \<and>
      RIBBody # i = RIBBody # i \<and> RIBBody # j = RIBBody # j \<and>
      (ri_leaf_shared P i j \<or>
       (ri_leaf_public P i n \<and> ri_leaf_public P j n))"
    by (rule conjI, rule refl, rule conjI, rule refl,
        rule conjI, rule refl, rule owner_choice)
  show ?case
    using chosen by blast
qed

lemma ri_leaf_shared_new:
  "ri_leaf_shared (RIPNew n K P) (RIBBody # i) (RIBBody # j) \<longleftrightarrow>
    ri_leaf_shared P i j \<or> (ri_leaf_public P i n \<and> ri_leaf_public P j n)"
proof
  assume h: "ri_leaf_shared (RIPNew n K P) (RIBBody # i) (RIBBody # j)"
  have shape: "\<exists>b L Q. RIPNew n K P = RIPNew b L Q"
    by (rule exI[where x=n], rule exI[where x=K], rule exI[where x=P], rule refl)
  have raw: "\<exists>b L Q u v. RIPNew n K P = RIPNew b L Q \<and> RIBBody # i = RIBBody # u \<and> RIBBody # j = RIBBody # v \<and>
    (ri_leaf_shared Q u v \<or> (ri_leaf_public Q u b \<and> ri_leaf_public Q v b))"
    by (rule mp, rule ri_leaf_shared_new_raw, fact h, fact shape)
  from raw obtain b L Q u v where eq: "RIPNew n K P = RIPNew b L Q"
    and iu: "RIBBody # i = RIBBody # u" and jv: "RIBBody # j = RIBBody # v"
    and alt: "ri_leaf_shared Q u v \<or> (ri_leaf_public Q u b \<and> ri_leaf_public Q v b)"
    by (elim exE conjE)
  have ui: "u = i" using iu by simp
  have vj: "v = j" using jv by simp
  note at = alt[unfolded ui vj]
  show "ri_leaf_shared P i j \<or> (ri_leaf_public P i n \<and> ri_leaf_public P j n)"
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
      assume q: "ri_leaf_shared Q i j"
      have moved: "ri_leaf_shared (?p \<bullet> Q) i j" by (rule ri_leaf_shared_perm, fact q)
      show ?thesis by (rule disjI1, fact moved[unfolded body])
    next
      assume q: "ri_leaf_public Q i b \<and> ri_leaf_public Q j b"
      have l: "ri_leaf_public (?p \<bullet> Q) i (?p \<bullet> b)" by (rule ri_leaf_public_perm, fact q[THEN conjunct1])
      have rr: "ri_leaf_public (?p \<bullet> Q) j (?p \<bullet> b)" by (rule ri_leaf_public_perm, fact q[THEN conjunct2])
      show ?thesis by (rule disjI2, rule conjI, fact l[unfolded body name], fact rr[unfolded body name])
    qed
  qed
next
  assume h: "ri_leaf_shared P i j \<or> (ri_leaf_public P i n \<and> ri_leaf_public P j n)"
  from h show "ri_leaf_shared (RIPNew n K P) (RIBBody # i) (RIBBody # j)"
  proof (rule disjE)
    assume q: "ri_leaf_shared P i j"
    show ?thesis by (rule ri_leaf_shared.RSNew, fact q)
  next
    assume q: "ri_leaf_public P i n \<and> ri_leaf_public P j n"
    show ?thesis by (rule ri_leaf_shared.RSHere, fact q[THEN conjunct1], fact q[THEN conjunct2])
  qed
qed

lemma ri_leaf_shared_left [simp]:
  "ri_leaf_shared (RIPPar P Q) (RIBLeft # i) (RIBLeft # j) \<longleftrightarrow> ri_leaf_shared P i j"
  by (auto elim: ri_leaf_shared.cases intro: ri_leaf_shared.RSLeft simp: ri_proc.eq_iff)
lemma ri_leaf_shared_right [simp]:
  "ri_leaf_shared (RIPPar P Q) (RIBRight # i) (RIBRight # j) \<longleftrightarrow> ri_leaf_shared Q i j"
  by (auto elim: ri_leaf_shared.cases intro: ri_leaf_shared.RSRight simp: ri_proc.eq_iff)
lemma ri_leaf_shared_lr [simp]:
  "\<not> ri_leaf_shared (RIPPar P Q) (RIBLeft # i) (RIBRight # j)"
  by (auto elim: ri_leaf_shared.cases simp: ri_proc.eq_iff)
lemma ri_leaf_shared_rl [simp]:
  "\<not> ri_leaf_shared (RIPPar P Q) (RIBRight # i) (RIBLeft # j)"
  by (auto elim: ri_leaf_shared.cases simp: ri_proc.eq_iff)
lemma ri_leaf_shared_root:
  assumes root: "[] \<in> ri_all_positions P"
  shows "\<not> ri_leaf_shared P i j"
proof
  assume h: "ri_leaf_shared P i j"
  from h root show False
    by (cases rule: ri_leaf_shared.cases) (auto simp: ri_all_positions_par ri_all_positions_new ri_path_prefix_def)
qed

end
