theory RI_Boundary_Public_Lookup
  imports RI_Boundary_Provider_Positions
begin

text \<open>A public occurrence is an active value-output whose subject is
  not bound on the path to the occurrence. Unlike a mere membership in
  the free-name set of the whole process, this excludes an occurrence
  bound by an intervening restriction even if another occurrence has
  the same displayed name. The lookup records the actual expression.\<close>

inductive ri_public_output_at :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> ri_name \<Rightarrow> ri_value_expression \<Rightarrow> bool" where
  POOut: "ri_public_output_at (RIPVOut a v) [] a v"
| POLeft: "ri_public_output_at P i a v \<Longrightarrow> ri_public_output_at (RIPPar P Q) (RIBLeft # i) a v"
| PORight: "ri_public_output_at Q i a v \<Longrightarrow> ri_public_output_at (RIPPar P Q) (RIBRight # i) a v"
| PONew: "ri_public_output_at P i a v \<Longrightarrow> a \<noteq> n \<Longrightarrow>
    ri_public_output_at (RIPNew n K P) (RIBBody # i) a v"

lemma ri_public_output_position:
  assumes h: "ri_public_output_at P i a v"
  shows "i \<in> ri_output_positions P"
proof -
  have "ri_output_position P i" using h
    by (induction rule: ri_public_output_at.induct) (auto intro: ri_output_position.intros)
  then show ?thesis unfolding ri_output_positions_def by simp
qed

lemma ri_public_output_names:
  assumes h: "ri_public_output_at P i a v"
  shows "a \<in> ri_proc_names P"
  using h by (induction rule: ri_public_output_at.induct) (simp_all add: ri_names_vout ri_names_par ri_names_new)

lemma ri_public_output_perm:
  assumes h: "ri_public_output_at P i a v"
  shows "ri_public_output_at (p \<bullet> P) i (p \<bullet> a) (p \<bullet> v)"
  using h
proof (induction rule: ri_public_output_at.induct)
  case POOut
  show ?case unfolding ri_proc.perm_simps by (rule ri_public_output_at.POOut)
next
  case POLeft
  show ?case unfolding ri_proc.perm_simps by (rule ri_public_output_at.POLeft, rule POLeft.IH)
next
  case PORight
  show ?case unfolding ri_proc.perm_simps by (rule ri_public_output_at.PORight, rule PORight.IH)
next
  case (PONew P i a v n K)
  have ne: "p \<bullet> a \<noteq> p \<bullet> n" using PONew.hyps(2) by (simp add: ri_boundary_perm_eq)
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_public_output_at.PONew, rule PONew.IH, rule ne)
qed

lemma ri_public_output_out_iff [simp]:
  "ri_public_output_at (RIPVOut b w :: 'd::fs ri_proc) i a v \<longleftrightarrow> i = [] \<and> a = b \<and> v = w"
proof
  assume h: "ri_public_output_at (RIPVOut b w :: 'd ri_proc) i a v"
  from h show "i = [] \<and> a = b \<and> v = w"
    by (cases rule: ri_public_output_at.cases) (auto simp: ri_proc.eq_iff)
next
  assume h: "i = [] \<and> a = b \<and> v = w"
  then show "ri_public_output_at (RIPVOut b w :: 'd ri_proc) i a v"
    by (elim conjE) (simp add: ri_public_output_at.POOut)
qed

lemma ri_public_output_par_left [simp]:
  "ri_public_output_at (RIPPar P Q) (RIBLeft # i) a v \<longleftrightarrow> ri_public_output_at P i a v"
proof
  assume h: "ri_public_output_at (RIPPar P Q) (RIBLeft # i) a v"
  from h show "ri_public_output_at P i a v"
    by (cases rule: ri_public_output_at.cases) (auto simp: ri_proc.eq_iff)
next
  assume h: "ri_public_output_at P i a v"
  show "ri_public_output_at (RIPPar P Q) (RIBLeft # i) a v" by (rule ri_public_output_at.POLeft, rule h)
qed

lemma ri_public_output_par_right [simp]:
  "ri_public_output_at (RIPPar P Q) (RIBRight # i) a v \<longleftrightarrow> ri_public_output_at Q i a v"
proof
  assume h: "ri_public_output_at (RIPPar P Q) (RIBRight # i) a v"
  from h show "ri_public_output_at Q i a v"
    by (cases rule: ri_public_output_at.cases) (auto simp: ri_proc.eq_iff)
next
  assume h: "ri_public_output_at Q i a v"
  show "ri_public_output_at (RIPPar P Q) (RIBRight # i) a v" by (rule ri_public_output_at.PORight, rule h)
qed

lemma ri_public_name_swap_fixed:
  fixes a b c :: ri_name
  assumes ca: "c \<noteq> a" and cb: "c \<noteq> b"
  shows "(atom a \<rightleftharpoons> atom b) \<bullet> c = c"
proof -
  have fa: "atom a \<sharp> c" using ca by (simp add: fresh_def supp_at_base)
  have fb: "atom b \<sharp> c" using cb by (simp add: fresh_def supp_at_base)
  show ?thesis by (rule swap_fresh_fresh[OF fa fb])
qed

lemma ri_public_value_name_swap_fixed:
  fixes a b :: ri_name and v :: ri_value_expression
  shows "(atom a \<rightleftharpoons> atom b) \<bullet> v = v"
proof -
  have fa: "atom a \<sharp> v" unfolding ri_value_fresh by auto
  have fb: "atom b \<sharp> v" unfolding ri_value_fresh by auto
  show ?thesis by (rule swap_fresh_fresh[OF fa fb])
qed

lemma ri_public_output_new_raw:
  assumes h: "ri_public_output_at S i a v"
  shows "(\<exists>n K P. S = RIPNew n K P) \<longrightarrow>
    (\<exists>b L Q j. S = RIPNew b L Q \<and> i = RIBBody # j \<and>
      ri_public_output_at Q j a v \<and> a \<noteq> b)"
  using h
proof (induction rule: ri_public_output_at.induct)
  case POOut
  show ?case by (simp add: ri_proc.eq_iff)
next
  case POLeft
  show ?case by (simp add: ri_proc.eq_iff)
next
  case PORight
  show ?case by (simp add: ri_proc.eq_iff)
next
  case (PONew P i a v n K)
  show ?case by (rule impI, rule exI[where x=n], rule exI[where x=K], rule exI[where x=P],
    rule exI[where x=i], rule conjI, rule refl, rule conjI, rule refl,
    rule conjI, rule PONew.hyps(1), rule PONew.hyps(2))
qed

lemma ri_public_output_new_iff [simp]:
  "ri_public_output_at (RIPNew n K P) (RIBBody # i) a v \<longleftrightarrow>
    ri_public_output_at P i a v \<and> a \<noteq> n"
proof
  assume h: "ri_public_output_at (RIPNew n K P) (RIBBody # i) a v"
  have free_mem: "a \<in> ri_proc_names (RIPNew n K P)" by (rule ri_public_output_names[OF h])
  have an: "a \<noteq> n" using free_mem unfolding ri_names_new by simp
  have shape: "\<exists>b L Q. RIPNew n K P = RIPNew b L Q"
    by (rule exI[where x=n], rule exI[where x=K], rule exI[where x=P], rule refl)
  have raw: "\<exists>b L Q j. RIPNew n K P = RIPNew b L Q \<and> RIBBody # i = RIBBody # j \<and>
    ri_public_output_at Q j a v \<and> a \<noteq> b"
    by (rule mp, rule ri_public_output_new_raw[OF h], rule shape)
  from raw obtain b L Q j where eq: "RIPNew n K P = RIPNew b L Q"
    and ij: "RIBBody # i = RIBBody # j" and q: "ri_public_output_at Q j a v" and ab: "a \<noteq> b"
    by (elim exE conjE)
  have ji: "j = i" using ij by simp
  have qq: "ri_public_output_at Q i a v" by (fact q[unfolded ji])
  have pp: "ri_public_output_at P i a v"
  proof (cases "n = b")
    case True
    have body: "P = Q" using eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    show ?thesis unfolding body by (rule qq)
  next
    case False
    have fr: "atom n \<sharp> RIPNew n K P" by (simp add: fresh_def ri_proc_supp_new)
    have fr': "atom n \<sharp> RIPNew b L Q" by (fact fr[unfolded eq])
    have fq: "atom n \<sharp> Q" using fr' False by (auto simp: fresh_def ri_proc_supp_new)
    let ?p = "(atom b \<rightleftharpoons> atom n)"
    have alpha: "RIPNew b L Q = RIPNew n L (?p \<bullet> Q)" by (rule ri_proc_new_alpha[OF fq])
    have same: "RIPNew n K P = RIPNew n L (?p \<bullet> Q)" by (rule trans[OF eq alpha])
    have body: "?p \<bullet> Q = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
    have name: "?p \<bullet> a = a" by (rule ri_public_name_swap_fixed[OF ab an])
    have val_eq: "?p \<bullet> v = v" by (rule ri_public_value_name_swap_fixed)
    have moved: "ri_public_output_at (?p \<bullet> Q) i (?p \<bullet> a) (?p \<bullet> v)"
      by (rule ri_public_output_perm[OF qq])
    show ?thesis by (fact moved[unfolded body name val_eq])
  qed
  show "ri_public_output_at P i a v \<and> a \<noteq> n" by (rule conjI[OF pp an])
next
  assume h: "ri_public_output_at P i a v \<and> a \<noteq> n"
  show "ri_public_output_at (RIPNew n K P) (RIBBody # i) a v"
    by (rule ri_public_output_at.PONew, rule conjunct1[OF h], rule conjunct2[OF h])
qed

lemma ri_public_output_unique:
  assumes h: "ri_public_output_at P i a v" and q: "ri_public_output_at P i b w"
  shows "a = b \<and> v = w"
  using h q
proof (induction arbitrary: b w rule: ri_public_output_at.induct)
  case POOut
  show ?case using POOut.prems by simp
next
  case (POLeft P i a v Q)
  have q: "ri_public_output_at P i b w" using POLeft.prems by simp
  show ?case by (rule POLeft.IH[OF q])
next
  case (PORight Q i a v P)
  have q: "ri_public_output_at Q i b w" using PORight.prems by simp
  show ?case by (rule PORight.IH[OF q])
next
  case (PONew P i a v n K)
  have q: "ri_public_output_at P i b w" using PONew.prems by simp
  show ?case by (rule PONew.IH[OF q])
qed


text \<open>Public occurrence is not the same as global free-name
  membership. The left occurrence is free, while the identical name in
  the right branch is bound at its own path.\<close>
lemma ri_public_lookup_scope_regression:
  fixes K :: "'d::fs ri_kind"
  shows "ri_public_output_at (RIPPar (RIPVOut n v) (RIPNew n K (RIPVOut n w))) [RIBLeft] n v \<and>
    \<not> ri_public_output_at (RIPPar (RIPVOut n v) (RIPNew n K (RIPVOut n w))) [RIBRight,RIBBody] n w"
  by simp

end
