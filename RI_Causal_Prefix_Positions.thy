theory RI_Causal_Prefix_Positions
  imports RI_Causal_Public_Packet
begin

text \<open>Tag-indexed active addresses. An input, guard or replication is
  a leaf, not a traversable context. Spawn is a primitive, not an SC rule.
  The path is invariant under alpha conversion of restrictions.\<close>

datatype ri_prefix_tag = RITagVOut | RITagNOut | RITagVIn | RITagNIn | RITagNGuard | RITagVGuard | RITagRep

inductive ri_prefix_position :: "ri_prefix_tag \<Rightarrow> 'd::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> bool" where
  PPVOut: "ri_prefix_position RITagVOut (RIPVOut a v) []"
| PPNOut: "ri_prefix_position RITagNOut (RIPNOut a n) []"
| PPVIn: "ri_prefix_position RITagVIn (RIPVIn e x P) []"
| PPNIn: "ri_prefix_position RITagNIn (RIPNIn a n K P) []"
| PPNGuard: "ri_prefix_position RITagNGuard (RIPNGuard c P) []"
| PPVGuard: "ri_prefix_position RITagVGuard (RIPVGuard c P) []"
| PPRep: "ri_prefix_position RITagRep (RIPRep P) []"
| PPLeft: "ri_prefix_position t P i \<Longrightarrow> ri_prefix_position t (RIPPar P Q) (RIBLeft # i)"
| PPRight: "ri_prefix_position t Q i \<Longrightarrow> ri_prefix_position t (RIPPar P Q) (RIBRight # i)"
| PPNew: "ri_prefix_position t P i \<Longrightarrow> ri_prefix_position t (RIPNew a K P) (RIBBody # i)"

lemma ri_prefix_position_perm:
  assumes pos: "ri_prefix_position t P i"
  shows "ri_prefix_position t (p \<bullet> P) i"
  using pos
proof (induction rule: ri_prefix_position.induct)
  case PPVOut
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_prefix_position.PPVOut)
next
  case PPNOut
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_prefix_position.PPNOut)
next
  case PPVIn
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_prefix_position.PPVIn)
next
  case PPNIn
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_prefix_position.PPNIn)
next
  case PPNGuard
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_prefix_position.PPNGuard)
next
  case PPVGuard
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_prefix_position.PPVGuard)
next
  case PPRep
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_prefix_position.PPRep)
next
  case PPLeft
  show ?case unfolding ri_proc.perm_simps by (rule ri_prefix_position.PPLeft, rule PPLeft.IH)
next
  case PPRight
  show ?case unfolding ri_proc.perm_simps by (rule ri_prefix_position.PPRight, rule PPRight.IH)
next
  case PPNew
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_prefix_position.PPNew, rule PPNew.IH)
qed

lemma ri_prefix_position_new_raw:
  assumes pos: "ri_prefix_position t S i"
  shows "(\<exists>a K P. S = RIPNew a K P) \<longrightarrow>
    (\<exists>b L Q j. S = RIPNew b L Q \<and> i = RIBBody # j \<and> ri_prefix_position t Q j)"
  using pos
proof (induction rule: ri_prefix_position.induct)
  case PPVOut
  show ?case by (simp add: ri_proc.eq_iff)
next
  case PPNOut
  show ?case by (simp add: ri_proc.eq_iff)
next
  case PPVIn
  show ?case by (simp add: ri_proc.eq_iff)
next
  case PPNIn
  show ?case by (simp add: ri_proc.eq_iff)
next
  case PPNGuard
  show ?case by (simp add: ri_proc.eq_iff)
next
  case PPVGuard
  show ?case by (simp add: ri_proc.eq_iff)
next
  case PPRep
  show ?case by (simp add: ri_proc.eq_iff)
next
  case PPLeft
  show ?case by (simp add: ri_proc.eq_iff)
next
  case PPRight
  show ?case by (simp add: ri_proc.eq_iff)
next
  case (PPNew t P i a K)
  show ?case by (rule impI, rule exI[where x=a], rule exI[where x=K],
    rule exI[where x=P], rule exI[where x=i], rule conjI, rule refl,
    rule conjI, rule refl, rule PPNew.hyps)
qed

lemma ri_prefix_position_new_inv:
  assumes pos: "ri_prefix_position t (RIPNew a K P) i"
  shows "\<exists>j. i = RIBBody # j \<and> ri_prefix_position t P j"
proof -
  have shape: "\<exists>b L Q. RIPNew a K P = RIPNew b L Q"
    by (rule exI[where x=a], rule exI[where x=K], rule exI[where x=P], rule refl)
  have raw: "\<exists>b L Q j. RIPNew a K P = RIPNew b L Q \<and>
      i = RIBBody # j \<and> ri_prefix_position t Q j"
    by (rule mp, rule ri_prefix_position_new_raw, rule pos, rule shape)
  from raw obtain b L Q j where eq: "RIPNew a K P = RIPNew b L Q"
    and ij: "i = RIBBody # j" and q: "ri_prefix_position t Q j"
    by (elim exE conjE)
  have pp: "ri_prefix_position t P j"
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
    have moved: "ri_prefix_position t (?p \<bullet> Q) j" by (rule ri_prefix_position_perm, rule q)
    show ?thesis by (fact moved[unfolded body])
  qed
  show ?thesis by (rule exI[where x=j], rule conjI, rule ij, rule pp)
qed

definition ri_prefix_positions :: "ri_prefix_tag \<Rightarrow> 'd::fs ri_proc \<Rightarrow> ri_boundary_path set" where
  "ri_prefix_positions t P = {i. ri_prefix_position t P i}"

lemma ri_prefix_positions_zero [simp]: "ri_prefix_positions t (RIPZero :: 'd::fs ri_proc) = {}"
  unfolding ri_prefix_positions_def by (auto elim: ri_prefix_position.cases simp: ri_proc.eq_iff)

lemma ri_prefix_positions_vout [simp]:
  "ri_prefix_positions t (RIPVOut a v :: 'd::fs ri_proc) = (if t = RITagVOut then {[]} else {})"
  unfolding ri_prefix_positions_def
  by (auto elim: ri_prefix_position.cases intro: ri_prefix_position.PPVOut simp: ri_proc.eq_iff)

lemma ri_prefix_positions_nout [simp]:
  "ri_prefix_positions t (RIPNOut a n :: 'd::fs ri_proc) = (if t = RITagNOut then {[]} else {})"
  unfolding ri_prefix_positions_def
  by (auto elim: ri_prefix_position.cases intro: ri_prefix_position.PPNOut simp: ri_proc.eq_iff)

lemma ri_prefix_positions_vin [simp]:
  "ri_prefix_positions t (RIPVIn e x P :: 'd::fs ri_proc) = (if t = RITagVIn then {[]} else {})"
  unfolding ri_prefix_positions_def
  by (auto elim: ri_prefix_position.cases intro: ri_prefix_position.PPVIn simp: ri_proc.eq_iff)

lemma ri_prefix_positions_nin [simp]:
  "ri_prefix_positions t (RIPNIn a n K P :: 'd::fs ri_proc) = (if t = RITagNIn then {[]} else {})"
  unfolding ri_prefix_positions_def
  by (auto elim: ri_prefix_position.cases intro: ri_prefix_position.PPNIn simp: ri_proc.eq_iff)

lemma ri_prefix_positions_nguard [simp]:
  "ri_prefix_positions t (RIPNGuard c P :: 'd::fs ri_proc) = (if t = RITagNGuard then {[]} else {})"
  unfolding ri_prefix_positions_def
  by (auto elim: ri_prefix_position.cases intro: ri_prefix_position.PPNGuard simp: ri_proc.eq_iff)

lemma ri_prefix_positions_vguard [simp]:
  "ri_prefix_positions t (RIPVGuard c P :: 'd::fs ri_proc) = (if t = RITagVGuard then {[]} else {})"
  unfolding ri_prefix_positions_def
  by (auto elim: ri_prefix_position.cases intro: ri_prefix_position.PPVGuard simp: ri_proc.eq_iff)

lemma ri_prefix_positions_rep [simp]:
  "ri_prefix_positions t (RIPRep P :: 'd::fs ri_proc) = (if t = RITagRep then {[]} else {})"
  unfolding ri_prefix_positions_def
  by (auto elim: ri_prefix_position.cases intro: ri_prefix_position.PPRep simp: ri_proc.eq_iff)

lemma ri_prefix_positions_par:
  "ri_prefix_positions t (RIPPar P Q) =
   ri_path_prefix [RIBLeft] (ri_prefix_positions t P) \<union> ri_path_prefix [RIBRight] (ri_prefix_positions t Q)"
  unfolding ri_prefix_positions_def ri_path_prefix_def
  by (auto elim: ri_prefix_position.cases intro: ri_prefix_position.PPLeft ri_prefix_position.PPRight simp: ri_proc.eq_iff)

lemma ri_prefix_positions_new:
  "ri_prefix_positions t (RIPNew a K P) = ri_path_prefix [RIBBody] (ri_prefix_positions t P)"
proof (rule equalityI)
  show "ri_prefix_positions t (RIPNew a K P) \<subseteq> ri_path_prefix [RIBBody] (ri_prefix_positions t P)"
  proof (rule subsetI)
    fix i assume mem: "i \<in> ri_prefix_positions t (RIPNew a K P)"
    have pos: "ri_prefix_position t (RIPNew a K P) i" using mem unfolding ri_prefix_positions_def by simp
    obtain j where ij: "i = RIBBody # j" and p: "ri_prefix_position t P j"
      using ri_prefix_position_new_inv[OF pos] by (elim exE conjE)
    have m: "j \<in> ri_prefix_positions t P" unfolding ri_prefix_positions_def using p by simp
    have im: "[RIBBody] @ j \<in> ri_path_prefix [RIBBody] (ri_prefix_positions t P)"
      unfolding ri_path_prefix_def by (rule imageI, rule m)
    show "i \<in> ri_path_prefix [RIBBody] (ri_prefix_positions t P)" unfolding ij using im by simp
  qed
next
  show "ri_path_prefix [RIBBody] (ri_prefix_positions t P) \<subseteq> ri_prefix_positions t (RIPNew a K P)"
  proof (rule subsetI)
    fix i assume mem: "i \<in> ri_path_prefix [RIBBody] (ri_prefix_positions t P)"
    obtain j where j: "j \<in> ri_prefix_positions t P" and ij: "i = [RIBBody] @ j"
      using mem unfolding ri_path_prefix_def by (elim imageE) simp
    have pos: "ri_prefix_position t P j" using j unfolding ri_prefix_positions_def by simp
    have q: "ri_prefix_position t (RIPNew a K P) (RIBBody # j)" by (rule ri_prefix_position.PPNew, rule pos)
    show "i \<in> ri_prefix_positions t (RIPNew a K P)" unfolding ij ri_prefix_positions_def using q by simp
  qed
qed

lemma ri_prefix_positions_vout_exact:
  "ri_prefix_positions RITagVOut P = ri_output_positions P"
proof (rule equalityI)
  show "ri_prefix_positions RITagVOut P \<subseteq> ri_output_positions P"
  proof (rule subsetI)
    fix i assume mem: "i \<in> ri_prefix_positions RITagVOut P"
    have pos: "ri_prefix_position RITagVOut P i" using mem unfolding ri_prefix_positions_def by simp
    have aux: "ri_output_position Q j" if h: "ri_prefix_position t Q j" and eq: "t = RITagVOut" for t Q j
      using h eq by (induction rule: ri_prefix_position.induct) (auto intro: ri_output_position.intros)
    have out: "ri_output_position P i" by (rule aux, fact pos, rule refl)
    show "i \<in> ri_output_positions P" unfolding ri_output_positions_def using out by simp
  qed
next
  show "ri_output_positions P \<subseteq> ri_prefix_positions RITagVOut P"
  proof (rule subsetI)
    fix i assume mem: "i \<in> ri_output_positions P"
    have pos: "ri_output_position P i" using mem unfolding ri_output_positions_def by simp
    have at: "ri_prefix_position RITagVOut P i"
      using pos by (induction rule: ri_output_position.induct) (auto intro: ri_prefix_position.intros)
    show "i \<in> ri_prefix_positions RITagVOut P" unfolding ri_prefix_positions_def using at by simp
  qed
qed

lemma ri_prefix_address_member:
  assumes m: "i \<in> ri_prefix_positions t P"
  shows "ri_active_address C @ i \<in> ri_prefix_positions t (ri_act_plug C P)"
proof (induction C)
  case Nil
  show ?case by (simp add: m)
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: ri_prefix_positions_par ri_prefix_positions_new ri_path_prefix_def Cons.IH)
qed


text \<open>At a root the tag forces the actual constructor, independently
  of the choice of alpha representative.\<close>
lemma ri_prefix_vin_root_shape:
  assumes root: "[] \<in> ri_prefix_positions RITagVIn P"
  shows "\<exists>e x A. P = RIPVIn e x A"
proof -
  have pos: "ri_prefix_position RITagVIn P []" using root unfolding ri_prefix_positions_def by simp
  from pos show ?thesis by (cases rule: ri_prefix_position.cases) auto
qed

lemma ri_prefix_exclusive_tags:
  assumes wf: "ri_proc_wf G T P" and neq: "t \<noteq> u"
  shows "ri_prefix_positions t P \<inter> ri_prefix_positions u P = {}"
  using wf
proof (induction rule: ri_proc_wf.induct)
  case WFZero
  show ?case by simp
next
  case WFPar
  show ?case unfolding ri_prefix_positions_par ri_path_prefix_def
    using WFPar.IH(1,2) by auto
next
  case WFRep
  show ?case using neq by (auto split: if_splits)
next
  case WFNew
  show ?case unfolding ri_prefix_positions_new ri_path_prefix_def using WFNew.IH by auto
next
  case WFNIn
  show ?case using neq by (auto split: if_splits)
next
  case WFNOut
  show ?case using neq by (auto split: if_splits)
next
  case WFVIn
  show ?case using neq by (auto split: if_splits)
next
  case WFVOut
  show ?case using neq by (auto split: if_splits)
next
  case WFNGuard
  show ?case using neq by (auto split: if_splits)
next
  case WFVGuard
  show ?case using neq by (auto split: if_splits)
qed

end
