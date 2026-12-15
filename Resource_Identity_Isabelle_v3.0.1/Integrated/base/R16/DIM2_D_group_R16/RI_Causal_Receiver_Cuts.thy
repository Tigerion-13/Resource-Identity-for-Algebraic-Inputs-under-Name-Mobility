theory RI_Causal_Receiver_Cuts
  imports RI_Causal_Public_Packet
begin

section \<open>Causal Prefix Positions\<close>

(* Source theory: RI_Causal_Prefix_Positions (v1.1.0). Original body follows. *)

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


section \<open>Causal Prefix Routes\<close>

(* Source theory: RI_Causal_Prefix_Routes (v1.1.0). Original body follows. *)

text \<open>The new projection is computed from the SAME SC certificate.
  It does not find another SC proof between the endpoints. Congruence
  below an input, guard or replication preserves just that active root.\<close>

fun ri_prefix_route :: "ri_prefix_tag \<Rightarrow> 'd::fs ri_sc_record \<Rightarrow> ri_boundary_route" where
  "ri_prefix_route t (RIBCRef G T P) = ri_route_id (ri_prefix_positions t P)"
| "ri_prefix_route t (RIBCSym c) = converse (ri_prefix_route t c)"
| "ri_prefix_route t (RIBCTrans c d) = ri_route_comp (ri_prefix_route t c) (ri_prefix_route t d)"
| "ri_prefix_route t (RIBCParUnit G T P) = ri_route_prefix [RIBLeft] [] (ri_route_id (ri_prefix_positions t P))"
| "ri_prefix_route t (RIBCParComm G T P Q) =
    ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_prefix_positions t P)) \<union>
    ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_prefix_positions t Q))"
| "ri_prefix_route t (RIBCParAssoc G T P Q R) =
    ri_route_prefix [RIBLeft,RIBLeft] [RIBLeft] (ri_route_id (ri_prefix_positions t P)) \<union>
    (ri_route_prefix [RIBLeft,RIBRight] [RIBRight,RIBLeft] (ri_route_id (ri_prefix_positions t Q)) \<union>
     ri_route_prefix [RIBRight] [RIBRight,RIBRight] (ri_route_id (ri_prefix_positions t R)))"
| "ri_prefix_route t (RIBCNewUnit G T n K) = {}"
| "ri_prefix_route t (RIBCNewComm G T a b K L P) =
    ri_route_prefix [RIBBody,RIBBody] [RIBBody,RIBBody] (ri_route_id (ri_prefix_positions t P))"
| "ri_prefix_route t (RIBCExtr G T a K P Q) =
    ri_route_prefix [RIBBody,RIBLeft] [RIBLeft] (ri_route_id (ri_prefix_positions t P)) \<union>
    ri_route_prefix [RIBBody,RIBRight] [RIBRight,RIBBody] (ri_route_id (ri_prefix_positions t Q))"
| "ri_prefix_route t (RIBCAlgOut G T a D v w) = ri_route_id (if t = RITagVOut then {[]} else {})"
| "ri_prefix_route t (RIBCAlgNGuard G T c d P) = ri_route_id (if t = RITagNGuard then {[]} else {})"
| "ri_prefix_route t (RIBCAlgVGuard G T c d P) = ri_route_id (if t = RITagVGuard then {[]} else {})"
| "ri_prefix_route t (RIBCPar c d) =
    ri_route_prefix [RIBLeft] [RIBLeft] (ri_prefix_route t c) \<union>
    ri_route_prefix [RIBRight] [RIBRight] (ri_prefix_route t d)"
| "ri_prefix_route t (RIBCRep c) = ri_route_id (if t = RITagRep then {[]} else {})"
| "ri_prefix_route t (RIBCNew G T a K c) = ri_route_prefix [RIBBody] [RIBBody] (ri_prefix_route t c)"
| "ri_prefix_route t (RIBCNIn G T a n K c) = ri_route_id (if t = RITagNIn then {[]} else {})"
| "ri_prefix_route t (RIBCVIn G T e D x c) = ri_route_id (if t = RITagVIn then {[]} else {})"
| "ri_prefix_route t (RIBCNGuard G T c d) = ri_route_id (if t = RITagNGuard then {[]} else {})"
| "ri_prefix_route t (RIBCVGuard G T c d) = ri_route_id (if t = RITagVGuard then {[]} else {})"

lemma ri_prefix_route_value_exact:
  assumes h: "ri_sc_route G T P Q c M"
  shows "ri_prefix_route RITagVOut c = M"
  using h by (induction rule: ri_sc_route.induct)
    (simp_all add: ri_prefix_positions_vout_exact ri_route_id_def)

theorem ri_sc_prefix_route_bij:
  assumes h: "ri_sc_route G T P Q c m"
  shows "ri_route_bij (ri_prefix_positions t P) (ri_prefix_positions t Q) (ri_prefix_route t c)"
  using h
proof (induction rule: ri_sc_route.induct)
  case SCRef
  show ?case unfolding ri_prefix_route.simps by (rule ri_route_id_bij)
next
  case SCSym
  show ?case unfolding ri_prefix_route.simps by (rule ri_route_converse_bij, rule SCSym.IH)
next
  case SCTrans
  show ?case unfolding ri_prefix_route.simps by (rule ri_route_comp_bij, rule SCTrans.IH(1), rule SCTrans.IH(2))
next
  case SCParUnit
  show ?case
    by (simp only: ri_prefix_route.simps ri_prefix_positions_par ri_prefix_positions_zero ri_path_prefix_empty Un_empty_right,
        rule ri_route_prefix_bij[OF ri_route_id_bij, where ys="[]", unfolded ri_path_prefix_nil])
next
  case SCParComm
  show ?case unfolding ri_prefix_route.simps ri_prefix_positions_par by (rule ri_route_comm_bij)
next
  case SCParAssoc
  show ?case
    by (simp only: ri_prefix_route.simps ri_prefix_positions_par ri_path_prefix_union ri_path_prefix_append append_Cons append_Nil,
        rule ri_route_assoc_bij)
next
  case SCNewUnit
  show ?case unfolding ri_prefix_route.simps ri_prefix_positions_new ri_prefix_positions_zero ri_path_prefix_empty
    by (rule ri_route_empty_bij)
next
  case SCNewComm
  show ?case
    by (simp only: ri_prefix_route.simps ri_prefix_positions_new ri_path_prefix_append append_Cons append_Nil,
        rule ri_route_prefix_bij, rule ri_route_id_bij)
next
  case SCExtr
  show ?case
    by (simp only: ri_prefix_route.simps ri_prefix_positions_par ri_prefix_positions_new ri_path_prefix_union ri_path_prefix_append append_Cons append_Nil,
        rule ri_route_extr_bij)
next
  case SCAlgOut
  show ?case unfolding ri_prefix_route.simps ri_prefix_positions_vout by (rule ri_route_id_bij)
next
  case SCAlgNGuard
  show ?case unfolding ri_prefix_route.simps ri_prefix_positions_nguard by (rule ri_route_id_bij)
next
  case SCAlgVGuard
  show ?case unfolding ri_prefix_route.simps ri_prefix_positions_vguard by (rule ri_route_id_bij)
next
  case SCPar
  show ?case unfolding ri_prefix_route.simps ri_prefix_positions_par
    by (rule ri_route_parallel_bij, rule SCPar.IH(1), rule SCPar.IH(2))
next
  case SCRep
  show ?case unfolding ri_prefix_route.simps ri_prefix_positions_rep by (rule ri_route_id_bij)
next
  case SCNew
  show ?case unfolding ri_prefix_route.simps ri_prefix_positions_new by (rule ri_route_prefix_bij, rule SCNew.IH)
next
  case SCNIn
  show ?case unfolding ri_prefix_route.simps ri_prefix_positions_nin by (rule ri_route_id_bij)
next
  case SCVIn
  show ?case unfolding ri_prefix_route.simps ri_prefix_positions_vin by (rule ri_route_id_bij)
next
  case SCNGuard
  show ?case unfolding ri_prefix_route.simps ri_prefix_positions_nguard by (rule ri_route_id_bij)
next
  case SCVGuard
  show ?case unfolding ri_prefix_route.simps ri_prefix_positions_vguard by (rule ri_route_id_bij)
qed

text \<open>Same-record consistency: if an SC certificate admits two
  derivations, its recorded value-output route is nevertheless fixed.\<close>
lemma ri_sc_certificate_value_route_unique:
  assumes l: "ri_sc_route G T P Q c M" and r: "ri_sc_route G' T' P' Q' c N"
  shows "M = N"
proof -
  have a: "ri_prefix_route RITagVOut c = M" by (rule ri_prefix_route_value_exact, fact l)
  have b: "ri_prefix_route RITagVOut c = N" by (rule ri_prefix_route_value_exact, fact r)
  show ?thesis by (rule trans, rule a[symmetric], rule b)
qed


section \<open>Causal Prefix Exposure\<close>

(* Source theory: RI_Causal_Prefix_Exposure (v1.1.0). Original body follows. *)

text \<open>Recover a typed representative at the prescribed address, with
  all lexical restriction frames retained. No SC search is used.\<close>

definition ri_prefix_exposed_at where
  "ri_prefix_exposed_at t G T P i \<longleftrightarrow>
    (\<exists>C H U B. ri_act_wf G T C H U \<and> ri_proc_wf H U B \<and>
      [] \<in> ri_prefix_positions t B \<and> P = ri_act_plug C B \<and> i = ri_active_address C)"

lemma ri_prefix_exposed_root:
  assumes wf: "ri_proc_wf G T P" and root: "[] \<in> ri_prefix_positions t P"
  shows "ri_prefix_exposed_at t G T P []"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have ctx: "ri_act_wf G T [] G T"
    by (rule ri_act_wf.AHole, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  show ?thesis unfolding ri_prefix_exposed_at_def
    by (rule exI[where x="[]"], rule exI[where x=G], rule exI[where x=T],
        rule exI[where x=P], rule conjI, fact ctx, rule conjI, fact wf,
        rule conjI, fact root, simp)
qed

lemma ri_prefix_exposed_left:
  assumes h: "ri_prefix_exposed_at t G T P i" and w: "ri_proc_wf G T Q"
  shows "ri_prefix_exposed_at t G T (RIPPar P Q) (RIBLeft # i)"
proof -
  obtain C H U B where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U B"
    and root: "[] \<in> ri_prefix_positions t B"
    and p: "P = ri_act_plug C B" and ix: "i = ri_active_address C"
    using h unfolding ri_prefix_exposed_at_def by (elim exE conjE)
  have cc: "ri_act_wf G T (RIAParL Q # C) H U" by (rule ri_act_wf.ALeft[OF c w])
  have pp: "RIPPar P Q = ri_act_plug (RIAParL Q # C) B" unfolding p by simp
  have ii: "RIBLeft # i = ri_active_address (RIAParL Q # C)" unfolding ix by simp
  show ?thesis unfolding ri_prefix_exposed_at_def
    by (rule exI[where x="RIAParL Q # C"], rule exI[where x=H], rule exI[where x=U],
        rule exI[where x=B], rule conjI, rule cc, rule conjI, rule o, rule conjI, fact root, rule conjI, rule pp, rule ii)
qed

lemma ri_prefix_exposed_right:
  assumes h: "ri_prefix_exposed_at t G T Q i" and w: "ri_proc_wf G T P"
  shows "ri_prefix_exposed_at t G T (RIPPar P Q) (RIBRight # i)"
proof -
  obtain C H U B where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U B"
    and root: "[] \<in> ri_prefix_positions t B"
    and q: "Q = ri_act_plug C B" and ix: "i = ri_active_address C"
    using h unfolding ri_prefix_exposed_at_def by (elim exE conjE)
  have cc: "ri_act_wf G T (RIAParR P # C) H U" by (rule ri_act_wf.ARight[OF w c])
  have pp: "RIPPar P Q = ri_act_plug (RIAParR P # C) B" unfolding q by simp
  have ii: "RIBRight # i = ri_active_address (RIAParR P # C)" unfolding ix by simp
  show ?thesis unfolding ri_prefix_exposed_at_def
    by (rule exI[where x="RIAParR P # C"], rule exI[where x=H], rule exI[where x=U],
        rule exI[where x=B], rule conjI, rule cc, rule conjI, rule o, rule conjI, fact root, rule conjI, rule pp, rule ii)
qed

lemma ri_prefix_exposed_new:
  assumes h: "ri_prefix_exposed_at t (G(n := Some K)) T P i"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
  shows "ri_prefix_exposed_at t G T (RIPNew n K P) (RIBBody # i)"
proof -
  obtain C H U B where c: "ri_act_wf (G(n := Some K)) T C H U" and o: "ri_proc_wf H U B"
    and root: "[] \<in> ri_prefix_positions t B"
    and p: "P = ri_act_plug C B" and ix: "i = ri_active_address C"
    using h unfolding ri_prefix_exposed_at_def by (elim exE conjE)
  have cc: "ri_act_wf G T (RIANew n K # C) H U" by (rule ri_act_wf.ANew[OF fg ft fr c])
  have pp: "RIPNew n K P = ri_act_plug (RIANew n K # C) B" unfolding p by simp
  have ii: "RIBBody # i = ri_active_address (RIANew n K # C)" unfolding ix by simp
  show ?thesis unfolding ri_prefix_exposed_at_def
    by (rule exI[where x="RIANew n K # C"], rule exI[where x=H], rule exI[where x=U],
        rule exI[where x=B], rule conjI, rule cc, rule conjI, rule o, rule conjI, fact root, rule conjI, rule pp, rule ii)
qed

lemma ri_prefix_exposed_total:
  assumes wf: "ri_proc_wf G T P" and pos: "i \<in> ri_prefix_positions t P"
  shows "ri_prefix_exposed_at t G T P i"
  using wf pos
proof (induction arbitrary: i rule: ri_proc_wf.induct)
  case WFZero
  show ?case using WFZero.prems by simp
next
  case (WFPar G T P Q)
  have split: "(\<exists>j. i = RIBLeft # j \<and> j \<in> ri_prefix_positions t P) \<or>
      (\<exists>j. i = RIBRight # j \<and> j \<in> ri_prefix_positions t Q)"
    using WFPar.prems unfolding ri_prefix_positions_par ri_path_prefix_def by auto
  from split show ?case
  proof (rule disjE)
    assume ex: "\<exists>j. i = RIBLeft # j \<and> j \<in> ri_prefix_positions t P"
    from ex obtain j where eq: "i = RIBLeft # j" and j: "j \<in> ri_prefix_positions t P" by (elim exE conjE)
    have h: "ri_prefix_exposed_at t G T P j" by (rule WFPar.IH(1), fact j)
    show ?thesis unfolding eq by (rule ri_prefix_exposed_left, fact h, fact WFPar.hyps(4))
  next
    assume ex: "\<exists>j. i = RIBRight # j \<and> j \<in> ri_prefix_positions t Q"
    from ex obtain j where eq: "i = RIBRight # j" and j: "j \<in> ri_prefix_positions t Q" by (elim exE conjE)
    have h: "ri_prefix_exposed_at t G T Q j" by (rule WFPar.IH(2), fact j)
    show ?thesis unfolding eq by (rule ri_prefix_exposed_right, fact h, fact WFPar.hyps(3))
  qed
next
  case (WFRep G T P)
  have ix: "i = []" using WFRep.prems by (simp split: if_splits)
  have root: "[] \<in> ri_prefix_positions t (RIPRep P)" by (fact WFRep.prems[unfolded ix])
  have w: "ri_proc_wf G T (RIPRep P)"
    by (rule ri_proc_wf.WFRep, fact WFRep.hyps(1), fact WFRep.hyps(2), fact WFRep.hyps(3))
  show ?case unfolding ix by (rule ri_prefix_exposed_root, fact w, fact root)
next
  case (WFNew G T n K P)
  obtain j where eq: "i = RIBBody # j" and j: "j \<in> ri_prefix_positions t P"
    using WFNew.prems unfolding ri_prefix_positions_new ri_path_prefix_def by (elim imageE) simp
  have h: "ri_prefix_exposed_at t (G(n := Some K)) T P j" by (rule WFNew.IH, fact j)
  show ?case unfolding eq by (rule ri_prefix_exposed_new, fact h, fact WFNew.hyps(1), fact WFNew.hyps(2), fact WFNew.hyps(3))
next
  case (WFNIn G T a n K P)
  have ix: "i = []" using WFNIn.prems by (simp split: if_splits)
  have root: "[] \<in> ri_prefix_positions t (RIPNIn a n K P)" by (fact WFNIn.prems[unfolded ix])
  have w: "ri_proc_wf G T (RIPNIn a n K P)"
    by (rule ri_proc_wf.WFNIn, fact WFNIn.hyps(1), fact WFNIn.hyps(2), fact WFNIn.hyps(3), fact WFNIn.hyps(4), fact WFNIn.hyps(5))
  show ?case unfolding ix by (rule ri_prefix_exposed_root, fact w, fact root)
next
  case (WFNOut G T a n K)
  have ix: "i = []" using WFNOut.prems by (simp split: if_splits)
  have w: "ri_proc_wf G T (RIPNOut a n)"
    by (rule ri_proc_wf.WFNOut, fact WFNOut.hyps(1), fact WFNOut.hyps(2), fact WFNOut.hyps(3), fact WFNOut.hyps(4))
  show ?case unfolding ix
    by (rule ri_prefix_exposed_root, fact w, fact WFNOut.prems[unfolded ix])
next
  case (WFVIn G T e D x P)
  have ix: "i = []" using WFVIn.prems by (simp split: if_splits)
  have root: "[] \<in> ri_prefix_positions t (RIPVIn e x P)" by (fact WFVIn.prems[unfolded ix])
  have w: "ri_proc_wf G T (RIPVIn e x P)"
    by (rule ri_proc_wf.WFVIn, fact WFVIn.hyps(1), fact WFVIn.hyps(2), fact WFVIn.hyps(3), fact WFVIn.hyps(4), fact WFVIn.hyps(5))
  show ?case unfolding ix by (rule ri_prefix_exposed_root, fact w, fact root)
next
  case (WFVOut G T a D v)
  have ix: "i = []" using WFVOut.prems by (simp split: if_splits)
  have w: "ri_proc_wf G T (RIPVOut a v)"
    by (rule ri_proc_wf.WFVOut, fact WFVOut.hyps(1), fact WFVOut.hyps(2), fact WFVOut.hyps(3), fact WFVOut.hyps(4))
  show ?case unfolding ix
    by (rule ri_prefix_exposed_root, fact w, fact WFVOut.prems[unfolded ix])
next
  case (WFNGuard G T c P)
  have ix: "i = []" using WFNGuard.prems by (simp split: if_splits)
  have root: "[] \<in> ri_prefix_positions t (RIPNGuard c P)" by (fact WFNGuard.prems[unfolded ix])
  have w: "ri_proc_wf G T (RIPNGuard c P)"
    by (rule ri_proc_wf.WFNGuard, fact WFNGuard.hyps(1), fact WFNGuard.hyps(2), fact WFNGuard.hyps(3), fact WFNGuard.hyps(4))
  show ?case unfolding ix by (rule ri_prefix_exposed_root, fact w, fact root)
next
  case (WFVGuard G T c P)
  have ix: "i = []" using WFVGuard.prems by (simp split: if_splits)
  have root: "[] \<in> ri_prefix_positions t (RIPVGuard c P)" by (fact WFVGuard.prems[unfolded ix])
  have w: "ri_proc_wf G T (RIPVGuard c P)"
    by (rule ri_proc_wf.WFVGuard, fact WFVGuard.hyps(1), fact WFVGuard.hyps(2), fact WFVGuard.hyps(3), fact WFVGuard.hyps(4))
  show ?case unfolding ix by (rule ri_prefix_exposed_root, fact w, fact root)
qed

text \<open>Lexical context accounting. The actual path determines the
  extra declarations. A private name of the hole is bound on this path,
  not merely some name chosen fresh for a different representative.\<close>

lemma ri_prefix_context_dom:
  assumes ctx: "ri_act_wf G T C H U"
  shows "dom H = dom G \<union> ri_boundary_binders C"
  using ctx
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case by simp
next
  case ALeft
  show ?case unfolding ri_boundary_binders.simps by (rule ALeft.IH)
next
  case ARight
  show ?case unfolding ri_boundary_binders.simps by (rule ARight.IH)
next
  case (ANew G T n K C H U)
  have step: "dom H = dom (G(n := Some K)) \<union> ri_boundary_binders C" by (rule ANew.IH)
  have upd: "dom (G(n := Some K)) = insert n (dom G)" by (rule ri_scope_dom_update)
  show ?case unfolding step upd ri_boundary_binders.simps by auto
qed

lemma ri_prefix_context_binders_disjoint:
  assumes ctx: "ri_act_wf G T C H U"
  shows "dom G \<inter> ri_boundary_binders C = {}"
  using ctx
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case by simp
next
  case ALeft
  show ?case unfolding ri_boundary_binders.simps by (rule ALeft.IH)
next
  case ARight
  show ?case unfolding ri_boundary_binders.simps by (rule ARight.IH)
next
  case (ANew G T n K C H U)
  have upd: "dom (G(n := Some K)) = insert n (dom G)" by (rule ri_scope_dom_update)
  have dis: "insert n (dom G) \<inter> ri_boundary_binders C = {}"
    by (fact ANew.IH[unfolded upd])
  show ?case unfolding ri_boundary_binders.simps using dis ANew.hyps(3) by auto
qed

fun ri_prefix_binder_list :: "('p,'k) ri_act_frame list \<Rightarrow> ri_name list" where
  "ri_prefix_binder_list [] = []"
| "ri_prefix_binder_list (RIAParL P # C) = ri_prefix_binder_list C"
| "ri_prefix_binder_list (RIAParR P # C) = ri_prefix_binder_list C"
| "ri_prefix_binder_list (RIANew n K # C) = n # ri_prefix_binder_list C"

lemma ri_prefix_binder_list_set:
  "set (ri_prefix_binder_list C) = ri_boundary_binders C"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH)
qed

lemma ri_prefix_binder_list_distinct:
  assumes ctx: "ri_act_wf G T C H U"
  shows "distinct (ri_prefix_binder_list C)"
  using ctx
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case by simp
next
  case ALeft
  show ?case unfolding ri_prefix_binder_list.simps by (rule ALeft.IH)
next
  case ARight
  show ?case unfolding ri_prefix_binder_list.simps by (rule ARight.IH)
next
  case (ANew G T n K C H U)
  have dis: "dom (G(n := Some K)) \<inter> ri_boundary_binders C = {}"
    by (rule ri_prefix_context_binders_disjoint, fact ANew.hyps(4))
  have upd: "dom (G(n := Some K)) = insert n (dom G)" by (rule ri_scope_dom_update)
  have absent: "n \<notin> ri_boundary_binders C" using dis[unfolded upd] by auto
  show ?case using absent ANew.IH by (simp add: ri_prefix_binder_list_set)
qed

lemma ri_prefix_private_binder_unique:
  assumes ctx: "ri_act_wf G T C H U" and local_decl: "H a = Some K" and fresh_outer: "a \<notin> dom G"
  shows "\<exists>!j. j < length (ri_prefix_binder_list C) \<and> ri_prefix_binder_list C ! j = a"
proof -
  let ?ns = "ri_prefix_binder_list C"
  have dom: "dom H = dom G \<union> ri_boundary_binders C" by (rule ri_prefix_context_dom, fact ctx)
  have a: "a \<in> dom H" using local_decl by (simp add: dom_def)
  have bound: "a \<in> ri_boundary_binders C" using a[unfolded dom] fresh_outer by auto
  have mem: "a \<in> set ?ns" unfolding ri_prefix_binder_list_set by (fact bound)
  have ex: "\<exists>j<length ?ns. ?ns ! j = a" using mem unfolding in_set_conv_nth by auto
  from ex obtain j where j: "j < length ?ns" and at: "?ns ! j = a" by (elim exE conjE)
  have dist: "distinct ?ns" by (rule ri_prefix_binder_list_distinct, fact ctx)
  have inj: "inj_on ((!) ?ns) {i. i < length ?ns}" by (rule ri_boundary_nth_inj, fact dist)
  show ?thesis
  proof (rule ex1I[where a=j])
    show "j < length ?ns \<and> ?ns ! j = a" by (rule conjI, fact j, fact at)
    fix l assume l: "l < length ?ns \<and> ?ns ! l = a"
    have le: "l \<in> {i. i < length ?ns}" using l by simp
    have je: "j \<in> {i. i < length ?ns}" using j by simp
    have eq: "?ns ! l = ?ns ! j" using l at by simp
    show "l = j" by (rule inj_onD, fact inj, fact eq, fact le, fact je)
  qed
qed


section \<open>Causal Prefix Record\<close>

(* Source theory: RI_Causal_Prefix_Record (v1.1.0). Original body follows. *)

text \<open>Recursive projections of the actual reduction record. No new
  congruence certificates or primitive data are selected. Value-output
  projections agree with the established provider provenance.\<close>

fun ri_prefix_context_route :: "ri_prefix_tag \<Rightarrow> ('d::fs ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow> ri_boundary_route \<Rightarrow> ri_boundary_route" where
  "ri_prefix_context_route t [] M = M"
| "ri_prefix_context_route t (RIAParL R # C) M =
    ri_route_prefix [RIBLeft] [RIBLeft] (ri_prefix_context_route t C M) \<union>
    ri_route_prefix [RIBRight] [RIBRight] (ri_route_id (ri_prefix_positions t R))"
| "ri_prefix_context_route t (RIAParR R # C) M =
    ri_route_prefix [RIBLeft] [RIBLeft] (ri_route_id (ri_prefix_positions t R)) \<union>
    ri_route_prefix [RIBRight] [RIBRight] (ri_prefix_context_route t C M)"
| "ri_prefix_context_route t (RIANew n K # C) M =
    ri_route_prefix [RIBBody] [RIBBody] (ri_prefix_context_route t C M)"

lemma ri_prefix_context_value_exact:
  "ri_prefix_context_route RITagVOut C M = ri_context_route C M"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all only: ri_prefix_context_route.simps ri_context_route.simps ri_prefix_positions_vout_exact Cons.IH)
qed

lemma ri_prefix_context_route_bij:
  assumes bij: "ri_route_bij (ri_prefix_positions t P) (ri_prefix_positions t Q) M"
  shows "ri_route_bij (ri_prefix_positions t (ri_act_plug C P))
    (ri_prefix_positions t (ri_act_plug C Q)) (ri_prefix_context_route t C M)"
proof (induction C)
  case Nil
  show ?case unfolding ri_act_plug.simps ri_prefix_context_route.simps by (fact bij)
next
  case (Cons f C)
  show ?case
  proof (cases f)
    case (RIAParL S)
    show ?thesis unfolding RIAParL ri_act_plug.simps ri_prefix_context_route.simps ri_prefix_positions_par
      by (rule ri_route_parallel_bij, fact Cons.IH, rule ri_route_id_bij)
  next
    case (RIAParR S)
    show ?thesis unfolding RIAParR ri_act_plug.simps ri_prefix_context_route.simps ri_prefix_positions_par
      by (rule ri_route_parallel_bij, rule ri_route_id_bij, fact Cons.IH)
  next
    case (RIANew n K)
    show ?thesis unfolding RIANew ri_act_plug.simps ri_prefix_context_route.simps ri_prefix_positions_new
      by (rule ri_route_prefix_bij, fact Cons.IH)
  qed
qed

fun ri_prefix_leaf_source :: "'d ri_leaf_record \<Rightarrow> 'd ri_proc" where
  "ri_prefix_leaf_source (G,T,P,Q,p) = P"
fun ri_prefix_leaf_target :: "'d ri_leaf_record \<Rightarrow> 'd ri_proc" where
  "ri_prefix_leaf_target (G,T,P,Q,p) = Q"

fun ri_red_prefix_pre :: "ri_prefix_tag \<Rightarrow> 'd::fs ri_red_record \<Rightarrow> ri_boundary_route" where
  "ri_red_prefix_pre t (RIBRPrim (G,T,P,Q,p)) = ri_route_id (ri_prefix_positions t P)"
| "ri_red_prefix_pre t (RIBRAct C r) = ri_prefix_context_route t C (ri_red_prefix_pre t r)"
| "ri_red_prefix_pre t (RIBRCong c M r d N) = ri_route_comp (ri_prefix_route t c) (ri_red_prefix_pre t r)"

fun ri_red_prefix_post :: "ri_prefix_tag \<Rightarrow> 'd::fs ri_red_record \<Rightarrow> ri_boundary_route" where
  "ri_red_prefix_post t (RIBRPrim (G,T,P,Q,p)) = ri_route_id (ri_prefix_positions t Q)"
| "ri_red_prefix_post t (RIBRAct C r) = ri_prefix_context_route t C (ri_red_prefix_post t r)"
| "ri_red_prefix_post t (RIBRCong c M r d N) = ri_route_comp (ri_red_prefix_post t r) (ri_prefix_route t d)"

lemma ri_red_prefix_pre_bij:
  assumes h: "ri_red_cert k G T P Q r"
  shows "ri_route_bij (ri_prefix_positions t P)
    (ri_prefix_positions t (ri_act_plug (ri_red_path r) (ri_prefix_leaf_source (ri_red_leaf r))))
    (ri_red_prefix_pre t r)"
  using h
proof (induction rule: ri_red_cert.induct)
  case RecPrim
  show ?case unfolding ri_red_prefix_pre.simps ri_red_path.simps ri_red_leaf.simps ri_prefix_leaf_source.simps ri_act_plug.simps
    by (rule ri_route_id_bij)
next
  case RecAct
  show ?case unfolding ri_red_prefix_pre.simps ri_red_path.simps ri_red_leaf.simps ri_act_plug_append
    by (rule ri_prefix_context_route_bij, fact RecAct.IH)
next
  case RecCong
  show ?case unfolding ri_red_prefix_pre.simps ri_red_path.simps ri_red_leaf.simps
    by (rule ri_route_comp_bij, rule ri_sc_prefix_route_bij, fact RecCong.hyps(1), fact RecCong.IH)
qed

lemma ri_red_prefix_post_bij:
  assumes h: "ri_red_cert k G T P Q r"
  shows "ri_route_bij (ri_prefix_positions t (ri_act_plug (ri_red_path r) (ri_prefix_leaf_target (ri_red_leaf r))))
    (ri_prefix_positions t Q) (ri_red_prefix_post t r)"
  using h
proof (induction rule: ri_red_cert.induct)
  case RecPrim
  show ?case unfolding ri_red_prefix_post.simps ri_red_path.simps ri_red_leaf.simps ri_prefix_leaf_target.simps ri_act_plug.simps
    by (rule ri_route_id_bij)
next
  case RecAct
  show ?case unfolding ri_red_prefix_post.simps ri_red_path.simps ri_red_leaf.simps ri_act_plug_append
    by (rule ri_prefix_context_route_bij, fact RecAct.IH)
next
  case RecCong
  show ?case unfolding ri_red_prefix_post.simps ri_red_path.simps ri_red_leaf.simps
    by (rule ri_route_comp_bij, fact RecCong.IH, rule ri_sc_prefix_route_bij, fact RecCong.hyps(3))
qed

lemma ri_red_prefix_pre_value_exact:
  assumes h: "ri_red_cert k G T P Q r"
  shows "ri_red_prefix_pre RITagVOut r = ri_red_pre_route r"
  using h
proof (induction rule: ri_red_cert.induct)
  case RecPrim
  show ?case by (simp only: ri_red_prefix_pre.simps ri_red_pre_route.simps ri_prefix_positions_vout_exact)
next
  case RecAct
  show ?case by (simp only: ri_red_prefix_pre.simps ri_red_pre_route.simps ri_prefix_context_value_exact RecAct.IH)
next
  case RecCong
  note val = ri_prefix_route_value_exact[OF RecCong.hyps(1)]
  show ?case by (simp only: ri_red_prefix_pre.simps ri_red_pre_route.simps val RecCong.IH)
qed

lemma ri_red_prefix_post_value_exact:
  assumes h: "ri_red_cert k G T P Q r"
  shows "ri_red_prefix_post RITagVOut r = ri_red_post_route r"
  using h
proof (induction rule: ri_red_cert.induct)
  case RecPrim
  show ?case by (simp only: ri_red_prefix_post.simps ri_red_post_route.simps ri_prefix_positions_vout_exact)
next
  case RecAct
  show ?case by (simp only: ri_red_prefix_post.simps ri_red_post_route.simps ri_prefix_context_value_exact RecAct.IH)
next
  case RecCong
  note val = ri_prefix_route_value_exact[OF RecCong.hyps(3)]
  show ?case by (simp only: ri_red_prefix_post.simps ri_red_post_route.simps val RecCong.IH)
qed

text \<open>Actual selected primitive slots. The V-Sync list contains
  each original provider index followed by the receiver; N-Com contains
  both name output and input. A spawn or guard selects its own root.\<close>

fun ri_primitive_slots :: "'d ri_prim_record \<Rightarrow> (ri_prefix_tag \<times> ri_boundary_path) list" where
  "ri_primitive_slots (RIBPNCom a m n K P Q) = [(RITagNOut,[RIBLeft]), (RITagNIn,[RIBRight])]"
| "ri_primitive_slots (RIBPSpawn P) = [(RITagRep,[])]"
| "ri_primitive_slots (RIBPNGTrue c P) = [(RITagNGuard,[])]"
| "ri_primitive_slots (RIBPNGFalse c P) = [(RITagNGuard,[])]"
| "ri_primitive_slots (RIBPVGTrue c P) = [(RITagVGuard,[])]"
| "ri_primitive_slots (RIBPVGFalse c P) = [(RITagVGuard,[])]"
| "ri_primitive_slots (RIBPVSync e D x P Q rs v) =
    map (\<lambda>i. (RITagVOut,ri_boundary_slot i)) [0..<length rs] @ [(RITagVIn,[RIBRight])]"

lemma ri_primitive_slot_member:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes h: "ri_prim_cert k G T P Q p" and at: "(t,i) \<in> set (ri_primitive_slots p)"
  shows "i \<in> ri_prefix_positions t P"
  using h at
proof (induction rule: ri_prim_cert.induct)
  case NCom
  show ?case using NCom.prems by (auto simp: ri_prefix_positions_par ri_path_prefix_def)
next
  case Spawn
  show ?case using Spawn.prems by auto
next
  case NGTrue
  show ?case using NGTrue.prems by auto
next
  case NGFalse
  show ?case using NGFalse.prems by auto
next
  case VGTrue
  show ?case using VGTrue.prems by auto
next
  case VGFalse
  show ?case using VGFalse.prems by auto
next
  case (VSync k e rs G T u D x P Q)
  have split: "(\<exists>j<length rs. t = RITagVOut \<and> i = ri_boundary_slot j) \<or>
    (t = RITagVIn \<and> i = [RIBRight])" using VSync.prems by (auto simp: ri_boundary_enum_set)
  from split show ?case
  proof (rule disjE)
    assume ex: "\<exists>j<length rs. t = RITagVOut \<and> i = ri_boundary_slot j"
    from ex obtain j where j: "j < length rs" and tag: "t = RITagVOut" and ix: "i = ri_boundary_slot j" by (elim exE conjE)
    have at: "ri_vsync_slot ([] :: ('d ri_proc, 'd ri_kind) ri_act_frame list) j \<in> ri_output_positions (ri_act_plug [] (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)))"
      by (rule ri_vsync_slot_member, fact j)
    have pos: "ri_boundary_slot j \<in> ri_output_positions (RIPPar (ri_provider_list e u rs) (RIPVIn e x P))"
      by (fact at[unfolded ri_vsync_slot_def ri_active_address.simps append_Nil ri_act_plug.simps])
    show ?thesis unfolding tag ix ri_prefix_positions_vout_exact by (fact pos)
  next
    assume ex: "t = RITagVIn \<and> i = [RIBRight]"
    then have tag: "t = RITagVIn" and ix: "i = [RIBRight]" by auto
    show ?thesis unfolding tag ix ri_prefix_positions_par ri_prefix_positions_vin
      by (simp add: ri_path_prefix_def)
  qed
qed


section \<open>Causal Primitive Provenance\<close>

(* Source theory: RI_Causal_Primitive_Provenance (v1.1.0). Original body follows. *)

text \<open>Inverting the exact pre-route of the given reduction record.
  In particular the V-Sync receiver and every provider come from the
  SAME record, not from independently chosen reductions.\<close>

definition ri_record_prefix_origin where
  "ri_record_prefix_origin r t i =
    ri_route_at (converse (ri_red_prefix_pre t r)) (ri_active_address (ri_red_path r) @ i)"

lemma ri_cpar_prefix_partition:
  assumes pos: "i \<in> ri_prefix_positions t (RIPPar F P)"
  shows "(\<exists>j. i = RIBLeft # j \<and> j \<in> ri_prefix_positions t F) \<or>
    (\<exists>j. i = RIBRight # j \<and> j \<in> ri_prefix_positions t P)"
  using pos unfolding ri_prefix_positions_par ri_path_prefix_def by auto

lemma ri_record_prefix_slot_pair:
  assumes red: "ri_red_cert k G T X Y r"
    and leaf: "ri_red_leaf r = (H,U,L,V,p)"
    and selected: "(t,i) \<in> set (ri_primitive_slots p)"
  shows "(ri_record_prefix_origin r t i,ri_active_address (ri_red_path r) @ i) \<in> ri_red_prefix_pre t r"
    and "\<exists>!j. (j,ri_active_address (ri_red_path r) @ i) \<in> ri_red_prefix_pre t r"
    and "ri_record_prefix_origin r t i \<in> ri_prefix_positions t X"
proof -
  let ?C = "ri_red_path r"
  let ?M = "ri_red_prefix_pre t r"
  let ?j = "ri_active_address ?C @ i"
  let ?src = "ri_record_prefix_origin r t i"
  have ex: "\<exists>c d. ri_act_wf G T ?C H U \<and> ri_prim_cert k H U L V p \<and>
      ri_sc_route G T X (ri_act_plug ?C L) c (ri_red_pre_route r) \<and>
      ri_sc_route G T (ri_act_plug ?C V) Y d (ri_red_post_route r)"
    by (rule ri_red_cert_normalize_fixed_leaf, fact red, fact leaf)
  from ex obtain c d where prim: "ri_prim_cert k H U L V p" by (elim exE conjE)
  have loc: "i \<in> ri_prefix_positions t L" by (rule ri_primitive_slot_member, fact prim, fact selected)
  have dst: "?j \<in> ri_prefix_positions t (ri_act_plug ?C L)" by (rule ri_prefix_address_member, fact loc)
  have raw: "ri_route_bij (ri_prefix_positions t X)
    (ri_prefix_positions t (ri_act_plug ?C (ri_prefix_leaf_source (ri_red_leaf r)))) ?M"
    by (rule ri_red_prefix_pre_bij, fact red)
  have bij: "ri_route_bij (ri_prefix_positions t X) (ri_prefix_positions t (ri_act_plug ?C L)) ?M"
    by (fact raw[unfolded leaf ri_prefix_leaf_source.simps])
  have pair: "(?src,?j) \<in> ?M" unfolding ri_record_prefix_origin_def
    by (rule ri_cpar_route_inverse_pair, fact bij, fact dst)
  show "(?src,?j) \<in> ?M" by (fact pair)
  show "\<exists>!j. (j,?j) \<in> ?M"
  proof (rule ex1I[where a="?src"])
    show "(?src,?j) \<in> ?M" by (fact pair)
    fix h assume hp: "(h,?j) \<in> ?M"
    show "h = ?src" unfolding ri_record_prefix_origin_def
      by (rule ri_cpar_route_inverse_unique, fact bij, fact dst, fact hp)
  qed
  have mem: "?src \<in> Domain ?M" by (rule DomainI, fact pair)
  show "?src \<in> ri_prefix_positions t X" by (fact mem[unfolded ri_route_bij_parts(1)[OF bij]])
qed

theorem ri_cpar_record_slot_provenance:
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,V,p)"
    and selected: "(t,i) \<in> set (ri_primitive_slots p)"
  shows "(ri_record_prefix_origin r t i,ri_active_address (ri_red_path r) @ i) \<in> ri_red_prefix_pre t r"
    and "(\<exists>j. ri_record_prefix_origin r t i = RIBLeft # j \<and> ri_prefix_exposed_at t G T F j) \<or>
      (\<exists>j. ri_record_prefix_origin r t i = RIBRight # j \<and> ri_prefix_exposed_at t G T P j)"
proof -
  let ?src = "ri_record_prefix_origin r t i"
  show "(?src,ri_active_address (ri_red_path r) @ i) \<in> ri_red_prefix_pre t r"
    by (rule ri_record_prefix_slot_pair(1), fact red, fact leaf, fact selected)
  have pos: "?src \<in> ri_prefix_positions t (RIPPar F P)"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact selected)
  have wf: "ri_proc_wf G T (RIPPar F P)"
    by (rule ri_red_typed[THEN conjunct1], rule ri_red_cert_forget, fact red)
  note parts = ri_completion_wf_par_components[OF wf]
  from ri_cpar_prefix_partition[OF pos] show "(\<exists>j. ?src = RIBLeft # j \<and> ri_prefix_exposed_at t G T F j) \<or>
      (\<exists>j. ?src = RIBRight # j \<and> ri_prefix_exposed_at t G T P j)"
  proof (rule disjE)
    assume ex: "\<exists>j. ?src = RIBLeft # j \<and> j \<in> ri_prefix_positions t F"
    from ex obtain j where eq: "?src = RIBLeft # j" and j: "j \<in> ri_prefix_positions t F" by (elim exE conjE)
    have at: "ri_prefix_exposed_at t G T F j" by (rule ri_prefix_exposed_total, fact parts[THEN conjunct1], fact j)
    show ?thesis by (rule disjI1, rule exI[where x=j], rule conjI, fact eq, fact at)
  next
    assume ex: "\<exists>j. ?src = RIBRight # j \<and> j \<in> ri_prefix_positions t P"
    from ex obtain j where eq: "?src = RIBRight # j" and j: "j \<in> ri_prefix_positions t P" by (elim exE conjE)
    have at: "ri_prefix_exposed_at t G T P j" by (rule ri_prefix_exposed_total, fact parts[THEN conjunct2], fact j)
    show ?thesis by (rule disjI2, rule exI[where x=j], rule conjI, fact eq, fact at)
  qed
qed

lemma ri_cpar_vsync_receiver_origin:
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,V,RIBPVSync e D x A W rs v)"
  shows "(ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address (ri_red_path r) @ [RIBRight]) \<in> ri_red_prefix_pre RITagVIn r"
    and "(\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # j \<and> ri_prefix_exposed_at RITagVIn G T F j) \<or>
      (\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # j \<and> ri_prefix_exposed_at RITagVIn G T P j)"
proof -
  have selected: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by simp
  show "(ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address (ri_red_path r) @ [RIBRight]) \<in> ri_red_prefix_pre RITagVIn r"
    by (rule ri_cpar_record_slot_provenance(1), fact red, fact leaf, fact selected)
  show "(\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # j \<and> ri_prefix_exposed_at RITagVIn G T F j) \<or>
      (\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # j \<and> ri_prefix_exposed_at RITagVIn G T P j)"
    by (rule ri_cpar_record_slot_provenance(2), fact red, fact leaf, fact selected)
qed

lemma ri_record_provider_origin_exact:
  assumes red: "ri_red_cert k G T X Y r"
  shows "ri_record_prefix_origin r RITagVOut (ri_boundary_slot j) =
    ri_route_at (converse (ri_red_pre_route r)) (ri_vsync_slot (ri_red_path r) j)"
proof -
  have eq: "ri_red_prefix_pre RITagVOut r = ri_red_pre_route r"
    by (rule ri_red_prefix_pre_value_exact, fact red)
  show ?thesis unfolding ri_record_prefix_origin_def eq ri_vsync_slot_def by (rule refl)
qed

text \<open>The actual primitive context determines the local declarations
  of all input subjects. This is a lexical certificate on that actual
  path; it does NOT yet match private owner coordinates across SC.\<close>
lemma ri_record_vsync_subject_lexical_owner:
  assumes red: "ri_red_cert k G T X Y r"
    and leaf: "ri_red_leaf r = (H,U,L,V,RIBPVSync e D x A W rs v)"
    and sub: "a \<in> ri_input_names e"
  shows "(a \<in> dom G \<and> H a = G a) \<or>
    (a \<notin> dom G \<and> (\<exists>!j. j < length (ri_prefix_binder_list (ri_red_path r)) \<and>
      ri_prefix_binder_list (ri_red_path r) ! j = a))"
proof -
  let ?C = "ri_red_path r"
  have ex: "\<exists>c d. ri_act_wf G T ?C H U \<and>
      ri_prim_cert k H U L V (RIBPVSync e D x A W rs v) \<and>
      ri_sc_route G T X (ri_act_plug ?C L) c (ri_red_pre_route r) \<and>
      ri_sc_route G T (ri_act_plug ?C V) Y d (ri_red_post_route r)"
    by (rule ri_red_cert_normalize_fixed_leaf, fact red, fact leaf)
  from ex obtain c d where ctx: "ri_act_wf G T ?C H U"
    and prim: "ri_prim_cert k H U L V (RIBPVSync e D x A W rs v)" by (elim exE conjE)
  have dim: "ri_input_dim H e D" using ri_prim_cert_vsync_data[OF prim] by blast
  have dom: "a \<in> dom H" by (rule subsetD, rule ri_input_names_typed, fact dim, fact sub)
  from dom obtain K where local_decl: "H a = Some K" unfolding dom_def by auto
  show ?thesis
  proof (cases "a \<in> dom G")
    case True
    have dis: "dom G \<inter> ri_boundary_binders ?C = {}" by (rule ri_prefix_context_binders_disjoint, fact ctx)
    have fresh: "a \<notin> ri_boundary_binders ?C" using True dis by auto
    have eq: "H a = G a" by (rule ri_boundary_context_decl, fact ctx, fact fresh)
    show ?thesis by (rule disjI1, rule conjI, fact True, fact eq)
  next
    case False
    have owner: "\<exists>!j. j < length (ri_prefix_binder_list ?C) \<and> ri_prefix_binder_list ?C ! j = a"
      by (rule ri_prefix_private_binder_unique, fact ctx, fact local_decl, fact False)
    show ?thesis by (rule disjI2, rule conjI, fact False, fact owner)
  qed
qed


section \<open>Causal Receiver Cuts\<close>

(* Source theory: RI_Causal_Receiver_Cuts (v1.1.0). Original body follows. *)

text \<open>Provider erasure preserves ALL non-value-output addresses.
  This is exact equality of address sets, not a cardinality statement.
  In particular the selected receiver survives the old residual square.\<close>

lemma ri_prefix_plug_same_positions:
  assumes eq: "ri_prefix_positions t B = ri_prefix_positions t D"
  shows "ri_prefix_positions t (ri_act_plug C B) = ri_prefix_positions t (ri_act_plug C D)"
proof (induction C)
  case Nil
  show ?case unfolding ri_act_plug.simps by (fact eq)
next
  case (Cons f C)
  show ?case by (cases f) (simp_all only: ri_act_plug.simps ri_prefix_positions_par ri_prefix_positions_new Cons.IH)
qed

lemma ri_prefix_cut_other_tag:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cut: "ri_boundary_cut G T P i Q" and tag: "t \<noteq> RITagVOut"
  shows "ri_prefix_positions t Q = ri_prefix_positions t P"
proof -
  from cut obtain C H U a v where ctx: "ri_act_wf G T C H U"
    and w: "ri_proc_wf H U (RIPVOut a v)" and src: "P = ri_act_plug C (RIPVOut a v)"
    and dst: "Q = ri_act_plug C RIPZero" unfolding ri_boundary_cut_def by (elim exE conjE)
  have eq: "ri_prefix_positions t (RIPZero :: 'd ri_proc) = ri_prefix_positions t (RIPVOut a v)"
    using tag by simp
  show ?thesis unfolding src dst by (rule ri_prefix_plug_same_positions, fact eq)
qed

lemma ri_prefix_cuts_other_tag:
  assumes cuts: "ri_boundary_cuts G T P ps Q" and tag: "t \<noteq> RITagVOut"
  shows "ri_prefix_positions t Q = ri_prefix_positions t P"
  using cuts
proof (induction rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by (rule refl)
next
  case BCCons
  show ?case by (rule trans, fact BCCons.IH, rule ri_prefix_cut_other_tag, fact BCCons.hyps(1), fact tag)
qed

lemma ri_prefix_cuts_selected_survives:
  assumes cuts: "ri_boundary_cuts G T P ps Q" and tag: "t \<noteq> RITagVOut"
    and pos: "i \<in> ri_prefix_positions t P"
  shows "ri_prefix_exposed_at t G T Q i"
proof -
  have eq: "ri_prefix_positions t Q = ri_prefix_positions t P" by (rule ri_prefix_cuts_other_tag, fact cuts, fact tag)
  have at: "i \<in> ri_prefix_positions t Q" by (fact pos[folded eq])
  have wf: "ri_proc_wf G T Q" by (rule ri_boundary_cuts_typed, fact cuts)
  show ?thesis by (rule ri_prefix_exposed_total, fact wf, fact at)
qed

lemma ri_cpar_vsync_receiver_after_provider_cuts:
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,V,RIBPVSync e D x A W rs v)"
    and cut_f: "ri_boundary_cuts G T F fs F0"
    and cut_p: "ri_boundary_cuts G T P ps P0"
  shows "(\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # j \<and>
      ri_prefix_exposed_at RITagVIn G T F0 j) \<or>
    (\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # j \<and>
      ri_prefix_exposed_at RITagVIn G T P0 j)"
proof -
  let ?src = "ri_record_prefix_origin r RITagVIn [RIBRight]"
  have sel: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by simp
  have pos: "?src \<in> ri_prefix_positions RITagVIn (RIPPar F P)"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact sel)
  have neq: "RITagVIn \<noteq> RITagVOut" by simp
  from ri_cpar_prefix_partition[OF pos] show ?thesis
  proof (rule disjE)
    assume ex: "\<exists>j. ?src = RIBLeft # j \<and> j \<in> ri_prefix_positions RITagVIn F"
    from ex obtain j where ix: "?src = RIBLeft # j" and j: "j \<in> ri_prefix_positions RITagVIn F" by (elim exE conjE)
    have surv: "ri_prefix_exposed_at RITagVIn G T F0 j"
      by (rule ri_prefix_cuts_selected_survives, fact cut_f, fact neq, fact j)
    show ?thesis by (rule disjI1, rule exI[where x=j], rule conjI, fact ix, fact surv)
  next
    assume ex: "\<exists>j. ?src = RIBRight # j \<and> j \<in> ri_prefix_positions RITagVIn P"
    from ex obtain j where ix: "?src = RIBRight # j" and j: "j \<in> ri_prefix_positions RITagVIn P" by (elim exE conjE)
    have surv: "ri_prefix_exposed_at RITagVIn G T P0 j"
      by (rule ri_prefix_cuts_selected_survives, fact cut_p, fact neq, fact j)
    show ?thesis by (rule disjI2, rule exI[where x=j], rule conjI, fact ix, fact surv)
  qed
qed

text \<open>Same witnesses as the all-provider residual square, augmented
  by the precise original receiver address in one of the two cut
  components. No new choice of provider or receiver is made. The
  residual SC certificate is still the old value-output residual;
  equality of its receiver route with the original receiver route is
  a separate future square.\<close>

theorem ri_cpar_record_vsync_joint_residual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,V,RIBPVSync e D x A W rs v)"
  shows "\<exists>F0 P0 Z d q.
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r [0..<length rs])) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r [0..<length rs])) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r [0..<length rs]) Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r [0..<length rs])) \<and>
    ri_sc G T Z (ri_act_plug (ri_red_path r) (RIPPar (RIPVIn e x A) RIPZero)) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) Y q (ri_red_post_route r) \<and>
    ((\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # j \<and> ri_prefix_exposed_at RITagVIn G T F0 j) \<or>
     (\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # j \<and> ri_prefix_exposed_at RITagVIn G T P0 j))"
proof -
  let ?C = "ri_red_path r"
  let ?js = "[0..<length rs]"
  let ?srcs = "ri_cpar_vsync_sources r ?js"
  let ?M = "ri_red_pre_route r"
  let ?i = "ri_record_prefix_origin r RITagVIn [RIBRight]"
  from ri_cpar_record_vsync_all_providers[OF red leaf] obtain F0 P0 Z d q where
    f: "ri_boundary_cuts G T F (ri_cpar_left_paths ?srcs) F0"
    and p: "ri_boundary_cuts G T P (ri_cpar_right_paths ?srcs) P0"
    and cut: "ri_boundary_cuts G T (ri_act_plug ?C L) (ri_cpar_vsync_slots r ?js) Z"
    and sc: "ri_sc_route G T (RIPPar F0 P0) Z d (?M - set (ri_cpar_vsync_pairs r ?js))"
    and remains: "ri_sc G T Z (ri_act_plug ?C (RIPPar (RIPVIn e x A) RIPZero))"
    and post: "ri_sc_route G T (ri_act_plug ?C W) Y q (ri_red_post_route r)" by (elim exE conjE)
  have rec: "(\<exists>j. ?i = RIBLeft # j \<and> ri_prefix_exposed_at RITagVIn G T F0 j) \<or>
    (\<exists>j. ?i = RIBRight # j \<and> ri_prefix_exposed_at RITagVIn G T P0 j)"
    by (rule ri_cpar_vsync_receiver_after_provider_cuts, fact red, fact leaf, fact f, fact p)
  show ?thesis
    by (rule exI[where x=F0], rule exI[where x=P0], rule exI[where x=Z], rule exI[where x=d], rule exI[where x=q],
        rule conjI, fact f, rule conjI, fact p, rule conjI, fact cut, rule conjI, fact sc,
        rule conjI, fact remains, rule conjI, fact post, fact rec)
qed

end
