theory RI_Boundary_Output_Positions
  imports RI_Boundary_Prescribed_Matching
begin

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

end
