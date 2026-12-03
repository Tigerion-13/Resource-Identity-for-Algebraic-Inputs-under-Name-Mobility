theory RI_Causal_Prefix_Routes
  imports RI_Causal_Prefix_Positions
begin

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

end
