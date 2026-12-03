theory RI_Causal_Prefix_Record
  imports RI_Causal_Prefix_Exposure
begin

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
  fixes G :: "'d::fs ri_nctx"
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

end
