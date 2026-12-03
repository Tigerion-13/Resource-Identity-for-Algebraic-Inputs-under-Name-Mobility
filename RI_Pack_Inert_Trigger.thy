theory RI_Pack_Inert_Trigger
  imports RI_Reduction_Name_Strengthening
begin

text \<open>Only subjects of trigger outputs are fresh, not their payloads.
  Inertness must therefore distinguish ordered ports. We use the actual
  reduction certificate, exclude every left-origin primitive slot, and
  localize the original primitive in the body without cancelling outputs.\<close>
lemma ri_pack_outputs_tags:
  "ri_active_tags (ri_pack_outputs c t hs :: 'd::fs ri_proc) \<subseteq> {RITagNOut}"
  by (induction hs) auto

lemma ri_nport_par_cases:
  assumes pub: "ri_nport_public (RIPPar P Q) i r a"
  shows "(\<exists>j. i = RIBLeft # j \<and> ri_nport_public P j r a) \<or>
    (\<exists>j. i = RIBRight # j \<and> ri_nport_public Q j r a)"
  using pub by (cases rule: ri_nport_public.cases) (auto simp: ri_proc.eq_iff)

lemma ri_pack_outputs_subject:
  assumes pub: "ri_nport_public (ri_pack_outputs c t hs :: 'd::fs ri_proc) i False a"
  shows "a \<in> t ` set hs"
  using pub
proof (induction hs arbitrary: i)
  case Nil show ?case using Nil.prems by (simp add: ri_nport_public_nonout)
next
  case (Cons h hs)
  have pub: "ri_nport_public (RIPPar (RIPNOut (t h) (c h)) (ri_pack_outputs c t hs) :: 'd ri_proc) i False a"
    by (fact Cons.prems[unfolded ri_pack_outputs.simps])
  from ri_nport_par_cases[OF pub] show ?case
  proof (elim disjE exE conjE)
    fix j assume "i = RIBLeft # j" and port: "ri_nport_public (RIPNOut (t h) (c h) :: 'd ri_proc) j False a"
    have eq: "a = t h" using port by simp
    show ?thesis using eq by simp
  next
    fix j assume "i = RIBRight # j" and port: "ri_nport_public (ri_pack_outputs c t hs :: 'd ri_proc) j False a"
    have mem: "a \<in> t ` set hs" by (rule Cons.IH, fact port)
    show ?thesis using mem by simp
  qed
qed

lemma ri_cpar_slot_right_if_absent:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r" and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and slot: "(t,i) \<in> set (ri_primitive_slots p)" and absent: "t \<notin> ri_active_tags F"
  shows "\<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
proof -
  have at: "ri_record_prefix_origin r t i \<in> ri_prefix_positions t (RIPPar F P)"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact slot)
  have empty: "ri_prefix_positions t F = {}" using absent unfolding ri_active_tags_def by simp
  show ?thesis using ri_cpar_prefix_partition[OF at] empty by blast
qed

text \<open>Crossing N-Com exposes the SAME public subject in the ordered
  sender port and in the actual receiver leaf of the original components.\<close>
lemma ri_cpar_crossing_receiver_name:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
  shows "ri_nport_public F i False a \<and> a \<in> ri_proc_names P"
proof -
  from ri_cpar_ncom_boundary[OF red leaf sender recv] obtain c q M where
    le: "L = RIPPar (RIPNOut a m) (RIPNIn a n K A)"
    and absent: "a \<notin> ri_boundary_binders (ri_red_path r)"
    and route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug (ri_red_path r) L) c M"
    and pair: "(RIBRight # j,ri_active_address (ri_red_path r) @ [RIBRight]) \<in> M"
    and pub: "ri_nport_public F i False a" by (elim exE conjE)
  have loc: "ri_leaf_public L [RIBRight] a" unfolding le by (simp add: ri_leaf_public_root ri_names_nin)
  have dst: "ri_leaf_public (ri_act_plug (ri_red_path r) L) (ri_active_address (ri_red_path r) @ [RIBRight]) a"
    unfolding ri_leaf_public_plug_iff by (rule conjI, fact loc, fact absent)
  have src: "ri_leaf_public (RIPPar F P) (RIBRight # j) a" by (rule ri_sc_leaf_public[OF route pair, THEN iffD2], fact dst)
  have pl: "ri_leaf_public P j a" using src by simp
  show ?thesis by (rule conjI, fact pub, rule ri_leaf_public_names, fact pl)
qed

lemma ri_pack_all_slots_right:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar (ri_pack_outputs c t hs) P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
  shows "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBRight # j"
proof (cases p)
  case (RIBPNCom a m n K A B)
  have leaf': "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)" by (fact leaf[unfolded RIBPNCom])
  have os: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have ins: "(RITagNIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  have no: "RITagNIn \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags by auto
  from ri_cpar_slot_right_if_absent[OF red leaf' ins no] obtain j where recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j" by (elim exE)
  have out: "\<exists>i. ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i"
  proof -
    from ri_cpar_slot_side[OF red leaf' os] show ?thesis
    proof (elim disjE)
      assume ex: "\<exists>i. ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
      from ex obtain i where sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i" by (elim exE)
      have both: "ri_nport_public (ri_pack_outputs c t hs :: 'd ri_proc) i False a \<and> a \<in> ri_proc_names P"
        by (rule ri_cpar_crossing_receiver_name, fact red, fact leaf', fact sender, fact recv)
      have hit: "a \<in> t ` set hs" by (rule ri_pack_outputs_subject, fact both[THEN conjunct1])
      have bad: "a \<in> t ` set hs \<inter> ri_proc_names P" by (rule IntI, fact hit, fact both[THEN conjunct2])
      from bad fresh show ?thesis by blast
    next
      assume e: "\<exists>i. ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i"
      show ?thesis by (fact e)
    qed
  qed
  show ?thesis unfolding RIBPNCom using out recv by simp
next
  case (RIBPSpawn A)
  have slot: "(RITagRep,[]) \<in> set (ri_primitive_slots p)" unfolding RIBPSpawn by simp
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  have no: "RITagRep \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags by auto
  have at: "\<exists>j. ri_record_prefix_origin r RITagRep [] = RIBRight # j" by (rule ri_cpar_slot_right_if_absent, fact red, fact leaf, fact slot, fact no)
  show ?thesis unfolding RIBPSpawn using at by simp
next
  case (RIBPNGTrue d A)
  have slot: "(RITagNGuard,[]) \<in> set (ri_primitive_slots p)" unfolding RIBPNGTrue by simp
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  have no: "RITagNGuard \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags by auto
  have at: "\<exists>j. ri_record_prefix_origin r RITagNGuard [] = RIBRight # j" by (rule ri_cpar_slot_right_if_absent, fact red, fact leaf, fact slot, fact no)
  show ?thesis unfolding RIBPNGTrue using at by simp
next
  case (RIBPNGFalse d A)
  have slot: "(RITagNGuard,[]) \<in> set (ri_primitive_slots p)" unfolding RIBPNGFalse by simp
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  have no: "RITagNGuard \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags by auto
  have at: "\<exists>j. ri_record_prefix_origin r RITagNGuard [] = RIBRight # j" by (rule ri_cpar_slot_right_if_absent, fact red, fact leaf, fact slot, fact no)
  show ?thesis unfolding RIBPNGFalse using at by simp
next
  case (RIBPVGTrue d A)
  have slot: "(RITagVGuard,[]) \<in> set (ri_primitive_slots p)" unfolding RIBPVGTrue by simp
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  have no: "RITagVGuard \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags by auto
  have at: "\<exists>j. ri_record_prefix_origin r RITagVGuard [] = RIBRight # j" by (rule ri_cpar_slot_right_if_absent, fact red, fact leaf, fact slot, fact no)
  show ?thesis unfolding RIBPVGTrue using at by simp
next
  case (RIBPVGFalse d A)
  have slot: "(RITagVGuard,[]) \<in> set (ri_primitive_slots p)" unfolding RIBPVGFalse by simp
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  have no: "RITagVGuard \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags by auto
  have at: "\<exists>j. ri_record_prefix_origin r RITagVGuard [] = RIBRight # j" by (rule ri_cpar_slot_right_if_absent, fact red, fact leaf, fact slot, fact no)
  show ?thesis unfolding RIBPVGFalse using at by simp
next
  case (RIBPVSync e D x A B rs v)
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  show ?thesis
  proof (intro ballI)
    fix z assume mem: "z \<in> set (ri_primitive_slots p)"
    obtain tag i where z: "z = (tag,i)" by (cases z) auto
    have ti: "(tag,i) \<in> set (ri_primitive_slots p)" by (fact mem[unfolded z])
    have tag: "tag = RITagVOut \<or> tag = RITagVIn" using ti unfolding RIBPVSync by auto
    have no: "tag \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags tag by auto
    have at: "\<exists>j. ri_record_prefix_origin r tag i = RIBRight # j" by (rule ri_cpar_slot_right_if_absent, fact red, fact leaf, fact ti, fact no)
    show "(case z of (tag,i) \<Rightarrow> \<exists>j. ri_record_prefix_origin r tag i = RIBRight # j)" using at unfolding z by simp
  qed
qed

lemma ri_pack_outputs_red_reflect:
  assumes red: "ri_red k G T (RIPPar (ri_pack_outputs c t hs) P) V"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
  shows "\<exists>Y. ri_red k G T P Y \<and> ri_sc G T (RIPPar (ri_pack_outputs c t hs) Y) V"
proof -
  from ri_red_cert_iff[THEN iffD1, OF red] obtain r where cert: "ri_red_cert k G T (RIPPar (ri_pack_outputs c t hs) P) V r" by (elim exE)
  from ri_red_cert_normalize[OF cert] obtain J U L W p d q where leaf: "ri_red_leaf r = (J,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by blast
  have origins: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBRight # j"
    by (rule ri_pack_all_slots_right, fact cert, fact leaf, fact fresh)
  from ri_cpar_actual_internal_right[OF cert leaf origins] obtain C Y where step: "ri_red k G T P Y"
    and terminal: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) Y) V" by (elim exE conjE)
  show ?thesis by (rule exI[where x=Y], rule conjI, fact step, fact terminal)
qed

end
