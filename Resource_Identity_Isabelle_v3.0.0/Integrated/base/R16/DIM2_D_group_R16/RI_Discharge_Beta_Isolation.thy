theory RI_Discharge_Beta_Isolation
  imports RI_Discharge_Beta_Reduction
    RI_Name_Receive_Exact
    RI_Causal_Cross_Provider_Packet
    RI_Causal_Public_NCom_Matching
begin

text \<open>Track PUBLIC subjects through all original LTS rules. The
position routes are required in LCong; free names of the whole process
would not suffice, because the continuation may mention the payload or
other public names. LVFill retains only the unfilled demand rows.\<close>

lemma ri_rc_a_role_position:
  assumes h: "ri_role_public P i r a"
  shows "i \<in> ri_all_positions P"
  using h by (induction rule: ri_role_public.induct)
    (auto simp: ri_all_positions_par ri_all_positions_new ri_path_prefix_def)

lemma ri_rc_a_nport_position:
  assumes h: "ri_nport_public P i r a"
  shows "i \<in> ri_all_positions P"
  using h by (induction rule: ri_nport_public.induct)
    (auto simp: ri_all_positions_par ri_all_positions_new ri_path_prefix_def)

lemma ri_rc_a_sc_role_back:
  assumes sc: "ri_sc G T P Q" and pub: "ri_role_public Q j r a"
  shows "\<exists>i. ri_role_public P i r a"
proof -
  from ri_rc_a_role_position[OF pub] obtain t where jt: "j \<in> ri_prefix_positions t Q"
    unfolding ri_all_positions_member by blast
  from ri_sc_route_exists[OF sc] obtain c M where rr: "ri_sc_route G T P Q c M" by (elim exE)
  note parts = ri_route_bij_parts[OF ri_sc_prefix_route_bij[OF rr, where t=t]]
  have ran: "j \<in> Range (ri_prefix_route t c)" by (fact jt[folded parts(2)])
  from ran obtain i where ij: "(i,j) \<in> ri_prefix_route t c" by (elim RangeE)
  have left: "ri_role_public P i r a" by (rule ri_sc_role_public[OF rr ij, THEN iffD2], fact pub)
  show ?thesis by (rule exI[where x=i], fact left)
qed

lemma ri_rc_a_sc_nport_back:
  assumes sc: "ri_sc G T P Q" and pub: "ri_nport_public Q j r a"
  shows "\<exists>i. ri_nport_public P i r a"
proof -
  from ri_sc_route_exists[OF sc] obtain c M where rr: "ri_sc_route G T P Q c M" by (elim exE)
  from ri_all_sc_route_lift[OF rr] obtain N where ar: "ri_all_sc_route G T P Q c N" by (elim exE)
  note parts = ri_route_bij_parts[OF ri_all_sc_route_bij[OF ar]]
  have ran: "j \<in> Range N" by (fact ri_rc_a_nport_position[OF pub, folded parts(2)])
  from ran obtain i where ij: "(i,j) \<in> N" by (elim RangeE)
  have left: "ri_nport_public P i r a" by (rule ri_sc_nport_public[OF ar ij, THEN iffD2], fact pub)
  show ?thesis by (rule exI[where x=i], fact left)
qed

fun ri_rc_a_value_subjects :: "'d ri_action \<Rightarrow> ri_name set" where
  "ri_rc_a_value_subjects (RIADemand q) = ri_demand_subjects q"
| "ri_rc_a_value_subjects (RIAVOut a v) = {a}"
| "ri_rc_a_value_subjects _ = {}"

fun ri_rc_a_name_out_subjects :: "'d ri_action \<Rightarrow> ri_name set" where
  "ri_rc_a_name_out_subjects (RIANOut a b) = {a}"
| "ri_rc_a_name_out_subjects (RIABOut a b K) = {a}"
| "ri_rc_a_name_out_subjects _ = {}"

lemma ri_rc_a_value_subjects_sub:
  "ri_rc_a_value_subjects l \<subseteq> ri_action_names l" by (cases l) simp_all
lemma ri_rc_a_name_out_subjects_sub:
  "ri_rc_a_name_out_subjects l \<subseteq> ri_action_names l" by (cases l) auto
lemma ri_rc_a_restrict_subjects:
  "ri_demand_subjects (ri_demand_restrict q I) \<subseteq> ri_demand_subjects q"
  unfolding ri_demand_subjects_def ri_demand_restrict_def by (auto split: if_splits)

lemma ri_rc_a_lts_value_public:
  assumes edge: "ri_lts k G T P l Q" and mem: "a \<in> ri_rc_a_value_subjects l"
  shows "\<exists>i r. ri_role_public P i r a"
  using edge mem
proof (induction arbitrary: a rule: ri_lts.induct)
  case LNIn show ?case using LNIn.prems by simp
next
  case (LVIn G0 e D x T0 z k0 P0 Q0)
  have am: "a \<in> ri_input_names e" using LVIn.prems
    by (simp only: ri_rc_a_value_subjects.simps ri_canonical_demand_subjects[OF LVIn.hyps(3)])
  from am obtain r where r: "r \<in> ri_roles e" and eq: "a = ri_incidence e r"
    unfolding ri_input_names_def by blast
  show ?case unfolding eq by (rule exI[where x="[]"], rule exI[where x=r], rule ri_role_public.RPIn, fact r)
next
  case LVOut show ?case using LVOut.prems by (auto intro: ri_role_public.RPOut)
next
  case LNOut show ?case using LNOut.prems by simp
next
  case LPar
  from LPar.IH[OF LPar.prems] show ?case by (blast intro: ri_role_public.RPLeft)
next
  case (LRes G0 T0 n k0 K P0 l0 P1)
  have ne: "a \<noteq> n" using LRes.prems LRes.hyps(5) ri_rc_a_value_subjects_sub[of l0] by blast
  from LRes.IH[OF LRes.prems] show ?case by (blast intro: ri_role_public.RPNew[OF _ ne])
next
  case LOpen show ?case using LOpen.prems by simp
next
  case LCong
  from LCong.IH[OF LCong.prems] show ?case by (blast dest: ri_rc_a_sc_role_back[OF LCong.hyps(1)])
next
  case LTau show ?case using LTau.prems by simp
next
  case LVFill
  have lift_subject: "a \<in> ri_rc_a_value_subjects (RIADemand d)"
    if "a \<in> ri_rc_a_value_subjects (RIADemand (ri_demand_restrict d I))" for d I
  proof -
    have mem: "a \<in> ri_demand_subjects (ri_demand_restrict d I)"
      by (fact that[unfolded ri_rc_a_value_subjects.simps])
    show ?thesis unfolding ri_rc_a_value_subjects.simps
      by (rule subsetD[OF ri_rc_a_restrict_subjects mem])
  qed
  from LVFill.IH[OF lift_subject[OF LVFill.prems]] show ?case
    by (blast intro: ri_role_public.RPLeft)
qed

lemma ri_rc_a_lts_name_out_public:
  assumes edge: "ri_lts k G T P l Q" and mem: "a \<in> ri_rc_a_name_out_subjects l"
  shows "\<exists>i. ri_nport_public P i False a"
  using edge mem
proof (induction arbitrary: a rule: ri_lts.induct)
  case LNIn show ?case using LNIn.prems by simp
next
  case LVIn show ?case using LVIn.prems by simp
next
  case LVOut show ?case using LVOut.prems by simp
next
  case LNOut show ?case using LNOut.prems by auto
next
  case LPar
  from LPar.IH[OF LPar.prems] show ?case by (blast intro: ri_nport_public.RPLeft)
next
  case (LRes G0 T0 n k0 K P0 l0 P1)
  have ne: "a \<noteq> n" using LRes.prems LRes.hyps(5) ri_rc_a_name_out_subjects_sub[of l0] by blast
  from LRes.IH[OF LRes.prems] show ?case by (blast intro: ri_nport_public.RPNew[OF _ ne])
next
  case (LOpen n G0 a0 k0 K T0 P0 P1)
  have eq: "a = a0" using LOpen.prems by simp
  have mem: "a \<in> ri_rc_a_name_out_subjects (RIANOut a0 n :: 'd ri_action)" unfolding eq by simp
  from LOpen.IH[OF mem] obtain i where pub: "ri_nport_public P0 i False a" by (elim exE)
  have ne: "a \<noteq> n" unfolding eq by (fact LOpen.hyps(2))
  show ?case by (rule exI[where x="RIBBody # i"], rule ri_nport_public.RPNew, fact pub, fact ne)
next
  case LCong
  from LCong.IH[OF LCong.prems] show ?case by (blast dest: ri_rc_a_sc_nport_back[OF LCong.hyps(1)])
next
  case LTau show ?case using LTau.prems by simp
next
  case LVFill show ?case using LVFill.prems by simp
qed

lemma ri_rc_a_beta_positions:
  "ri_all_positions (ri_rc_a_nbeta d b n K P) = {[RIBBody,RIBLeft], [RIBBody,RIBRight]}"
  "ri_all_positions (ri_rc_a_vbeta d D v x P) = {[RIBBody,RIBLeft], [RIBBody,RIBRight]}"
  unfolding ri_rc_a_nbeta_def ri_rc_a_vbeta_def ri_all_positions_new ri_all_positions_par ri_path_prefix_def by auto

lemma ri_rc_a_nbeta_no_nin:
  "\<not> ri_lts k G T (ri_rc_a_nbeta d b n K P) (RIANIn a m L) Q"
proof
  assume edge: "ri_lts k G T (ri_rc_a_nbeta d b n K P) (RIANIn a m L) Q"
  from ri_lts_nin_port_aux[OF edge refl] obtain i where pub: "ri_nin_port (ri_rc_a_nbeta d b n K P) i L a" by (elim exE)
  have pos: "i = [RIBBody,RIBLeft] \<or> i = [RIBBody,RIBRight]"
    using ri_nin_port_position[OF pub] unfolding ri_rc_a_beta_positions by simp
  show False using pub pos unfolding ri_rc_a_nbeta_def by (auto simp: ri_nin_port_new ri_nin_port_nonin)
qed

lemma ri_rc_a_nbeta_no_name_out:
  assumes edge: "ri_lts k G T (ri_rc_a_nbeta d b n K P) l Q"
  shows "ri_rc_a_name_out_subjects l = {}"
proof (rule equals0I)
  fix a assume mem: "a \<in> ri_rc_a_name_out_subjects l"
  from ri_rc_a_lts_name_out_public[OF edge mem] obtain i where pub: "ri_nport_public (ri_rc_a_nbeta d b n K P) i False a" by (elim exE)
  have pos: "i = [RIBBody,RIBLeft] \<or> i = [RIBBody,RIBRight]"
    using ri_rc_a_nport_position[OF pub] unfolding ri_rc_a_beta_positions by simp
  show False using pub pos unfolding ri_rc_a_nbeta_def by (auto simp: ri_nport_public_new ri_nport_public_nonout)
qed

lemma ri_rc_a_vbeta_no_value_subject:
  assumes edge: "ri_lts k G T (ri_rc_a_vbeta d D v x P) l Q"
  shows "ri_rc_a_value_subjects l = {}"
proof (rule equals0I)
  fix a assume mem: "a \<in> ri_rc_a_value_subjects l"
  from ri_rc_a_lts_value_public[OF edge mem] obtain i r where pub: "ri_role_public (ri_rc_a_vbeta d D v x P) i r a" by (elim exE)
  have pos: "i = [RIBBody,RIBLeft] \<or> i = [RIBBody,RIBRight]"
    using ri_rc_a_role_position[OF pub] unfolding ri_rc_a_beta_positions by simp
  show False using pub pos unfolding ri_rc_a_vbeta_def by (auto simp: ri_role_public_new)
qed

lemma ri_rc_a_nbeta_only_tau:
  assumes edge: "ri_lts k G T (ri_rc_a_nbeta d b n K P) l Q"
  shows "l = RITau"
proof -
  note tags = ri_lts_required_tags[OF edge, unfolded ri_rc_a_nbeta_def]
  note out = ri_rc_a_nbeta_no_name_out[OF edge]
  show ?thesis using tags out edge by (cases l) (auto simp: ri_rc_a_nbeta_no_nin)
qed

lemma ri_rc_a_vbeta_only_tau:
  assumes edge: "ri_lts k G T (ri_rc_a_vbeta d D v x P) l Q"
  shows "l = RITau"
proof -
  note tags = ri_lts_required_tags[OF edge, unfolded ri_rc_a_vbeta_def]
  note sub = ri_rc_a_vbeta_no_value_subject[OF edge]
  have label: "ri_action_wf G T l" by (rule ri_lts_label, fact edge)
  show ?thesis using tags sub label by (cases l) (auto simp: ri_demand_subjects_def dom_def)
qed

end
