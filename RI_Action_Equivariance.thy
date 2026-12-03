theory RI_Action_Equivariance
  imports RI_Canonical_Demand_Equivariance
begin

fun ri_action_move :: "perm \<Rightarrow> 'd ri_action \<Rightarrow> 'd ri_action" where
  "ri_action_move p RITau = RITau"
| "ri_action_move p (RIANIn a n K) = RIANIn (p \<bullet> a) (p \<bullet> n) K"
| "ri_action_move p (RIADemand d) = RIADemand (ri_demand_move p d)"
| "ri_action_move p (RIAVOut a v) = RIAVOut (p \<bullet> a) (p \<bullet> v)"
| "ri_action_move p (RIANOut a b) = RIANOut (p \<bullet> a) (p \<bullet> b)"
| "ri_action_move p (RIABOut a b K) = RIABOut (p \<bullet> a) (p \<bullet> b) K"

lemma ri_action_move_zero [simp]: "ri_action_move 0 l = l"
  by (cases l) (simp_all add: permute_zero)
lemma ri_action_move_plus:
  "ri_action_move p (ri_action_move q l) = ri_action_move (p + q) l"
  by (cases l) (simp_all add: permute_plus ri_demand_move_plus)
lemma ri_action_move_inverse:
  "ri_action_move (-p) (ri_action_move p l) = l"
  by (cases l) (simp_all add: ri_demand_move_inverse permute_minus_cancel)

lemma ri_action_names_move:
  "ri_action_names (ri_action_move p l) = (\<lambda>a. p \<bullet> a) ` ri_action_names l"
  by (cases l) (simp_all add: ri_demand_move_subjects image_insert image_empty)
lemma ri_action_bn_move:
  "ri_action_bn (ri_action_move p l) = (\<lambda>a. p \<bullet> a) ` ri_action_bn l"
  by (cases l) (simp_all add: image_insert image_empty)
lemma ri_action_bv_move:
  "ri_action_bv (ri_action_move p l) = (\<lambda>x. p \<bullet> x) ` ri_action_bv l"
  by (cases l) (simp_all add: ri_demand_move_dom image_empty)

lemma ri_action_nctx_move:
  "ri_action_nctx (p \<bullet> G) (ri_action_move p l) = p \<bullet> ri_action_nctx G l"
  by (cases l) (simp_all only: ri_action_move.simps ri_action_nctx.simps ri_ctx_update_perm)
lemma ri_action_vctx_move:
  "ri_action_vctx (p \<bullet> G) (p \<bullet> T) (ri_action_move p l) = p \<bullet> ri_action_vctx G T l"
  by (cases l) (simp_all only: ri_action_move.simps ri_action_vctx.simps ri_demand_target_move)

lemma ri_action_wf_move:
  assumes w: "ri_action_wf G T l" and ft: "finite (dom T)"
  shows "ri_action_wf (p \<bullet> G) (p \<bullet> T) (ri_action_move p l)"
  using w
proof (cases l)
  case RITau show ?thesis unfolding RITau ri_action_move.simps ri_action_wf.simps by (rule TrueI)
next
  case (RIANIn a n K)
  have dec: "G a = Some RINameKind" and fr: "n \<notin> dom G"
    using w unfolding RIANIn ri_action_wf.simps by auto
  show ?thesis unfolding RIANIn ri_action_move.simps ri_action_wf.simps
    by (rule conjI, rule ri_ctx_decl_perm, rule dec, rule ri_ctx_absent_perm, rule fr)
next
  case (RIADemand d)
  have ok: "ri_demand_ok G T d" and ne: "dom d \<noteq> {}" using w unfolding RIADemand ri_action_wf.simps by auto
  have ne': "dom (ri_demand_move p d) \<noteq> {}" unfolding ri_demand_move_dom using ne by auto
  show ?thesis unfolding RIADemand ri_action_move.simps ri_action_wf.simps
    by (rule conjI, rule ri_demand_ok_move, rule ok, rule ne')
next
  case (RIAVOut a v)
  obtain D where dec: "G a = Some (RIValueKind D)" and adm: "ri_value_adm T v D"
    using w unfolding RIAVOut ri_action_wf.simps by (elim exE conjE)
  show ?thesis unfolding RIAVOut ri_action_move.simps ri_action_wf.simps
    by (rule exI[where x=D], rule conjI, rule ri_ctx_decl_perm, rule dec,
        rule ri_value_adm_perm_forward, rule ft, rule adm)
next
  case (RIANOut a b)
  have dec: "G a = Some RINameKind" and mem: "b \<in> dom G" using w unfolding RIANOut ri_action_wf.simps by auto
  have mem': "p \<bullet> b \<in> dom (p \<bullet> G)" unfolding ri_ctx_perm_dom by (rule imageI, rule mem)
  show ?thesis unfolding RIANOut ri_action_move.simps ri_action_wf.simps
    by (rule conjI, rule ri_ctx_decl_perm, rule dec, rule mem')
next
  case (RIABOut a b K)
  have dec: "G a = Some RINameKind" and fr: "b \<notin> dom G" using w unfolding RIABOut ri_action_wf.simps by auto
  show ?thesis unfolding RIABOut ri_action_move.simps ri_action_wf.simps
    by (rule conjI, rule ri_ctx_decl_perm, rule dec, rule ri_ctx_absent_perm, rule fr)
qed

lemma ri_lts_ok_move:
  assumes ok: "ri_lts_ok G T P l Q"
  shows "ri_lts_ok (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_action_move p l) (p \<bullet> Q)"
proof -
  have src: "ri_proc_wf G T P" by (rule ri_lts_ok_source, rule ok)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], rule src)
  have lab: "ri_action_wf G T l" by (rule ri_lts_ok_label, rule ok)
  have dst: "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) Q" by (rule ri_lts_ok_target, rule ok)
  show ?thesis unfolding ri_lts_ok_def ri_action_nctx_move ri_action_vctx_move
    by (rule conjI, rule ri_proc_wf_perm_forward, rule src,
        rule conjI, rule ri_action_wf_move, rule lab, rule ft, rule ri_proc_wf_perm_forward, rule dst)
qed

end
