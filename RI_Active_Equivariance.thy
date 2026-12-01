theory RI_Active_Equivariance
  imports RI_Reduction_Weakening
begin

text \<open>Raw active presentations carry explicit coordinates. This is
  a transport function on frame lists, not a claim that contexts are
  already alpha-quotiented nominal objects. Both interfaces are moved,
  and plugging intentionally binds the transported hole coordinates.\<close>
fun ri_act_transport :: "perm \<Rightarrow> ('d::fs ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow>
    ('d ri_proc, 'd ri_kind) ri_act_frame list" where
  "ri_act_transport p [] = []"
| "ri_act_transport p (RIAParL R # A) = RIAParL (p \<bullet> R) # ri_act_transport p A"
| "ri_act_transport p (RIAParR R # A) = RIAParR (p \<bullet> R) # ri_act_transport p A"
| "ri_act_transport p (RIANew a K # A) = RIANew (p \<bullet> a) K # ri_act_transport p A"

lemma ri_act_transport_inverse:
  "ri_act_transport (-p) (ri_act_transport p A) = A"
proof (induction A)
  case Nil
  show ?case by (simp only: ri_act_transport.simps)
next
  case (Cons f A)
  show ?case by (cases f) (simp_all only: ri_act_transport.simps permute_minus_cancel Cons.IH)
qed

lemma ri_act_plug_perm:
  "ri_act_plug (ri_act_transport p A) (p \<bullet> P) = p \<bullet> ri_act_plug A P"
proof (induction A)
  case Nil
  show ?case by (simp only: ri_act_transport.simps ri_act_plug.simps)
next
  case (Cons f A)
  show ?case by (cases f) (simp_all only: ri_act_transport.simps ri_act_plug.simps ri_proc.perm_simps permute_pure Cons.IH)
qed

lemma ri_act_wf_perm_forward:
  assumes wf: "ri_act_wf G T A H U"
  shows "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U)"
  using wf
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_transport.simps
    by (rule ri_act_wf.AHole, rule ri_ctx_perm_finite, rule AHole.hyps(1), rule ri_ctx_perm_finite, rule AHole.hyps(2))
next
  case ALeft
  show ?case unfolding ri_act_transport.simps
    by (rule ri_act_wf.ALeft, rule ALeft.IH, rule ri_proc_wf_perm_forward, rule ALeft.hyps(2))
next
  case ARight
  show ?case unfolding ri_act_transport.simps
    by (rule ri_act_wf.ARight, rule ri_proc_wf_perm_forward, rule ARight.hyps(1), rule ARight.IH)
next
  case ANew
  show ?case unfolding ri_act_transport.simps
    by (rule ri_act_wf.ANew, rule ri_ctx_perm_finite, rule ANew.hyps(1),
      rule ri_ctx_perm_finite, rule ANew.hyps(2), rule ri_ctx_absent_perm, rule ANew.hyps(3),
      rule ANew.IH[unfolded ri_ctx_update_perm])
qed

lemma ri_act_wf_perm_iff:
  "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U) \<longleftrightarrow>
    ri_act_wf G T A H U"
proof (rule iffI)
  assume h: "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U)"
  have moved: "ri_act_wf ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T))
    (ri_act_transport (-p) (ri_act_transport p A)) ((-p) \<bullet> (p \<bullet> H)) ((-p) \<bullet> (p \<bullet> U))"
    by (rule ri_act_wf_perm_forward, rule h)
  show "ri_act_wf G T A H U" by (rule moved[unfolded permute_minus_cancel ri_act_transport_inverse])
next
  assume h: "ri_act_wf G T A H U"
  show "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U)"
    by (rule ri_act_wf_perm_forward, rule h)
qed

text \<open>Transport an actual exposure record with the same active
  shape, the same resource enumeration in a V-Sync, and the transported
  hole interface, not merely a fresh existential reduction witness.\<close>
lemma ri_exposure_record_perm:
  assumes c: "ri_act_wf G T A H U" and prim: "ri_prim k H U L R"
    and pre: "ri_sc G T P (ri_act_plug A L)"
    and post: "ri_sc G T (ri_act_plug A R) Q"
  shows "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U)"
    and "ri_prim k (p \<bullet> H) (p \<bullet> U) (p \<bullet> L) (p \<bullet> R)"
    and "ri_sc (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_act_plug (ri_act_transport p A) (p \<bullet> L))"
    and "ri_sc (p \<bullet> G) (p \<bullet> T) (ri_act_plug (ri_act_transport p A) (p \<bullet> R)) (p \<bullet> Q)"
proof -
  show "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U)"
    by (rule ri_act_wf_perm_forward, rule c)
  show "ri_prim k (p \<bullet> H) (p \<bullet> U) (p \<bullet> L) (p \<bullet> R)"
    by (rule ri_prim_perm_forward, rule prim)
  show "ri_sc (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_act_plug (ri_act_transport p A) (p \<bullet> L))"
    unfolding ri_act_plug_perm by (rule ri_sc_perm_forward, rule pre)
  show "ri_sc (p \<bullet> G) (p \<bullet> T) (ri_act_plug (ri_act_transport p A) (p \<bullet> R)) (p \<bullet> Q)"
    unfolding ri_act_plug_perm by (rule ri_sc_perm_forward, rule post)
qed

end
