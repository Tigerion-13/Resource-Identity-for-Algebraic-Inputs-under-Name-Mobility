theory RI_Reduction_Equivariance
  imports RI_Resource_Equivariance
begin

lemma ri_bimap_diag_id:
  "ri_bimap p p (id :: 'a::pt \<Rightarrow> 'a) = id"
proof (rule ext)
  fix y :: 'a
  show "ri_bimap p p id y = id y"
    by (simp add: ri_bimap_def)
qed

lemma ri_bimap_diag_X:
  "ri_bimap p p (RI_X :: ri_vvar \<Rightarrow> ri_value_expression) = RI_X"
proof (rule ext)
  fix y :: ri_vvar
  show "ri_bimap p p RI_X y = (RI_X y :: ri_value_expression)"
    by (simp add: ri_bimap_def)
qed

text \<open>The actual receive graph is transported, not reconstructed
  from mere existence of a well-typed result. The diagonal bimap
  preserves identity maps and commutes with both binder updates.\<close>
lemma ri_name_receive_perm:
  assumes r: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q"
  shows "ri_proc_subst ((p \<bullet> G)(p \<bullet> n := Some K)) (p \<bullet> T)
    (p \<bullet> G) (p \<bullet> T) (id(p \<bullet> n := p \<bullet> m)) RI_X (p \<bullet> P) (p \<bullet> Q)"
proof -
  note moved = ri_proc_subst_bimap[OF r, where p=p and q=p]
  show ?thesis by (rule moved[unfolded ri_ctx_update_perm ri_bimap_update ri_bimap_diag_id ri_bimap_diag_X])
qed

lemma ri_value_receive_perm:
  assumes r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P Q"
  shows "ri_proc_subst (p \<bullet> G) ((p \<bullet> T)(p \<bullet> x := Some D))
    (p \<bullet> G) (p \<bullet> T) id (RI_X(p \<bullet> x := p \<bullet> v)) (p \<bullet> P) (p \<bullet> Q)"
proof -
  note moved = ri_proc_subst_bimap[OF r, where p=p and q=p]
  show ?thesis by (rule moved[unfolded ri_ctx_update_perm ri_bimap_update ri_bimap_diag_id ri_bimap_diag_X])
qed

lemma ri_prim_vsync_perm:
  fixes G :: "'d::fs ri_nctx"
  assumes en0: "ri_provider_enum k e rs" and pay0: "ri_payload_resources G T k e u"
    and dim0: "ri_input_dim G e D" and fr0: "x \<notin> dom T"
    and r0: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q"
  shows "ri_prim k (p \<bullet> G) (p \<bullet> T)
    (p \<bullet> RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) (p \<bullet> Q)"
proof -
  have wf: "ri_proc_wf G T Q" by (rule ri_proc_subst_target, rule r0)
  note fin = ri_proc_wf_finite[OF wf]
  have en: "ri_provider_enum k (p \<bullet> e) rs"
    unfolding ri_provider_enum_perm by (rule en0)
  have sub: "set rs \<subseteq> ri_resources k e"
    using en0 unfolding ri_provider_enum_def by simp
  have prov: "ri_provider_list (p \<bullet> e) (\<lambda>r. p \<bullet> u r) rs =
      p \<bullet> (ri_provider_list e u rs :: 'd ri_proc)"
    by (rule ri_provider_list_perm, rule sub)
  have received: "ri_proc_subst (p \<bullet> G) ((p \<bullet> T)(p \<bullet> x := Some D))
      (p \<bullet> G) (p \<bullet> T) id (RI_X(p \<bullet> x := p \<bullet> ri_aggregate k e u))
      (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_value_receive_perm, rule r0)
  have step': "ri_prim k (p \<bullet> G) (p \<bullet> T)
      (RIPPar (ri_provider_list (p \<bullet> e) (\<lambda>r. p \<bullet> u r) rs)
        (RIPVIn (p \<bullet> e) (p \<bullet> x) (p \<bullet> P))) (p \<bullet> Q)"
    by (rule ri_prim.VSync, rule en,
        rule ri_payload_resources_perm, rule fin[THEN conjunct2], rule pay0,
        rule ri_input_dim_perm_forward, rule fin[THEN conjunct1], rule dim0,
        rule ri_ctx_absent_perm, rule fr0,
        unfold ri_aggregate_perm, rule received)
  show ?thesis unfolding ri_proc.perm_simps by (rule step'[unfolded prov])
qed

lemma ri_prim_perm_forward:
  assumes step: "ri_prim k G T P Q"
  shows "ri_prim k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  using step
proof (induction rule: ri_prim.induct)
  case NCom
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_prim.NCom,
        rule ri_ctx_decl_perm, rule NCom.hyps(1),
        rule ri_ctx_decl_perm, rule NCom.hyps(2),
        rule ri_ctx_absent_perm, rule NCom.hyps(3),
        rule ri_name_receive_perm, rule NCom.hyps(4))
next
  case Spawn
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_prim.Spawn, rule ri_proc_wf_perm_forward, rule Spawn.hyps)
next
  case NGTrue
  note fin = ri_proc_wf_finite[OF NGTrue.hyps(2)]
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_prim.NGTrue,
        rule ri_ncond_wf_perm_forward, rule fin[THEN conjunct1], rule NGTrue.hyps(1),
        rule ri_proc_wf_perm_forward, rule NGTrue.hyps(2),
        unfold ri_nverdict_perm, rule NGTrue.hyps(3))
next
  case NGFalse
  note fin = ri_proc_wf_finite[OF NGFalse.hyps(2)]
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_prim.NGFalse,
        rule ri_ncond_wf_perm_forward, rule fin[THEN conjunct1], rule NGFalse.hyps(1),
        rule ri_proc_wf_perm_forward, rule NGFalse.hyps(2),
        unfold ri_nverdict_perm, rule NGFalse.hyps(3))
next
  case VGTrue
  note fin = ri_proc_wf_finite[OF VGTrue.hyps(2)]
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_prim.VGTrue,
        rule ri_vcond_wf_perm_forward, rule fin[THEN conjunct2], rule VGTrue.hyps(1),
        rule ri_proc_wf_perm_forward, rule VGTrue.hyps(2),
        rule ri_vverdict_true_perm_forward, rule fin[THEN conjunct2], rule VGTrue.hyps(3))
next
  case VGFalse
  note fin = ri_proc_wf_finite[OF VGFalse.hyps(2)]
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_prim.VGFalse,
        rule ri_vcond_wf_perm_forward, rule fin[THEN conjunct2], rule VGFalse.hyps(1),
        rule ri_proc_wf_perm_forward, rule VGFalse.hyps(2),
        rule ri_vverdict_false_perm_forward, rule fin[THEN conjunct2], rule VGFalse.hyps(3))
next
  case VSync
  show ?case by (rule ri_prim_vsync_perm, rule VSync.hyps(1), rule VSync.hyps(2),
    rule VSync.hyps(3), rule VSync.hyps(4), rule VSync.hyps(5))
qed

lemma ri_prim_perm_iff:
  "ri_prim k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q) \<longleftrightarrow> ri_prim k G T P Q"
proof (rule iffI)
  assume h: "ri_prim k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  have moved: "ri_prim k ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T))
      ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> Q))"
    by (rule ri_prim_perm_forward, rule h)
  show "ri_prim k G T P Q" by (rule moved[unfolded permute_minus_cancel])
next
  assume h: "ri_prim k G T P Q"
  show "ri_prim k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_prim_perm_forward, rule h)
qed

lemma ri_red_perm_forward:
  assumes step: "ri_red k G T P Q"
  shows "ri_red k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  using step
proof (induction rule: ri_red.induct)
  case Prim
  show ?case by (rule ri_red.Prim, rule ri_prim_perm_forward, rule Prim.hyps)
next
  case ActLeft
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_red.ActLeft, rule ActLeft.IH, rule ri_proc_wf_perm_forward, rule ActLeft.hyps(2))
next
  case ActRight
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_red.ActRight, rule ri_proc_wf_perm_forward, rule ActRight.hyps(1), rule ActRight.IH)
next
  case ActNew
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_red.ActNew,
        rule ri_ctx_perm_finite, rule ActNew.hyps(1),
        rule ri_ctx_perm_finite, rule ActNew.hyps(2),
        rule ri_ctx_absent_perm, rule ActNew.hyps(3),
        rule ActNew.IH[unfolded ri_ctx_update_perm])
next
  case RedCong
  show ?case
    by (rule ri_red.RedCong, rule ri_sc_perm_forward, rule RedCong.hyps(1),
        rule RedCong.IH, rule ri_sc_perm_forward, rule RedCong.hyps(3))
qed

lemma ri_red_perm_iff:
  "ri_red k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q) \<longleftrightarrow> ri_red k G T P Q"
proof (rule iffI)
  assume h: "ri_red k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  have moved: "ri_red k ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T))
      ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> Q))"
    by (rule ri_red_perm_forward, rule h)
  show "ri_red k G T P Q" by (rule moved[unfolded permute_minus_cancel])
next
  assume h: "ri_red k G T P Q"
  show "ri_red k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_red_perm_forward, rule h)
qed

lemma ri_red_exact_perm_iff:
  "ri_red_exact k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q) \<longleftrightarrow>
    ri_red_exact k G T P Q"
  unfolding ri_red_exact_iff by (rule ri_red_perm_iff)

lemma ri_red_star_perm_forward:
  assumes r: "ri_red_star k G T P Q"
  shows "ri_red_star k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  using r
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case step
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, rule step.IH, rule ri_red_perm_forward, rule step.hyps(2))
qed

lemma ri_red_star_perm_iff:
  "ri_red_star k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q) \<longleftrightarrow> ri_red_star k G T P Q"
proof (rule iffI)
  assume h: "ri_red_star k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  have moved: "ri_red_star k ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T))
      ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> Q))"
    by (rule ri_red_star_perm_forward, rule h)
  show "ri_red_star k G T P Q" by (rule moved[unfolded permute_minus_cancel])
next
  assume h: "ri_red_star k G T P Q"
  show "ri_red_star k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_red_star_perm_forward, rule h)
qed

end
