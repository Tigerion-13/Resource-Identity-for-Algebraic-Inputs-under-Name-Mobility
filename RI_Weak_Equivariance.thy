theory RI_Weak_Equivariance
  imports RI_Weak_Equivalence_Laws
begin

text \<open>Transport an entire admissible family (all interfaces), not a
  single relation at one fixed interface. The inverse transport of a
  context moves its hole and binder coordinates as well as its exterior.\<close>
definition ri_family_move :: "perm \<Rightarrow> 'd::fs ri_relation_family \<Rightarrow> 'd ri_relation_family" where
  "ri_family_move p R G T P Q = R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> Q)"

lemma ri_family_move_closed:
  assumes fam: "ri_weak_family k ext_flag R"
  shows "ri_weak_family k ext_flag (ri_family_move p R)"
proof (rule ri_weak_familyI)
  fix G T P Q assume r: "ri_family_move p R G T P Q"
  have old: "R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> Q)" by (rule r[unfolded ri_family_move_def])
  have ty: "ri_proc_wf ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) \<and> ri_proc_wf ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> Q)"
    by (rule ri_family_typed, rule fam, rule old)
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
    by (rule conjI, rule ri_proc_wf_perm_iff[where p="-p", THEN iffD1], rule ty[THEN conjunct1],
        rule ri_proc_wf_perm_iff[where p="-p", THEN iffD1], rule ty[THEN conjunct2])
next
  fix G T P Q assume r: "ri_family_move p R G T P Q"
  show "ri_family_move p R G T Q P" unfolding ri_family_move_def
    by (rule ri_family_sym, rule fam, rule r[unfolded ri_family_move_def])
next
  fix G T P Q P' assume r: "ri_family_move p R G T P Q" and red: "ri_red k G T P P'"
  have old: "R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> Q)" by (rule r[unfolded ri_family_move_def])
  have step: "ri_red k ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> P')" by (rule ri_red_perm_forward, rule red)
  have ex: "\<exists>Y. ri_red_star k ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> Q) Y \<and> R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P') Y"
    by (rule ri_family_red, rule fam, rule old, rule step)
  from ex obtain Y where path: "ri_red_star k ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> Q) Y"
    and rel: "R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P') Y" by (elim exE conjE)
  have back_path: "ri_red_star k (p \<bullet> ((-p) \<bullet> G)) (p \<bullet> ((-p) \<bullet> T)) (p \<bullet> ((-p) \<bullet> Q)) (p \<bullet> Y)"
    by (rule ri_red_star_perm_forward, rule path)
  have fin: "ri_red_star k G T Q (p \<bullet> Y)" using back_path by simp
  have moved: "ri_family_move p R G T P' (p \<bullet> Y)" unfolding ri_family_move_def permute_minus_cancel by (rule rel)
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_family_move p R G T P' Q'"
    by (rule exI[where x="p \<bullet> Y"], rule conjI, rule fin, rule moved)
next
  fix G T P Q a assume r: "ri_family_move p R G T P Q" and b: "ri_barb G T P a"
  have old: "R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> Q)" by (rule r[unfolded ri_family_move_def])
  have hit: "ri_barb ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> a)" by (rule ri_barb_perm_forward, rule b)
  have obs: "ri_weak_barb k ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> Q) ((-p) \<bullet> a)"
    by (rule ri_family_barb, rule fam, rule old, rule hit)
  show "ri_weak_barb k G T Q a" by (rule ri_weak_barb_perm_iff[where p="-p", THEN iffD1], rule obs)
next
  fix G T H U C P Q assume r: "ri_family_move p R H U P Q" and c: "ri_ctx_wf G T C H U"
  have cp: "ri_ctx_wf ((-p) \<bullet> G) ((-p) \<bullet> T) (ri_ctx_transport (-p) C) ((-p) \<bullet> H) ((-p) \<bullet> U)"
    by (rule ri_ctx_wf_perm_forward, rule c)
  have old: "R ((-p) \<bullet> H) ((-p) \<bullet> U) ((-p) \<bullet> P) ((-p) \<bullet> Q)" by (rule r[unfolded ri_family_move_def])
  have out: "R ((-p) \<bullet> G) ((-p) \<bullet> T) (ri_ctx_plug (ri_ctx_transport (-p) C) ((-p) \<bullet> P))
      (ri_ctx_plug (ri_ctx_transport (-p) C) ((-p) \<bullet> Q))"
    by (rule ri_family_ctx, rule fam, rule old, rule cp)
  show "ri_family_move p R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
    unfolding ri_family_move_def by (rule out[unfolded ri_ctx_plug_perm])
next
  fix G T H P Q assume flag: ext_flag and r: "ri_family_move p R G T P Q"
    and fh: "finite (dom H)" and e: "ri_ctx_extends G H"
  have old: "R ((-p) \<bullet> G) ((-p) \<bullet> T) ((-p) \<bullet> P) ((-p) \<bullet> Q)" by (rule r[unfolded ri_family_move_def])
  have fin: "finite (dom ((-p) \<bullet> H))" by (rule ri_ctx_perm_finite, rule fh)
  have ep: "ri_ctx_extends ((-p) \<bullet> G) ((-p) \<bullet> H)" by (rule ri_ctx_extends_perm, rule e)
  show "ri_family_move p R H T P Q" unfolding ri_family_move_def
    by (rule ri_family_ext, rule fam, rule flag, rule old, rule fin, rule ep)
qed

lemma ri_weak_equiv_perm_forward:
  assumes r: "ri_weak_equiv k ext_flag G T P Q"
  shows "ri_weak_equiv k ext_flag (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
proof -
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R G T P Q" by (rule ri_weak_equivE)
  have moved: "ri_weak_family k ext_flag (ri_family_move p R)" by (rule ri_family_move_closed, rule f)
  have rel: "ri_family_move p R (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
    unfolding ri_family_move_def permute_minus_cancel by (rule e)
  show ?thesis by (rule ri_weak_equivI, rule moved, rule rel)
qed

lemma ri_weak_equiv_perm_iff:
  "ri_weak_equiv k ext_flag (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q) \<longleftrightarrow> ri_weak_equiv k ext_flag G T P Q"
proof (rule iffI)
  assume r: "ri_weak_equiv k ext_flag (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  have old: "ri_weak_equiv k ext_flag ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> Q))"
    by (rule ri_weak_equiv_perm_forward, rule r)
  show "ri_weak_equiv k ext_flag G T P Q" by (rule old[unfolded permute_minus_cancel])
next
  assume r: "ri_weak_equiv k ext_flag G T P Q"
  show "ri_weak_equiv k ext_flag (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)" by (rule ri_weak_equiv_perm_forward, rule r)
qed

end
