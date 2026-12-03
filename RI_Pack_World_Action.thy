theory RI_Pack_World_Action
  imports RI_Pack_Representative
begin

text \<open>Transport the entire Pack witness along a world isomorphism.
  The handle enumeration is mapped, not sorted or chosen again. The
  concrete permutation acts on trigger names as well as chart names.\<close>
lemma ri_pack_world_public_perm:
  assumes iso: "ri_world_iso G H J L f g" and real: "ri_iso_realizes G H f g c d p"
  shows "p \<bullet> G = J"
proof (rule ri_boundary_perm_ext[where p=p])
  fix a :: ri_name
  have at: "(p \<bullet> G) (p \<bullet> a) = G a" by (rule ri_ctx_perm_at)
  have pub: "\<And>b. b \<in> dom G \<Longrightarrow> p \<bullet> b = f b"
  proof -
    fix b assume bm: "b \<in> dom G"
    have ref: "RIPublic b \<in> ri_refs G H" unfolding ri_refs_def by (rule UnI1, rule imageI, fact bm)
    note eq = ri_iso_realizes_at[OF real ref]
    show "p \<bullet> b = f b" by (fact eq[unfolded ri_realize_ref.simps ri_iso_ref.simps])
  qed
  have img: "dom J = (\<lambda>b. p \<bullet> b) ` dom G"
  proof -
    have im: "f ` dom G = dom J" using ri_world_iso_parts(1)[OF iso] unfolding bij_betw_def by blast
    have eq: "(\<lambda>b. p \<bullet> b) ` dom G = f ` dom G" by (rule image_cong, rule refl, rule pub, assumption)
    show ?thesis by (rule trans, fact im[symmetric], fact eq[symmetric])
  qed
  show "(p \<bullet> G) (p \<bullet> a) = J (p \<bullet> a)"
  proof (cases "a \<in> dom G")
    case True
    have kind: "J (f a) = G a" using ri_world_iso_parts(3)[OF iso] True by blast
    have rhs: "J (p \<bullet> a) = G a"
      unfolding pub[OF True] by (rule kind)
    show ?thesis by (rule trans, fact at, rule sym, fact rhs)
  next
    case False
    have nf: "p \<bullet> a \<notin> dom J" unfolding img ri_boundary_perm_mem by (fact False)
    show ?thesis unfolding at using False nf unfolding dom_def by auto
  qed
qed

lemma ri_pack_world_trigger_point:
  fixes g :: "ri_handle \<Rightarrow> ri_handle" and t :: ri_chart
  assumes inj: "inj_on g A" and hm: "h \<in> A"
  shows "p \<bullet> t (inv_into A g (g h)) = p \<bullet> t h"
proof -
  have inv: "inv_into A g (g h) = h" by (rule inv_into_f_f, fact inj, fact hm)
  show ?thesis unfolding inv by (rule refl)
qed

lemma ri_pack_world_trigger_image:
  fixes g :: "ri_handle \<Rightarrow> ri_handle" and t :: ri_chart
  assumes bij: "bij_betw g A B"
  shows "(\<lambda>h. p \<bullet> t (inv_into A g h)) ` B = (\<lambda>a. p \<bullet> a) ` (t ` A)"
proof -
  have inj: "inj_on g A" and im: "g ` A = B" using bij unfolding bij_betw_def by blast+
  show ?thesis unfolding im[symmetric] image_image comp_def
  proof (rule image_cong, rule refl)
    fix x :: ri_handle
    assume xm: "x \<in> A"
    have inv: "inv_into A g (g x) = x" by (rule inv_into_f_f, fact inj, fact xm)
    show "p \<bullet> t (inv_into A g (g x)) = p \<bullet> t x"
      unfolding inv by (rule refl)
  qed
qed

lemma ri_pack_world_env:
  assumes gp: "p \<bullet> G = J" and im: "u ` dom L = (\<lambda>a. p \<bullet> a) ` (t ` dom H)"
  shows "p \<bullet> ri_pack_env G H t = ri_pack_env J L u"
proof (rule ri_boundary_perm_ext[where p=p])
  fix a :: ri_name
  have old: "(p \<bullet> ri_pack_env G H t) (p \<bullet> a) = ri_pack_env G H t a" by (rule ri_ctx_perm_at)
  have ga0: "(p \<bullet> G) (p \<bullet> a) = G a" by (rule ri_ctx_perm_at)
  have ga: "J (p \<bullet> a) = G a" by (fact ga0[unfolded gp])
  have hit: "(p \<bullet> a \<in> u ` dom L) = (a \<in> t ` dom H)" unfolding im by (rule ri_boundary_perm_mem)
  show "(p \<bullet> ri_pack_env G H t) (p \<bullet> a) = ri_pack_env J L u (p \<bullet> a)"
    unfolding old ri_pack_env_def hit ga by (rule refl)
qed

lemma ri_pack_world_outputs:
  fixes H :: "'d::fs ri_hctx"
  assumes sub: "set hs \<subseteq> dom H"
    and coords: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d (g h)"
    and triggers: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = u (g h)"
  shows "p \<bullet> (ri_pack_outputs c t hs :: 'd ri_proc) = ri_pack_outputs d u (map g hs)"
  using sub
proof (induction hs)
  case Nil show ?case by (simp add: ri_proc.perm_simps)
next
  case (Cons h hs)
  have hm: "h \<in> dom H" and tail: "set hs \<subseteq> dom H" using Cons.prems by auto+
  show ?case by (simp only: list.map ri_pack_outputs.simps ri_proc.perm_simps coords[OF hm] triggers[OF hm] Cons.IH[OF tail])
qed

lemma ri_pack_world_restrict:
  fixes H :: "'d::fs ri_hctx"
  assumes sub: "set hs \<subseteq> dom H"
    and coords: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d (g h)"
    and kinds: "\<And>h. h \<in> dom H \<Longrightarrow> L (g h) = H h"
  shows "p \<bullet> ri_pack_restrict H c hs P = ri_pack_restrict L d (map g hs) (p \<bullet> P)"
  using sub
proof (induction hs)
  case Nil show ?case by simp
next
  case (Cons h hs)
  have hm: "h \<in> dom H" and tail: "set hs \<subseteq> dom H" using Cons.prems by auto+
  show ?case by (simp only: list.map ri_pack_restrict.simps ri_proc.perm_simps permute_pure coords[OF hm] kinds[OF hm] Cons.IH[OF tail])
qed

lemma ri_pack_world_process:
  fixes H :: "'d::fs ri_hctx"
  assumes sub: "set hs \<subseteq> dom H"
    and coords: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d (g h)"
    and triggers: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = u (g h)"
    and kinds: "\<And>h. h \<in> dom H \<Longrightarrow> L (g h) = H h"
  shows "p \<bullet> ri_pack_process H c t hs P = ri_pack_process L d u (map g hs) (p \<bullet> P)"
proof -
  have out: "p \<bullet> (ri_pack_outputs c t hs :: 'd ri_proc) = ri_pack_outputs d u (map g hs)"
    by (rule ri_pack_world_outputs[where H=H], fact sub, fact coords, fact triggers)
  have restr: "p \<bullet> ri_pack_restrict H c hs (RIPPar (ri_pack_outputs c t hs) P) =
      ri_pack_restrict L d (map g hs) (p \<bullet> RIPPar (ri_pack_outputs c t hs) P)"
    by (rule ri_pack_world_restrict, fact sub, fact coords, fact kinds)
  show ?thesis unfolding ri_pack_process_def restr ri_proc.perm_simps out by (rule refl)
qed

lemma ri_pack_world_trigger_ok:
  fixes G :: "'d::fs ri_nctx"
  assumes iso: "ri_world_iso G H J L f g" and real: "ri_iso_realizes G H f g c d p"
    and old: "ri_chart_ok (ri_chart_env G H c) H t"
    and points: "\<And>h. h \<in> dom H \<Longrightarrow> u (g h) = p \<bullet> t h"
    and im: "u ` dom L = (\<lambda>a. p \<bullet> a) ` (t ` dom H)"
  shows "ri_chart_ok (ri_chart_env J L d) L u"
proof -
  have ginj: "inj_on g (dom H)" and gim: "g ` dom H = dom L" using ri_world_iso_parts(2)[OF iso] unfolding bij_betw_def by blast+
  have tinj: "inj_on t (dom H)" and dis: "t ` dom H \<inter> dom (ri_chart_env G H c) = {}" using old unfolding ri_chart_ok_def by blast+
  have ui: "inj_on u (dom L)"
  proof (rule inj_onI)
    fix j l assume jm: "j \<in> dom L" and lm: "l \<in> dom L" and eq: "u j = u l"
    obtain h h' where hm: "h \<in> dom H" and hm': "h' \<in> dom H" and j: "j = g h" and l: "l = g h'" using jm lm gim by blast
    have ep: "p \<bullet> t h = p \<bullet> t h'" by (fact eq[unfolded j l points[OF hm] points[OF hm']])
    have et: "t h = t h'" by (rule ri_boundary_perm_eq[THEN iffD1], fact ep)
    have same: "h = h'" by (rule inj_onD, fact tinj, fact et, fact hm, fact hm')
    show "j = l" unfolding j l same by (rule refl)
  qed
  have nd: "u ` dom L \<inter> dom (ri_chart_env J L d) = {}"
    unfolding im ri_iso_realizes_domain[OF iso real]
    by (rule ri_boundary_perm_disjoint[THEN iffD2], fact dis)
  show ?thesis unfolding ri_chart_ok_def by (rule conjI, fact ui, fact nd)
qed

theorem ri_pack_candidate_world:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_world_at (ri_pack_candidate k) G H T X Y"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J L f g A B
  assume ax: "ri_world_action G H T J L f g X A" and ay: "ri_world_action G H T J L f g Y B"
  from rel obtain c P Q t hs where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    and tok: "ri_pack_trigger_ok G H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" using ax unfolding ri_world_action_def by blast
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have target_world: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact world_at)
  obtain d where dc: "ri_chart_ok J L d" using ri_chart_exists[OF ri_world_finite_parts(1)[OF target_world] ri_world_finite_parts(2)[OF target_world]] by (elim exE)
  obtain p where real: "ri_iso_realizes G H f g c d p"
    using ri_iso_realizes_exists[OF iso world_at ri_config_rep_chart[OF cp] dc] by (elim exE)
  let ?u = "\<lambda>h. p \<bullet> t (inv_into (dom H) g h)"
  let ?hs = "map g hs"
  let ?P = "p \<bullet> P"
  let ?Q = "p \<bullet> Q"
  have bij: "bij_betw g (dom H) (dom L)" by (rule ri_world_iso_parts(2), fact iso)
  have ginj: "inj_on g (dom H)" and gim: "g ` dom H = dom L" using bij unfolding bij_betw_def by blast+
  have point: "\<And>h. h \<in> dom H \<Longrightarrow> ?u (g h) = p \<bullet> t h"
  proof -
    fix h :: ri_handle
    assume hm: "h \<in> dom H"
    have inv: "inv_into (dom H) g (g h) = h"
      by (rule inv_into_f_f, fact ginj, fact hm)
    show "?u (g h) = p \<bullet> t h" unfolding inv by (rule refl)
  qed
  have im: "?u ` dom L = (\<lambda>a. p \<bullet> a) ` (t ` dom H)"
    by (rule ri_pack_world_trigger_image[where A="dom H" and B="dom L" and g=g and t=t and p=p], fact bij)
  have coords: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> c h = d (g h)"
  proof -
    fix h assume hm: "h \<in> dom H"
    have ref: "RIHandle h \<in> ri_refs G H" unfolding ri_refs_def by (rule UnI2, rule imageI, fact hm)
    note eq = ri_iso_realizes_at[OF real ref]
    show "p \<bullet> c h = d (g h)" by (fact eq[unfolded ri_realize_ref.simps ri_iso_ref.simps])
  qed
  have triggers: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = ?u (g h)"
    by (rule sym, rule point, assumption)
  have kinds: "\<And>h. h \<in> dom H \<Longrightarrow> L (g h) = H h" using ri_world_iso_parts(4)[OF iso] by blast
  have sub: "set hs \<subseteq> dom H" unfolding sets by simp
  have ginj_hs: "inj_on g (set hs)" unfolding sets by (fact ginj)
  have mapped_dist: "distinct ?hs" by (subst distinct_map, rule conjI, fact dist, fact ginj_hs)
  have mapped_sets: "set ?hs = dom L" by (simp only: set_map sets gim)
  have dp: "ri_config_rep J L T d ?P" by (rule ri_iso_config_rep, fact iso, fact cp, fact dc, fact real)
  have dq: "ri_config_rep J L T d ?Q" by (rule ri_iso_config_rep, fact iso, fact cq, fact dc, fact real)
  have old: "ri_chart_ok (ri_chart_env G H c) H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  have target_chart: "ri_chart_ok (ri_chart_env J L d) L ?u"
    by (rule ri_pack_world_trigger_ok[where G=G and H=H and f=f and g=g and c=c and p=p and t=t], fact iso, fact real, fact old, fact point, fact im)
  have newtok: "ri_pack_trigger_ok J L d ?P ?Q ?u" by (rule ri_pack_trigger_chart[OF dp dq, THEN iffD2], fact target_chart)
  have gp: "p \<bullet> G = J" by (rule ri_pack_world_public_perm, fact iso, fact real)
  have env: "p \<bullet> ri_pack_env G H t = ri_pack_env J L ?u" by (rule ri_pack_world_env, fact gp, fact im)
  have vals: "p \<bullet> T = T" by (rule ri_name_only_values, rule ri_iso_realizes_only, fact real)
  have pp: "p \<bullet> ri_pack_process H c t hs P = ri_pack_process L d ?u ?hs ?P"
    by (rule ri_pack_world_process, fact sub, fact coords, fact triggers, fact kinds)
  have qp: "p \<bullet> ri_pack_process H c t hs Q = ri_pack_process L d ?u ?hs ?Q"
    by (rule ri_pack_world_process, fact sub, fact coords, fact triggers, fact kinds)
  note moved = ri_weak_equiv_perm_forward[OF ew, where p=p]
  have ew_new: "ri_ewbc k (ri_pack_env J L ?u) T (ri_pack_process L d ?u ?hs ?P) (ri_pack_process L d ?u ?hs ?Q)"
    by (fact moved[unfolded env vals pp qp])
  have act_p: "ri_world_action G H T J L f g X (ri_config_class J L T d ?P)" unfolding xx
    by (rule ri_world_action_intro, fact iso, fact cp, fact dc, fact real)
  have act_q: "ri_world_action G H T J L f g Y (ri_config_class J L T d ?Q)" unfolding yy
    by (rule ri_world_action_intro, fact iso, fact cq, fact dc, fact real)
  have ae: "A = ri_config_class J L T d ?P" by (rule ri_world_action_unique, fact ax, fact act_p)
  have be: "B = ri_config_class J L T d ?Q" by (rule ri_world_action_unique, fact ay, fact act_q)
  show "ri_pack_candidate k J L T A B" unfolding ri_pack_candidate_def
    by (rule exI[where x=d], rule exI[where x="?P"], rule exI[where x="?Q"], rule exI[where x="?u"], rule exI[where x="?hs"],
        rule conjI, fact dp, rule conjI, fact dq, rule conjI, fact ae, rule conjI, fact be,
        rule conjI, fact newtok, rule conjI, fact mapped_dist, rule conjI, fact mapped_sets, fact ew_new)
qed

end
