theory RI_Replication_Tau
  imports RI_Guard_Prefix_Image
begin

section \<open>Guard Prefix Admin\<close>

(* Source theory: RI_Guard_Prefix_Admin (v1.1.0). Original body follows. *)

lemma ri_guard_image_pdis:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_guard_image k G H T X Y" and ge: "G = J(n := Some K)"
    and dx: "ri_public_discharge J H T n K m X U" and dy: "ri_public_discharge J H T n K m Y V"
  shows "ri_guard_image k J H T U V"
proof -
  from r obtain c a P Q where cp: "ri_config_rep G H T c (ri_guard_wrap a P)" and cq: "ri_config_rep G H T c (ri_guard_wrap a Q)"
    and rel: "ri_root_nwss k (ri_chart_env G H c) T P Q"
    and xx: "X = ri_config_class G H T c (ri_guard_wrap a P)" and yy: "Y = ri_config_class G H T c (ri_guard_wrap a Q)"
    unfolding ri_guard_image_def by blast
  let ?E = "ri_chart_env J H c"
  let ?F = "ri_chart_env G H c"
  let ?g = "id(n := m)"
  let ?a = "ri_guard_map ?g RI_X a"
  have nf: "n \<notin> dom J" and md: "J m = Some K" using dx unfolding ri_public_discharge_def by blast+
  have ok: "ri_chart_ok (J(n := Some K)) H c" by (fact ri_config_rep_chart[OF cp, unfolded ge])
  have chart: "ri_chart_ok J H c" by (rule ri_public_discharge_chart(1), fact nf, fact ok)
  have ne: "n \<notin> dom ?E" by (rule ri_public_discharge_chart(2)[where K=K], fact nf, fact ok)
  have env: "?F = ?E(n := Some K)" unfolding ge by (rule ri_public_discharge_chart(3), fact nf, fact ok)
  have world: "ri_world_wf J H T" by (rule ri_public_discharge_world[where n=n and K=K], fact nf, fact ri_config_rep_world[OF cp, unfolded ge])
  note fin = ri_world_finite_parts[OF world]
  have fe: "finite (dom ?E)" by (rule ri_chart_env_finite, fact fin(1), fact fin(2))
  have mm: "m \<in> dom J" by (rule domI, fact md)
  have mdecl: "?E m = Some K" by (rule trans, rule ri_chart_public_at, fact mm, fact md)
  have rb: "ri_root_nwss k (?E(n := Some K)) T P Q" by (fact rel[unfolded env])
  obtain A where ga: "ri_proc_subst (?E(n := Some K)) T ?E T ?g RI_X P A"
    using ri_proc_name_receive[OF ri_root_nwss_typed(1)[OF rb] fe ne mdecl] by blast
  obtain B where gb: "ri_proc_subst (?E(n := Some K)) T ?E T ?g RI_X Q B"
    and rr: "ri_root_nwss k ?E T A B"
    using ri_root_nwss_name_receive[OF rb ne mdecl ga] by blast
  have guard: "ri_guard_ok ?F T a" by (rule ri_guard_wrap_inv[THEN conjunct2], rule ri_config_rep_proc, fact cp)
  have pa: "ri_public_discharge_raw J H T n K m c (ri_guard_wrap a P) (ri_guard_wrap ?a A)"
    unfolding ri_public_discharge_raw_def env[symmetric] by (rule ri_guard_wrap_subst, fact ga[folded env], fact guard)
  have pb: "ri_public_discharge_raw J H T n K m c (ri_guard_wrap a Q) (ri_guard_wrap ?a B)"
    unfolding ri_public_discharge_raw_def env[symmetric] by (rule ri_guard_wrap_subst, fact gb[folded env], fact guard)
  have sa: "ri_public_discharge J H T n K m X (ri_config_class J H T c (ri_guard_wrap ?a A))"
    unfolding xx ge by (rule ri_public_dischargeI, fact nf, fact md, fact cp[unfolded ge], fact pa)
  have sb: "ri_public_discharge J H T n K m Y (ri_config_class J H T c (ri_guard_wrap ?a B))"
    unfolding yy ge by (rule ri_public_dischargeI, fact nf, fact md, fact cq[unfolded ge], fact pb)
  have ue: "U = ri_config_class J H T c (ri_guard_wrap ?a A)" by (rule ri_public_discharge_unique, fact dx, fact sa)
  have ve: "V = ri_config_class J H T c (ri_guard_wrap ?a B)" by (rule ri_public_discharge_unique, fact dy, fact sb)
  have ca: "ri_config_rep J H T c (ri_guard_wrap ?a A)" unfolding ri_config_rep_def
    by (rule conjI, fact world, rule conjI, fact chart, rule ri_proc_subst_target, fact pa[unfolded ri_public_discharge_raw_def])
  have cb: "ri_config_rep J H T c (ri_guard_wrap ?a B)" unfolding ri_config_rep_def
    by (rule conjI, fact world, rule conjI, fact chart, rule ri_proc_subst_target, fact pb[unfolded ri_public_discharge_raw_def])
  show ?thesis unfolding ue ve by (rule ri_guard_imageI, fact ca, fact cb, fact rr)
qed

lemma ri_guard_image_vdis:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_guard_image k G H T X Y" and te: "T = W(n := Some K)"
    and dx: "ri_value_discharge G H W n K v X U" and dy: "ri_value_discharge G H W n K v Y V"
  shows "ri_guard_image k G H W U V"
proof -
  from r obtain c a P Q where cp: "ri_config_rep G H T c (ri_guard_wrap a P)" and cq: "ri_config_rep G H T c (ri_guard_wrap a Q)"
    and rel: "ri_root_nwss k (ri_chart_env G H c) T P Q"
    and xx: "X = ri_config_class G H T c (ri_guard_wrap a P)" and yy: "Y = ri_config_class G H T c (ri_guard_wrap a Q)"
    unfolding ri_guard_image_def by blast
  let ?E = "ri_chart_env G H c"
  let ?s = "RI_X(n := v)"
  let ?a = "ri_guard_map id ?s a"
  have nf: "n \<notin> dom W" and adm: "ri_value_adm W v K" using dx unfolding ri_value_discharge_def by blast+
  have world: "ri_world_wf G H W" by (rule ri_value_discharge_world[where x=n and D=K], fact nf, fact ri_config_rep_world[OF cp, unfolded te])
  note fin = ri_world_finite_parts[OF world]
  have rb: "ri_root_nwss k ?E (W(n := Some K)) P Q" by (fact rel[unfolded te])
  obtain A where ga: "ri_proc_subst ?E (W(n := Some K)) ?E W id ?s P A"
    using ri_proc_value_receive[OF ri_root_nwss_typed(1)[OF rb] fin(3) nf adm] by blast
  obtain B where gb: "ri_proc_subst ?E (W(n := Some K)) ?E W id ?s Q B" and rr: "ri_root_nwss k ?E W A B"
    using ri_root_nwss_value_receive[OF rb nf adm ga] by blast
  have guard: "ri_guard_ok ?E T a" by (rule ri_guard_wrap_inv[THEN conjunct2], rule ri_config_rep_proc, fact cp)
  have pa: "ri_value_discharge_raw G H W n K v c (ri_guard_wrap a P) (ri_guard_wrap ?a A)"
    unfolding ri_value_discharge_raw_def by (rule ri_guard_wrap_subst, fact ga, fact guard[unfolded te])
  have pb: "ri_value_discharge_raw G H W n K v c (ri_guard_wrap a Q) (ri_guard_wrap ?a B)"
    unfolding ri_value_discharge_raw_def by (rule ri_guard_wrap_subst, fact gb, fact guard[unfolded te])
  have sa: "ri_value_discharge G H W n K v X (ri_config_class G H W c (ri_guard_wrap ?a A))"
    unfolding xx te by (rule ri_value_dischargeI, fact nf, fact adm, fact cp[unfolded te], fact pa)
  have sb: "ri_value_discharge G H W n K v Y (ri_config_class G H W c (ri_guard_wrap ?a B))"
    unfolding yy te by (rule ri_value_dischargeI, fact nf, fact adm, fact cq[unfolded te], fact pb)
  have ue: "U = ri_config_class G H W c (ri_guard_wrap ?a A)" by (rule ri_value_discharge_unique, fact dx, fact sa)
  have ve: "V = ri_config_class G H W c (ri_guard_wrap ?a B)" by (rule ri_value_discharge_unique, fact dy, fact sb)
  have ca: "ri_config_rep G H W c (ri_guard_wrap ?a A)" unfolding ri_config_rep_def
    by (rule conjI, fact world, rule conjI, rule ri_config_rep_chart, fact cp, rule ri_proc_subst_target, fact pa[unfolded ri_value_discharge_raw_def])
  have cb: "ri_config_rep G H W c (ri_guard_wrap ?a B)" unfolding ri_config_rep_def
    by (rule conjI, fact world, rule conjI, rule ri_config_rep_chart, fact cq, rule ri_proc_subst_target, fact pb[unfolded ri_value_discharge_raw_def])
  show ?thesis unfolding ue ve by (rule ri_guard_imageI, fact ca, fact cb, fact rr)
qed

lemma ri_guard_image_world:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_guard_image k G H T X Y" and dx: "ri_world_action G H T J L f g X U" and dy: "ri_world_action G H T J L f g Y V"
  shows "ri_guard_image k J L T U V"
proof -
  from r obtain c a P Q where cp: "ri_config_rep G H T c (ri_guard_wrap a P)" and cq: "ri_config_rep G H T c (ri_guard_wrap a Q)"
    and rel: "ri_root_nwss k (ri_chart_env G H c) T P Q"
    and xx: "X = ri_config_class G H T c (ri_guard_wrap a P)" and yy: "Y = ri_config_class G H T c (ri_guard_wrap a Q)"
    unfolding ri_guard_image_def by blast
  have iso: "ri_world_iso G H J L f g" by (fact dx[unfolded ri_world_action_def, THEN conjunct1])
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have target: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact world)
  obtain d where dc: "ri_chart_ok J L d" using ri_chart_exists[OF ri_world_finite_parts(1)[OF target] ri_world_finite_parts(2)[OF target]] by blast
  obtain p where real: "ri_iso_realizes G H f g c d p" using ri_iso_realizes_exists[OF iso world ri_config_rep_chart[OF cp] dc] by blast
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d" by (rule ri_iso_realizes_env, fact iso, fact real, rule ri_config_rep_chart, fact cp, fact dc)
  have names: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact real)
  have moved: "ri_root_nwss k (ri_chart_env J L d) T (p \<bullet> P) (p \<bullet> Q)" unfolding env[symmetric]
    by (rule ri_root_nwss_name_perm, fact rel, fact names)
  let ?A = "ri_guard_wrap (ri_guard_move p a) (p \<bullet> P)"
  let ?B = "ri_guard_wrap (ri_guard_move p a) (p \<bullet> Q)"
  have ax: "ri_world_action G H T J L f g X (ri_config_class J L T d ?A)"
    unfolding xx ri_guard_wrap_move[symmetric] by (rule ri_world_action_intro, fact iso, fact cp, fact dc, fact real)
  have ay: "ri_world_action G H T J L f g Y (ri_config_class J L T d ?B)"
    unfolding yy ri_guard_wrap_move[symmetric] by (rule ri_world_action_intro, fact iso, fact cq, fact dc, fact real)
  have ue: "U = ri_config_class J L T d ?A" by (rule ri_world_action_unique, fact dx, fact ax)
  have ve: "V = ri_config_class J L T d ?B" by (rule ri_world_action_unique, fact dy, fact ay)
  have ca: "ri_config_rep J L T d ?A" unfolding ri_guard_wrap_move[symmetric]
    by (rule ri_iso_config_rep, fact iso, fact cp, fact dc, fact real)
  have cb: "ri_config_rep J L T d ?B" unfolding ri_guard_wrap_move[symmetric]
    by (rule ri_iso_config_rep, fact iso, fact cq, fact dc, fact real)
  show ?thesis unfolding ue ve by (rule ri_guard_imageI, fact ca, fact cb, fact moved)
qed

lemma ri_guard_image_mon:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_guard_image k G H T X Y" and dx: "ri_public_extension G H T J X U" and dy: "ri_public_extension G H T J Y V"
  shows "ri_guard_image k J H T U V"
proof -
  from r obtain c a P Q where cp: "ri_config_rep G H T c (ri_guard_wrap a P)" and cq: "ri_config_rep G H T c (ri_guard_wrap a Q)"
    and rel: "ri_root_nwss k (ri_chart_env G H c) T P Q"
    and xx: "X = ri_config_class G H T c (ri_guard_wrap a P)" and yy: "Y = ri_config_class G H T c (ri_guard_wrap a Q)"
    unfolding ri_guard_image_def by blast
  have ext: "ri_ctx_extends G J" and fj: "finite (dom J)" using dx unfolding ri_public_extension_def by blast+
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  note fin = ri_world_finite_parts[OF world]
  obtain d where dc: "ri_chart_ok J H d" using ri_chart_exists[OF fj fin(2)] by blast
  have old: "ri_chart_ok G H d" by (rule ri_chart_public_shrink, fact ext, fact dc)
  obtain p where refresh: "ri_chart_refresh G H T c d p"
    using ri_chart_refresh_exists[OF fin(2) ri_config_rep_chart[OF cp] old] by blast
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d" by (rule ri_chart_refresh_env, fact refresh, rule ri_config_rep_chart, fact cp, fact old)
  have names: "ri_name_only_perm p" by (fact refresh[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  have moved: "ri_root_nwss k (ri_chart_env G H d) T (p \<bullet> P) (p \<bullet> Q)" unfolding env[symmetric]
    by (rule ri_root_nwss_name_perm, fact rel, fact names)
  let ?A = "ri_guard_wrap (ri_guard_move p a) (p \<bullet> P)"
  let ?B = "ri_guard_wrap (ri_guard_move p a) (p \<bullet> Q)"
  have op: "ri_config_orbit G H T c (ri_guard_wrap a P) d ?A" unfolding ri_guard_wrap_move[symmetric]
    by (rule ri_config_refresh_rep, fact cp, fact old, fact refresh)
  have oq: "ri_config_orbit G H T c (ri_guard_wrap a Q) d ?B" unfolding ri_guard_wrap_move[symmetric]
    by (rule ri_config_refresh_rep, fact cq, fact old, fact refresh)
  have ca: "ri_config_rep G H T d ?A" by (rule ri_config_orbit_rep(2), fact op)
  have cb: "ri_config_rep G H T d ?B" by (rule ri_config_orbit_rep(2), fact oq)
  have xa: "X = ri_config_class G H T d ?A" unfolding xx by (rule ri_config_class_eq[THEN iffD2], fact cp, fact ca, fact op)
  have yb: "Y = ri_config_class G H T d ?B" unfolding yy by (rule ri_config_class_eq[THEN iffD2], fact cq, fact cb, fact oq)
  have ax: "ri_public_extension G H T J X (ri_config_class J H T d ?A)" unfolding xa by (rule ri_pack_extension_rep, fact ca, fact ext, fact fj, fact dc)
  have ay: "ri_public_extension G H T J Y (ri_config_class J H T d ?B)" unfolding yb by (rule ri_pack_extension_rep, fact cb, fact ext, fact fj, fact dc)
  have ue: "U = ri_config_class J H T d ?A" by (rule ri_public_extension_unique, fact dx, fact ax)
  have ve: "V = ri_config_class J H T d ?B" by (rule ri_public_extension_unique, fact dy, fact ay)
  have ff: "finite (dom (ri_chart_env J H d))" by (rule ri_chart_env_finite, fact fj, fact fin(2))
  have ee: "ri_ctx_extends (ri_chart_env G H d) (ri_chart_env J H d)" by (rule ri_chart_public_env_extends, fact ext, fact dc)
  have rr: "ri_root_nwss k (ri_chart_env J H d) T (p \<bullet> P) (p \<bullet> Q)" by (rule ri_root_nwss_ext, fact moved, fact ff, fact ee)
  have cw: "ri_world_wf J H T" by (rule ri_world_ext_public, fact world, fact fj)
  have ca': "ri_config_rep J H T d ?A" unfolding ri_config_rep_def
    by (rule conjI, fact cw, rule conjI, fact dc, rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact ca, fact ff, fact fin(3), fact ee, simp add: ri_ctx_extends_def)
  have cb': "ri_config_rep J H T d ?B" unfolding ri_config_rep_def
    by (rule conjI, fact cw, rule conjI, fact dc, rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cb, fact ff, fact fin(3), fact ee, simp add: ri_ctx_extends_def)
  show ?thesis unfolding ue ve by (rule ri_guard_imageI, fact ca', fact cb', fact rr)
qed


section \<open>Guard Prefix Compatibility\<close>

(* Source theory: RI_Guard_Prefix_Compatibility (v1.1.0). Original body follows. *)

definition ri_guard_candidate :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family" where
  "ri_guard_candidate k G H T X Y \<longleftrightarrow> ri_nwss_equiv k G H T X Y \<or> ri_guard_image k G H T X Y"

lemma ri_guard_candidate_base:
  "ri_nwss_equiv k G H T X Y \<Longrightarrow> ri_guard_candidate k G H T X Y"
  unfolding ri_guard_candidate_def by (rule disjI1)

lemma ri_guard_candidate_image:
  "ri_guard_image k G H T X Y \<Longrightarrow> ri_guard_candidate k G H T X Y"
  unfolding ri_guard_candidate_def by (rule disjI2)

lemma ri_guard_candidate_image_obligations:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_guard_image k G H T X Y"
  shows "ri_nwss_obligations k (ri_guard_candidate k) G H T X Y"
proof (rule ri_nwss_obligationsI)
  show "ri_nwss_tau_at k (ri_guard_candidate k) G H T X Y"
    by (rule ri_nwss_tau_mono[where R="ri_nwss_equiv k"], erule ri_guard_candidate_base, rule ri_guard_image_tau, fact r)
next
  show "ri_nwss_nin_at k (ri_guard_candidate k) G H T X Y" by (rule ri_guard_image_other_actions(1), fact r)
next
  show "ri_nwss_vin_at k (ri_guard_candidate k) G H T X Y" by (rule ri_guard_image_other_actions(2), fact r)
next
  show "ri_nwss_out_at k (ri_guard_candidate k) G H T X Y" by (rule ri_guard_image_other_actions(3), fact r)
next
  show "ri_nwss_bout_at k (ri_guard_candidate k) G H T X Y" by (rule ri_guard_image_other_actions(4), fact r)
next
  show "ri_nwss_pdis_at (ri_guard_candidate k) G H T X Y"
    unfolding ri_nwss_pdis_at_def
  proof (intro allI impI)
    fix J n K b A B
    assume ge: "G = J(n := Some K)" and dx: "ri_public_discharge J H T n K b X A" and dy: "ri_public_discharge J H T n K b Y B"
    show "ri_guard_candidate k J H T A B" by (rule ri_guard_candidate_image, rule ri_guard_image_pdis, fact r, fact ge, fact dx, fact dy)
  qed
next
  show "ri_nwss_vdis_at (ri_guard_candidate k) G H T X Y"
    unfolding ri_nwss_vdis_at_def
  proof (intro allI impI)
    fix U x D v A B
    assume te: "T = U(x := Some D)" and dx: "ri_value_discharge G H U x D v X A" and dy: "ri_value_discharge G H U x D v Y B"
    show "ri_guard_candidate k G H U A B" by (rule ri_guard_candidate_image, rule ri_guard_image_vdis, fact r, fact te, fact dx, fact dy)
  qed
next
  show "ri_nwss_mon_at (ri_guard_candidate k) G H T X Y"
    unfolding ri_nwss_mon_at_def
  proof (intro allI impI)
    fix J A B
    assume dx: "ri_public_extension G H T J X A" and dy: "ri_public_extension G H T J Y B"
    show "ri_guard_candidate k J H T A B" by (rule ri_guard_candidate_image, rule ri_guard_image_mon, fact r, fact dx, fact dy)
  qed
next
  show "ri_nwss_world_at (ri_guard_candidate k) G H T X Y"
    unfolding ri_nwss_world_at_def
  proof (intro allI impI)
    fix J L f g A B
    assume dx: "ri_world_action G H T J L f g X A" and dy: "ri_world_action G H T J L f g Y B"
    show "ri_guard_candidate k J L T A B" by (rule ri_guard_candidate_image, rule ri_guard_image_world, fact r, fact dx, fact dy)
  qed
qed

theorem ri_guard_candidate_nwss:
  "ri_nwss k (ri_guard_candidate k :: 'd::{fs,ab_group_add} ri_nwss_family)"
proof (rule ri_nwssI[where R="ri_guard_candidate k :: 'd ri_nwss_family" and k=k])
  fix G H T X Y assume r: "ri_guard_candidate k G H T X Y"
  from r show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    unfolding ri_guard_candidate_def by (elim disjE) (blast intro: ri_nwss_equiv_parts(1) ri_nwss_equiv_parts(2) ri_guard_image_carriers)+
next
  fix G H T X Y assume r: "ri_guard_candidate k G H T X Y"
  from r show "ri_guard_candidate k G H T Y X"
    unfolding ri_guard_candidate_def by (elim disjE) (blast intro: ri_nwss_equiv_parts(3) ri_guard_image_sym)+
next
  fix G H T X Y assume r: "ri_guard_candidate k G H T X Y"
  have cases_at: "ri_nwss_equiv k G H T X Y \<or> ri_guard_image k G H T X Y" by (fact r[unfolded ri_guard_candidate_def])
  from cases_at show "ri_nwss_obligations k (ri_guard_candidate k) G H T X Y"
  proof (elim disjE)
    assume b: "ri_nwss_equiv k G H T X Y"
    show ?thesis by (rule ri_nwss_obligations_mono[where R="ri_nwss_equiv k"], erule ri_guard_candidate_base, rule ri_nwss_equiv_parts(4), fact b)
  next
    assume im: "ri_guard_image k G H T X Y"
    show ?thesis by (rule ri_guard_candidate_image_obligations, fact im)
  qed
qed

theorem ri_root_nwss_guard:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes g: "ri_guard_ok G T a" and rel: "ri_root_nwss k G T P Q"
  shows "ri_root_nwss k G T (ri_guard_wrap a P) (ri_guard_wrap a Q)"
proof -
  let ?c = ri_root_chart
  have cp: "ri_config_rep G Map.empty T ?c (ri_guard_wrap a P)"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_guard_wrap_wf, rule ri_root_nwss_typed(1), fact rel, fact g)
  have cq: "ri_config_rep G Map.empty T ?c (ri_guard_wrap a Q)"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_guard_wrap_wf, rule ri_root_nwss_typed(2), fact rel, fact g)
  have rb: "ri_root_nwss k (ri_chart_env G Map.empty ?c) T P Q" unfolding ri_root_env by (fact rel)
  have im: "ri_guard_image k G Map.empty T (ri_config_class G Map.empty T ?c (ri_guard_wrap a P)) (ri_config_class G Map.empty T ?c (ri_guard_wrap a Q))"
    by (rule ri_guard_imageI, fact cp, fact cq, fact rb)
  show ?thesis unfolding ri_root_nwss_def ri_root_class_def
    by (rule ri_nwss_equiv_greatest[where R="ri_guard_candidate k"], rule ri_guard_candidate_nwss, rule ri_guard_candidate_image, fact im)
qed

lemma ri_root_nwss_nguard:
  assumes "ri_ncond_wf G c" "ri_root_nwss k G T P Q"
  shows "ri_root_nwss k G T (RIPNGuard c P) (RIPNGuard c Q)"
  using ri_root_nwss_guard[where a="RIGName c" and P=P and Q=Q and k=k and G=G and T=T] assms by simp

lemma ri_root_nwss_vguard:
  assumes "ri_vcond_wf T c" "ri_root_nwss k G T P Q"
  shows "ri_root_nwss k G T (RIPVGuard c P) (RIPVGuard c Q)"
  using ri_root_nwss_guard[where a="RIGValue c" and P=P and Q=Q and k=k and G=G and T=T] assms by simp


section \<open>Replication Tau\<close>

(* Source theory: RI_Replication_Tau (v1.1.0). Original body follows. *)

text \<open>Localize the actual primitive using its original selected slots.
The inactive replication template is never a provider or receiver.\<close>
lemma ri_rep_raw_split:
  assumes raw: "ri_red k G T (RIPPar (RIPRep P) F) V"
  shows "(\<exists>Y. ri_red k G T F Y \<and> ri_sc G T (RIPPar (RIPRep P) Y) V) \<or>
    ri_sc G T (RIPPar (RIPRep P) (RIPPar P F)) V"
proof -
  from ri_red_cert_iff[THEN iffD1, OF raw] obtain r where red: "ri_red_cert k G T (RIPPar (RIPRep P) F) V r" by (elim exE)
  from ri_red_cert_normalize[OF red] obtain J U L W p d q where leaf: "ri_red_leaf r = (J,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by (elim exE conjE)
  have split: "(\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j) \<or>
    (\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j)"
  proof -
    have side: "\<And>t i. (t,i) \<in> set (ri_primitive_slots p) \<Longrightarrow>
      (\<exists>j. ri_record_prefix_origin r t i = RIBRight # j) \<or>
      (t = RITagRep \<and> ri_record_prefix_origin r t i = [RIBLeft])"
    proof -
      fix t i
      assume selected: "(t,i) \<in> set (ri_primitive_slots p)"
      let ?o = "ri_record_prefix_origin r t i"
      have pos: "?o \<in> ri_prefix_positions t (RIPPar (RIPRep P) F)"
        by (rule ri_record_prefix_slot_pair(3)[OF red leaf selected])
      from ri_cpar_prefix_partition[OF pos] show
        "(\<exists>j. ?o = RIBRight # j) \<or> (t = RITagRep \<and> ?o = [RIBLeft])"
      proof (elim disjE)
        assume l: "\<exists>j. ?o = RIBLeft # j \<and> j \<in> ri_prefix_positions t (RIPRep P)"
        from l obtain j where origin: "?o = RIBLeft # j"
          and mem: "j \<in> ri_prefix_positions t (RIPRep P)" by (elim exE conjE)
        have tag: "t = RITagRep"
        proof (rule ccontr)
          assume neq: "t \<noteq> RITagRep"
          from mem neq show False by simp
        qed
        have root: "j = []" using mem tag by simp
        have left_root: "?o = [RIBLeft]" by (simp only: origin root)
        show ?thesis by (rule disjI2, rule conjI, fact tag, fact left_root)
      next
        assume rgt: "\<exists>j. ?o = RIBRight # j \<and> j \<in> ri_prefix_positions t F"
        from rgt obtain j where origin: "?o = RIBRight # j" by (elim exE conjE)
        show ?thesis by (rule disjI1, rule exI[where x=j], fact origin)
      qed
    qed
    show ?thesis using side by (cases p) auto
  qed
  from split show ?thesis
  proof (elim disjE)
    assume right: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
    show ?thesis using ri_cpar_actual_internal_right[OF red leaf right] by blast
  next
    assume left: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j"
    from ri_cpar_swap_record[OF red leaf] obtain s where sw: "ri_red_cert k G T (RIPPar F (RIPRep P)) V s"
      and sl: "ri_red_leaf s = ri_red_leaf r"
      and sides: "\<forall>t i j. (t,i) \<in> set (ri_primitive_slots p) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin s t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin s t i = RIBLeft # j)" by (elim exE conjE)
    have sl': "ri_red_leaf s = (J,U,L,W,p)" by (fact sl[unfolded leaf])
    have right: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin s t i = RIBRight # j" using sides left by auto
    from ri_cpar_actual_internal_right[OF sw sl' right] obtain C Y where rr: "ri_red k G T (RIPRep P) Y"
      and terminal: "ri_sc G T (RIPPar F Y) V" by (elim exE conjE)
    note wf = ri_completion_wf_par_components[OF ri_red_source[OF raw]]
    have wp: "ri_proc_wf G T P" by (rule ri_control_rep_body, fact wf[THEN conjunct1])
    have a: "ri_sc G T (RIPPar (RIPRep P) (RIPPar P F)) (RIPPar P (RIPPar (RIPRep P) F))"
      by (rule ri_sc_par_swap_heads, fact wf[THEN conjunct1], fact wp, fact wf[THEN conjunct2])
    have b: "ri_sc G T (RIPPar P (RIPPar (RIPRep P) F)) (RIPPar (RIPPar P (RIPRep P)) F)"
      by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact wp, fact wf[THEN conjunct1], fact wf[THEN conjunct2])
    have c: "ri_sc G T (RIPPar (RIPPar P (RIPRep P)) F) (RIPPar Y F)"
      by (rule ri_sc_par_left, rule ri_control_rep_red, fact rr, fact wf[THEN conjunct2])
    have d: "ri_sc G T (RIPPar Y F) (RIPPar F Y)"
      by (rule ri_sc_par_comm_wf, rule ri_red_subject, fact rr, fact wf[THEN conjunct2])
    show ?thesis by (rule disjI2, rule ri_sc.SCTrans, fact a, rule ri_sc.SCTrans, fact b,
      rule ri_sc.SCTrans, fact c, rule ri_sc.SCTrans, fact d, fact terminal)
  qed
qed

lemma ri_rep_config:
  assumes cp: "ri_config_rep G H T c P"
  shows "ri_config_rep G H T c (RIPRep P)"
proof -
  note wf = ri_config_rep_proc[OF cp]
  note fin = ri_proc_wf_finite[OF wf]
  show ?thesis by (rule ri_causal_rep_from_wf, fact cp, rule ri_proc_wf.WFRep, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact wf)
qed

lemma ri_rep_spawn_step:
  assumes cp: "ri_config_rep G H T c P" and cf: "ri_config_rep G H T c F"
  shows "ri_red k (ri_chart_env G H c) T (RIPPar (RIPRep P) F) (RIPPar (RIPRep P) (RIPPar P F))"
proof -
  let ?E = "ri_chart_env G H c"
  note wp = ri_config_rep_proc[OF cp]
  note wf = ri_config_rep_proc[OF cf]
  note wr = ri_config_rep_proc[OF ri_rep_config[OF cp]]
  have st: "ri_red k ?E T (RIPPar (RIPRep P) F) (RIPPar (RIPPar P (RIPRep P)) F)"
    by (rule ri_red.ActLeft, rule ri_red.Prim, rule ri_prim.Spawn, fact wp, fact wf)
  have a: "ri_sc ?E T (RIPPar (RIPPar P (RIPRep P)) F) (RIPPar P (RIPPar (RIPRep P) F))"
    by (rule ri_sc_par_assoc_wf, fact wp, fact wr, fact wf)
  have b: "ri_sc ?E T (RIPPar P (RIPPar (RIPRep P) F)) (RIPPar (RIPRep P) (RIPPar P F))"
    by (rule ri_sc_par_swap_heads, fact wp, fact wr, fact wf)
  show ?thesis by (rule ri_red.RedCong, rule ri_sc.SCRef, rule ri_config_rep_proc, rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf,
      fact st, rule ri_sc.SCTrans, fact a, fact b)
qed

lemma ri_rep_front_pair:
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPPar P F)) (ri_config_class G H T c (RIPPar Q L))"
proof -
  have a: "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPPar P F)) (ri_config_class G H T c (RIPPar P L))"
    by (rule ri_nwss_equiv_common_par, fact cf, fact cl, fact cp, fact fronts)
  have b: "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPPar L P)) (ri_config_class G H T c (RIPPar L Q))"
    by (rule ri_nwss_equiv_common_par, fact cp, fact cq, fact cl, fact bodies)
  have e1: "ri_config_class G H T c (RIPPar L P) = ri_config_class G H T c (RIPPar P L)"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cl, fact cp, rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cl, rule ri_config_rep_proc, fact cp)
  have e2: "ri_config_class G H T c (RIPPar L Q) = ri_config_class G H T c (RIPPar Q L)"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cl, fact cq, rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cl, rule ri_config_rep_proc, fact cq)
  show ?thesis by (rule ri_nwss_equiv_trans, fact a, fact b[unfolded e1 e2])
qed

text \<open>Strong endpoint theorem: the same replication templates remain
at both endpoints. This is needed when a fresh-input challenge is closed.\<close>
theorem ri_rep_tau_match_components:
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) A"
  shows "\<exists>F' L'. ri_config_rep G H T c F' \<and> ri_config_rep G H T c L' \<and>
    ri_nwss_equiv k G H T (ri_config_class G H T c F') (ri_config_class G H T c L') \<and>
    A = ri_config_class G H T c (RIPPar (RIPRep P) F') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) (ri_config_class G H T c (RIPPar (RIPRep Q) L'))"
proof -
  let ?E = "ri_chart_env G H c"
  note rp = ri_rep_config[OF cp]
  note rq = ri_rep_config[OF cq]
  from ri_sem_tau_rep[OF ri_cpar_rep[OF rp cf], THEN iffD1, OF attack] obtain V where raw: "ri_red k ?E T (RIPPar (RIPRep P) F) V"
    and ae: "A = ri_config_class G H T c V" by (elim exE conjE)
  from ri_rep_raw_split[OF raw] show ?thesis
  proof (elim disjE)
    assume ex: "\<exists>Y. ri_red k ?E T F Y \<and> ri_sc ?E T (RIPPar (RIPRep P) Y) V"
    from ex obtain Y where edge: "ri_red k ?E T F Y" and terminal: "ri_sc ?E T (RIPPar (RIPRep P) Y) V" by (elim exE conjE)
    have cy: "ri_config_rep G H T c Y" by (rule ri_cpar_red_rep, fact cf, fact edge)
    have at: "ri_sem_tau k G H T (ri_config_class G H T c F) (ri_config_class G H T c Y)"
      by (rule ri_sem_tau_rep[THEN iffD2], fact cf, rule exI[where x=Y], rule conjI, fact edge, rule refl)
    from ri_nwss_tau_match[OF ri_nwss_equiv_is_nwss fronts at] obtain Z where run: "ri_sem_tau_star k G H T (ri_config_class G H T c L) Z"
      and rel: "ri_nwss_equiv k G H T (ri_config_class G H T c Y) Z" by (elim exE conjE)
    from ri_sem_tau_star_rep[OF cl, THEN iffD1, OF run] obtain L' where path: "ri_red_star k ?E T L L'"
      and ze: "Z = ri_config_class G H T c L'" by (elim exE conjE)
    have cl': "ri_config_rep G H T c L'" by (rule ri_cpar_star_rep, fact cl, fact path)
    have a: "A = ri_config_class G H T c (RIPPar (RIPRep P) Y)" unfolding ae
      by (rule sym, rule ri_cpar_sc_class, rule ri_cpar_rep, fact rp, fact cy, fact terminal)
    have lifted: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) (ri_config_class G H T c (RIPPar (RIPRep Q) L'))"
      by (rule ri_causal_sem_star_par, fact rq, fact cl, fact cl', fact run[unfolded ze])
    show ?thesis by (rule exI[where x=Y], rule exI[where x=L'], rule conjI, fact cy, rule conjI, fact cl',
      rule conjI, fact rel[unfolded ze], rule conjI, fact a, fact lifted)
  next
    assume sc: "ri_sc ?E T (RIPPar (RIPRep P) (RIPPar P F)) V"
    note cf' = ri_cpar_rep[OF cp cf]
    note cl' = ri_cpar_rep[OF cq cl]
    have rel: "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPPar P F)) (ri_config_class G H T c (RIPPar Q L))"
      by (rule ri_rep_front_pair, fact cp, fact cq, fact cf, fact cl, fact bodies, fact fronts)
    have a: "A = ri_config_class G H T c (RIPPar (RIPRep P) (RIPPar P F))" unfolding ae
      by (rule sym, rule ri_cpar_sc_class, rule ri_cpar_rep, fact rp, fact cf', fact sc)
    have step: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) (ri_config_class G H T c (RIPPar (RIPRep Q) (RIPPar Q L)))"
      by (rule ri_sem_tau_rep[THEN iffD2], rule ri_cpar_rep, fact rq, fact cl,
        rule exI[where x="RIPPar (RIPRep Q) (RIPPar Q L)"], rule conjI, rule ri_rep_spawn_step, fact cq, fact cl, rule refl)
    show ?thesis by (rule exI[where x="RIPPar P F"], rule exI[where x="RIPPar Q L"], rule conjI, fact cf', rule conjI, fact cl',
      rule conjI, fact rel, rule conjI, fact a, rule ri_sem_tau_star_one, fact step)
  qed
qed

end
