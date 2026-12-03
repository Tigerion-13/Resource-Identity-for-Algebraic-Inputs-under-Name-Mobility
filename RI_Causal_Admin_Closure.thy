theory RI_Causal_Admin_Closure
  imports RI_Causal_Parallel_Admin
begin

text \<open>Finite word presentation used solely for the administrative
proof. Every word image is administratively closed if its argument is.
This is a genuine induction on a strict child image: even CProm/Mon,
which uses World then Mon, operates entirely inside the child family.
No Tau, Out, NIn, BOut or VIn matching of the causal family is used.\<close>

definition ri_admin_flip :: "'d ri_nwss_family \<Rightarrow> 'd ri_nwss_family" where
  "ri_admin_flip R G H T X Y \<longleftrightarrow> R G H T Y X"

lemma ri_admin_flip_closed:
  assumes adm: "ri_admin_closed R"
  shows "ri_admin_closed (ri_admin_flip R)"
proof (rule ri_admin_closedI)
  fix G H T X Y assume r: "ri_admin_flip R G H T X Y"
  have r0: "R G H T Y X" by (fact r[unfolded ri_admin_flip_def])
  note parts = ri_admin_parts[OF adm r0]
  have pd: "ri_nwss_pdis_at (ri_admin_flip R) G H T X Y"
    using parts(3) unfolding ri_nwss_pdis_at_def ri_admin_flip_def by blast
  have vd: "ri_nwss_vdis_at (ri_admin_flip R) G H T X Y"
    using parts(4) unfolding ri_nwss_vdis_at_def ri_admin_flip_def by blast
  have mo: "ri_nwss_mon_at (ri_admin_flip R) G H T X Y"
    using parts(5) unfolding ri_nwss_mon_at_def ri_admin_flip_def by blast
  have wo: "ri_nwss_world_at (ri_admin_flip R) G H T X Y"
    using parts(6) unfolding ri_nwss_world_at_def ri_admin_flip_def by blast
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at (ri_admin_flip R) G H T X Y \<and> ri_nwss_vdis_at (ri_admin_flip R) G H T X Y \<and>
    ri_nwss_mon_at (ri_admin_flip R) G H T X Y \<and> ri_nwss_world_at (ri_admin_flip R) G H T X Y"
    by (rule conjI, fact parts(2), rule conjI, fact parts(1), rule conjI, fact pd,
        rule conjI, fact vd, rule conjI, fact mo, fact wo)
qed

datatype ri_causal_tag = RICPar | RICProm | RICSeal | RICSym

fun ri_causal_word :: "'d::fs ri_nwss_family \<Rightarrow> ri_causal_tag list \<Rightarrow> 'd ri_nwss_family" where
  "ri_causal_word R [] = R"
| "ri_causal_word R (RICPar # w) = ri_cpar_image (ri_causal_word R w)"
| "ri_causal_word R (RICProm # w) = ri_nwss_prom_image (ri_causal_word R w)"
| "ri_causal_word R (RICSeal # w) = ri_nwss_seal_image (ri_causal_word R w)"
| "ri_causal_word R (RICSym # w) = ri_admin_flip (ri_causal_word R w)"

lemma ri_causal_word_admin:
  assumes adm: "ri_admin_closed R"
  shows "ri_admin_closed (ri_causal_word R w)"
proof (induction w)
  case Nil
  show ?case unfolding ri_causal_word.simps by (fact adm)
next
  case (Cons a w)
  have child: "ri_admin_closed (ri_causal_word R w)" by (fact Cons.IH)
  show ?case
  proof (cases a)
    case RICPar
    show ?thesis unfolding RICPar ri_causal_word.simps by (rule ri_admin_par_image, fact child)
  next
    case RICProm
    show ?thesis unfolding RICProm ri_causal_word.simps by (rule ri_admin_prom_image, fact child)
  next
    case RICSeal
    show ?thesis unfolding RICSeal ri_causal_word.simps by (rule ri_admin_seal_image, fact child)
  next
    case RICSym
    show ?thesis unfolding RICSym ri_causal_word.simps by (rule ri_admin_flip_closed, fact child)
  qed
qed

lemma ri_causal_word_intro:
  assumes adm: "ri_admin_closed R" and r: "ri_causal_word R w G H T X Y"
  shows "ri_causal R G H T X Y"
  using r
proof (induction w arbitrary: G H T X Y)
  case Nil
  have rel: "R G H T X Y" by (fact Nil.prems[unfolded ri_causal_word.simps])
  show ?case by (rule ri_causal.CBase, fact rel, rule ri_admin_parts(1), fact adm, fact rel,
      rule ri_admin_parts(2), fact adm, fact rel)
next
  case (Cons a w)
  show ?case
  proof (cases a)
    case RICPar
    have at: "ri_cpar_image (ri_causal_word R w) G H T X Y"
      by (fact Cons.prems[unfolded RICPar ri_causal_word.simps])
    from at obtain c F P Q where f: "ri_config_rep G H T c F" and p: "ri_config_rep G H T c P"
      and q: "ri_config_rep G H T c Q" and rel: "ri_causal_word R w G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
      and xe: "X = ri_config_class G H T c (RIPPar F P)" and ye: "Y = ri_config_class G H T c (RIPPar F Q)"
      unfolding ri_cpar_image_def by (elim exE conjE)
    show ?thesis unfolding xe ye by (rule ri_causal.CPar, rule Cons.IH, fact rel, fact p, fact q, fact f)
  next
    case RICProm
    have at: "ri_nwss_prom_image (ri_causal_word R w) G H T X Y"
      by (fact Cons.prems[unfolded RICProm ri_causal_word.simps])
    from at show ?thesis unfolding ri_nwss_prom_image_def
      by (blast intro: Cons.IH ri_causal.CProm)
  next
    case RICSeal
    have at: "ri_nwss_seal_image (ri_causal_word R w) G H T X Y"
      by (fact Cons.prems[unfolded RICSeal ri_causal_word.simps])
    from at show ?thesis unfolding ri_nwss_seal_image_def
      by (blast intro: Cons.IH ri_causal.CSeal)
  next
    case RICSym
    have at: "ri_causal_word R w G H T Y X"
      by (fact Cons.prems[unfolded RICSym ri_causal_word.simps ri_admin_flip_def])
    show ?thesis by (rule ri_causal.CSym, rule Cons.IH, fact at)
  qed
qed


lemma ri_causal_word_ex_sym:
  assumes ex: "\<exists>w. ri_causal_word R w G H T X Y"
  shows "\<exists>w. ri_causal_word R w G H T Y X"
proof -
  from ex obtain w where r: "ri_causal_word R w G H T X Y" by (elim exE)
  show ?thesis by (rule exI[where x="RICSym # w"], unfold ri_causal_word.simps ri_admin_flip_def, fact r)
qed

lemma ri_causal_word_ex_par:
  assumes ex: "\<exists>w. ri_causal_word R w G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and p: "ri_config_rep G H T c P" and q: "ri_config_rep G H T c Q" and f: "ri_config_rep G H T c F"
  shows "\<exists>w. ri_causal_word R w G H T (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
proof -
  from ex obtain w where r: "ri_causal_word R w G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)" by (elim exE)
  show ?thesis by (rule exI[where x="RICPar # w"], unfold ri_causal_word.simps,
      rule ri_cpar_imageI, fact f, fact p, fact q, fact r)
qed

lemma ri_causal_word_ex_prom:
  assumes ex: "\<exists>w. ri_causal_word R w (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "\<exists>w. ri_causal_word R w G (H(h := Some K)) T U V"
proof -
  from ex obtain w where r: "ri_causal_word R w (G(n := Some K)) H T X Y" by (elim exE)
  show ?thesis by (rule exI[where x="RICProm # w"], unfold ri_causal_word.simps,
      rule ri_nwss_prom_imageI, fact r, fact px, fact py)
qed

lemma ri_causal_word_ex_seal:
  assumes ex: "\<exists>w. ri_causal_word R w G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "\<exists>w. ri_causal_word R w G H T U V"
proof -
  from ex obtain w where r: "ri_causal_word R w G (H(h := Some K)) T X Y" by (elim exE)
  show ?thesis by (rule exI[where x="RICSeal # w"], unfold ri_causal_word.simps,
      rule ri_nwss_seal_imageI, fact r, fact sx, fact sy)
qed

lemma ri_causal_word_exists:
  assumes r: "ri_causal R G H T X Y"
  shows "\<exists>w. ri_causal_word R w G H T X Y"
  using r
proof (induction rule: ri_causal.induct)
  case CBase
  show ?case by (rule exI[where x="[]"], unfold ri_causal_word.simps, fact CBase.hyps(1))
next
  case CSym
  show ?case by (rule ri_causal_word_ex_sym, fact CSym.IH)
next
  case CPar
  show ?case by (rule ri_causal_word_ex_par, fact CPar.IH, fact CPar.hyps(2), fact CPar.hyps(3), fact CPar.hyps(4))
next
  case CProm
  show ?case by (rule ri_causal_word_ex_prom, fact CProm.IH, fact CProm.hyps(2), fact CProm.hyps(3))
next
  case CSeal
  show ?case by (rule ri_causal_word_ex_seal, fact CSeal.IH, fact CSeal.hyps(2), fact CSeal.hyps(3))
qed

lemma ri_causal_word_characterization:
  assumes adm: "ri_admin_closed R"
  shows "ri_causal R G H T X Y \<longleftrightarrow> (\<exists>w. ri_causal_word R w G H T X Y)"
proof (rule iffI)
  assume rel: "ri_causal R G H T X Y"
  show "\<exists>w. ri_causal_word R w G H T X Y"
    by (rule ri_causal_word_exists, fact rel)
next
  assume ex: "\<exists>w. ri_causal_word R w G H T X Y"
  from ex obtain w where rw: "ri_causal_word R w G H T X Y"
    by (elim exE)
  show "ri_causal R G H T X Y"
    by (rule ri_causal_word_intro[OF adm rw])
qed

text \<open>All four administrative obligations for the full five-constructor
causal family, without any of its action matching. Endpoint inclusion
uses the actual word witness; it is not a postulated context rule.\<close>
theorem ri_causal_admin_closed:
  assumes adm: "ri_admin_closed R"
  shows "ri_admin_closed (ri_causal R)"
proof (rule ri_admin_closedI)
  fix G H T X Y assume r: "ri_causal R G H T X Y"
  from ri_causal_word_exists[OF r] obtain w where rw: "ri_causal_word R w G H T X Y" by (elim exE)
  have aw: "ri_admin_closed (ri_causal_word R w)" by (rule ri_causal_word_admin, fact adm)
  note parts = ri_admin_parts[OF aw rw]
  have incl: "\<And>J L U A B. ri_causal_word R w J L U A B \<Longrightarrow> ri_causal R J L U A B"
  proof -
    fix J L U A B
    assume rel: "ri_causal_word R w J L U A B"
    show "ri_causal R J L U A B"
      by (rule ri_causal_word_intro[OF adm rel])
  qed
  have pdis: "ri_nwss_pdis_at (ri_causal R) G H T X Y"
    by (rule ri_nwss_pdis_mono[where R="ri_causal_word R w"], erule incl, fact parts(3))
  have vdis: "ri_nwss_vdis_at (ri_causal R) G H T X Y"
    by (rule ri_nwss_vdis_mono[where R="ri_causal_word R w"], erule incl, fact parts(4))
  have mon: "ri_nwss_mon_at (ri_causal R) G H T X Y"
    by (rule ri_nwss_mon_mono[where R="ri_causal_word R w"], erule incl, fact parts(5))
  have world: "ri_nwss_world_at (ri_causal R) G H T X Y"
    by (rule ri_nwss_world_mono[where R="ri_causal_word R w"], erule incl, fact parts(6))
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at (ri_causal R) G H T X Y \<and> ri_nwss_vdis_at (ri_causal R) G H T X Y \<and>
    ri_nwss_mon_at (ri_causal R) G H T X Y \<and> ri_nwss_world_at (ri_causal R) G H T X Y"
    by (rule conjI, fact parts(1), rule conjI, fact parts(2), rule conjI, fact pdis,
        rule conjI, fact vdis, rule conjI, fact mon, fact world)
qed

corollary ri_causal_nwss_admin:
  assumes nw: "ri_nwss k R" and r: "ri_causal R G H T X Y"
  shows "ri_nwss_pdis_at (ri_causal R) G H T X Y"
    "ri_nwss_vdis_at (ri_causal R) G H T X Y"
    "ri_nwss_mon_at (ri_causal R) G H T X Y"
    "ri_nwss_world_at (ri_causal R) G H T X Y"
proof -
  have adm: "ri_admin_closed (ri_causal R)" by (rule ri_causal_admin_closed, rule ri_nwss_admin_closed, fact nw)
  show "ri_nwss_pdis_at (ri_causal R) G H T X Y" by (rule ri_admin_parts(3), fact adm, fact r)
  show "ri_nwss_vdis_at (ri_causal R) G H T X Y" by (rule ri_admin_parts(4), fact adm, fact r)
  show "ri_nwss_mon_at (ri_causal R) G H T X Y" by (rule ri_admin_parts(5), fact adm, fact r)
  show "ri_nwss_world_at (ri_causal R) G H T X Y" by (rule ri_admin_parts(6), fact adm, fact r)
qed

end
