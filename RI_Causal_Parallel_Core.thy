theory RI_Causal_Parallel_Core
  imports RI_NWSS_Finite_Unary
begin

text \<open>Common parallel on an actual shared chart. Both the spectator and
both endpoints are typed. Rechart the spectator together with the two
endpoints, never keep its concrete handle names fixed across a refresh.\<close>
lemma ri_cpar_rep:
  assumes f: "ri_config_rep G H T c F" and p: "ri_config_rep G H T c P"
  shows "ri_config_rep G H T c (RIPPar F P)"
proof -
  note wf = ri_config_rep_proc[OF f]
  note fin = ri_proc_wf_finite[OF wf]
  show ?thesis unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact f, rule conjI,
        rule ri_config_rep_chart, fact f, rule ri_proc_wf.WFPar,
        fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact wf,
        rule ri_config_rep_proc, fact p)
qed

lemma ri_cpar_representative:
  assumes cp: "ri_config_rep G H T c P" and cf: "ri_config_rep G H T c F"
    and cq: "ri_config_rep G H T c Q"
    and eq: "ri_config_class G H T c P = ri_config_class G H T c Q"
  shows "ri_config_class G H T c (RIPPar F P) = ri_config_class G H T c (RIPPar F Q)"
proof -
  have orb: "ri_config_orbit G H T c P c Q"
    by (rule ri_config_class_eq[THEN iffD1], fact cp, fact cq, fact eq)
  have sc: "ri_sc (ri_chart_env G H c) T P Q" by (rule ri_config_orbit_same_chart, fact orb)
  have joined: "ri_sc (ri_chart_env G H c) T (RIPPar F P) (RIPPar F Q)"
    by (rule ri_sc_par_right, rule ri_config_rep_proc, fact cf, fact sc)
  show ?thesis by (rule ri_config_class_eq[THEN iffD2], rule ri_cpar_rep, fact cf, fact cp,
      rule ri_cpar_rep, fact cf, fact cq, rule ri_config_orbit_sc,
      rule ri_cpar_rep, fact cf, fact cp, fact joined)
qed

lemma ri_cpar_refresh:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and chart: "ri_chart_ok G H d" and move: "ri_chart_refresh G H T c d p"
  shows "ri_config_rep G H T d (p \<bullet> F)"
    and "ri_config_rep G H T d (p \<bullet> P)"
    and "ri_config_class G H T c P = ri_config_class G H T d (p \<bullet> P)"
    and "ri_config_class G H T c (RIPPar F P) =
         ri_config_class G H T d (RIPPar (p \<bullet> F) (p \<bullet> P))"
proof -
  have fo: "ri_config_orbit G H T c F d (p \<bullet> F)"
    by (rule ri_config_refresh_rep, fact cf, fact chart, fact move)
  have po: "ri_config_orbit G H T c P d (p \<bullet> P)"
    by (rule ri_config_refresh_rep, fact cp, fact chart, fact move)
  show df: "ri_config_rep G H T d (p \<bullet> F)" by (rule ri_config_orbit_rep(2), fact fo)
  show dp: "ri_config_rep G H T d (p \<bullet> P)" by (rule ri_config_orbit_rep(2), fact po)
  show "ri_config_class G H T c P = ri_config_class G H T d (p \<bullet> P)"
    by (rule ri_config_class_eq[THEN iffD2], fact cp, fact dp, fact po)
  have both: "ri_config_rep G H T c (RIPPar F P)" by (rule ri_cpar_rep, fact cf, fact cp)
  have bo: "ri_config_orbit G H T c (RIPPar F P) d (p \<bullet> RIPPar F P)"
    by (rule ri_config_refresh_rep, fact both, fact chart, fact move)
  have bo': "ri_config_orbit G H T c (RIPPar F P) d (RIPPar (p \<bullet> F) (p \<bullet> P))"
    by (fact bo[unfolded ri_proc.perm_simps])
  show "ri_config_class G H T c (RIPPar F P) = ri_config_class G H T d (RIPPar (p \<bullet> F) (p \<bullet> P))"
    by (rule ri_config_class_eq[THEN iffD2], fact both, rule ri_cpar_rep, fact df, fact dp, fact bo')
qed

text \<open>Actual five constructors of B.79. The Base premise is typed
explicitly, redundant for an NWSS family. No NWSS or coinductive rule is
asserted for this new inductive relation.\<close>
inductive ri_causal :: "'d::fs ri_nwss_family \<Rightarrow> 'd ri_nwss_family" for R where
  CBase: "R G H T X Y \<Longrightarrow> X \<in> ri_config_carrier G H T \<Longrightarrow> Y \<in> ri_config_carrier G H T \<Longrightarrow>
    ri_causal R G H T X Y"
| CSym: "ri_causal R G H T X Y \<Longrightarrow> ri_causal R G H T Y X"
| CPar: "ri_causal R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q) \<Longrightarrow>
    ri_config_rep G H T c P \<Longrightarrow> ri_config_rep G H T c Q \<Longrightarrow> ri_config_rep G H T c F \<Longrightarrow>
    ri_causal R G H T (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
| CProm: "ri_causal R (G(n := Some K)) H T X Y \<Longrightarrow> ri_promotion G H T n h K X U \<Longrightarrow>
    ri_promotion G H T n h K Y V \<Longrightarrow> ri_causal R G (H(h := Some K)) T U V"
| CSeal: "ri_causal R G (H(h := Some K)) T X Y \<Longrightarrow> ri_handle_seal G H T h K X U \<Longrightarrow>
    ri_handle_seal G H T h K Y V \<Longrightarrow> ri_causal R G H T U V"

lemma ri_causal_carriers:
  assumes r: "ri_causal R G H T X Y"
  shows "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
  using r
proof (induction rule: ri_causal.induct)
  case CBase
  show ?case by (rule conjI, fact CBase.hyps(2), fact CBase.hyps(3))
next
  case CSym
  then show ?case by blast
next
  case CPar
  show ?case by (rule conjI, rule ri_config_class_member, rule ri_cpar_rep,
      fact CPar.hyps(4), fact CPar.hyps(2), rule ri_config_class_member,
      rule ri_cpar_rep, fact CPar.hyps(4), fact CPar.hyps(3))
next
  case CProm
  show ?case by (rule conjI, rule ri_promotion_carriers(2), fact CProm.hyps(2),
      rule ri_promotion_carriers(2), fact CProm.hyps(3))
next
  case CSeal
  show ?case by (rule conjI, rule ri_handle_seal_target, fact CSeal.hyps(2),
      rule ri_handle_seal_target, fact CSeal.hyps(3))
qed

lemma ri_causal_base_nwss:
  assumes nw: "ri_nwss k R" and rel: "R G H T X Y"
  shows "ri_causal R G H T X Y"
  by (rule ri_causal.CBase, fact rel, rule ri_nwss_parts(1), fact nw, fact rel,
      rule ri_nwss_parts(2), fact nw, fact rel)

text \<open>One common-spectator image; no matching is asserted by its definition.\<close>
definition ri_cpar_image :: "'d::fs ri_nwss_family \<Rightarrow> 'd ri_nwss_family" where
  "ri_cpar_image R G H T U V \<longleftrightarrow> (\<exists>c F P Q.
    ri_config_rep G H T c F \<and> ri_config_rep G H T c P \<and> ri_config_rep G H T c Q \<and>
    R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q) \<and>
    U = ri_config_class G H T c (RIPPar F P) \<and> V = ri_config_class G H T c (RIPPar F Q))"

lemma ri_cpar_imageI:
  assumes f: "ri_config_rep G H T c F" and p: "ri_config_rep G H T c P" and q: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
  unfolding ri_cpar_image_def
  by (rule exI[where x=c], rule exI[where x=F], rule exI[where x=P], rule exI[where x=Q],
      rule conjI, fact f, rule conjI, fact p, rule conjI, fact q, rule conjI, fact rel, rule conjI, rule refl, rule refl)

lemma ri_cpar_image_causal:
  assumes h: "ri_cpar_image (ri_causal R) G H T X Y"
  shows "ri_causal R G H T X Y"
  using h unfolding ri_cpar_image_def by (blast intro: ri_causal.CPar)

end
