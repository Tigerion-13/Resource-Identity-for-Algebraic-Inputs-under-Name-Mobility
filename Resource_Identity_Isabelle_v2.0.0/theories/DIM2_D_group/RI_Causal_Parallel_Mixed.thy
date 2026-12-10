theory RI_Causal_Parallel_Mixed
  imports RI_NWSS_Finite_Unary
begin

section \<open>Causal Parallel Core\<close>

(* Source theory: RI_Causal_Parallel_Core (v1.1.0). Original body follows. *)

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
inductive ri_causal :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nwss_family" for R where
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
definition ri_cpar_image :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nwss_family" where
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


section \<open>Causal Admin Core\<close>

(* Source theory: RI_Causal_Admin_Core (v1.1.0). Original body follows. *)

text \<open>Only the administrative part of NWSS, on typed carriers. It does
not assume any of the five action fields or even symmetry.\<close>
definition ri_admin_closed :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> bool" where
  "ri_admin_closed R \<longleftrightarrow> (\<forall>G H T X Y. R G H T X Y \<longrightarrow>
    X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at R G H T X Y \<and> ri_nwss_vdis_at R G H T X Y \<and>
    ri_nwss_mon_at R G H T X Y \<and> ri_nwss_world_at R G H T X Y)"

lemma ri_admin_parts:
  assumes adm: "ri_admin_closed R" and rel: "R G H T X Y"
  shows "X \<in> ri_config_carrier G H T" "Y \<in> ri_config_carrier G H T"
    "ri_nwss_pdis_at R G H T X Y" "ri_nwss_vdis_at R G H T X Y"
    "ri_nwss_mon_at R G H T X Y" "ri_nwss_world_at R G H T X Y"
  using adm rel unfolding ri_admin_closed_def by blast+

lemma ri_admin_closedI:
  assumes fields: "\<And>G H T X Y. R G H T X Y \<Longrightarrow>
    X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at R G H T X Y \<and> ri_nwss_vdis_at R G H T X Y \<and>
    ri_nwss_mon_at R G H T X Y \<and> ri_nwss_world_at R G H T X Y"
  shows "ri_admin_closed R"
  unfolding ri_admin_closed_def by (intro allI impI, rule fields, assumption)

lemma ri_nwss_admin_closed:
  assumes nw: "ri_nwss k R"
  shows "ri_admin_closed R"
proof (rule ri_admin_closedI)
  fix G H T X Y assume r: "R G H T X Y"
  note typed = ri_nwss_parts(1,2)[OF nw r]
  note fields = ri_nwss_obligations_parts[OF ri_nwss_parts(4)[OF nw r]]
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at R G H T X Y \<and> ri_nwss_vdis_at R G H T X Y \<and>
    ri_nwss_mon_at R G H T X Y \<and> ri_nwss_world_at R G H T X Y"
    by (rule conjI, fact typed(1), rule conjI, fact typed(2), rule conjI, fact fields(6),
      rule conjI, fact fields(7), rule conjI, fact fields(8), fact fields(9))
qed

lemma ri_admin_world_apply:
  assumes family_at: "ri_admin_closed R" and rel_at: "R G H T X Y"
    and ax: "ri_world_action G H T J L f g X U" and ay: "ri_world_action G H T J L f g Y V"
  shows "R J L T U V"
proof -
  have field_at: "ri_nwss_world_at R G H T X Y" by (rule ri_admin_parts(6), fact family_at, fact rel_at)
  show ?thesis using field_at ax ay unfolding ri_nwss_world_at_def by blast
qed

lemma ri_admin_mon_apply:
  assumes family_at: "ri_admin_closed R" and rel_at: "R G H T X Y"
    and ax: "ri_public_extension G H T J X U" and ay: "ri_public_extension G H T J Y V"
  shows "R J H T U V"
proof -
  have field_at: "ri_nwss_mon_at R G H T X Y" by (rule ri_admin_parts(5), fact family_at, fact rel_at)
  show ?thesis using field_at ax ay unfolding ri_nwss_mon_at_def by blast
qed

lemma ri_admin_prom_pdis_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_pdis_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J a L b A B
  assume env_at: "G = J(a := Some L)"
    and dx: "ri_public_discharge J (H(h := Some K)) T a L b U A"
    and dy: "ri_public_discharge J (H(h := Some K)) T a L b V B"
  obtain A0 where da: "ri_public_discharge (J(n := Some K)) H T a L b X A0"
    and pa: "ri_promotion J H T n h K A0 A"
    using ri_prom_public_discharge_pull[OF px env_at dx] by (elim exE conjE)
  obtain B0 where db: "ri_public_discharge (J(n := Some K)) H T a L b Y B0"
    and pb: "ri_promotion J H T n h K B0 B"
    using ri_prom_public_discharge_pull[OF py env_at dy] by (elim exE conjE)
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have nf_at: "n \<notin> insert a (dom J)" by (fact nf[unfolded env_at ri_scope_dom_update])
  have an: "a \<noteq> n" using nf_at by auto
  have comm_at: "G(n := Some K) = (J(n := Some K))(a := Some L)"
    unfolding env_at by (rule ri_prom_distinct_updates, fact an)
  have field_at: "ri_nwss_pdis_at R (G(n := Some K)) H T X Y"
    by (rule ri_admin_parts(3), fact family_at, fact rel_at)
  have rel_end: "R (J(n := Some K)) H T A0 B0"
    using field_at comm_at da db unfolding ri_nwss_pdis_at_def by blast
  show "ri_nwss_prom_image R J (H(h := Some K)) T A B"
    by (rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pb)
qed

lemma ri_admin_prom_vdis_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_vdis_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix E x D v A B
  assume env_at: "T = E(x := Some D)"
    and dx: "ri_value_discharge G (H(h := Some K)) E x D v U A"
    and dy: "ri_value_discharge G (H(h := Some K)) E x D v V B"
  obtain A0 where da: "ri_value_discharge (G(n := Some K)) H E x D v X A0"
    and pa: "ri_promotion G H E n h K A0 A"
    using ri_prom_value_discharge_pull[OF px env_at dx] by (elim exE conjE)
  obtain B0 where db: "ri_value_discharge (G(n := Some K)) H E x D v Y B0"
    and pb: "ri_promotion G H E n h K B0 B"
    using ri_prom_value_discharge_pull[OF py env_at dy] by (elim exE conjE)
  have field_at: "ri_nwss_vdis_at R (G(n := Some K)) H T X Y"
    by (rule ri_admin_parts(4), fact family_at, fact rel_at)
  have rel_end: "R (G(n := Some K)) H E A0 B0"
    using field_at env_at da db unfolding ri_nwss_vdis_at_def by blast
  show "ri_nwss_prom_image R G (H(h := Some K)) E A B"
    by (rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pb)
qed

lemma ri_admin_prom_mon_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_mon_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J A B assume ext_x: "ri_public_extension G (H(h := Some K)) T J U A"
    and ext_y: "ri_public_extension G (H(h := Some K)) T J V B"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have ext_at: "ri_ctx_extends G J" by (fact ext_x[unfolded ri_public_extension_def, THEN conjunct1])
  have fin_at: "finite (dom J)" by (fact ext_x[unfolded ri_public_extension_def, THEN conjunct2, THEN conjunct1])
  have atoms_at: "finite (atom ` dom J)" by (rule finite_imageI, fact fin_at)
  obtain m :: ri_name where atom_at: "atom m \<notin> atom ` dom J" by (rule obtain_at_base[OF atoms_at])
  have mf: "m \<notin> dom J" using atom_at by auto
  have xc: "X \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_promotion_carriers(1), fact px)
  have yc: "Y \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_promotion_carriers(1), fact py)
  have ex_x: "\<exists>U0 X1 X2 A0. ri_promotion G H T n h K X U0 \<and>
    ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id X X1 \<and>
    ri_public_extension G (H(h := Some K)) T J U0 A0 \<and>
    ri_public_extension (G(m := Some K)) H T (J(m := Some K)) X1 X2 \<and>
    ri_promotion J H T m h K X2 A0"
    by (rule ri_promotion_extension_square_total, fact xc, fact nf, fact hf, fact ext_at, fact fin_at, fact mf)
  from ex_x obtain U0 X1 X2 A0 where px0: "ri_promotion G H T n h K X U0"
    and iso_x: "ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id X X1"
    and ex0: "ri_public_extension G (H(h := Some K)) T J U0 A0"
    and ex1_at: "ri_public_extension (G(m := Some K)) H T (J(m := Some K)) X1 X2"
    and px2: "ri_promotion J H T m h K X2 A0" by (elim exE conjE)
  have ex_y: "\<exists>V0 Y1 Y2 B0. ri_promotion G H T n h K Y V0 \<and>
    ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id Y Y1 \<and>
    ri_public_extension G (H(h := Some K)) T J V0 B0 \<and>
    ri_public_extension (G(m := Some K)) H T (J(m := Some K)) Y1 Y2 \<and>
    ri_promotion J H T m h K Y2 B0"
    by (rule ri_promotion_extension_square_total, fact yc, fact nf, fact hf, fact ext_at, fact fin_at, fact mf)
  from ex_y obtain V0 Y1 Y2 B0 where py0: "ri_promotion G H T n h K Y V0"
    and iso_y: "ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id Y Y1"
    and ey0: "ri_public_extension G (H(h := Some K)) T J V0 B0"
    and ey1_at: "ri_public_extension (G(m := Some K)) H T (J(m := Some K)) Y1 Y2"
    and py2: "ri_promotion J H T m h K Y2 B0" by (elim exE conjE)
  have ueq: "U0 = U" by (rule ri_promotion_unique, fact px0, fact px)
  have veq: "V0 = V" by (rule ri_promotion_unique, fact py0, fact py)
  have aeq: "A0 = A" by (rule ri_public_extension_unique, fact ex0[unfolded ueq], fact ext_x)
  have beq: "B0 = B" by (rule ri_public_extension_unique, fact ey0[unfolded veq], fact ext_y)
  have middle_at: "R (G(m := Some K)) H T X1 Y1" by (rule ri_admin_world_apply, fact family_at, fact rel_at, fact iso_x, fact iso_y)
  have final_at: "R (J(m := Some K)) H T X2 Y2" by (rule ri_admin_mon_apply, fact family_at, fact middle_at, fact ex1_at, fact ey1_at)
  show "ri_nwss_prom_image R J (H(h := Some K)) T A B"
    by (rule ri_nwss_prom_imageI, fact final_at, fact px2[unfolded aeq], fact py2[unfolded beq])
qed

lemma ri_admin_prom_world_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_world_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J M f g A B
  assume ax: "ri_world_action G (H(h := Some K)) T J M f g U A"
    and ay: "ri_world_action G (H(h := Some K)) T J M f g V B"
  have ac: "A \<in> ri_config_carrier J M T" by (rule ri_world_action_target, fact ax)
  from ac obtain c P where cp: "ri_config_rep J M T c P" unfolding ri_config_carrier_def mem_Collect_eq by blast
  have fin_at: "finite (dom J)" by (rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have atoms_at: "finite (atom ` dom J)" by (rule finite_imageI, fact fin_at)
  obtain m :: ri_name where atom_at: "atom m \<notin> atom ` dom J" by (rule obtain_at_base[OF atoms_at])
  have mf: "m \<notin> dom J" using atom_at by auto
  let ?L = "M(g h := None)"
  obtain A0 where ax0: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) ?L (f(n := m)) g X A0"
    and pa: "ri_promotion J ?L T m (g h) K A0 A"
    using ri_prom_world_pull[OF px ax mf] by (elim exE conjE)
  obtain B0 where ay0: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) ?L (f(n := m)) g Y B0"
    and pb: "ri_promotion J ?L T m (g h) K B0 B"
    using ri_prom_world_pull[OF py ay mf] by (elim exE conjE)
  have end_rel: "R (J(m := Some K)) ?L T A0 B0"
    by (rule ri_admin_world_apply, fact family_at, fact rel_at, fact ax0, fact ay0)
  have iso_at: "ri_world_iso G (H(h := Some K)) J M f g" by (fact ax[unfolded ri_world_action_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have recover_at: "(?L(g h := Some K)) = M" by (rule ri_prom_world_remove_handle(3), fact iso_at, fact hf)
  have result_at: "ri_nwss_prom_image R J (?L(g h := Some K)) T A B"
    by (rule ri_nwss_prom_imageI, fact end_rel, fact pa, fact pb)
  show "ri_nwss_prom_image R J M T A B" by (fact result_at[unfolded recover_at])
qed

lemma ri_admin_seal_pdis_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_pdis_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J n L b A B
  assume env_at: "G = J(n := Some L)" and dx: "ri_public_discharge J H T n L b U A"
    and dy: "ri_public_discharge J H T n L b V B"
  let ?H = "H(h := Some K)"
  have xc: "X \<in> ri_config_carrier G ?H T" by (rule ri_admin_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G ?H T" by (rule ri_admin_parts(2), fact family_at, fact rel_at)
  from ri_seal_public_discharge_pull[OF sx[unfolded env_at] dx xc[unfolded env_at]] obtain A0 where da: "ri_public_discharge J ?H T n L b X A0"
    and sa: "ri_handle_seal J H T h K A0 A" by (elim exE conjE)
  from ri_seal_public_discharge_pull[OF sy[unfolded env_at] dy yc[unfolded env_at]] obtain B0 where db: "ri_public_discharge J ?H T n L b Y B0"
    and sb: "ri_handle_seal J H T h K B0 B" by (elim exE conjE)
  have field_at: "ri_nwss_pdis_at R G ?H T X Y" by (rule ri_admin_parts(3), fact family_at, fact rel_at)
  have rel_end: "R J ?H T A0 B0" using field_at env_at da db unfolding ri_nwss_pdis_at_def by blast
  show "ri_nwss_seal_image R J H T A B" by (rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sb)
qed

lemma ri_admin_seal_vdis_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_vdis_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix E x D v A B
  assume env_at: "T = E(x := Some D)" and dx: "ri_value_discharge G H E x D v U A"
    and dy: "ri_value_discharge G H E x D v V B"
  let ?H = "H(h := Some K)"
  have xc: "X \<in> ri_config_carrier G ?H T" by (rule ri_admin_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G ?H T" by (rule ri_admin_parts(2), fact family_at, fact rel_at)
  from ri_seal_value_discharge_pull[OF sx[unfolded env_at] dx xc[unfolded env_at]] obtain A0 where da: "ri_value_discharge G ?H E x D v X A0"
    and sa: "ri_handle_seal G H E h K A0 A" by (elim exE conjE)
  from ri_seal_value_discharge_pull[OF sy[unfolded env_at] dy yc[unfolded env_at]] obtain B0 where db: "ri_value_discharge G ?H E x D v Y B0"
    and sb: "ri_handle_seal G H E h K B0 B" by (elim exE conjE)
  have field_at: "ri_nwss_vdis_at R G ?H T X Y" by (rule ri_admin_parts(4), fact family_at, fact rel_at)
  have rel_end: "R G ?H E A0 B0" using field_at env_at da db unfolding ri_nwss_vdis_at_def by blast
  show "ri_nwss_seal_image R G H E A B" by (rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sb)
qed

lemma ri_admin_seal_mon_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_mon_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J A B assume ax: "ri_public_extension G H T J U A" and ay: "ri_public_extension G H T J V B"
  let ?H = "H(h := Some K)"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have ext: "ri_ctx_extends G J" by (fact ax[unfolded ri_public_extension_def, THEN conjunct1])
  have fj: "finite (dom J)" by (fact ax[unfolded ri_public_extension_def, THEN conjunct2, THEN conjunct1])
  have xc: "X \<in> ri_config_carrier G ?H T" by (rule ri_admin_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G ?H T" by (rule ri_admin_parts(2), fact family_at, fact rel_at)
  from ri_public_extension_total[OF xc ext fj] obtain A0 where ex_at: "ri_public_extension G ?H T J X A0" by (elim exE)
  from ri_public_extension_total[OF yc ext fj] obtain B0 where ey_at: "ri_public_extension G ?H T J Y B0" by (elim exE)
  have ac: "A0 \<in> ri_config_carrier J ?H T" by (rule ri_public_extension_target, fact ex_at)
  have bc: "B0 \<in> ri_config_carrier J ?H T" by (rule ri_public_extension_target, fact ey_at)
  from ri_handle_seal_total[OF hf ac] obtain A' where sa: "ri_handle_seal J H T h K A0 A'" by (elim exE)
  from ri_handle_seal_total[OF hf bc] obtain B' where sb: "ri_handle_seal J H T h K B0 B'" by (elim exE)
  have eq_a: "A = A'" by (rule ri_seal_extension_naturality, fact sx, fact ex_at, fact ax, fact sa)
  have eq_b: "B = B'" by (rule ri_seal_extension_naturality, fact sy, fact ey_at, fact ay, fact sb)
  have rel_end: "R J ?H T A0 B0" by (rule ri_admin_mon_apply, fact family_at, fact rel_at, fact ex_at, fact ey_at)
  show "ri_nwss_seal_image R J H T A B" unfolding eq_a eq_b
    by (rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sb)
qed

lemma ri_admin_seal_world_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J L f g A B
  assume ax: "ri_world_action G H T J L f g U A"
    and ay: "ri_world_action G H T J L f g V B"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have iso_at: "ri_world_iso G H J L f g" by (fact ax[unfolded ri_world_action_def, THEN conjunct1])
  have ac: "A \<in> ri_config_carrier J L T" by (rule ri_world_action_target, fact ax)
  from ac obtain c P where cp: "ri_config_rep J L T c P" unfolding ri_config_carrier_def mem_Collect_eq by blast
  have fin_at: "finite (dom L)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have atoms_at: "finite (atom ` dom L)" by (rule finite_imageI, fact fin_at)
  obtain j :: ri_handle where atom_at: "atom j \<notin> atom ` dom L" by (rule obtain_at_base[OF atoms_at])
  have jf: "j \<notin> dom L" using atom_at by auto
  have iso_big: "ri_world_iso G (H(h := Some K)) J (L(j := Some K)) f (g(h := j))"
    by (rule ri_world_iso_handle_update, fact iso_at, fact hf, fact jf)
  have xc: "X \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_admin_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_admin_parts(2), fact family_at, fact rel_at)
  have ex_x: "\<exists>X'. ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) X X'"
    by (rule ri_world_action_total, fact iso_big, fact xc)
  from ex_x obtain X' where xact: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) X X'" by (elim exE)
  have ex_y: "\<exists>Y'. ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y Y'"
    by (rule ri_world_action_total, fact iso_big, fact yc)
  from ex_y obtain Y' where yact: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y Y'" by (elim exE)
  have rel_new: "R J (L(j := Some K)) T X' Y'"
    by (rule ri_admin_world_apply, fact family_at, fact rel_at, fact xact, fact yact)
  have ex_a: "\<exists>A'. ri_handle_seal J L T j K X' A'"
    by (rule ri_handle_seal_total, fact jf, rule ri_world_action_target, fact xact)
  from ex_a obtain A' where sa: "ri_handle_seal J L T j K X' A'" by (elim exE)
  have ex_b: "\<exists>B'. ri_handle_seal J L T j K Y' B'"
    by (rule ri_handle_seal_total, fact jf, rule ri_world_action_target, fact yact)
  from ex_b obtain B' where sb: "ri_handle_seal J L T j K Y' B'" by (elim exE)
  have eq_a: "A = A'" by (rule ri_seal_world_naturality, fact sx, fact xact, fact ax, fact sa)
  have eq_b: "B = B'" by (rule ri_seal_world_naturality, fact sy, fact yact, fact ay, fact sb)
  show "ri_nwss_seal_image R J L T A B" unfolding eq_a eq_b
    by (rule ri_nwss_seal_imageI, fact rel_new, fact sa, fact sb)
qed

lemma ri_admin_prom_image:
  assumes family_at: "ri_admin_closed R"
  shows "ri_admin_closed (ri_nwss_prom_image R)"
proof (rule ri_admin_closedI)
  fix G H T U V assume pair_at: "ri_nwss_prom_image R G H T U V"
  show "U \<in> ri_config_carrier G H T \<and> V \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at (ri_nwss_prom_image R) G H T U V \<and> ri_nwss_vdis_at (ri_nwss_prom_image R) G H T U V \<and>
    ri_nwss_mon_at (ri_nwss_prom_image R) G H T U V \<and> ri_nwss_world_at (ri_nwss_prom_image R) G H T U V"
  proof (cases "R G H T U V")
    case True
    have incl: "\<And>J L W A B. R J L W A B \<Longrightarrow> ri_nwss_prom_image R J L W A B"
      unfolding ri_nwss_prom_image_def by (rule disjI1, assumption)
    note part = ri_admin_parts[OF family_at True]
    have pdis: "ri_nwss_pdis_at (ri_nwss_prom_image R) G H T U V"
      by (rule ri_nwss_pdis_mono[where R=R], rule incl, assumption, fact part(3))
    have vdis: "ri_nwss_vdis_at (ri_nwss_prom_image R) G H T U V"
      by (rule ri_nwss_vdis_mono[where R=R], rule incl, assumption, fact part(4))
    have mon: "ri_nwss_mon_at (ri_nwss_prom_image R) G H T U V"
      by (rule ri_nwss_mon_mono[where R=R], rule incl, assumption, fact part(5))
    have world: "ri_nwss_world_at (ri_nwss_prom_image R) G H T U V"
      by (rule ri_nwss_world_mono[where R=R], rule incl, assumption, fact part(6))
    show ?thesis by (rule conjI, fact part(1), rule conjI, fact part(2), rule conjI, fact pdis, rule conjI, fact vdis, rule conjI, fact mon, fact world)
  next
    case False
    from pair_at False obtain L n h K X Y where eq: "H = L(h := Some K)"
      and rel: "R (G(n := Some K)) L T X Y"
      and px: "ri_promotion G L T n h K X U" and py: "ri_promotion G L T n h K Y V"
      unfolding ri_nwss_prom_image_def by blast
    show ?thesis unfolding eq
      by (rule conjI, rule ri_promotion_carriers(2), fact px,
        rule conjI, rule ri_promotion_carriers(2), fact py,
        rule conjI, rule ri_admin_prom_pdis_field, fact family_at, fact rel, fact px, fact py,
        rule conjI, rule ri_admin_prom_vdis_field, fact family_at, fact rel, fact px, fact py,
        rule conjI, rule ri_admin_prom_mon_field, fact family_at, fact rel, fact px, fact py,
        rule ri_admin_prom_world_field, fact family_at, fact rel, fact px, fact py)
  qed
qed

lemma ri_admin_seal_image:
  assumes family_at: "ri_admin_closed R"
  shows "ri_admin_closed (ri_nwss_seal_image R)"
proof (rule ri_admin_closedI)
  fix G H T U V assume pair_at: "ri_nwss_seal_image R G H T U V"
  show "U \<in> ri_config_carrier G H T \<and> V \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at (ri_nwss_seal_image R) G H T U V \<and> ri_nwss_vdis_at (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_mon_at (ri_nwss_seal_image R) G H T U V \<and> ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
  proof (cases "R G H T U V")
    case True
    have incl: "\<And>J L W A B. R J L W A B \<Longrightarrow> ri_nwss_seal_image R J L W A B"
      unfolding ri_nwss_seal_image_def by (rule disjI1, assumption)
    note part = ri_admin_parts[OF family_at True]
    have pdis: "ri_nwss_pdis_at (ri_nwss_seal_image R) G H T U V"
      by (rule ri_nwss_pdis_mono[where R=R], rule incl, assumption, fact part(3))
    have vdis: "ri_nwss_vdis_at (ri_nwss_seal_image R) G H T U V"
      by (rule ri_nwss_vdis_mono[where R=R], rule incl, assumption, fact part(4))
    have mon: "ri_nwss_mon_at (ri_nwss_seal_image R) G H T U V"
      by (rule ri_nwss_mon_mono[where R=R], rule incl, assumption, fact part(5))
    have world: "ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
      by (rule ri_nwss_world_mono[where R=R], rule incl, assumption, fact part(6))
    show ?thesis by (rule conjI, fact part(1), rule conjI, fact part(2), rule conjI, fact pdis, rule conjI, fact vdis, rule conjI, fact mon, fact world)
  next
    case False
    from pair_at False obtain h K X Y where rel: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
      unfolding ri_nwss_seal_image_def by blast
    show ?thesis
      by (rule conjI, rule ri_handle_seal_target, fact sx,
        rule conjI, rule ri_handle_seal_target, fact sy,
        rule conjI, rule ri_admin_seal_pdis_field, fact family_at, fact rel, fact sx, fact sy,
        rule conjI, rule ri_admin_seal_vdis_field, fact family_at, fact rel, fact sx, fact sy,
        rule conjI, rule ri_admin_seal_mon_field, fact family_at, fact rel, fact sx, fact sy,
        rule ri_admin_seal_world_field, fact family_at, fact rel, fact sx, fact sy)
  qed
qed


section \<open>Causal Parallel Admin\<close>

(* Source theory: RI_Causal_Parallel_Admin (v1.1.0). Original body follows. *)

text \<open>Actual C-Par administrative squares. Discharge transports the
spectator by the same typed substitution as the child, including
noninjective name substitution. Mon chooses one chart fresh for the
entire enlarged world, and World uses one common realization.\<close>

lemma ri_cpar_public_raw:
  assumes f: "ri_public_discharge_raw G H T n K b c F F'" and p: "ri_public_discharge_raw G H T n K b c P P'"
  shows "ri_public_discharge_raw G H T n K b c (RIPPar F P) (RIPPar F' P')"
  unfolding ri_public_discharge_raw_def
  by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, fact f[unfolded ri_public_discharge_raw_def],
      fact f[unfolded ri_public_discharge_raw_def], fact p[unfolded ri_public_discharge_raw_def])

lemma ri_cpar_value_raw:
  assumes f: "ri_value_discharge_raw G H T x D v c F F'" and p: "ri_value_discharge_raw G H T x D v c P P'"
  shows "ri_value_discharge_raw G H T x D v c (RIPPar F P) (RIPPar F' P')"
  unfolding ri_value_discharge_raw_def
  by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, fact f[unfolded ri_value_discharge_raw_def],
      fact f[unfolded ri_value_discharge_raw_def], fact p[unfolded ri_value_discharge_raw_def])

lemma ri_admin_par_pdis_field:
  assumes family_at: "ri_admin_closed R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_nwss_pdis_at (ri_cpar_image R) G H T
    (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J n K b A B
  assume env_at: "G = J(n := Some K)"
    and dx: "ri_public_discharge J H T n K b (ri_config_class G H T c (RIPPar F P)) A"
    and dy: "ri_public_discharge J H T n K b (ri_config_class G H T c (RIPPar F Q)) B"
  have fr: "n \<notin> dom J" by (fact dx[unfolded ri_public_discharge_def, THEN conjunct1])
  have adm: "J b = Some K" by (fact dx[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1])
  have f0: "ri_config_rep (J(n := Some K)) H T c F" by (fact cf[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm f0] obtain F' where fg: "ri_public_discharge_raw J H T n K b c F F'"
    and f1: "ri_config_rep J H T c F'" by (elim exE conjE)
  have p0: "ri_config_rep (J(n := Some K)) H T c P" by (fact cp[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm p0] obtain P' where pg: "ri_public_discharge_raw J H T n K b c P P'"
    and p1: "ri_config_rep J H T c P'" by (elim exE conjE)
  have q0: "ri_config_rep (J(n := Some K)) H T c Q" by (fact cq[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm q0] obtain Q' where qg: "ri_public_discharge_raw J H T n K b c Q Q'"
    and q1: "ri_config_rep J H T c Q'" by (elim exE conjE)
  have dp: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c P) (ri_config_class J H T c P')"
    by (rule ri_public_dischargeI, fact fr, fact adm, fact p0, fact pg)
  have dfp: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c (RIPPar F P))
    (ri_config_class J H T c (RIPPar F' P'))"
    by (rule ri_public_dischargeI, fact fr, fact adm, rule ri_cpar_rep, fact f0, fact p0,
      rule ri_cpar_public_raw, fact fg, fact pg)
  have dq: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c Q) (ri_config_class J H T c Q')"
    by (rule ri_public_dischargeI, fact fr, fact adm, fact q0, fact qg)
  have dfq: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c (RIPPar F Q))
    (ri_config_class J H T c (RIPPar F' Q'))"
    by (rule ri_public_dischargeI, fact fr, fact adm, rule ri_cpar_rep, fact f0, fact q0,
      rule ri_cpar_public_raw, fact fg, fact qg)
  have aeq: "A = ri_config_class J H T c (RIPPar F' P')"
    by (rule ri_public_discharge_unique, fact dx[unfolded env_at], fact dfp)
  have beq: "B = ri_config_class J H T c (RIPPar F' Q')"
    by (rule ri_public_discharge_unique, fact dy[unfolded env_at], fact dfq)
  have field: "ri_nwss_pdis_at R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_admin_parts(3), fact family_at, fact rel)
  have field0: "ri_nwss_pdis_at R (J(n := Some K)) H T (ri_config_class (J(n := Some K)) H T c P) (ri_config_class (J(n := Some K)) H T c Q)"
    by (fact field[unfolded env_at])
  have inner: "R J H T (ri_config_class J H T c P') (ri_config_class J H T c Q')"
    using field0 dp dq unfolding ri_nwss_pdis_at_def by blast
  show "ri_cpar_image R J H T A B" unfolding aeq beq
    by (rule ri_cpar_imageI, fact f1, fact p1, fact q1, fact inner)
qed

lemma ri_admin_par_vdis_field:
  assumes family_at: "ri_admin_closed R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_nwss_vdis_at (ri_cpar_image R) G H T
    (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix W x D v A B
  assume env_at: "T = W(x := Some D)"
    and dx: "ri_value_discharge G H W x D v (ri_config_class G H T c (RIPPar F P)) A"
    and dy: "ri_value_discharge G H W x D v (ri_config_class G H T c (RIPPar F Q)) B"
  have fr: "x \<notin> dom W" by (fact dx[unfolded ri_value_discharge_def, THEN conjunct1])
  have adm: "ri_value_adm W v D" by (fact dx[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1])
  have f0: "ri_config_rep G H (W(x := Some D)) c F" by (fact cf[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm f0] obtain F' where fg: "ri_value_discharge_raw G H W x D v c F F'"
    and f1: "ri_config_rep G H W c F'" by (elim exE conjE)
  have p0: "ri_config_rep G H (W(x := Some D)) c P" by (fact cp[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm p0] obtain P' where pg: "ri_value_discharge_raw G H W x D v c P P'"
    and p1: "ri_config_rep G H W c P'" by (elim exE conjE)
  have q0: "ri_config_rep G H (W(x := Some D)) c Q" by (fact cq[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm q0] obtain Q' where qg: "ri_value_discharge_raw G H W x D v c Q Q'"
    and q1: "ri_config_rep G H W c Q'" by (elim exE conjE)
  have dp: "ri_value_discharge G H W x D v (ri_config_class G H (W(x := Some D)) c P) (ri_config_class G H W c P')"
    by (rule ri_value_dischargeI, fact fr, fact adm, fact p0, fact pg)
  have dfp: "ri_value_discharge G H W x D v (ri_config_class G H (W(x := Some D)) c (RIPPar F P))
    (ri_config_class G H W c (RIPPar F' P'))"
    by (rule ri_value_dischargeI, fact fr, fact adm, rule ri_cpar_rep, fact f0, fact p0,
      rule ri_cpar_value_raw, fact fg, fact pg)
  have dq: "ri_value_discharge G H W x D v (ri_config_class G H (W(x := Some D)) c Q) (ri_config_class G H W c Q')"
    by (rule ri_value_dischargeI, fact fr, fact adm, fact q0, fact qg)
  have dfq: "ri_value_discharge G H W x D v (ri_config_class G H (W(x := Some D)) c (RIPPar F Q))
    (ri_config_class G H W c (RIPPar F' Q'))"
    by (rule ri_value_dischargeI, fact fr, fact adm, rule ri_cpar_rep, fact f0, fact q0,
      rule ri_cpar_value_raw, fact fg, fact qg)
  have aeq: "A = ri_config_class G H W c (RIPPar F' P')"
    by (rule ri_value_discharge_unique, fact dx[unfolded env_at], fact dfp)
  have beq: "B = ri_config_class G H W c (RIPPar F' Q')"
    by (rule ri_value_discharge_unique, fact dy[unfolded env_at], fact dfq)
  have field: "ri_nwss_vdis_at R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_admin_parts(4), fact family_at, fact rel)
  have field0: "ri_nwss_vdis_at R G H (W(x := Some D)) (ri_config_class G H (W(x := Some D)) c P) (ri_config_class G H (W(x := Some D)) c Q)"
    by (fact field[unfolded env_at])
  have inner: "R G H W (ri_config_class G H W c P') (ri_config_class G H W c Q')"
    using field0 dp dq unfolding ri_nwss_vdis_at_def by blast
  show "ri_cpar_image R G H W A B" unfolding aeq beq
    by (rule ri_cpar_imageI, fact f1, fact p1, fact q1, fact inner)
qed

lemma ri_cpar_extension_intro:
  assumes cp: "ri_config_rep G H T c P" and ext: "ri_ctx_extends G J" and fin: "finite (dom J)"
    and cj: "ri_chart_ok J H c"
  shows "ri_public_extension G H T J (ri_config_class G H T c P) (ri_config_class J H T c P)"
  unfolding ri_public_extension_def
  by (rule conjI, fact ext, rule conjI, fact fin, rule exI[where x=c], rule exI[where x=P],
      rule conjI, fact cp, rule conjI, fact cj, rule conjI, rule refl, rule refl)

lemma ri_admin_par_mon_field:
  assumes family_at: "ri_admin_closed R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_nwss_mon_at (ri_cpar_image R) G H T
    (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J A B
  assume dx: "ri_public_extension G H T J (ri_config_class G H T c (RIPPar F P)) A"
    and dy: "ri_public_extension G H T J (ri_config_class G H T c (RIPPar F Q)) B"
  have ext: "ri_ctx_extends G J" by (fact dx[unfolded ri_public_extension_def, THEN conjunct1])
  have fin: "finite (dom J)" by (fact dx[unfolded ri_public_extension_def, THEN conjunct2, THEN conjunct1])
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  from ri_chart_exists[OF fin fh] obtain d where dj: "ri_chart_ok J H d" by (elim exE)
  have dg: "ri_chart_ok G H d" by (rule ri_chart_public_shrink, fact ext, fact dj)
  have refresh_ex: "\<exists>p. ri_chart_refresh G H T c d p"
    by (rule ri_chart_refresh_exists, fact fh, rule ri_config_rep_chart, fact cp, fact dg)
  from refresh_ex obtain p where pr: "ri_chart_refresh G H T c d p" by (elim exE)
  note left = ri_cpar_refresh[OF cf cp dg pr]
  note right = ri_cpar_refresh[OF cf cq dg pr]
  let ?F = "p \<bullet> F"
  let ?P = "p \<bullet> P"
  let ?Q = "p \<bullet> Q"
  have fj: "ri_config_rep J H T d ?F" by (rule ri_config_public_rep, fact left(1), fact ext, fact fin, fact dj)
  have pj: "ri_config_rep J H T d ?P" by (rule ri_config_public_rep, fact left(2), fact ext, fact fin, fact dj)
  have qj: "ri_config_rep J H T d ?Q" by (rule ri_config_public_rep, fact right(2), fact ext, fact fin, fact dj)
  have dp: "ri_public_extension G H T J (ri_config_class G H T d ?P) (ri_config_class J H T d ?P)"
    by (rule ri_cpar_extension_intro, fact left(2), fact ext, fact fin, fact dj)
  have dq: "ri_public_extension G H T J (ri_config_class G H T d ?Q) (ri_config_class J H T d ?Q)"
    by (rule ri_cpar_extension_intro, fact right(2), fact ext, fact fin, fact dj)
  have dfp: "ri_public_extension G H T J (ri_config_class G H T d (RIPPar ?F ?P)) (ri_config_class J H T d (RIPPar ?F ?P))"
    by (rule ri_cpar_extension_intro, rule ri_cpar_rep, fact left(1), fact left(2), fact ext, fact fin, fact dj)
  have dfq: "ri_public_extension G H T J (ri_config_class G H T d (RIPPar ?F ?Q)) (ri_config_class J H T d (RIPPar ?F ?Q))"
    by (rule ri_cpar_extension_intro, rule ri_cpar_rep, fact right(1), fact right(2), fact ext, fact fin, fact dj)
  have aeq: "A = ri_config_class J H T d (RIPPar ?F ?P)"
    by (rule ri_public_extension_unique, fact dx[unfolded left(4)], fact dfp)
  have beq: "B = ri_config_class J H T d (RIPPar ?F ?Q)"
    by (rule ri_public_extension_unique, fact dy[unfolded right(4)], fact dfq)
  have rel0: "R G H T (ri_config_class G H T d ?P) (ri_config_class G H T d ?Q)"
    by (fact rel[unfolded left(3) right(3)])
  have rel1: "R J H T (ri_config_class J H T d ?P) (ri_config_class J H T d ?Q)"
    by (rule ri_admin_mon_apply, fact family_at, fact rel0, fact dp, fact dq)
  show "ri_cpar_image R J H T A B" unfolding aeq beq
    by (rule ri_cpar_imageI, fact fj, fact pj, fact qj, fact rel1)
qed

lemma ri_admin_par_world_field:
  assumes family_at: "ri_admin_closed R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_nwss_world_at (ri_cpar_image R) G H T
    (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J L f g A B
  assume dx: "ri_world_action G H T J L f g (ri_config_class G H T c (RIPPar F P)) A"
    and dy: "ri_world_action G H T J L f g (ri_config_class G H T c (RIPPar F Q)) B"
  have iso: "ri_world_iso G H J L f g" by (fact dx[unfolded ri_world_action_def, THEN conjunct1])
  have w: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have wj: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact w)
  from ri_chart_exists[OF ri_world_finite_parts(1)[OF wj] ri_world_finite_parts(2)[OF wj]]
    obtain d where dj: "ri_chart_ok J L d" by (elim exE)
  from ri_iso_realizes_exists[OF iso w ri_config_rep_chart[OF cp] dj]
    obtain p where pr: "ri_iso_realizes G H f g c d p" by (elim exE)
  let ?F = "p \<bullet> F"
  let ?P = "p \<bullet> P"
  let ?Q = "p \<bullet> Q"
  have fj: "ri_config_rep J L T d ?F" by (rule ri_iso_config_rep, fact iso, fact cf, fact dj, fact pr)
  have pj: "ri_config_rep J L T d ?P" by (rule ri_iso_config_rep, fact iso, fact cp, fact dj, fact pr)
  have qj: "ri_config_rep J L T d ?Q" by (rule ri_iso_config_rep, fact iso, fact cq, fact dj, fact pr)
  have dp: "ri_world_action G H T J L f g (ri_config_class G H T c P) (ri_config_class J L T d ?P)"
    by (rule ri_world_action_intro, fact iso, fact cp, fact dj, fact pr)
  have dq: "ri_world_action G H T J L f g (ri_config_class G H T c Q) (ri_config_class J L T d ?Q)"
    by (rule ri_world_action_intro, fact iso, fact cq, fact dj, fact pr)
  have dfp0: "ri_world_action G H T J L f g (ri_config_class G H T c (RIPPar F P)) (ri_config_class J L T d (p \<bullet> RIPPar F P))"
    by (rule ri_world_action_intro, fact iso, rule ri_cpar_rep, fact cf, fact cp, fact dj, fact pr)
  have dfq0: "ri_world_action G H T J L f g (ri_config_class G H T c (RIPPar F Q)) (ri_config_class J L T d (p \<bullet> RIPPar F Q))"
    by (rule ri_world_action_intro, fact iso, rule ri_cpar_rep, fact cf, fact cq, fact dj, fact pr)
  have dfp: "ri_world_action G H T J L f g (ri_config_class G H T c (RIPPar F P)) (ri_config_class J L T d (RIPPar ?F ?P))"
    by (fact dfp0[unfolded ri_proc.perm_simps])
  have dfq: "ri_world_action G H T J L f g (ri_config_class G H T c (RIPPar F Q)) (ri_config_class J L T d (RIPPar ?F ?Q))"
    by (fact dfq0[unfolded ri_proc.perm_simps])
  have aeq: "A = ri_config_class J L T d (RIPPar ?F ?P)" by (rule ri_world_action_unique, fact dx, fact dfp)
  have beq: "B = ri_config_class J L T d (RIPPar ?F ?Q)" by (rule ri_world_action_unique, fact dy, fact dfq)
  have rel1: "R J L T (ri_config_class J L T d ?P) (ri_config_class J L T d ?Q)"
    by (rule ri_admin_world_apply, fact family_at, fact rel, fact dp, fact dq)
  show "ri_cpar_image R J L T A B" unfolding aeq beq
    by (rule ri_cpar_imageI, fact fj, fact pj, fact qj, fact rel1)
qed

lemma ri_admin_par_image:
  assumes family_at: "ri_admin_closed R"
  shows "ri_admin_closed (ri_cpar_image R)"
proof (rule ri_admin_closedI)
  fix G H T U V assume pair_at: "ri_cpar_image R G H T U V"
  from pair_at obtain c F P Q where cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and ue: "U = ri_config_class G H T c (RIPPar F P)" and ve: "V = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  show "U \<in> ri_config_carrier G H T \<and> V \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at (ri_cpar_image R) G H T U V \<and> ri_nwss_vdis_at (ri_cpar_image R) G H T U V \<and>
    ri_nwss_mon_at (ri_cpar_image R) G H T U V \<and> ri_nwss_world_at (ri_cpar_image R) G H T U V"
    unfolding ue ve
    by (rule conjI, rule ri_config_class_member, rule ri_cpar_rep, fact cf, fact cp,
        rule conjI, rule ri_config_class_member, rule ri_cpar_rep, fact cf, fact cq,
        rule conjI, rule ri_admin_par_pdis_field, fact family_at, fact cf, fact cp, fact cq, fact rel,
        rule conjI, rule ri_admin_par_vdis_field, fact family_at, fact cf, fact cp, fact cq, fact rel,
        rule conjI, rule ri_admin_par_mon_field, fact family_at, fact cf, fact cp, fact cq, fact rel,
        rule ri_admin_par_world_field, fact family_at, fact cf, fact cp, fact cq, fact rel)
qed


section \<open>Causal Admin Closure\<close>

(* Source theory: RI_Causal_Admin_Closure (v1.1.0). Original body follows. *)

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

fun ri_causal_word :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> ri_causal_tag list \<Rightarrow> 'd ri_nwss_family" where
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


section \<open>Causal Parallel Mixed\<close>

(* Source theory: RI_Causal_Parallel_Mixed (v1.1.0). Original body follows. *)

text \<open>Selected crossing challenges on a fixed shared chart. The
selected provider packet Packet and the unconsumed common spectator S are
separate. The theorem works with the actual discharge/receive endpoint,
not an arbitrary same-labelled residual. It does not yet invert an
arbitrary routed reduction of F | P into such a selected packet.\<close>
lemma ri_cpar_red_star_right:
  assumes wf: "ri_proc_wf G T F" and run: "ri_red_star k G T P Q"
  shows "ri_red_star k G T (RIPPar F P) (RIPPar F Q)"
  using run
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step A B)
  have edge: "ri_red k G T (RIPPar F A) (RIPPar F B)" by (rule ri_red.ActRight, fact wf, fact step.hyps(2))
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, fact step.IH, fact edge)
qed

lemma ri_cpar_red_star_left:
  assumes wf: "ri_proc_wf G T F" and run: "ri_red_star k G T P Q"
  shows "ri_red_star k G T (RIPPar P F) (RIPPar Q F)"
  using run
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step A B)
  have edge: "ri_red k G T (RIPPar A F) (RIPPar B F)" by (rule ri_red.ActLeft, fact step.hyps(2), fact wf)
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, fact step.IH, fact edge)
qed

lemma ri_cpar_sc_class:
  assumes cp: "ri_config_rep G H T c P" and sc: "ri_sc (ri_chart_env G H c) T P Q"
  shows "ri_config_class G H T c P = ri_config_class G H T c Q"
proof -
  have orb: "ri_config_orbit G H T c P c Q" by (rule ri_config_orbit_sc, fact cp, fact sc)
  show ?thesis by (rule ri_config_class_eq[THEN iffD2], fact cp,
      rule ri_config_orbit_rep(2), fact orb, fact orb)
qed

lemma ri_cpar_red_rep:
  assumes cp: "ri_config_rep G H T c P" and red: "ri_red k (ri_chart_env G H c) T P Q"
  shows "ri_config_rep G H T c Q"
  unfolding ri_config_rep_def
  by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI,
      rule ri_config_rep_chart, fact cp, rule ri_red_subject, fact red)

lemma ri_cpar_star_rep:
  assumes cp: "ri_config_rep G H T c P" and run: "ri_red_star k (ri_chart_env G H c) T P Q"
  shows "ri_config_rep G H T c Q"
  unfolding ri_config_rep_def
  by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI,
      rule ri_config_rep_chart, fact cp, rule ri_red_star_subject,
      rule ri_config_rep_proc, fact cp, fact run)

lemma ri_cpar_selected_source:
  assumes exposed: "ri_sc G T F (RIPPar Packet S)" and p: "ri_proc_wf G T P"
  shows "ri_sc G T (RIPPar F P) (RIPPar S (RIPPar Packet P))"
proof -
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF exposed]]
  have o: "ri_proc_wf G T Packet" by (fact parts[THEN conjunct1])
  have s: "ri_proc_wf G T S" by (fact parts[THEN conjunct2])
  have e: "ri_sc G T F (RIPPar S Packet)"
    by (rule ri_sc.SCTrans, fact exposed, rule ri_sc_par_comm_wf, fact o, fact s)
  have a: "ri_sc G T (RIPPar F P) (RIPPar (RIPPar S Packet) P)" by (rule ri_sc_par_left, fact e, fact p)
  have b: "ri_sc G T (RIPPar (RIPPar S Packet) P) (RIPPar S (RIPPar Packet P))"
    by (rule ri_sc_par_assoc_wf, fact s, fact o, fact p)
  show ?thesis by (rule ri_sc.SCTrans, fact a, fact b)
qed

text \<open>Common reconstruction used by known NIn and VIn. The attacker
completion is a genuine single reduction. The defender is a finite
path, possibly empty. In the empty case the source SC is accounted for
by configuration equality, not counted as an artificial tau.\<close>
lemma ri_cpar_selected_challenge:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and co: "ri_config_rep G H T c Packet" and cs: "ri_config_rep G H T c S"
    and exposed: "ri_sc (ri_chart_env G H c) T F (RIPPar Packet S)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar Packet P)) A"
    and defend: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar Packet Q)) B"
    and related: "R G H T A B"
  shows "\<exists>P' Q'. A = ri_config_class G H T c P' \<and> B = ri_config_class G H T c Q' \<and>
    ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar S Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P')) (ri_config_class G H T c (RIPPar S Q'))"
proof -
  have op: "ri_config_rep G H T c (RIPPar Packet P)" by (rule ri_cpar_rep, fact co, fact cp)
  have oq: "ri_config_rep G H T c (RIPPar Packet Q)" by (rule ri_cpar_rep, fact co, fact cq)
  from ri_sem_tau_rep[OF op, THEN iffD1, OF attack] obtain P' where rp: "ri_red k (ri_chart_env G H c) T (RIPPar Packet P) P'"
    and ae: "A = ri_config_class G H T c P'" by (elim exE conjE)
  from ri_sem_tau_star_rep[OF oq, THEN iffD1, OF defend] obtain Q' where rq: "ri_red_star k (ri_chart_env G H c) T (RIPPar Packet Q) Q'"
    and be: "B = ri_config_class G H T c Q'" by (elim exE conjE)
  have pp: "ri_config_rep G H T c P'" by (rule ri_cpar_red_rep, fact op, fact rp)
  have qq: "ri_config_rep G H T c Q'" by (rule ri_cpar_star_rep, fact oq, fact rq)
  have pre_p: "ri_sc (ri_chart_env G H c) T (RIPPar F P) (RIPPar S (RIPPar Packet P))"
    by (rule ri_cpar_selected_source, fact exposed, rule ri_config_rep_proc, fact cp)
  have pre_q: "ri_sc (ri_chart_env G H c) T (RIPPar F Q) (RIPPar S (RIPPar Packet Q))"
    by (rule ri_cpar_selected_source, fact exposed, rule ri_config_rep_proc, fact cq)
  have ar: "ri_red k (ri_chart_env G H c) T (RIPPar S (RIPPar Packet P)) (RIPPar S P')"
    by (rule ri_red.ActRight, rule ri_config_rep_proc, fact cs, fact rp)
  have attack_end: "ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P')"
    by (rule ri_red.RedCong, fact pre_p, fact ar, rule ri_sc.SCRef, rule ri_red_subject, fact ar)
  have dr: "ri_red_star k (ri_chart_env G H c) T (RIPPar S (RIPPar Packet Q)) (RIPPar S Q')"
    by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cs, fact rq)
  have eq: "ri_config_class G H T c (RIPPar F Q) = ri_config_class G H T c (RIPPar S (RIPPar Packet Q))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cq, fact pre_q)
  have defend_end: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar S Q'))"
    unfolding eq by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact cs, fact oq, fact dr)
  have rel_end: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P')) (ri_config_class G H T c (RIPPar S Q'))"
    by (rule ri_cpar_imageI, fact cs, fact pp, fact qq, fact related[unfolded ae be])
  show ?thesis by (rule exI[where x=P'], rule exI[where x=Q'], rule conjI, fact ae,
      rule conjI, fact be, rule conjI, fact attack_end, rule conjI, fact defend_end, fact rel_end)
qed

text \<open>Known name: the spectator contains the actual selected name
provider, not just a provider with the same subject. The residual class
A is fixed before selecting the defender. No CP premise.\<close>
lemma ri_cpar_mixed_known_input:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cs: "ri_config_rep G H T c S"
    and exposed: "ri_sc (ri_chart_env G H c) T F (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) S)"
    and input: "ri_nin_res_step k G H T (ri_config_class G H T c P) u K C"
    and decl: "ri_ref_kind G H w = Some K" and recv: "ri_known_receive_res G H T K w C A"
    and field: "ri_nwss_nin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>P' Q'. A = ri_config_class G H T c P' \<and>
    ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar S Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P')) (ri_config_class G H T c (RIPPar S Q'))"
proof -
  let ?Packet = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c w) :: 'd ri_proc"
  have wo: "ri_proc_wf (ri_chart_env G H c) T ?Packet"
    by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_target, fact exposed)
  have co: "ri_config_rep G H T c ?Packet" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cf, rule conjI, rule ri_config_rep_chart, fact cf, fact wo)
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact input)
  have cha: "ri_known_challenge G H T u w K (ri_config_class G H T c P) (ri_config_class G H T c (RIPPar ?Packet P))"
    by (rule ri_known_challengeI, fact cp, fact chan, fact decl)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?Packet P)) A"
    by (rule ri_known_challenge_completion, fact input, fact recv, fact cha)
  have ex: "\<exists>A0 B Z. ri_known_receive_res G H T K w C A0 \<and>
    ri_known_challenge G H T u w K (ri_config_class G H T c Q) B \<and>
    ri_sem_tau_star k G H T B Z \<and> R G H T A0 Z"
    using field input decl unfolding ri_nwss_nin_at_def by blast
  from ex obtain A0 B Z where recv0: "ri_known_receive_res G H T K w C A0"
    and chb: "ri_known_challenge G H T u w K (ri_config_class G H T c Q) B"
    and run: "ri_sem_tau_star k G H T B Z" and rel0: "R G H T A0 Z" by (elim exE conjE)
  have eq_a: "A0 = A" by (rule ri_known_receive_res_unique, fact recv0, fact recv)
  have eq_b: "B = ri_config_class G H T c (RIPPar ?Packet Q)"
    by (rule ri_known_challenge_rep, fact chb, fact cq, rule refl)
  have defend: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?Packet Q)) Z" by (fact run[unfolded eq_b])
  have related: "R G H T A Z" by (fact rel0[unfolded eq_a])
  have selected:
    "\<exists>P' Q'. A = ri_config_class G H T c P' \<and>
      Z = ri_config_class G H T c Q' \<and>
      ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P') \<and>
      ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
        (ri_config_class G H T c (RIPPar S Q')) \<and>
      ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P'))
        (ri_config_class G H T c (RIPPar S Q'))"
    by (rule ri_cpar_selected_challenge[where R=R and G=G and H=H and T=T and c=c
          and F=F and P=P and Q=Q and Packet="?Packet" and S=S and k=k and A=A and B=Z],
        fact cf, fact cp, fact cq, fact co, fact cs, fact exposed, fact attack, fact defend, fact related)
  from selected obtain P' Q' where ae: "A = ri_config_class G H T c P'"
    and ze: "Z = ri_config_class G H T c Q'"
    and ar: "ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P')"
    and dr: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar S Q'))"
    and rel_end: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P'))
      (ri_config_class G H T c (RIPPar S Q'))"
    by (elim exE conjE)
  show ?thesis
    by (rule exI[where x=P'], rule exI[where x=Q'], rule conjI, fact ae,
        rule conjI, fact ar, rule conjI, fact dr, fact rel_end)
qed

text \<open>Value input: a fixed indexed demand and its admissible supply.
All packet occurrences are retained (including equal subjects or
payloads); no set of output subjects is used in place of the list.
This proves the positive selected-packet consumer, not its general
provenance from arbitrary SC/Prim/Act/RedCong.\<close>
lemma ri_cpar_mixed_value_input:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cs: "ri_config_rep G H T c S"
    and enum: "distinct zs" "set zs = dom d"
    and exposed: "ri_sc (ri_chart_env G H c) T F (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) S)"
    and input: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d C"
    and supply_ok: "ri_sem_supply_ok G H T d v" and recv: "ri_sem_discharge G H T d v C A"
    and field: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>P' Q'. A = ri_config_class G H T c P' \<and>
    ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar S Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P')) (ri_config_class G H T c (RIPPar S Q'))"
proof -
  let ?Packet = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  have ok: "ri_sem_demand_ok G H T d" by (fact input[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have co: "ri_config_rep G H T c ?Packet"
    by (rule ri_sem_provider_rep, rule ri_config_rep_world, fact cf, rule ri_config_rep_chart, fact cf,
      fact ok, fact supply_ok, fact enum(2))
  have cha: "ri_demand_challenge G H T d v (ri_config_class G H T c P) (ri_config_class G H T c (RIPPar ?Packet P))"
    by (rule ri_demand_challengeI, fact cp, fact ok, fact supply_ok, fact enum(1), fact enum(2))
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?Packet P)) A"
    by (rule ri_demand_challenge_completion, fact input, fact recv, fact cha)
  have ex: "\<exists>A0 B Z. ri_sem_discharge G H T d v C A0 \<and>
    ri_demand_challenge G H T d v (ri_config_class G H T c Q) B \<and>
    ri_sem_tau_star k G H T B Z \<and> R G H T A0 Z"
    using field input supply_ok unfolding ri_nwss_vin_at_def by blast
  from ex obtain A0 B Z where recv0: "ri_sem_discharge G H T d v C A0"
    and chb: "ri_demand_challenge G H T d v (ri_config_class G H T c Q) B"
    and run: "ri_sem_tau_star k G H T B Z" and rel0: "R G H T A0 Z" by (elim exE conjE)
  have eq_a: "A0 = A" by (rule ri_sem_discharge_unique, fact recv0, fact recv)
  have eq_b: "B = ri_config_class G H T c (RIPPar ?Packet Q)"
    by (rule ri_demand_challenge_rep, fact chb, fact cq, rule refl, fact enum(1), fact enum(2))
  have defend: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?Packet Q)) Z" by (fact run[unfolded eq_b])
  have related: "R G H T A Z" by (fact rel0[unfolded eq_a])
  have selected:
    "\<exists>P' Q'. A = ri_config_class G H T c P' \<and>
      Z = ri_config_class G H T c Q' \<and>
      ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P') \<and>
      ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
        (ri_config_class G H T c (RIPPar S Q')) \<and>
      ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P'))
        (ri_config_class G H T c (RIPPar S Q'))"
    by (rule ri_cpar_selected_challenge[where R=R and G=G and H=H and T=T and c=c
          and F=F and P=P and Q=Q and Packet="?Packet" and S=S and k=k and A=A and B=Z],
        fact cf, fact cp, fact cq, fact co, fact cs, fact exposed, fact attack, fact defend, fact related)
  from selected obtain P' Q' where ae: "A = ri_config_class G H T c P'"
    and ze: "Z = ri_config_class G H T c Q'"
    and ar: "ri_red k (ri_chart_env G H c) T (RIPPar F P) (RIPPar S P')"
    and dr: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar S Q'))"
    and rel_end: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P'))
      (ri_config_class G H T c (RIPPar S Q'))"
    by (elim exE conjE)
  show ?thesis
    by (rule exI[where x=P'], rule exI[where x=Q'], rule conjI, fact ae,
        rule conjI, fact ar, rule conjI, fact dr, fact rel_end)
qed


text \<open>Terminal SC is not an additional transition. If the selected
child residual is represented in two ways, retain the prescribed final
raw endpoint of the original reduction.\<close>
lemma ri_cpar_selected_red_target:
  assumes cs: "ri_config_rep G H T c S" and c0: "ri_config_rep G H T c P0"
    and c1: "ri_config_rep G H T c P1"
    and eq: "ri_config_class G H T c P1 = ri_config_class G H T c P0"
    and red: "ri_red k (ri_chart_env G H c) T U (RIPPar S P1)"
    and post: "ri_sc (ri_chart_env G H c) T (RIPPar S P0) V"
  shows "ri_red k (ri_chart_env G H c) T U V"
    and "ri_config_class G H T c (RIPPar S P1) = ri_config_class G H T c V"
proof -
  have orb: "ri_config_orbit G H T c P1 c P0"
    by (rule ri_config_class_eq[THEN iffD1], fact c1, fact c0, fact eq)
  have sc: "ri_sc (ri_chart_env G H c) T P1 P0"
    by (rule ri_config_orbit_same_chart, fact orb)
  have join: "ri_sc (ri_chart_env G H c) T (RIPPar S P1) (RIPPar S P0)"
    by (rule ri_sc_par_right, rule ri_config_rep_proc, fact cs, fact sc)
  have terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S P1) V"
    by (rule ri_sc.SCTrans, fact join, fact post)
  show "ri_red k (ri_chart_env G H c) T U V"
    by (rule ri_red.RedCong, rule ri_sc.SCRef, rule ri_red_source, fact red, fact red, fact terminal)
  show "ri_config_class G H T c (RIPPar S P1) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cs, fact c1, fact terminal)
qed

end
