theory RI_NWSS_Finite_Unary
  imports RI_NWSS_Seal_Closure
    RI_NWSS_Promotion_Closure
begin

section \<open>Unary Close Realization\<close>

(* Source theory: RI_Unary_Close_Realization (v1.1.0). Original body follows. *)

text \<open>FV157 Close-Realization and C.212. The comparison is of actual
class graph endpoints, not chosen syntactic representatives of a function.
Promotion changes only the classification of the very same concrete name.\<close>
lemma ri_close_prom_seal_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes px: "ri_promotion G H T n h K X U"
    and sx: "ri_handle_seal G H T h K U V"
  shows "ri_name_close_at G H T n K X V"
proof -
  from px obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and at: "c h = n" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have promoted: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact at, fact cp)
  have vv0: "V = ri_config_class G H T c (RIPNew (c h) K P)"
    by (rule ri_handle_seal_rep, fact sx, fact promoted, fact uu)
  have vv: "V = ri_config_class G H T c (RIPNew n K P)"
    by (fact vv0[unfolded at])
  show ?thesis unfolding xx vv by (rule ri_name_close_atI, fact nf, fact cp)
qed

lemma ri_close_prom_seal_reverse:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cl: "ri_name_close_at G H T n K X V" and hf: "h \<notin> dom H"
  shows "\<exists>U. ri_promotion G H T n h K X U \<and> ri_handle_seal G H T h K U V"
proof -
  from cl obtain c P where nf: "n \<notin> dom G" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    unfolding ri_name_close_at_def by (elim conjE exE)
  have xc: "X \<in> ri_config_carrier (G(n := Some K)) H T"
    unfolding xx by (rule ri_config_class_member, fact cp)
  from ri_promotion_total[OF nf hf xc] obtain U where px: "ri_promotion G H T n h K X U" by (elim exE)
  have uc: "U \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_promotion_carriers(2), fact px)
  from ri_handle_seal_total[OF hf uc] obtain W where sw: "ri_handle_seal G H T h K U W" by (elim exE)
  have cw: "ri_name_close_at G H T n K X W" by (rule ri_close_prom_seal_forward, fact px, fact sw)
  have eq: "W = V" by (rule ri_name_close_at_unique, fact cw, fact cl)
  have sv: "ri_handle_seal G H T h K U V" by (fact sw[unfolded eq])
  show ?thesis by (rule exI[where x=U], rule conjI, fact px, fact sv)
qed

lemma ri_close_prom_seal_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes hf: "h \<notin> dom H"
  shows "ri_name_close_at G H T n K X V \<longleftrightarrow>
    (\<exists>U. ri_promotion G H T n h K X U \<and> ri_handle_seal G H T h K U V)"
proof (rule iffI)
  assume cl: "ri_name_close_at G H T n K X V"
  show "\<exists>U. ri_promotion G H T n h K X U \<and> ri_handle_seal G H T h K U V"
    by (rule ri_close_prom_seal_reverse, fact cl, fact hf)
next
  assume ex_at: "\<exists>U. ri_promotion G H T n h K X U \<and> ri_handle_seal G H T h K U V"
  from ex_at obtain U where px: "ri_promotion G H T n h K X U"
    and sx: "ri_handle_seal G H T h K U V" by (elim exE conjE)
  show "ri_name_close_at G H T n K X V" by (rule ri_close_prom_seal_forward, fact px, fact sx)
qed

lemma ri_close_handle_independence:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ph: "ri_promotion G H T n h K X A" and sh: "ri_handle_seal G H T h K A U"
    and pj: "ri_promotion G H T n j K X B" and sj: "ri_handle_seal G H T j K B V"
  shows "U = V"
proof -
  have cu: "ri_name_close_at G H T n K X U" by (rule ri_close_prom_seal_forward, fact ph, fact sh)
  have cv: "ri_name_close_at G H T n K X V" by (rule ri_close_prom_seal_forward, fact pj, fact sj)
  show ?thesis by (rule ri_name_close_at_unique, fact cu, fact cv)
qed

text \<open>C.227: actual public Close edges on both sides, no CP or
transitivity. A single common fresh handle is chosen from the finite world.\<close>
lemma ri_nwss_equiv_close:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel_at: "ri_nwss_equiv k (G(n := Some K)) H T X Y"
    and cx: "ri_name_close_at G H T n K X U" and cy: "ri_name_close_at G H T n K Y V"
  shows "ri_nwss_equiv k G H T U V"
proof -
  have xc: "X \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_nwss_equiv_parts(1), fact rel_at)
  have wf: "ri_world_wf (G(n := Some K)) H T" by (rule ri_config_carrier_world, fact xc)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), fact wf)
  have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
  obtain h :: ri_handle where ah: "atom h \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
  have hf: "h \<notin> dom H" using ah by auto
  from ri_close_prom_seal_reverse[OF cx hf] obtain A where px: "ri_promotion G H T n h K X A"
    and sx: "ri_handle_seal G H T h K A U" by (elim exE conjE)
  from ri_close_prom_seal_reverse[OF cy hf] obtain B where py: "ri_promotion G H T n h K Y B"
    and sy: "ri_handle_seal G H T h K B V" by (elim exE conjE)
  have middle: "ri_nwss_equiv k G (H(h := Some K)) T A B"
    by (rule ri_nwss_equiv_promotion, fact rel_at, fact px, fact py)
  show ?thesis by (rule ri_nwss_equiv_sealing, fact middle, fact sx, fact sy)
qed

lemma ri_nwss_equiv_close_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and cq: "ri_config_rep (G(n := Some K)) H T c Q"
    and rel_at: "ri_nwss_equiv k (G(n := Some K)) H T
      (ri_config_class (G(n := Some K)) H T c P) (ri_config_class (G(n := Some K)) H T c Q)"
  shows "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPNew n K P))
    (ri_config_class G H T c (RIPNew n K Q))"
  by (rule ri_nwss_equiv_close, fact rel_at,
      rule ri_name_close_atI, fact nf, fact cp, rule ri_name_close_atI, fact nf, fact cq)


section \<open>NWSS Handle Weakening\<close>

(* Source theory: RI_NWSS_Handle_Weakening (v1.1.0). Original body follows. *)

text \<open>HW in FV157: public extension followed by promotion, on the
original graphs. The concrete name is not fixed by the old chart: choose
one common chart avoiding it, or start from a given chart already avoiding it.\<close>
lemma ri_nwss_equiv_hw_edges:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel_at: "ri_nwss_equiv k G H T X Y"
    and ex: "ri_public_extension G H T (G(n := Some K)) X A"
    and ey: "ri_public_extension G H T (G(n := Some K)) Y B"
    and px: "ri_promotion G H T n h K A U" and py: "ri_promotion G H T n h K B V"
  shows "ri_nwss_equiv k G (H(h := Some K)) T U V"
proof -
  have middle: "ri_nwss_equiv k (G(n := Some K)) H T A B"
    by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact rel_at, fact ex, fact ey)
  show ?thesis by (rule ri_nwss_equiv_promotion, fact middle, fact px, fact py)
qed

lemma ri_hw_factor_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and hf: "h \<notin> dom H"
    and nf: "n \<notin> dom (ri_chart_env G H c)"
  shows "ri_public_extension G H T (G(n := Some K)) (ri_config_class G H T c P)
      (ri_config_class (G(n := Some K)) H T (c(h := n)) P)"
    and "ri_promotion G H T n h K (ri_config_class (G(n := Some K)) H T (c(h := n)) P)
      (ri_config_class G (H(h := Some K)) T (c(h := n)) P)"
proof -
  let ?d = "c(h := n)"
  let ?J = "G(n := Some K)"
  have old_chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have public_fresh: "n \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact old_chart, fact nf)
  have chart_big: "ri_chart_ok ?J H c" by (rule ri_chart_public_single, fact old_chart, fact nf)
  have norm: "ri_config_orbit G H T c P ?d P" by (rule ri_prom_normalize, fact cp, fact hf)
  have dp: "ri_config_rep G H T ?d P" by (rule ri_config_orbit_rep(2), fact norm)
  have eq: "ri_config_class G H T c P = ri_config_class G H T ?d P"
    by (rule ri_config_class_eq[THEN iffD2], fact cp, fact dp, fact norm)
  have chart_norm: "ri_chart_ok ?J H ?d" by (rule ri_prom_chart_update, fact chart_big, fact hf)
  have ext: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact public_fresh)
  have fin: "finite (dom ?J)" by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have big: "ri_config_rep ?J H T ?d P" by (rule ri_config_public_rep, fact dp, fact ext, fact fin, fact chart_norm)
  show "ri_public_extension G H T ?J (ri_config_class G H T c P) (ri_config_class ?J H T ?d P)"
    unfolding eq ri_public_extension_def
    by (rule conjI, fact ext, rule conjI, fact fin, rule exI[where x="?d"], rule exI[where x=P],
        rule conjI, fact dp, rule conjI, fact chart_norm, rule conjI, rule refl, rule refl)
  have at: "?d h = n" by (rule fun_upd_same)
  show "ri_promotion G H T n h K (ri_config_class ?J H T ?d P) (ri_config_class G (H(h := Some K)) T ?d P)"
    by (rule ri_promotionI, fact public_fresh, fact hf, fact at, fact big)
qed

lemma ri_nwss_equiv_hw_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel_at: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and hf: "h \<notin> dom H" and nf: "n \<notin> dom (ri_chart_env G H c)"
  shows "ri_nwss_equiv k G (H(h := Some K)) T
    (ri_config_class G (H(h := Some K)) T (c(h := n)) P)
    (ri_config_class G (H(h := Some K)) T (c(h := n)) Q)"
proof -
  let ?d = "c(h := n)"
  let ?J = "G(n := Some K)"
  let ?L = "H(h := Some K)"
  have ex: "ri_public_extension G H T ?J (ri_config_class G H T c P) (ri_config_class ?J H T ?d P)"
    by (rule ri_hw_factor_rep(1), fact cp, fact hf, fact nf)
  have ey: "ri_public_extension G H T ?J (ri_config_class G H T c Q) (ri_config_class ?J H T ?d Q)"
    by (rule ri_hw_factor_rep(1), fact cq, fact hf, fact nf)
  have px: "ri_promotion G H T n h K (ri_config_class ?J H T ?d P) (ri_config_class G ?L T ?d P)"
    by (rule ri_hw_factor_rep(2), fact cp, fact hf, fact nf)
  have py: "ri_promotion G H T n h K (ri_config_class ?J H T ?d Q) (ri_config_class G ?L T ?d Q)"
    by (rule ri_hw_factor_rep(2), fact cq, fact hf, fact nf)
  show ?thesis by (rule ri_nwss_equiv_hw_edges, fact rel_at, fact ex, fact ey, fact px, fact py)
qed

text \<open>For each prescribed public-fresh name (not merely some such name)
and each prescribed fresh handle, exhibit both edges on both sides. The
same chart and its same update are used for the two endpoints.\<close>
lemma ri_nwss_equiv_hw_total:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel_at: "ri_nwss_equiv k G H T X Y" and nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
  shows "\<exists>A B U V. ri_public_extension G H T (G(n := Some K)) X A \<and>
    ri_public_extension G H T (G(n := Some K)) Y B \<and>
    ri_promotion G H T n h K A U \<and> ri_promotion G H T n h K B V \<and>
    ri_nwss_equiv k G (H(h := Some K)) T U V"
proof -
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nwss_equiv_parts(1), fact rel_at)
  have yc: "Y \<in> ri_config_carrier G H T" by (rule ri_nwss_equiv_parts(2), fact rel_at)
  from ri_nwss_pair_fresh_chart[OF xc yc nf] obtain c P Q where cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and xx: "X = ri_config_class G H T c P"
    and yy: "Y = ri_config_class G H T c Q" and fresh_at: "n \<notin> dom (ri_chart_env G H c)"
    by (elim exE conjE)
  let ?d = "c(h := n)"
  let ?J = "G(n := Some K)"
  let ?L = "H(h := Some K)"
  let ?A = "ri_config_class ?J H T ?d P"
  let ?B = "ri_config_class ?J H T ?d Q"
  let ?U = "ri_config_class G ?L T ?d P"
  let ?V = "ri_config_class G ?L T ?d Q"
  have ex: "ri_public_extension G H T ?J X ?A" unfolding xx by (rule ri_hw_factor_rep(1), fact cp, fact hf, fact fresh_at)
  have ey: "ri_public_extension G H T ?J Y ?B" unfolding yy by (rule ri_hw_factor_rep(1), fact cq, fact hf, fact fresh_at)
  have px: "ri_promotion G H T n h K ?A ?U" by (rule ri_hw_factor_rep(2), fact cp, fact hf, fact fresh_at)
  have py: "ri_promotion G H T n h K ?B ?V" by (rule ri_hw_factor_rep(2), fact cq, fact hf, fact fresh_at)
  have end_at: "ri_nwss_equiv k G ?L T ?U ?V" by (rule ri_nwss_equiv_hw_edges, fact rel_at, fact ex, fact ey, fact px, fact py)
  show ?thesis by (rule exI[where x="?A"], rule exI[where x="?B"], rule exI[where x="?U"], rule exI[where x="?V"],
      rule conjI, fact ex, rule conjI, fact ey, rule conjI, fact px, rule conjI, fact py, fact end_at)
qed

lemma ri_nwss_equiv_hw:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel_at: "ri_nwss_equiv k G H T X Y" and hf: "h \<notin> dom H"
  shows "\<exists>n A B U V. n \<notin> dom G \<and>
    ri_public_extension G H T (G(n := Some K)) X A \<and>
    ri_public_extension G H T (G(n := Some K)) Y B \<and>
    ri_promotion G H T n h K A U \<and> ri_promotion G H T n h K B V \<and>
    ri_nwss_equiv k G (H(h := Some K)) T U V"
proof -
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nwss_equiv_parts(1), fact rel_at)
  have wf: "ri_world_wf G H T" by (rule ri_config_carrier_world, fact xc)
  have fg: "finite (dom G)" by (rule ri_world_finite_parts(1), fact wf)
  have fa: "finite (atom ` dom G)" by (rule finite_imageI, fact fg)
  obtain n :: ri_name where an: "atom n \<notin> atom ` dom G" by (rule obtain_at_base[OF fa])
  have nf: "n \<notin> dom G" using an by auto
  from ri_nwss_equiv_hw_total[OF rel_at nf hf, where K=K] obtain A B U V where
    ex: "ri_public_extension G H T (G(n := Some K)) X A" and ey: "ri_public_extension G H T (G(n := Some K)) Y B"
    and px: "ri_promotion G H T n h K A U" and py: "ri_promotion G H T n h K B V"
    and end_at: "ri_nwss_equiv k G (H(h := Some K)) T U V" by (elim exE conjE)
  show ?thesis by (rule exI[where x=n], rule exI[where x=A], rule exI[where x=B], rule exI[where x=U], rule exI[where x=V],
      rule conjI, fact nf, rule conjI, fact ex, rule conjI, fact ey, rule conjI, fact px, rule conjI, fact py, fact end_at)
qed


section \<open>NWSS Finite Unary\<close>

(* Source theory: RI_NWSS_Finite_Unary (v1.1.0). Original body follows. *)

text \<open>Original finite unary closure, using the two already proved
single-image theorems for arbitrary NWSS families. A word specifies the
outermost-to-innermost sequence of unary constructors; each image also
contains its argument. Taking the union of the word images therefore
captures exactly the least family closed under both original graphs.
No context closure or transitivity of the maximal NWSS is used.\<close>
datatype ri_unary_tag = RIUProm | RIUSeal

fun ri_unary_image :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> ri_unary_tag list \<Rightarrow> 'd ri_nwss_family" where
  "ri_unary_image R [] = R"
| "ri_unary_image R (RIUProm # w) = ri_nwss_prom_image (ri_unary_image R w)"
| "ri_unary_image R (RIUSeal # w) = ri_nwss_seal_image (ri_unary_image R w)"

lemma ri_unary_image_nwss:
  fixes R :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes base_at: "ri_nwss k R"
  shows "ri_nwss k (ri_unary_image R w)"
proof (induction w)
  case Nil
  show ?case unfolding ri_unary_image.simps by (fact base_at)
next
  case (Cons a w)
  show ?case
  proof (cases a)
    case RIUProm
    show ?thesis unfolding RIUProm ri_unary_image.simps
      by (rule ri_nwss_prom_image_is_nwss, fact Cons.IH)
  next
    case RIUSeal
    show ?thesis unfolding RIUSeal ri_unary_image.simps
      by (rule ri_nwss_seal_image_is_nwss, fact Cons.IH)
  qed
qed

definition ri_unary_closure :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nwss_family" where
  "ri_unary_closure R = ri_nwss_union (range (ri_unary_image R))"

lemma ri_unary_closureI:
  assumes at: "ri_unary_image R w G H T X Y"
  shows "ri_unary_closure R G H T X Y"
  unfolding ri_unary_closure_def
  by (rule ri_nwss_unionI[where R="ri_unary_image R w"], rule rangeI, fact at)

lemma ri_unary_closureE:
  assumes at: "ri_unary_closure R G H T X Y"
  obtains w where "ri_unary_image R w G H T X Y"
  using at unfolding ri_unary_closure_def ri_nwss_union_def by blast

lemma ri_unary_closure_base:
  assumes at: "R G H T X Y"
  shows "ri_unary_closure R G H T X Y"
proof -
  have base_at: "ri_unary_image R [] G H T X Y" unfolding ri_unary_image.simps by (fact at)
  show ?thesis by (rule ri_unary_closureI, fact base_at)
qed

lemma ri_unary_closure_prom:
  assumes at: "ri_unary_closure R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_unary_closure R G (H(h := Some K)) T U V"
proof -
  from at obtain w where base_at: "ri_unary_image R w (G(n := Some K)) H T X Y" by (rule ri_unary_closureE)
  have next_at: "ri_unary_image R (RIUProm # w) G (H(h := Some K)) T U V"
    unfolding ri_unary_image.simps by (rule ri_nwss_prom_imageI, fact base_at, fact px, fact py)
  show ?thesis by (rule ri_unary_closureI, fact next_at)
qed

lemma ri_unary_closure_seal:
  assumes at: "ri_unary_closure R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_unary_closure R G H T U V"
proof -
  from at obtain w where base_at: "ri_unary_image R w G (H(h := Some K)) T X Y" by (rule ri_unary_closureE)
  have next_at: "ri_unary_image R (RIUSeal # w) G H T U V"
    unfolding ri_unary_image.simps by (rule ri_nwss_seal_imageI, fact base_at, fact sx, fact sy)
  show ?thesis by (rule ri_unary_closureI, fact next_at)
qed

text \<open>Leastness is proved independently of the NWSS property.
Thus the word-union is the original closure, not an overapproximation.\<close>
lemma ri_unary_image_least:
  fixes R S :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes base_at: "\<And>G H T X Y. R G H T X Y \<Longrightarrow> S G H T X Y"
    and prom_at: "\<And>G H T n h K X Y U V. S (G(n := Some K)) H T X Y \<Longrightarrow>
      ri_promotion G H T n h K X U \<Longrightarrow> ri_promotion G H T n h K Y V \<Longrightarrow> S G (H(h := Some K)) T U V"
    and seal_at: "\<And>G H T h K X Y U V. S G (H(h := Some K)) T X Y \<Longrightarrow>
      ri_handle_seal G H T h K X U \<Longrightarrow> ri_handle_seal G H T h K Y V \<Longrightarrow> S G H T U V"
    and rel_at: "ri_unary_image R w G H T X Y"
  shows "S G H T X Y"
  using rel_at
proof (induction w arbitrary: G H T X Y)
  case Nil
  have at: "R G H T X Y" by (fact Nil.prems[unfolded ri_unary_image.simps])
  show ?case by (rule base_at, fact at)
next
  case (Cons a w)
  show ?case
  proof (cases a)
    case RIUProm
    have step: "ri_nwss_prom_image (ri_unary_image R w) G H T X Y"
      by (fact Cons.prems[unfolded RIUProm ri_unary_image.simps])
    note cases_at = step[unfolded ri_nwss_prom_image_def]
    from cases_at show ?thesis
    proof (elim disjE)
      assume old: "ri_unary_image R w G H T X Y"
      show ?thesis by (rule Cons.IH, fact old)
    next
      assume ex: "\<exists>J n h K A B. H = J(h := Some K) \<and>
        ri_unary_image R w (G(n := Some K)) J T A B \<and>
        ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y"
      from ex obtain J n h K A B where hh: "H = J(h := Some K)"
        and old: "ri_unary_image R w (G(n := Some K)) J T A B"
        and px: "ri_promotion G J T n h K A X" and py: "ri_promotion G J T n h K B Y" by (elim exE conjE)
      have mid: "S (G(n := Some K)) J T A B" by (rule Cons.IH, fact old)
      show ?thesis unfolding hh by (rule prom_at, fact mid, fact px, fact py)
    qed
  next
    case RIUSeal
    have step: "ri_nwss_seal_image (ri_unary_image R w) G H T X Y"
      by (fact Cons.prems[unfolded RIUSeal ri_unary_image.simps])
    note cases_at = step[unfolded ri_nwss_seal_image_def]
    from cases_at show ?thesis
    proof (elim disjE)
      assume old: "ri_unary_image R w G H T X Y"
      show ?thesis by (rule Cons.IH, fact old)
    next
      assume ex: "\<exists>h K A B. ri_unary_image R w G (H(h := Some K)) T A B \<and>
        ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y"
      from ex obtain h K A B where old: "ri_unary_image R w G (H(h := Some K)) T A B"
        and sx: "ri_handle_seal G H T h K A X" and sy: "ri_handle_seal G H T h K B Y" by (elim exE conjE)
      have mid: "S G (H(h := Some K)) T A B" by (rule Cons.IH, fact old)
      show ?thesis by (rule seal_at, fact mid, fact sx, fact sy)
    qed
  qed
qed

lemma ri_unary_closure_least:
  fixes R S :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes base_at: "\<And>G H T X Y. R G H T X Y \<Longrightarrow> S G H T X Y"
    and prom_at: "\<And>G H T n h K X Y U V. S (G(n := Some K)) H T X Y \<Longrightarrow>
      ri_promotion G H T n h K X U \<Longrightarrow> ri_promotion G H T n h K Y V \<Longrightarrow> S G (H(h := Some K)) T U V"
    and seal_at: "\<And>G H T h K X Y U V. S G (H(h := Some K)) T X Y \<Longrightarrow>
      ri_handle_seal G H T h K X U \<Longrightarrow> ri_handle_seal G H T h K Y V \<Longrightarrow> S G H T U V"
    and rel_at: "ri_unary_closure R G H T X Y"
  shows "S G H T X Y"
proof -
  from rel_at obtain w where at: "ri_unary_image R w G H T X Y" by (rule ri_unary_closureE)
  show ?thesis by (rule ri_unary_image_least[where R=R and w=w], rule base_at, assumption,
      rule prom_at, assumption, assumption, assumption, rule seal_at, assumption, assumption, assumption, fact at)
qed

lemma ri_unary_closure_is_nwss:
  fixes R :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes family_at: "ri_nwss k R"
  shows "ri_nwss k (ri_unary_closure R)"
  unfolding ri_unary_closure_def
proof (rule ri_nwss_union_closed)
  fix S
  assume mem_at: "S \<in> range (ri_unary_image R)"
  from mem_at obtain w where eq: "S = ri_unary_image R w" by blast
  show "ri_nwss k S" unfolding eq by (rule ri_unary_image_nwss, fact family_at)
qed

lemma ri_unary_closure_maximal:
  fixes R :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes family_at: "ri_nwss k R" and at: "ri_unary_closure R G H T X Y"
  shows "ri_nwss_equiv k G H T X Y"
  by (rule ri_nwss_equiv_greatest, rule ri_unary_closure_is_nwss, fact family_at, fact at)

lemma ri_unary_closure_equiv:
  "ri_unary_closure (ri_nwss_equiv k :: 'd::{fs,ab_group_add} ri_nwss_family) = ri_nwss_equiv k"
proof (rule ext, rule ext, rule ext, rule ext, rule ext)
  fix G H T X Y
  show "ri_unary_closure (ri_nwss_equiv k) G H T X Y = ri_nwss_equiv k G H T X Y"
  proof (rule iffI)
    assume at: "ri_unary_closure (ri_nwss_equiv k) G H T X Y"
    show "ri_nwss_equiv k G H T X Y" by (rule ri_unary_closure_maximal, rule ri_nwss_equiv_is_nwss, fact at)
  next
    assume at: "ri_nwss_equiv k G H T X Y"
    show "ri_unary_closure (ri_nwss_equiv k) G H T X Y" by (rule ri_unary_closure_base, fact at)
  qed
qed

end
