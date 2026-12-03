theory RI_NWSS_Finite_Unary
  imports RI_NWSS_Handle_Weakening
begin

text \<open>Original finite unary closure, using the two already proved
single-image theorems for arbitrary NWSS families. A word specifies the
outermost-to-innermost sequence of unary constructors; each image also
contains its argument. Taking the union of the word images therefore
captures exactly the least family closed under both original graphs.
No context closure or transitivity of the maximal NWSS is used.\<close>
datatype ri_unary_tag = RIUProm | RIUSeal

fun ri_unary_image :: "'d::fs ri_nwss_family \<Rightarrow> ri_unary_tag list \<Rightarrow> 'd ri_nwss_family" where
  "ri_unary_image R [] = R"
| "ri_unary_image R (RIUProm # w) = ri_nwss_prom_image (ri_unary_image R w)"
| "ri_unary_image R (RIUSeal # w) = ri_nwss_seal_image (ri_unary_image R w)"

lemma ri_unary_image_nwss:
  fixes R :: "'d::fs ri_nwss_family"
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

definition ri_unary_closure :: "'d::fs ri_nwss_family \<Rightarrow> 'd ri_nwss_family" where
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
  fixes R S :: "'d::fs ri_nwss_family"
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
  fixes R S :: "'d::fs ri_nwss_family"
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
  fixes R :: "'d::fs ri_nwss_family"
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
  fixes R :: "'d::fs ri_nwss_family"
  assumes family_at: "ri_nwss k R" and at: "ri_unary_closure R G H T X Y"
  shows "ri_nwss_equiv k G H T X Y"
  by (rule ri_nwss_equiv_greatest, rule ri_unary_closure_is_nwss, fact family_at, fact at)

lemma ri_unary_closure_equiv:
  "ri_unary_closure (ri_nwss_equiv k :: 'd::fs ri_nwss_family) = ri_nwss_equiv k"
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
