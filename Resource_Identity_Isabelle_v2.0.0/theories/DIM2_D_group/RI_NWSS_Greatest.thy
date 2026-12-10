theory RI_NWSS_Greatest
  imports RI_NWSS_Clauses
begin

text \<open>FV157 lem:na-greatest. A family relates only admissible
configurations; the same family is used at every world and after every
matching or closure operation. The union argument is not a proof of
reflexivity, transitivity, context closure or full abstraction.\<close>
definition ri_nwss :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family \<Rightarrow> bool" where
  "ri_nwss k R \<longleftrightarrow>
    (\<forall>G H T X Y. R G H T X Y \<longrightarrow>
      X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
      R G H T Y X \<and> ri_nwss_obligations k R G H T X Y)"

lemma ri_nwssI:
  fixes R :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes typed_at: "\<And>G H T X Y. R G H T X Y \<Longrightarrow> X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    and sym_at: "\<And>G H T X Y. R G H T X Y \<Longrightarrow> R G H T Y X"
    and obs_at: "\<And>G H T X Y. R G H T X Y \<Longrightarrow> ri_nwss_obligations k R G H T X Y"
  shows "ri_nwss k R"
  unfolding ri_nwss_def
proof (intro allI impI)
  fix G H T X Y
  assume pair_at: "R G H T X Y"
  have typed_pair: "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T" by (rule typed_at, fact pair_at)
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
      R G H T Y X \<and> ri_nwss_obligations k R G H T X Y"
    by (rule conjI, fact typed_pair[THEN conjunct1], rule conjI, fact typed_pair[THEN conjunct2],
        rule conjI, rule sym_at, fact pair_at, rule obs_at, fact pair_at)
qed

lemma ri_nwss_parts:
  assumes nwss_at: "ri_nwss k R" and pair_at: "R G H T X Y"
  shows "X \<in> ri_config_carrier G H T"
    and "Y \<in> ri_config_carrier G H T"
    and "R G H T Y X"
    and "ri_nwss_obligations k R G H T X Y"
  using nwss_at pair_at unfolding ri_nwss_def by blast+

definition ri_nwss_union :: "('d ri_nwss_family) set \<Rightarrow> 'd ri_nwss_family" where
  "ri_nwss_union A G H T X Y \<longleftrightarrow> (\<exists>R\<in>A. R G H T X Y)"

lemma ri_nwss_unionI:
  assumes member_at: "R \<in> A" and pair_at: "R G H T X Y"
  shows "ri_nwss_union A G H T X Y"
  unfolding ri_nwss_union_def by (rule bexI[where x=R], fact pair_at, fact member_at)

lemma ri_nwss_union_closed:
  fixes A :: "('d::{fs,ab_group_add} ri_nwss_family) set"
  assumes family_at: "\<And>R. R \<in> A \<Longrightarrow> ri_nwss k R"
  shows "ri_nwss k (ri_nwss_union A)"
proof (rule ri_nwssI)
  fix G H T X Y
  assume pair_at: "ri_nwss_union A G H T X Y"
  from pair_at obtain R where mem_at: "R \<in> A" and rel_at: "R G H T X Y"
    unfolding ri_nwss_union_def by (elim bexE)
  have nwss_at: "ri_nwss k R" by (rule family_at, fact mem_at)
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    by (rule conjI, rule ri_nwss_parts(1), fact nwss_at, fact rel_at,
        rule ri_nwss_parts(2), fact nwss_at, fact rel_at)
next
  fix G H T X Y
  assume pair_at: "ri_nwss_union A G H T X Y"
  from pair_at obtain R where mem_at: "R \<in> A" and rel_at: "R G H T X Y"
    unfolding ri_nwss_union_def by (elim bexE)
  have nwss_at: "ri_nwss k R" by (rule family_at, fact mem_at)
  show "ri_nwss_union A G H T Y X"
    by (rule ri_nwss_unionI, fact mem_at, rule ri_nwss_parts(3), fact nwss_at, fact rel_at)
next
  fix G H T X Y
  assume pair_at: "ri_nwss_union A G H T X Y"
  from pair_at obtain R where mem_at: "R \<in> A" and rel_at: "R G H T X Y"
    unfolding ri_nwss_union_def by (elim bexE)
  have nwss_at: "ri_nwss k R" by (rule family_at, fact mem_at)
  have obs_at: "ri_nwss_obligations k R G H T X Y" by (rule ri_nwss_parts(4), fact nwss_at, fact rel_at)
  show "ri_nwss_obligations k (ri_nwss_union A) G H T X Y"
  proof (rule ri_nwss_obligations_mono[where R=R])
    fix J L U P Q
    assume rel_new: "R J L U P Q"
    show "ri_nwss_union A J L U P Q" by (rule ri_nwss_unionI, fact mem_at, fact rel_new)
  next
    show "ri_nwss_obligations k R G H T X Y" by (fact obs_at)
  qed
qed

definition ri_nwss_equiv :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family" where
  "ri_nwss_equiv k = ri_nwss_union {R. ri_nwss k R}"

lemma ri_nwss_equiv_is_nwss:
  "ri_nwss k (ri_nwss_equiv k :: 'd::{fs,ab_group_add} ri_nwss_family)"
  unfolding ri_nwss_equiv_def
  by (rule ri_nwss_union_closed, simp only: mem_Collect_eq)

lemma ri_nwss_equiv_greatest:
  assumes nwss_at: "ri_nwss k R" and rel_at: "R G H T X Y"
  shows "ri_nwss_equiv k G H T X Y"
  unfolding ri_nwss_equiv_def
  by (rule ri_nwss_unionI[where R=R], simp only: mem_Collect_eq nwss_at, fact rel_at)

lemma ri_nwss_equiv_iff:
  "ri_nwss_equiv k G H T X Y \<longleftrightarrow> (\<exists>R. ri_nwss k R \<and> R G H T X Y)"
proof (rule iffI)
  assume rel_at: "ri_nwss_equiv k G H T X Y"
  show "\<exists>R. ri_nwss k R \<and> R G H T X Y"
    by (rule exI[where x="ri_nwss_equiv k"], rule conjI,
        rule ri_nwss_equiv_is_nwss, fact rel_at)
next
  assume ex_at: "\<exists>R. ri_nwss k R \<and> R G H T X Y"
  from ex_at obtain R where nwss_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    by (elim exE conjE)
  show "ri_nwss_equiv k G H T X Y"
    by (rule ri_nwss_equiv_greatest, fact nwss_at, fact rel_at)
qed

lemma ri_nwss_equiv_parts:
  assumes rel_at: "ri_nwss_equiv k G H T X Y"
  shows "X \<in> ri_config_carrier G H T"
    and "Y \<in> ri_config_carrier G H T"
    and "ri_nwss_equiv k G H T Y X"
    and "ri_nwss_obligations k (ri_nwss_equiv k) G H T X Y"
  by (rule ri_nwss_parts(1), rule ri_nwss_equiv_is_nwss, fact rel_at,
      rule ri_nwss_parts(2), rule ri_nwss_equiv_is_nwss, fact rel_at,
      rule ri_nwss_parts(3), rule ri_nwss_equiv_is_nwss, fact rel_at,
      rule ri_nwss_parts(4), rule ri_nwss_equiv_is_nwss, fact rel_at)

end
