theory RI_RW6_D6_Ren_Support
  imports "RI_RW6_D6_Ren_Action.RI_RW6_D6_Ren_Action"
begin

text \<open>Set-of-representatives quotient of generated presentations, not
raw equality of polynomials or a new syntax. All operations on classes below
are asserted on generated classes only. Finite change refers to the set of
points moved by a total name map, not a permutation support.\<close>

definition d6_class :: "ri_discipline \<Rightarrow> ri_input \<Rightarrow> ri_input set" where
  "d6_class k e = {f. ri_input_iso k e k f}"

definition d6_act :: "ri_discipline \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> ri_input set \<Rightarrow> ri_input set" where
  "d6_act k g X = \<Union>((\<lambda>e. d6_class k (ri_rename g e)) ` X)"

definition d6_finite_change :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> bool" where
  "d6_finite_change g \<longleftrightarrow> finite {a. g a \<noteq> a}"

definition d6_support :: "ri_discipline \<Rightarrow> ri_name set \<Rightarrow> ri_input set \<Rightarrow> bool" where
  "d6_support k B X \<longleftrightarrow> finite B \<and>
    (\<forall>g h. d6_finite_change g \<longrightarrow> d6_finite_change h \<longrightarrow>
      (\<forall>a\<in>B. g a = h a) \<longrightarrow> d6_act k g X = d6_act k h X)"

definition d6_least_support :: "ri_discipline \<Rightarrow> ri_input set \<Rightarrow> ri_name set" where
  "d6_least_support k X = \<Inter>{B. d6_support k B X}"

lemma d6_iso_refl: "ri_input_iso k e k e"
  by (rule ri_pres_iso_refl)
lemma d6_iso_sym:
  assumes iso: "ri_input_iso k e k f"
  shows "ri_input_iso k f k e"
  by (rule ri_pres_iso_sym[OF iso]) (simp only: ri_res_vars subset_refl)
lemma d6_iso_trans:
  assumes left: "ri_input_iso k e k f" and right: "ri_input_iso k f k u"
  shows "ri_input_iso k e k u"
  by (rule rw3_pres_trans[OF left right])
lemma d6_class_self: "e \<in> d6_class k e"
  unfolding d6_class_def by (rule CollectI, rule d6_iso_refl)
lemma d6_class_eq:
  "d6_class k e = d6_class k f \<longleftrightarrow> ri_input_iso k e k f"
proof
  assume eq: "d6_class k e = d6_class k f"
  have "f \<in> d6_class k e" using d6_class_self[where e=f and k=k] by (simp only: eq)
  then show "ri_input_iso k e k f" unfolding d6_class_def by (rule CollectD)
next
  assume iso: "ri_input_iso k e k f"
  have rev: "ri_input_iso k f k e" by (rule d6_iso_sym[OF iso])
  show "d6_class k e = d6_class k f"
  proof (rule equalityI)
    show "d6_class k e \<subseteq> d6_class k f"
    proof (rule subsetI)
      fix u assume "u \<in> d6_class k e"
      then have eu: "ri_input_iso k e k u" unfolding d6_class_def by (rule CollectD)
      show "u \<in> d6_class k f" unfolding d6_class_def
        by (rule CollectI, rule d6_iso_trans[OF rev eu])
    qed
    show "d6_class k f \<subseteq> d6_class k e"
    proof (rule subsetI)
      fix u assume "u \<in> d6_class k f"
      then have fu: "ri_input_iso k f k u" unfolding d6_class_def by (rule CollectD)
      show "u \<in> d6_class k e" unfolding d6_class_def
        by (rule CollectI, rule d6_iso_trans[OF iso fu])
    qed
  qed
qed

lemma d6_act_class:
  "d6_act k g (d6_class k e) = d6_class k (ri_rename g e)"
proof -
  have each: "d6_class k (ri_rename g f) = d6_class k (ri_rename g e)"
    if mem: "f \<in> d6_class k e" for f
  proof -
    have ef: "ri_input_iso k e k f" using mem unfolding d6_class_def by (rule CollectD)
    have img: "ri_input_iso k (ri_rename g e) k (ri_rename g f)"
      by (rule d6_iso_rename[OF ef])
    have eq: "d6_class k (ri_rename g e) = d6_class k (ri_rename g f)"
      by (rule d6_class_eq[THEN iffD2], rule img)
    show ?thesis by (rule eq[symmetric])
  qed
  have self: "e \<in> d6_class k e" by (rule d6_class_self)
  show ?thesis unfolding d6_act_def
  proof (rule equalityI)
    show "\<Union>((\<lambda>e. d6_class k (ri_rename g e)) ` d6_class k e) \<subseteq> d6_class k (ri_rename g e)"
      using each by auto
    show "d6_class k (ri_rename g e) \<subseteq> \<Union>((\<lambda>e. d6_class k (ri_rename g e)) ` d6_class k e)"
      using self by blast
  qed
qed

lemma d6_act_closed:
  assumes "X \<in> range (d6_class k)"
  shows "d6_act k g X \<in> range (d6_class k)"
  using assms by (auto simp: d6_act_class)
lemma d6_act_identity:
  assumes "X \<in> range (d6_class k)"
  shows "d6_act k id X = X"
  using assms by (auto simp: d6_act_class d6_rename_identity)
lemma d6_act_composition:
  assumes "X \<in> range (d6_class k)"
  shows "d6_act k h (d6_act k g X) = d6_act k (h \<circ> g) X"
  using assms by (auto simp: d6_act_class d6_rename_composition)

lemma d6_finite_change_id: "d6_finite_change id"
  by (simp add: d6_finite_change_def)
lemma d6_finite_change_comp:
  assumes "d6_finite_change g" "d6_finite_change h"
  shows "d6_finite_change (h \<circ> g)"
proof -
  have fin: "finite ({a. g a \<noteq> a} \<union> {a. h a \<noteq> a})"
    using assms unfolding d6_finite_change_def by simp
  have sub: "{a. (h \<circ> g) a \<noteq> a} \<subseteq> {a. g a \<noteq> a} \<union> {a. h a \<noteq> a}"
    by auto
  show ?thesis unfolding d6_finite_change_def by (rule finite_subset[OF sub fin])
qed
lemma d6_finite_change_update: "d6_finite_change (id(a := b))"
proof -
  have sub: "{x. (id(a := b)) x \<noteq> x} \<subseteq> {a}" by auto
  show ?thesis unfolding d6_finite_change_def by (rule finite_subset[OF sub]) simp
qed

text \<open>Fresh witness: use the RI fresh-declaration theorem already used in
RI_Input_Full_Abstraction, not an assumed fresh name in a fixed finite context.
The context is auxiliary; it does not constrain the action.\<close>
lemma d6_fresh_name:
  fixes B :: "ri_name set"
  assumes fin: "finite B"
  shows "\<exists>a::ri_name. a \<notin> B"
proof -
  let ?G = "(\<lambda>a. if a \<in> B then Some (RINameKind :: int ri_kind) else None) :: int ri_nctx"
  have dom_eq: "dom ?G = B" by (auto simp: dom_def)
  have fg: "finite (dom ?G)" using fin by (simp only: dom_eq)
  obtain a :: ri_name where fresh: "a \<notin> dom ?G"
    using ri_subst_fresh_decl[OF fg] by (elim exE)
  have "a \<notin> B" by (fact fresh[unfolded dom_eq])
  then show ?thesis by (rule exI)
qed

lemma d6_support_names: "d6_support k (ri_input_names e) (d6_class k e)"
  unfolding d6_support_def
proof (rule conjI)
  show "finite (ri_input_names e)" by (rule ri_input_names_finite)
  show "\<forall>g h. d6_finite_change g \<longrightarrow> d6_finite_change h \<longrightarrow>
       (\<forall>a\<in>ri_input_names e. g a = h a) \<longrightarrow>
       d6_act k g (d6_class k e) = d6_act k h (d6_class k e)"
  proof (intro allI impI)
    fix g h :: "ri_name \<Rightarrow> ri_name"
    assume "d6_finite_change g" "d6_finite_change h"
       and agree: "\<forall>a\<in>ri_input_names e. g a = h a"
    have eq: "ri_rename g e = ri_rename h e" by (rule d6_rename_agreement[OF agree])
    show "d6_act k g (d6_class k e) = d6_act k h (d6_class k e)"
      by (simp only: d6_act_class eq)
  qed
qed

lemma d6_support_least:
  assumes sup: "d6_support k B (d6_class k e)"
  shows "ri_input_names e \<subseteq> B"
proof (rule subsetI, rule ccontr)
  fix a assume mem: "a \<in> ri_input_names e" and outside: "a \<notin> B"
  obtain c where fresh: "c \<notin> ri_input_names e"
    using d6_fresh_name[OF ri_input_names_finite[of e]] by (elim exE)
  let ?g = "id(a := c)"
  have fc: "d6_finite_change ?g" by (rule d6_finite_change_update)
  have agree: "\<forall>x\<in>B. id x = ?g x" using outside by simp
  have act: "d6_act k id (d6_class k e) = d6_act k ?g (d6_class k e)"
    using sup d6_finite_change_id fc agree unfolding d6_support_def by blast
  have classes: "d6_class k e = d6_class k (ri_rename ?g e)"
    using act by (simp only: d6_act_class d6_rename_identity)
  have iso: "ri_input_iso k e k (ri_rename ?g e)" by (rule d6_class_eq[THEN iffD1], rule classes)
  have eq: "ri_input_names e = ri_input_names (ri_rename ?g e)" by (rule d6_iso_names[OF iso])
  have hit0: "?g a \<in> ?g ` ri_input_names e" by (rule imageI[where f="?g"], rule mem)
  have hit: "c \<in> ?g ` ri_input_names e" using hit0 by (simp only: fun_upd_same)
  have "c \<in> ri_input_names (ri_rename ?g e)" using hit by (simp only: d6_names_image)
  then have "c \<in> ri_input_names e" using eq by simp
  then show False by (rule notE[OF fresh])
qed

lemma d6_support_exact_iff:
  "d6_support k B (d6_class k e) \<longleftrightarrow> finite B \<and> ri_input_names e \<subseteq> B"
proof
  assume sup: "d6_support k B (d6_class k e)"
  have fin: "finite B" using sup unfolding d6_support_def by (rule conjunct1)
  show "finite B \<and> ri_input_names e \<subseteq> B"
    by (rule conjI[OF fin d6_support_least[OF sup]])
next
  assume rhs: "finite B \<and> ri_input_names e \<subseteq> B"
  have fin: "finite B" by (rule conjunct1[OF rhs])
  have sub: "ri_input_names e \<subseteq> B" by (rule conjunct2[OF rhs])
  show "d6_support k B (d6_class k e)" unfolding d6_support_def
  proof (rule conjI)
    show "finite B" by (fact fin)
    show "\<forall>g h. d6_finite_change g \<longrightarrow> d6_finite_change h \<longrightarrow>
       (\<forall>a\<in>B. g a = h a) \<longrightarrow>
       d6_act k g (d6_class k e) = d6_act k h (d6_class k e)"
    proof (intro allI impI)
      fix g h :: "ri_name \<Rightarrow> ri_name"
      assume "d6_finite_change g" "d6_finite_change h"
        and agree: "\<forall>a\<in>B. g a = h a"
      have small: "\<forall>a\<in>ri_input_names e. g a = h a"
      proof (rule ballI)
        fix a assume a: "a \<in> ri_input_names e"
        have aB: "a \<in> B" by (rule subsetD[OF sub a])
        show "g a = h a" by (rule bspec[OF agree aB])
      qed
      have eq: "ri_rename g e = ri_rename h e" by (rule d6_rename_agreement[OF small])
      show "d6_act k g (d6_class k e) = d6_act k h (d6_class k e)" by (simp only: d6_act_class eq)
    qed
  qed
qed

lemma d6_exact_support:
  "d6_least_support k (d6_class k e) = ri_input_names e"
  unfolding d6_least_support_def
  using d6_support_names[of k e] d6_support_least[where k=k and e=e] by auto

theorem d6_relevance:
  "d6_least_support k (d6_act k g (d6_class k e)) = g ` d6_least_support k (d6_class k e)"
  by (simp only: d6_act_class d6_exact_support d6_names_image)

lemma d6_sharing_zero_support:
  shows "d6_least_support Sharing (d6_class Sharing (RIAdd (RILeaf a) (RINeg (RILeaf a)))) = {a}"
    and "ri_poly_eq (rw6_name_poly (RIAdd (RILeaf a) (RINeg (RILeaf a)))) (RI_C 0)"
proof -
  show "d6_least_support Sharing (d6_class Sharing (RIAdd (RILeaf a) (RINeg (RILeaf a)))) = {a}"
    by (simp only: d6_exact_support d6_names_Add d6_names_Neg d6_names_Leaf Un_absorb)
  show "ri_poly_eq (rw6_name_poly (RIAdd (RILeaf a) (RINeg (RILeaf a)))) (RI_C 0)"
    by (rule rw6_zero_input_poly)
qed

end
