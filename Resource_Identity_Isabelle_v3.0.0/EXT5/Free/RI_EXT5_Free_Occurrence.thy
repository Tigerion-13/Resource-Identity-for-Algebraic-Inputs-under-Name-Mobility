theory RI_EXT5_Free_Occurrence
  imports RI_EXT5_Free_Quotient
begin

definition ri_ext_lin_space :: "ri_input set set" where
  "ri_ext_lin_space = d6_class Occurrence ` {e. ri_ext_linear e}"

lemma ri_ext_lin_spaceI:
  assumes "ri_ext_linear e"
  shows "d6_class Occurrence e \<in> ri_ext_lin_space"
  unfolding ri_ext_lin_space_def by (rule imageI, rule CollectI, fact assms)

lemma ri_ext_lin_spaceE:
  assumes X: "X \<in> ri_ext_lin_space"
  obtains e where "ri_ext_linear e" "X = d6_class Occurrence e"
proof -
  obtain e where e: "e \<in> {e. ri_ext_linear e}" and eq: "X = d6_class Occurrence e"
    using X unfolding ri_ext_lin_space_def by (rule imageE) (rule that, assumption, assumption)
  have lin: "ri_ext_linear e" by (rule CollectD, fact e)
  show thesis by (rule that, fact lin, fact eq)
qed

lemma ri_ext_lin_generated:
  assumes X: "X \<in> ri_ext_lin_space"
  shows "X \<in> range (d6_class Occurrence)"
proof -
  obtain e where "ri_ext_linear e" and eq: "X = d6_class Occurrence e" using X by (rule ri_ext_lin_spaceE)
  show ?thesis unfolding eq by (rule rangeI)
qed

lemma ri_ext_lin_perm_closed:
  assumes X: "X \<in> ri_ext_lin_space" and p: "ri_ext_perm p"
  shows "d6_act Occurrence p X \<in> ri_ext_lin_space"
proof -
  obtain e where lin: "ri_ext_linear e" and eq: "X = d6_class Occurrence e" using X by (rule ri_ext_lin_spaceE)
  have bij: "bij p" by (rule p[THEN conjunct1])
  have inj: "inj_on p (ri_input_names e)" using bij unfolding bij_betw_def inj_on_def by auto
  have lin': "ri_ext_linear (ri_rename p e)" by (rule ri_ext_linear_rename, fact lin, fact inj)
  show ?thesis unfolding eq d6_act_class by (rule ri_ext_lin_spaceI, fact lin')
qed

text \<open>Permutation support and renaming support coincide on the actual
generated RI classes. This also identifies the support used by F(Xlin).\<close>
lemma ri_ext_perm_support_iff:
  "(finite B \<and> (\<forall>p. ri_ext_perm p \<longrightarrow> (\<forall>a\<in>B. p a = a) \<longrightarrow>
       d6_act k p (d6_class k e) = d6_class k e)) \<longleftrightarrow>
    (finite B \<and> ri_input_names e \<subseteq> B)"
proof
  assume sup: "finite B \<and> (\<forall>p. ri_ext_perm p \<longrightarrow> (\<forall>a\<in>B. p a = a) \<longrightarrow> d6_act k p (d6_class k e) = d6_class k e)"
  have fin: "finite B" by (rule sup[THEN conjunct1])
  have fixes_support: "\<forall>p. ri_ext_perm p \<longrightarrow> (\<forall>a\<in>B. p a = a) \<longrightarrow> d6_act k p (d6_class k e) = d6_class k e"
    by (rule sup[THEN conjunct2])
  show "finite B \<and> ri_input_names e \<subseteq> B"
  proof (rule conjI, fact fin, rule subsetI, rule ccontr)
    fix a assume a: "a \<in> ri_input_names e" and out: "a \<notin> B"
    have fn: "finite (B \<union> ri_input_names e)" using fin ri_input_names_finite[of e] by simp
    obtain c where c: "c \<notin> B \<union> ri_input_names e" using d6_fresh_name[OF fn] by (elim exE)
    have cB: "c \<notin> B" using c by auto
    have ce: "c \<notin> ri_input_names e" using c by auto
    let ?p = "ri_ext_swap a c"
    have p: "ri_ext_perm ?p" by (rule ri_ext_swap_perm)
    have pB: "\<forall>x\<in>B. ?p x = x" using out cB by auto
    have imp: "ri_ext_perm ?p \<longrightarrow> (\<forall>a\<in>B. ?p a = a) \<longrightarrow> d6_act k ?p (d6_class k e) = d6_class k e"
      by (rule fixes_support[THEN spec[where x="?p"]])
    have act: "d6_act k ?p (d6_class k e) = d6_class k e" by (rule mp, rule mp, fact imp, fact p, fact pB)
    have eq: "d6_class k (ri_rename ?p e) = d6_class k e" by (fact act[unfolded d6_act_class])
    have iso: "ri_input_iso k (ri_rename ?p e) k e" by (rule d6_class_eq[THEN iffD1], fact eq)
    have names: "ri_input_names (ri_rename ?p e) = ri_input_names e" by (rule d6_iso_names, fact iso)
    have hit: "?p a \<in> ?p ` ri_input_names e" by (rule imageI[where f="?p"], fact a)
    have pa: "?p a = c" by simp
    have hit0: "c \<in> ?p ` ri_input_names e" by (fact hit[unfolded pa])
    have hit1: "c \<in> ri_input_names (ri_rename ?p e)" unfolding d6_names_image by (fact hit0)
    have hit': "c \<in> ri_input_names e" by (fact hit1[unfolded names])
    show False by (rule notE, fact ce, fact hit')
  qed
next
  assume rhs: "finite B \<and> ri_input_names e \<subseteq> B"
  have fin: "finite B" by (rule rhs[THEN conjunct1])
  have sub: "ri_input_names e \<subseteq> B" by (rule rhs[THEN conjunct2])
  show "finite B \<and> (\<forall>p. ri_ext_perm p \<longrightarrow> (\<forall>a\<in>B. p a = a) \<longrightarrow> d6_act k p (d6_class k e) = d6_class k e)"
  proof (rule conjI, fact fin, intro allI impI)
    fix p assume "ri_ext_perm p" and ag: "\<forall>a\<in>B. p a = a"
    have small: "\<forall>a\<in>ri_input_names e. p a = id a" using ag sub by auto
    have eq: "ri_rename p e = ri_rename id e" by (rule d6_rename_agreement, fact small)
    show "d6_act k p (d6_class k e) = d6_class k e" by (simp only: d6_act_class eq d6_rename_identity)
  qed
qed

lemma ri_ext_lin_support_finite:
  assumes X: "X \<in> ri_ext_lin_space"
  shows "finite (d6_least_support Occurrence X)"
proof -
  obtain e where "ri_ext_linear e" and eq: "X = d6_class Occurrence e" using X by (rule ri_ext_lin_spaceE)
  show ?thesis unfolding eq d6_exact_support by (rule ri_input_names_finite)
qed

lemma ri_ext_lin_support_fixed:
  assumes X: "X \<in> ri_ext_lin_space" and p: "ri_ext_perm p"
    and ag: "\<forall>a\<in>d6_least_support Occurrence X. p a = a"
  shows "d6_act Occurrence p X = X"
proof -
  obtain e where "ri_ext_linear e" and eq: "X = d6_class Occurrence e" using X by (rule ri_ext_lin_spaceE)
  have small: "\<forall>a\<in>ri_input_names e. p a = id a" using ag[unfolded eq d6_exact_support] by simp
  have ren: "ri_rename p e = ri_rename id e" by (rule d6_rename_agreement, fact small)
  show ?thesis by (simp only: eq d6_act_class ren d6_rename_identity)
qed

lemma ri_ext_lin_support_card:
  assumes X: "X \<in> ri_ext_lin_space" and p: "ri_ext_perm p"
  shows "card (d6_least_support Occurrence (d6_act Occurrence p X)) = card (d6_least_support Occurrence X)"
proof -
  obtain e where "ri_ext_linear e" and eq: "X = d6_class Occurrence e" using X by (rule ri_ext_lin_spaceE)
  have bij: "bij p" by (rule p[THEN conjunct1])
  have inj: "inj_on p (ri_input_names e)" using bij unfolding bij_betw_def inj_on_def by auto
  have card: "card (p ` ri_input_names e) = card (ri_input_names e)" by (rule card_image, fact inj)
  show ?thesis unfolding eq d6_relevance d6_exact_support by (fact card)
qed

abbreviation ri_ext_occ_free_class where
  "ri_ext_occ_free_class \<equiv> ri_ext_free_class ri_ext_lin_space (d6_least_support Occurrence) (d6_act Occurrence)"

abbreviation ri_ext_occ_free_space where
  "ri_ext_occ_free_space \<equiv> ri_ext_free_space ri_ext_lin_space (d6_least_support Occurrence) (d6_act Occurrence)"

abbreviation ri_ext_occ_free_act where
  "ri_ext_occ_free_act \<equiv> ri_ext_free_act ri_ext_lin_space (d6_least_support Occurrence) (d6_act Occurrence)"

lemma ri_ext_occ_free_sound:
  assumes rel: "ri_ext_free_rel ri_ext_lin_space (d6_least_support Occurrence) (d6_act Occurrence) x y"
  shows "d6_act Occurrence (fst x) (snd x) = d6_act Occurrence (fst y) (snd y)"
proof (rule ri_ext_free_respects[where E="\<lambda>x. d6_act Occurrence (fst x) (snd x)"], fact rel)
  fix X m n assume X: "X \<in> ri_ext_lin_space" and m: "d6_finite_change m" and n: "d6_finite_change n"
    and ag: "\<forall>a\<in>d6_least_support Occurrence X. m a = n a"
  obtain e where "ri_ext_linear e" and eq: "X = d6_class Occurrence e" using X by (rule ri_ext_lin_spaceE)
  have names: "\<forall>a\<in>ri_input_names e. m a = n a" by (fact ag[unfolded eq d6_exact_support])
  have ren: "ri_rename m e = ri_rename n e" by (rule d6_rename_agreement, fact names)
  show "d6_act Occurrence (fst (m,X)) (snd (m,X)) = d6_act Occurrence (fst (n,X)) (snd (n,X))"
    by (simp only: fst_conv snd_conv eq d6_act_class ren)
next
  fix X p m assume X: "X \<in> ri_ext_lin_space" and "d6_act Occurrence p X \<in> ri_ext_lin_space"
    and "d6_finite_change m" and "ri_ext_perm p"
  have gen: "X \<in> range (d6_class Occurrence)" by (rule ri_ext_lin_generated, fact X)
  show "d6_act Occurrence (fst (m \<circ> p,X)) (snd (m \<circ> p,X)) =
    d6_act Occurrence (fst (m,d6_act Occurrence p X)) (snd (m,d6_act Occurrence p X))"
    unfolding fst_conv snd_conv by (rule sym, rule d6_act_composition, fact gen)
qed

lemma ri_ext_occ_free_complete:
  assumes X: "X \<in> ri_ext_lin_space" and Y: "Y \<in> ri_ext_lin_space"
    and m: "d6_finite_change m" and n: "d6_finite_change n"
    and eq: "d6_act Occurrence m X = d6_act Occurrence n Y"
  shows "ri_ext_occ_free_class (m,X) = ri_ext_occ_free_class (n,Y)"
proof -
  obtain e where e: "ri_ext_linear e" and Xe: "X = d6_class Occurrence e" using X by (rule ri_ext_lin_spaceE)
  obtain f where f: "ri_ext_linear f" and Yf: "Y = d6_class Occurrence f" using Y by (rule ri_ext_lin_spaceE)
  have eq': "d6_class Occurrence (ri_rename m e) = d6_class Occurrence (ri_rename n f)"
    by (fact eq[unfolded Xe Yf d6_act_class])
  have ex: "\<exists>p. ri_ext_perm p \<and> d6_class Occurrence (ri_rename p e) = d6_class Occurrence f \<and>
      (\<forall>a\<in>ri_input_names e. m a = n (p a))"
    by (rule ri_ext_linear_representation_unique, fact e, fact f, fact eq')
  from ex obtain p where pb: "bij p" and pfc: "d6_finite_change p"
    and pe: "d6_class Occurrence (ri_rename p e) = d6_class Occurrence f"
    and ag: "\<forall>a\<in>ri_input_names e. m a = n (p a)" by (elim exE conjE)
  have p: "ri_ext_perm p" by (rule conjI, fact pb, fact pfc)
  have np: "d6_finite_change (n \<circ> p)" by (rule d6_finite_change_comp, fact pfc, fact n)
  have pX: "d6_act Occurrence p X = Y" by (simp only: Xe Yf d6_act_class pe)
  have agree: "\<forall>a\<in>d6_least_support Occurrence X. m a = (n \<circ> p) a"
    unfolding Xe d6_exact_support comp_apply by (fact ag)
  have left: "ri_ext_occ_free_class (m,X) = ri_ext_occ_free_class (n \<circ> p,X)"
    by (rule ri_ext_free_class_eq[THEN iffD2], rule ri_ext_free_rel.FAgree, fact X, fact m, fact np, fact agree)
  have pclosed: "d6_act Occurrence p X \<in> ri_ext_lin_space" unfolding pX by (fact Y)
  have right: "ri_ext_occ_free_class (n \<circ> p,X) = ri_ext_occ_free_class (n,d6_act Occurrence p X)"
    by (rule ri_ext_free_class_eq[THEN iffD2], rule ri_ext_free_rel.FPerm, fact X, fact pclosed, fact n, fact p)
  have "ri_ext_occ_free_class (m,X) = ri_ext_occ_free_class (n,d6_act Occurrence p X)"
    by (rule trans, fact left, fact right)
  then show ?thesis unfolding pX .
qed

definition ri_ext_free_to_occ where
  "ri_ext_free_to_occ Q = ri_ext_free_lift (\<lambda>x. d6_act Occurrence (fst x) (snd x)) Q"

lemma ri_ext_free_to_occ_class:
  "ri_ext_free_to_occ (ri_ext_occ_free_class (m,X)) = d6_act Occurrence m X"
proof -
  have eq: "ri_ext_free_lift (\<lambda>x. d6_act Occurrence (fst x) (snd x)) (ri_ext_occ_free_class (m,X)) =
    d6_act Occurrence (fst (m,X)) (snd (m,X))"
    by (rule ri_ext_free_lift_class, rule ri_ext_occ_free_sound)
  show ?thesis unfolding ri_ext_free_to_occ_def by (fact eq[unfolded fst_conv snd_conv])
qed

theorem ri_ext_free_to_occ_bij:
  "bij_betw ri_ext_free_to_occ ri_ext_occ_free_space (range (d6_class Occurrence))"
  unfolding bij_betw_def
proof (rule conjI)
  show "inj_on ri_ext_free_to_occ ri_ext_occ_free_space"
  proof (rule inj_onI)
    fix Q W assume Q: "Q \<in> ri_ext_occ_free_space" and W: "W \<in> ri_ext_occ_free_space"
      and eq: "ri_ext_free_to_occ Q = ri_ext_free_to_occ W"
    obtain m X where X: "X \<in> ri_ext_lin_space" and m: "d6_finite_change m" and Qe: "Q = ri_ext_occ_free_class (m,X)"
      using Q by (rule ri_ext_free_spaceE)
    obtain n Y where Y: "Y \<in> ri_ext_lin_space" and n: "d6_finite_change n" and We: "W = ri_ext_occ_free_class (n,Y)"
      using W by (rule ri_ext_free_spaceE)
    have act: "d6_act Occurrence m X = d6_act Occurrence n Y" by (fact eq[unfolded Qe We ri_ext_free_to_occ_class])
    show "Q = W" unfolding Qe We by (rule ri_ext_occ_free_complete, fact X, fact Y, fact m, fact n, fact act)
  qed
  show "ri_ext_free_to_occ ` ri_ext_occ_free_space = range (d6_class Occurrence)"
  proof (rule equalityI)
    show "ri_ext_free_to_occ ` ri_ext_occ_free_space \<subseteq> range (d6_class Occurrence)"
    proof (rule subsetI)
      fix Y assume Y: "Y \<in> ri_ext_free_to_occ ` ri_ext_occ_free_space"
      obtain Q where Q: "Q \<in> ri_ext_occ_free_space" and YQ: "Y = ri_ext_free_to_occ Q"
        using Y by (rule imageE) (rule that, assumption, assumption)
      obtain m X where X: "X \<in> ri_ext_lin_space" and m: "d6_finite_change m" and Qe: "Q = ri_ext_occ_free_class (m,X)"
        using Q by (rule ri_ext_free_spaceE)
      have gen: "X \<in> range (d6_class Occurrence)" by (rule ri_ext_lin_generated, fact X)
      show "Y \<in> range (d6_class Occurrence)" unfolding YQ Qe ri_ext_free_to_occ_class by (rule d6_act_closed, fact gen)
    qed
    show "range (d6_class Occurrence) \<subseteq> ri_ext_free_to_occ ` ri_ext_occ_free_space"
    proof (rule subsetI)
      fix Y assume Y: "Y \<in> range (d6_class Occurrence)"
      obtain e where Ye: "Y = d6_class Occurrence e" using Y by (rule rangeE) (rule that, assumption)
      obtain f g where f: "ri_ext_linear f" and g: "d6_finite_change g"
        and eq: "d6_class Occurrence (ri_rename g f) = d6_class Occurrence e"
        using ri_ext_linearize[where e=e] by (elim exE conjE)
      let ?X = "d6_class Occurrence f"
      have X: "?X \<in> ri_ext_lin_space" by (rule ri_ext_lin_spaceI, fact f)
      have Q: "ri_ext_occ_free_class (g,?X) \<in> ri_ext_occ_free_space" by (rule ri_ext_free_spaceI, fact X, fact g)
      have hit: "ri_ext_free_to_occ (ri_ext_occ_free_class (g,?X)) \<in> ri_ext_free_to_occ ` ri_ext_occ_free_space"
        by (rule imageI, fact Q)
      show "Y \<in> ri_ext_free_to_occ ` ri_ext_occ_free_space"
        unfolding Ye by (fact hit[unfolded ri_ext_free_to_occ_class d6_act_class eq])
    qed
  qed
qed

theorem ri_ext_free_to_occ_equivariant:
  assumes Q: "Q \<in> ri_ext_occ_free_space" and g: "d6_finite_change g"
  shows "ri_ext_free_to_occ (ri_ext_occ_free_act g Q) = d6_act Occurrence g (ri_ext_free_to_occ Q)"
proof -
  obtain m X where X: "X \<in> ri_ext_lin_space" and m: "d6_finite_change m" and Qe: "Q = ri_ext_occ_free_class (m,X)"
    using Q by (rule ri_ext_free_spaceE)
  have gen: "X \<in> range (d6_class Occurrence)" by (rule ri_ext_lin_generated, fact X)
  show ?thesis unfolding Qe ri_ext_free_act_class[OF g] ri_ext_free_to_occ_class
    by (rule sym, rule d6_act_composition, fact gen)
qed

end
