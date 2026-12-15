theory RI_EXT5_Free_Quotient
  imports RI_EXT5_Linear
begin

text \<open>The ordinary free-extension presentation by pairs (m,z). Z is
an explicit carrier, S its finite permutation support, and P its
permutation action. All generator endpoints lie in M times Z. No
category library, quotient type or axiom about rank is introduced.\<close>

type_synonym 'z ri_ext_rep = "(ri_name \<Rightarrow> ri_name) \<times> 'z"

inductive ri_ext_free_rel ::
  "'z set \<Rightarrow> ('z \<Rightarrow> ri_name set) \<Rightarrow>
    ((ri_name \<Rightarrow> ri_name) \<Rightarrow> 'z \<Rightarrow> 'z) \<Rightarrow>
    'z ri_ext_rep \<Rightarrow> 'z ri_ext_rep \<Rightarrow> bool"
  for Z S P
where
  FRefl: "ri_ext_free_rel Z S P x x"
| FSym: "ri_ext_free_rel Z S P x y \<Longrightarrow> ri_ext_free_rel Z S P y x"
| FTrans: "ri_ext_free_rel Z S P x y \<Longrightarrow> ri_ext_free_rel Z S P y w \<Longrightarrow> ri_ext_free_rel Z S P x w"
| FAgree: "z \<in> Z \<Longrightarrow> d6_finite_change m \<Longrightarrow> d6_finite_change n \<Longrightarrow>
    (\<forall>a\<in>S z. m a = n a) \<Longrightarrow> ri_ext_free_rel Z S P (m,z) (n,z)"
| FPerm: "z \<in> Z \<Longrightarrow> P p z \<in> Z \<Longrightarrow> d6_finite_change m \<Longrightarrow>
    ri_ext_perm p \<Longrightarrow> ri_ext_free_rel Z S P (m \<circ> p,z) (m,P p z)"

definition ri_ext_free_class where
  "ri_ext_free_class Z S P x = {y. ri_ext_free_rel Z S P x y}"

definition ri_ext_free_space where
  "ri_ext_free_space Z S P = ri_ext_free_class Z S P ` {(m,z). d6_finite_change m \<and> z \<in> Z}"

definition ri_ext_free_lift where
  "ri_ext_free_lift E X = E (SOME x. x \<in> X)"

abbreviation ri_ext_free_left where
  "ri_ext_free_left g x \<equiv> (g \<circ> fst x, snd x)"

definition ri_ext_free_act where
  "ri_ext_free_act Z S P g X = ri_ext_free_lift (\<lambda>x. ri_ext_free_class Z S P (ri_ext_free_left g x)) X"

lemma ri_ext_free_class_self: "x \<in> ri_ext_free_class Z S P x"
  unfolding ri_ext_free_class_def by (rule CollectI, rule ri_ext_free_rel.FRefl)

lemma ri_ext_free_class_eq:
  "ri_ext_free_class Z S P x = ri_ext_free_class Z S P y \<longleftrightarrow> ri_ext_free_rel Z S P x y"
proof
  assume eq: "ri_ext_free_class Z S P x = ri_ext_free_class Z S P y"
  have mem: "y \<in> ri_ext_free_class Z S P y" by (rule ri_ext_free_class_self)
  have "y \<in> ri_ext_free_class Z S P x" unfolding eq by (fact mem)
  then show "ri_ext_free_rel Z S P x y" unfolding ri_ext_free_class_def by (rule CollectD)
next
  assume xy: "ri_ext_free_rel Z S P x y"
  have yx: "ri_ext_free_rel Z S P y x" by (rule ri_ext_free_rel.FSym, fact xy)
  show "ri_ext_free_class Z S P x = ri_ext_free_class Z S P y"
    unfolding ri_ext_free_class_def
  proof (rule equalityI)
    show "{w. ri_ext_free_rel Z S P x w} \<subseteq> {w. ri_ext_free_rel Z S P y w}"
    proof (rule subsetI, rule CollectI)
      fix w assume w: "w \<in> {w. ri_ext_free_rel Z S P x w}"
      have xw: "ri_ext_free_rel Z S P x w" by (rule CollectD, fact w)
      show "ri_ext_free_rel Z S P y w" by (rule ri_ext_free_rel.FTrans, fact yx, fact xw)
    qed
    show "{w. ri_ext_free_rel Z S P y w} \<subseteq> {w. ri_ext_free_rel Z S P x w}"
    proof (rule subsetI, rule CollectI)
      fix w assume w: "w \<in> {w. ri_ext_free_rel Z S P y w}"
      have yw: "ri_ext_free_rel Z S P y w" by (rule CollectD, fact w)
      show "ri_ext_free_rel Z S P x w" by (rule ri_ext_free_rel.FTrans, fact xy, fact yw)
    qed
  qed
qed

lemma ri_ext_free_lift_class:
  assumes stable: "\<And>x y. ri_ext_free_rel Z S P x y \<Longrightarrow> E x = E y"
  shows "ri_ext_free_lift E (ri_ext_free_class Z S P x) = E x"
proof -
  let ?y = "SOME y. y \<in> ri_ext_free_class Z S P x"
  have self: "x \<in> ri_ext_free_class Z S P x" by (rule ri_ext_free_class_self)
  have mem: "?y \<in> ri_ext_free_class Z S P x" by (rule someI[where x=x], fact self)
  have rel: "ri_ext_free_rel Z S P x ?y" using mem unfolding ri_ext_free_class_def by (rule CollectD)
  have eq: "E x = E ?y" by (rule stable, fact rel)
  show ?thesis unfolding ri_ext_free_lift_def by (rule eq[symmetric])
qed

lemma ri_ext_free_respects:
  assumes rel: "ri_ext_free_rel Z S P x y"
    and agree: "\<And>z m n. z \<in> Z \<Longrightarrow> d6_finite_change m \<Longrightarrow> d6_finite_change n \<Longrightarrow>
      (\<forall>a\<in>S z. m a = n a) \<Longrightarrow> E (m,z) = E (n,z)"
    and perm: "\<And>z p m. z \<in> Z \<Longrightarrow> P p z \<in> Z \<Longrightarrow> d6_finite_change m \<Longrightarrow>
      ri_ext_perm p \<Longrightarrow> E (m \<circ> p,z) = E (m,P p z)"
  shows "E x = E y"
  using rel
proof (induction rule: ri_ext_free_rel.induct)
  case (FRefl x)
  show ?case by (rule refl)
next
  case FSym
  show ?case by (rule sym, fact FSym.IH)
next
  case FTrans
  show ?case by (rule trans, fact FTrans.IH(1), fact FTrans.IH(2))
next
  case FAgree
  show ?case by (rule agree, fact FAgree.hyps(1), fact FAgree.hyps(2), fact FAgree.hyps(3), fact FAgree.hyps(4))
next
  case FPerm
  show ?case by (rule perm, fact FPerm.hyps(1), fact FPerm.hyps(2), fact FPerm.hyps(3), fact FPerm.hyps(4))
qed

lemma ri_ext_free_rel_left:
  assumes rel: "ri_ext_free_rel Z S P x y" and fc: "d6_finite_change g"
  shows "ri_ext_free_rel Z S P (ri_ext_free_left g x) (ri_ext_free_left g y)"
  using rel
proof (induction rule: ri_ext_free_rel.induct)
  case FRefl
  show ?case by (rule ri_ext_free_rel.FRefl)
next
  case FSym
  show ?case by (rule ri_ext_free_rel.FSym, fact FSym.IH)
next
  case FTrans
  show ?case by (rule ri_ext_free_rel.FTrans, fact FTrans.IH(1), fact FTrans.IH(2))
next
  case (FAgree z m n)
  have gm: "d6_finite_change (g \<circ> m)" by (rule d6_finite_change_comp, fact FAgree.hyps(2), fact fc)
  have gn: "d6_finite_change (g \<circ> n)" by (rule d6_finite_change_comp, fact FAgree.hyps(3), fact fc)
  have ag: "\<forall>a\<in>S z. (g \<circ> m) a = (g \<circ> n) a"
    using FAgree.hyps(4) by (auto simp: comp_apply)
  have R: "ri_ext_free_rel Z S P (g \<circ> m,z) (g \<circ> n,z)"
    by (rule ri_ext_free_rel.FAgree, fact FAgree.hyps(1), fact gm, fact gn, fact ag)
  show ?case by (simp only: fst_conv snd_conv R)
next
  case (FPerm z p m)
  have gm: "d6_finite_change (g \<circ> m)" by (rule d6_finite_change_comp, fact FPerm.hyps(3), fact fc)
  have R: "ri_ext_free_rel Z S P ((g \<circ> m) \<circ> p,z) (g \<circ> m,P p z)"
    by (rule ri_ext_free_rel.FPerm, fact FPerm.hyps(1), fact FPerm.hyps(2), fact gm, fact FPerm.hyps(4))
  have assoc: "g \<circ> (m \<circ> p) = (g \<circ> m) \<circ> p" by (rule ext, simp add: comp_apply)
  show ?case by (simp only: fst_conv snd_conv assoc R)
qed

lemma ri_ext_free_act_class:
  assumes fc: "d6_finite_change g"
  shows "ri_ext_free_act Z S P g (ri_ext_free_class Z S P (m,z)) = ri_ext_free_class Z S P (g \<circ> m,z)"
proof -
  have st: "ri_ext_free_class Z S P (ri_ext_free_left g x) = ri_ext_free_class Z S P (ri_ext_free_left g y)"
    if r: "ri_ext_free_rel Z S P x y" for x y
    by (rule ri_ext_free_class_eq[THEN iffD2], rule ri_ext_free_rel_left, fact r, fact fc)
  have eq: "ri_ext_free_lift (\<lambda>x. ri_ext_free_class Z S P (ri_ext_free_left g x))
      (ri_ext_free_class Z S P (m,z)) = ri_ext_free_class Z S P (ri_ext_free_left g (m,z))"
    by (rule ri_ext_free_lift_class, rule st)
  show ?thesis unfolding ri_ext_free_act_def by (fact eq[unfolded fst_conv snd_conv])
qed

lemma ri_ext_free_spaceI:
  assumes z: "z \<in> Z" and m: "d6_finite_change m"
  shows "ri_ext_free_class Z S P (m,z) \<in> ri_ext_free_space Z S P"
proof -
  have "(m,z) \<in> {(m,z). d6_finite_change m \<and> z \<in> Z}" using z m by simp
  then show ?thesis unfolding ri_ext_free_space_def by (rule imageI)
qed

lemma ri_ext_free_spaceE:
  assumes X: "X \<in> ri_ext_free_space Z S P"
  obtains m z where "z \<in> Z" "d6_finite_change m" "X = ri_ext_free_class Z S P (m,z)"
proof -
  obtain x where x: "x \<in> {(m,z). d6_finite_change m \<and> z \<in> Z}" and eq: "X = ri_ext_free_class Z S P x"
    using X unfolding ri_ext_free_space_def by (rule imageE) (rule that, assumption, assumption)
  let ?m = "fst x"
  let ?z = "snd x"
  have xeq: "x = (?m,?z)" by (cases x, simp)
  have mem: "d6_finite_change ?m \<and> ?z \<in> Z" using x by (cases x, simp)
  have ze: "?z \<in> Z" by (rule mem[THEN conjunct2])
  have fc: "d6_finite_change ?m" by (rule mem[THEN conjunct1])
  have eq': "X = ri_ext_free_class Z S P (?m,?z)" by (rule trans, fact eq, rule arg_cong[where f="ri_ext_free_class Z S P"], fact xeq)
  show thesis by (rule that[where m="?m" and z="?z"], fact ze, fact fc, fact eq')
qed

lemma ri_ext_free_closed:
  assumes X: "X \<in> ri_ext_free_space Z S P" and g: "d6_finite_change g"
  shows "ri_ext_free_act Z S P g X \<in> ri_ext_free_space Z S P"
proof -
  obtain m z where z: "z \<in> Z" and m: "d6_finite_change m" and Xeq: "X = ri_ext_free_class Z S P (m,z)"
    using X by (rule ri_ext_free_spaceE)
  have fc: "d6_finite_change (g \<circ> m)" by (rule d6_finite_change_comp, fact m, fact g)
  show ?thesis unfolding Xeq ri_ext_free_act_class[OF g] by (rule ri_ext_free_spaceI, fact z, fact fc)
qed

lemma ri_ext_free_agreement:
  assumes z: "z \<in> Z" and m: "d6_finite_change m" and g: "d6_finite_change g" and h: "d6_finite_change h"
    and ag: "\<forall>a\<in>m ` S z. g a = h a"
  shows "ri_ext_free_act Z S P g (ri_ext_free_class Z S P (m,z)) =
    ri_ext_free_act Z S P h (ri_ext_free_class Z S P (m,z))"
proof -
  have gm: "d6_finite_change (g \<circ> m)" by (rule d6_finite_change_comp, fact m, fact g)
  have hm: "d6_finite_change (h \<circ> m)" by (rule d6_finite_change_comp, fact m, fact h)
  have ag': "\<forall>a\<in>S z. (g \<circ> m) a = (h \<circ> m) a"
  proof (rule ballI)
    fix a assume a: "a \<in> S z"
    have ma: "m a \<in> m ` S z" by (rule imageI, fact a)
    show "(g \<circ> m) a = (h \<circ> m) a" unfolding comp_apply
      by (rule ag[THEN bspec[where x="m a"]], fact ma)
  qed
  have eq: "ri_ext_free_class Z S P (g \<circ> m,z) = ri_ext_free_class Z S P (h \<circ> m,z)"
    by (rule ri_ext_free_class_eq[THEN iffD2], rule ri_ext_free_rel.FAgree, fact z, fact gm, fact hm, fact ag')
  show ?thesis by (simp only: ri_ext_free_act_class[OF g] ri_ext_free_act_class[OF h] eq)
qed

lemma ri_ext_free_identity:
  assumes X: "X \<in> ri_ext_free_space Z S P"
  shows "ri_ext_free_act Z S P id X = X"
proof -
  obtain m z where z: "z \<in> Z" and m: "d6_finite_change m" and Xeq: "X = ri_ext_free_class Z S P (m,z)"
    using X by (rule ri_ext_free_spaceE)
  show ?thesis by (simp add: Xeq ri_ext_free_act_class[OF d6_finite_change_id])
qed

lemma ri_ext_free_composition:
  assumes X: "X \<in> ri_ext_free_space Z S P" and g: "d6_finite_change g" and h: "d6_finite_change h"
  shows "ri_ext_free_act Z S P h (ri_ext_free_act Z S P g X) = ri_ext_free_act Z S P (h \<circ> g) X"
proof -
  obtain m z where z: "z \<in> Z" and m: "d6_finite_change m" and Xeq: "X = ri_ext_free_class Z S P (m,z)"
    using X by (rule ri_ext_free_spaceE)
  have hg: "d6_finite_change (h \<circ> g)" by (rule d6_finite_change_comp, fact g, fact h)
  show ?thesis by (simp only: Xeq ri_ext_free_act_class[OF g] ri_ext_free_act_class[OF h] ri_ext_free_act_class[OF hg] comp_assoc)
qed

lemma ri_ext_free_unit_perm:
  assumes z: "z \<in> Z" and pz: "P p z \<in> Z" and p: "ri_ext_perm p"
  shows "ri_ext_free_act Z S P p (ri_ext_free_class Z S P (id,z)) =
    ri_ext_free_class Z S P (id,P p z)"
proof -
  have pf: "d6_finite_change p" by (rule p[THEN conjunct2])
  have eq: "ri_ext_free_class Z S P (id \<circ> p,z) = ri_ext_free_class Z S P (id,P p z)"
    by (rule ri_ext_free_class_eq[THEN iffD2], rule ri_ext_free_rel.FPerm, fact z, fact pz, rule d6_finite_change_id, fact p)
  have act: "ri_ext_free_act Z S P p (ri_ext_free_class Z S P (id,z)) = ri_ext_free_class Z S P (p \<circ> id,z)"
    by (rule ri_ext_free_act_class, fact pf)
  have middle: "ri_ext_free_class Z S P (p \<circ> id,z) = ri_ext_free_class Z S P (id \<circ> p,z)" by simp
  show ?thesis by (rule trans, fact act, rule trans, fact middle, fact eq)
qed

text \<open>Rank of a general free extension. The hypothesis is the usual
permutation-support covariance in cardinal form, not a rank assumption
on the quotient.\<close>

definition ri_ext_free_rank where
  "ri_ext_free_rank S X = ri_ext_free_lift (\<lambda>x. card (S (snd x))) X"

lemma ri_ext_free_rank_class:
  assumes card_perm: "\<And>z p. z \<in> Z \<Longrightarrow> P p z \<in> Z \<Longrightarrow> ri_ext_perm p \<Longrightarrow> card (S (P p z)) = card (S z)"
  shows "ri_ext_free_rank S (ri_ext_free_class Z S P (m,z)) = card (S z)"
proof -
  have stable: "card (S (snd x)) = card (S (snd y))" if r: "ri_ext_free_rel Z S P x y" for x y
  proof (rule ri_ext_free_respects[where E="\<lambda>x. card (S (snd x))"], fact r)
    fix z m n assume "z \<in> Z" "d6_finite_change m" "d6_finite_change n" "\<forall>a\<in>S z. m a = n a"
    show "card (S (snd (m,z))) = card (S (snd (n,z)))" by (simp only: snd_conv)
  next
    fix z p m assume z: "z \<in> Z" and pz: "P p z \<in> Z" and "d6_finite_change m" and p: "ri_ext_perm p"
    have eq: "card (S (P p z)) = card (S z)" by (rule card_perm, fact z, fact pz, fact p)
    show "card (S (snd (m \<circ> p,z))) = card (S (snd (m,P p z)))"
      unfolding snd_conv by (rule eq[symmetric])
  qed
  have eq: "ri_ext_free_lift (\<lambda>x. card (S (snd x))) (ri_ext_free_class Z S P (m,z)) = card (S (snd (m,z)))"
    by (rule ri_ext_free_lift_class, rule stable)
  show ?thesis unfolding ri_ext_free_rank_def by (fact eq[unfolded snd_conv])
qed

end
