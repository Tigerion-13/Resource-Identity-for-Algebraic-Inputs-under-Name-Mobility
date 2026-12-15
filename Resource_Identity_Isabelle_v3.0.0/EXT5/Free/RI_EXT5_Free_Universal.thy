theory RI_EXT5_Free_Universal
  imports RI_EXT5_Nonfree
begin

lemma ri_ext_finite_update:
  assumes fc: "d6_finite_change g"
  shows "d6_finite_change (g(a := b))"
proof -
  have fin: "finite (insert a {x. g x \<noteq> x})" using fc unfolding d6_finite_change_def by simp
  have sub: "{x. (g(a := b)) x \<noteq> x} \<subseteq> insert a {x. g x \<noteq> x}" by auto
  show ?thesis unfolding d6_finite_change_def by (rule finite_subset, fact sub, fact fin)
qed

text \<open>Support transfer for a finite-change action: agreement on S for
permutations suffices to obtain agreement on S for all finite renamings,
provided the element already has some finite renaming support B. This
is why no extra support-preservation axiom on the universal map is needed.\<close>
lemma ri_ext_support_transfer:
  fixes T :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> 'y \<Rightarrow> 'y"
  assumes finB: "finite B" and finS: "finite S"
    and sup: "\<And>g h. d6_finite_change g \<Longrightarrow> d6_finite_change h \<Longrightarrow> (\<forall>a\<in>B. g a = h a) \<Longrightarrow> T g y = T h y"
    and comp: "\<And>g h. d6_finite_change g \<Longrightarrow> d6_finite_change h \<Longrightarrow> T g (T h y) = T (g \<circ> h) y"
    and fixed: "\<And>p. ri_ext_perm p \<Longrightarrow> (\<forall>a\<in>S. p a = a) \<Longrightarrow> T p y = y"
    and g: "d6_finite_change g" and h: "d6_finite_change h" and agree: "\<forall>a\<in>S. g a = h a"
  shows "T g y = T h y"
proof -
  have update: "T u y = T (u(a := b)) y" if u: "d6_finite_change u" and a: "a \<notin> S" for u a b
  proof -
    have ub: "d6_finite_change (u(a := b))" by (rule ri_ext_finite_update, fact u)
    show ?thesis
    proof (cases "a \<in> B")
      case False
      have ag: "\<forall>x\<in>B. u x = (u(a := b)) x" using False by simp
      show ?thesis by (rule sup, fact u, fact ub, fact ag)
    next
      case True
      have finite: "finite (B \<union> S)" using finB finS by simp
      obtain c where c: "c \<notin> B \<union> S" using d6_fresh_name[OF finite] by (elim exE)
      have cB: "c \<notin> B" using c by auto
      have cS: "c \<notin> S" using c by auto
      let ?p = "ri_ext_swap a c"
      let ?v = "u(c := b)"
      have p: "ri_ext_perm ?p" by (rule ri_ext_swap_perm)
      have pf: "d6_finite_change ?p" by (rule p[THEN conjunct2])
      have pS: "\<forall>x\<in>S. ?p x = x" using a cS by auto
      have py: "T ?p y = y" by (rule fixed, fact p, fact pS)
      have v: "d6_finite_change ?v" by (rule ri_ext_finite_update, fact u)
      have vp: "d6_finite_change (?v \<circ> ?p)" by (rule d6_finite_change_comp, fact pf, fact v)
      have ag1: "\<forall>x\<in>B. u x = ?v x" using cB by simp
      have ag2: "\<forall>x\<in>B. (?v \<circ> ?p) x = (u(a := b)) x"
        using cB True by (auto simp: comp_apply)
      have eq: "T ?v (T ?p y) = T (?v \<circ> ?p) y" by (rule comp, fact v, fact pf)
      have "T u y = T ?v y" by (rule sup, fact u, fact v, fact ag1)
      also have "... = T (?v \<circ> ?p) y" by (fact eq[unfolded py])
      also have "... = T (u(a := b)) y" by (rule sup, fact vp, fact ub, fact ag2)
      finally show ?thesis .
    qed
  qed
  have bridge: "T u y = T h y" if fd: "finite D" and out: "\<forall>a\<in>D. a \<notin> S"
    and u: "d6_finite_change u" and ag: "\<forall>a\<in>B-D. u a = h a" for D u
    using fd out u ag
  proof (induction D arbitrary: u rule: finite_induct)
    case (empty u)
    have ag: "\<forall>a\<in>B. u a = h a" using empty.prems(3) by simp
    show ?case by (rule sup, fact empty.prems(2), fact h, fact ag)
  next
    case (insert a D u)
    let ?v = "u(a := h a)"
    have a: "a \<notin> S" using insert.prems(1) by simp
    have v: "d6_finite_change ?v" by (rule ri_ext_finite_update, fact insert.prems(2))
    have out: "\<forall>x\<in>D. x \<notin> S" using insert.prems(1) by simp
    have ag: "\<forall>x\<in>B-D. ?v x = h x" using insert.prems(3) by auto
    have "T u y = T ?v y" by (rule update, fact insert.prems(2), fact a)
    also have "... = T h y" by (rule insert.IH, fact out, fact v, fact ag)
    finally show ?case .
  qed
  let ?D = "B-S"
  have fd: "finite ?D" using finB by simp
  have out: "\<forall>a\<in>?D. a \<notin> S" by simp
  have ag: "\<forall>a\<in>B-?D. g a = h a" using agree by auto
  show ?thesis by (rule bridge, fact fd, fact out, fact g, fact ag)
qed

text \<open>Universal mapping property on explicit carriers. S is the
finite permutation support of Z. The assumptions are the action laws,
finite support, and equivariance of the given map on permutations. No
assumption about the existence of an extension is made.\<close>
locale ri_ext_free_universal =
  fixes Z :: "'z set" and S :: "'z \<Rightarrow> ri_name set"
    and P :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> 'z \<Rightarrow> 'z"
    and C :: "'y set" and T :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> 'y \<Rightarrow> 'y"
    and f :: "'z \<Rightarrow> 'y"
  assumes source_fin: "\<And>z. z \<in> Z \<Longrightarrow> finite (S z)"
    and source_closed: "\<And>z p. z \<in> Z \<Longrightarrow> ri_ext_perm p \<Longrightarrow> P p z \<in> Z"
    and source_fixed: "\<And>z p. z \<in> Z \<Longrightarrow> ri_ext_perm p \<Longrightarrow> (\<forall>a\<in>S z. p a = a) \<Longrightarrow> P p z = z"
    and target_closed: "\<And>y m. y \<in> C \<Longrightarrow> d6_finite_change m \<Longrightarrow> T m y \<in> C"
    and target_id: "\<And>y. y \<in> C \<Longrightarrow> T id y = y"
    and target_comp: "\<And>y m n. y \<in> C \<Longrightarrow> d6_finite_change m \<Longrightarrow> d6_finite_change n \<Longrightarrow> T m (T n y) = T (m \<circ> n) y"
    and target_sup: "\<And>y. y \<in> C \<Longrightarrow> \<exists>B. finite B \<and> (\<forall>g h. d6_finite_change g \<longrightarrow> d6_finite_change h \<longrightarrow> (\<forall>a\<in>B. g a = h a) \<longrightarrow> T g y = T h y)"
    and f_closed: "\<And>z. z \<in> Z \<Longrightarrow> f z \<in> C"
    and f_perm: "\<And>z p. z \<in> Z \<Longrightarrow> ri_ext_perm p \<Longrightarrow> f (P p z) = T p (f z)"
begin

lemma f_agreement:
  assumes z: "z \<in> Z" and g: "d6_finite_change g" and h: "d6_finite_change h" and ag: "\<forall>a\<in>S z. g a = h a"
  shows "T g (f z) = T h (f z)"
proof -
  have C: "f z \<in> C" by (rule f_closed, fact z)
  obtain B where fin: "finite B" and sup: "\<forall>g h. d6_finite_change g \<longrightarrow> d6_finite_change h \<longrightarrow> (\<forall>a\<in>B. g a = h a) \<longrightarrow> T g (f z) = T h (f z)"
    using target_sup[OF C] by (elim exE conjE)
  show ?thesis
  proof (rule ri_ext_support_transfer[where B=B and S="S z"], fact fin, rule source_fin, fact z)
    fix u v assume u: "d6_finite_change u" and v: "d6_finite_change v" and ag: "\<forall>a\<in>B. u a = v a"
    have at: "d6_finite_change u \<longrightarrow> d6_finite_change v \<longrightarrow> (\<forall>a\<in>B. u a = v a) \<longrightarrow> T u (f z) = T v (f z)"
      by (rule sup[THEN spec[where x=u], THEN spec[where x=v]])
    show "T u (f z) = T v (f z)" by (rule mp, rule mp, rule mp, fact at, fact u, fact v, fact ag)
  next
    fix u v assume u: "d6_finite_change u" and v: "d6_finite_change v"
    show "T u (T v (f z)) = T (u \<circ> v) (f z)" by (rule target_comp, fact C, fact u, fact v)
  next
    fix p assume p: "ri_ext_perm p" and ag: "\<forall>a\<in>S z. p a = a"
    have fp: "f (P p z) = T p (f z)" by (rule f_perm, fact z, fact p)
    have fix_eq: "P p z = z" by (rule source_fixed, fact z, fact p, fact ag)
    show "T p (f z) = f z" by (rule sym, fact fp[unfolded fix_eq])
  next
    show "d6_finite_change g" by (fact g)
    show "d6_finite_change h" by (fact h)
    show "\<forall>a\<in>S z. g a = h a" by (fact ag)
  qed
qed

definition extension_map where
  "extension_map = ri_ext_free_lift (\<lambda>x. T (fst x) (f (snd x)))"

lemma extension_class:
  "extension_map (ri_ext_free_class Z S P (m,z)) = T m (f z)"
proof -
  have stable: "T (fst x) (f (snd x)) = T (fst y) (f (snd y))"
    if r: "ri_ext_free_rel Z S P x y" for x y
  proof (rule ri_ext_free_respects[where E="\<lambda>x. T (fst x) (f (snd x))"], fact r)
    fix z m n assume z: "z \<in> Z" and m: "d6_finite_change m" and n: "d6_finite_change n" and ag: "\<forall>a\<in>S z. m a = n a"
    show "T (fst (m,z)) (f (snd (m,z))) = T (fst (n,z)) (f (snd (n,z)))"
      unfolding fst_conv snd_conv by (rule f_agreement, fact z, fact m, fact n, fact ag)
  next
    fix z p m assume z: "z \<in> Z" and "P p z \<in> Z" and m: "d6_finite_change m" and p: "ri_ext_perm p"
    have pf: "d6_finite_change p" by (rule p[THEN conjunct2])
    have C: "f z \<in> C" by (rule f_closed, fact z)
    have eq: "f (P p z) = T p (f z)" by (rule f_perm, fact z, fact p)
    show "T (fst (m \<circ> p,z)) (f (snd (m \<circ> p,z))) = T (fst (m,P p z)) (f (snd (m,P p z)))"
      unfolding fst_conv snd_conv eq by (rule sym, rule target_comp, fact C, fact m, fact pf)
  qed
  have eq: "ri_ext_free_lift (\<lambda>x. T (fst x) (f (snd x))) (ri_ext_free_class Z S P (m,z)) = T (fst (m,z)) (f (snd (m,z)))"
    by (rule ri_ext_free_lift_class, rule stable)
  show ?thesis unfolding extension_map_def by (fact eq[unfolded fst_conv snd_conv])
qed

lemma extension_closed:
  assumes Q: "Q \<in> ri_ext_free_space Z S P"
  shows "extension_map Q \<in> C"
proof -
  obtain m z where z: "z \<in> Z" and m: "d6_finite_change m" and Qe: "Q = ri_ext_free_class Z S P (m,z)"
    using Q by (rule ri_ext_free_spaceE)
  show ?thesis unfolding Qe extension_class by (rule target_closed, rule f_closed, fact z, fact m)
qed

lemma extension_unit:
  assumes z: "z \<in> Z"
  shows "extension_map (ri_ext_free_class Z S P (id,z)) = f z"
  unfolding extension_class by (rule target_id, rule f_closed, fact z)

lemma extension_equivariant:
  assumes Q: "Q \<in> ri_ext_free_space Z S P" and g: "d6_finite_change g"
  shows "extension_map (ri_ext_free_act Z S P g Q) = T g (extension_map Q)"
proof -
  obtain m z where z: "z \<in> Z" and m: "d6_finite_change m" and Qe: "Q = ri_ext_free_class Z S P (m,z)"
    using Q by (rule ri_ext_free_spaceE)
  show ?thesis unfolding Qe ri_ext_free_act_class[OF g] extension_class
    by (rule sym, rule target_comp, rule f_closed, fact z, fact g, fact m)
qed

theorem extension_unique:
  assumes unit: "\<And>z. z \<in> Z \<Longrightarrow> F (ri_ext_free_class Z S P (id,z)) = f z"
    and equiv: "\<And>Q g. Q \<in> ri_ext_free_space Z S P \<Longrightarrow> d6_finite_change g \<Longrightarrow> F (ri_ext_free_act Z S P g Q) = T g (F Q)"
    and Q: "Q \<in> ri_ext_free_space Z S P"
  shows "F Q = extension_map Q"
proof -
  obtain m z where z: "z \<in> Z" and m: "d6_finite_change m" and Qe: "Q = ri_ext_free_class Z S P (m,z)"
    using Q by (rule ri_ext_free_spaceE)
  let ?U = "ri_ext_free_class Z S P (id,z)"
  have U: "?U \<in> ri_ext_free_space Z S P" by (rule ri_ext_free_spaceI, fact z, rule d6_finite_change_id)
  have act: "ri_ext_free_act Z S P m ?U = Q" by (simp add: Qe ri_ext_free_act_class[OF m])
  have eq: "F (ri_ext_free_act Z S P m ?U) = T m (F ?U)" by (rule equiv, fact U, fact m)
  have u: "F ?U = f z" by (rule unit, fact z)
  have "F Q = T m (f z)" by (fact eq[unfolded act u])
  also have "... = extension_map Q" by (simp only: Qe extension_class)
  finally show ?thesis .
qed

end

end
