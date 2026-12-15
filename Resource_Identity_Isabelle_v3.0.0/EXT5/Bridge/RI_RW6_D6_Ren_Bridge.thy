theory RI_RW6_D6_Ren_Bridge
  imports "RI_RW6_D6_Ren_Support.RI_RW6_D6_Ren_Support"
begin

text \<open>The typed class is a restriction of the actual generated
presentation class. Observational classes use the existing extension-stable
relation unchanged, with the finite environment and common dimension.\<close>

definition d6_typed_class :: "ri_discipline \<Rightarrow> 'd::ab_group_add ri_nctx \<Rightarrow> 'd ri_dim \<Rightarrow> ri_input \<Rightarrow> ri_input set" where
  "d6_typed_class k G D e = {f. ri_input_dim G f D} \<inter> d6_class k e"

definition d6_obs_class :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_dim \<Rightarrow> ri_input \<Rightarrow> ri_input set" where
  "d6_obs_class k G D e = {f. ri_input_dim G f D \<and> ri_input_ewbc k G e f D}"

definition d6_typed_act :: "ri_discipline \<Rightarrow> 'd::ab_group_add ri_nctx \<Rightarrow> 'd ri_dim \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> ri_input set \<Rightarrow> ri_input set" where
  "d6_typed_act k H D g X = {f. ri_input_dim H f D} \<inter> d6_act k g X"

lemma d6_obs_class_bridge:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and te: "ri_input_dim G e D"
  shows "d6_obs_class k G D e = d6_typed_class k G D e"
proof (rule set_eqI)
  fix f
  show "(f \<in> d6_obs_class k G D e) = (f \<in> d6_typed_class k G D e)"
  proof (cases "ri_input_dim G f D")
    case True
    have t2: "ri_input_ewbc k G e f D \<longleftrightarrow> ri_input_iso k e k f"
      by (rule ri_paper_finite_input_full_abstraction(1)[where G=G and D=D and e=e and f=f and k=k], rule fg, rule te, rule True)
    show ?thesis using True t2 unfolding d6_obs_class_def d6_typed_class_def d6_class_def by simp
  next
    case False
    then show ?thesis unfolding d6_obs_class_def d6_typed_class_def by simp
  qed
qed

lemma d6_typed_class_eq:
  fixes G :: "'d::ab_group_add ri_nctx"
  assumes te: "ri_input_dim G e D" and tf: "ri_input_dim G f D"
  shows "d6_typed_class k G D e = d6_typed_class k G D f \<longleftrightarrow> ri_input_iso k e k f"
proof
  assume eq: "d6_typed_class k G D e = d6_typed_class k G D f"
  have self: "f \<in> d6_typed_class k G D f" using tf d6_class_self[where e=f and k=k]
    unfolding d6_typed_class_def by simp
  have "f \<in> d6_typed_class k G D e" using self by (simp only: eq)
  then show "ri_input_iso k e k f" unfolding d6_typed_class_def d6_class_def by simp
next
  assume iso: "ri_input_iso k e k f"
  have eq: "d6_class k e = d6_class k f" by (rule d6_class_eq[THEN iffD2], rule iso)
  show "d6_typed_class k G D e = d6_typed_class k G D f" unfolding d6_typed_class_def eq by (rule refl)
qed

lemma d6_act_restricted:
  assumes sub: "X \<subseteq> d6_class k e" and self: "e \<in> X"
  shows "d6_act k g X = d6_class k (ri_rename g e)"
proof -
  have each: "d6_class k (ri_rename g f) = d6_class k (ri_rename g e)" if mem: "f \<in> X" for f
  proof -
    have ef: "f \<in> d6_class k e" by (rule subsetD[OF sub mem])
    have iso: "ri_input_iso k e k f" using ef unfolding d6_class_def by (rule CollectD)
    have new: "ri_input_iso k (ri_rename g e) k (ri_rename g f)" by (rule d6_iso_rename[OF iso])
    have eq: "d6_class k (ri_rename g e) = d6_class k (ri_rename g f)"
      by (rule d6_class_eq[THEN iffD2], rule new)
    show ?thesis by (rule eq[symmetric])
  qed
  show ?thesis unfolding d6_act_def
  proof (rule equalityI)
    show "\<Union>((\<lambda>f. d6_class k (ri_rename g f)) ` X) \<subseteq> d6_class k (ri_rename g e)"
      using each by auto
    show "d6_class k (ri_rename g e) \<subseteq> \<Union>((\<lambda>f. d6_class k (ri_rename g f)) ` X)"
      using self by blast
  qed
qed

lemma d6_typed_act_class:
  fixes G H :: "'d::ab_group_add ri_nctx"
  assumes te: "ri_input_dim G e D"
  shows "d6_typed_act k H D g (d6_typed_class k G D e) = d6_typed_class k H D (ri_rename g e)"
proof -
  have sub: "d6_typed_class k G D e \<subseteq> d6_class k e" unfolding d6_typed_class_def by simp
  have self: "e \<in> d6_typed_class k G D e"
    using te d6_class_self[where e=e and k=k] unfolding d6_typed_class_def by simp
  have eq: "d6_act k g (d6_typed_class k G D e) = d6_class k (ri_rename g e)"
    by (rule d6_act_restricted[OF sub self])
  show ?thesis unfolding d6_typed_act_def
  proof (subst eq)
    show "{f. ri_input_dim H f D} \<inter> d6_class k (ri_rename g e) =
      d6_typed_class k H D (ri_rename g e)"
      unfolding d6_typed_class_def by (rule refl)
  qed
qed

theorem d6_typed_ewbc_rename:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and fh: "finite (dom H)"
    and te: "ri_input_dim G e D" and tf: "ri_input_dim G f D"
    and typed: "ri_typed_map G H g" and old: "ri_input_ewbc k G e f D"
  shows "ri_input_ewbc k H (ri_rename g e) (ri_rename g f) D"
proof -
  have source: "ri_input_ewbc k G e f D \<longleftrightarrow> ri_input_iso k e k f"
    by (rule ri_paper_finite_input_full_abstraction(1)[where G=G and D=D and e=e and f=f and k=k], rule fg, rule te, rule tf)
  have iso: "ri_input_iso k e k f" by (rule source[THEN iffD1], rule old)
  have new: "ri_input_iso k (ri_rename g e) k (ri_rename g f)" by (rule d6_iso_rename[OF iso])
  have eg: "ri_input_dim H (ri_rename g e) D"
    by (rule ri_input_dim_rename[where G=G and H=H and g=g and e=e and D=D], rule te, rule typed)
  have fg': "ri_input_dim H (ri_rename g f) D"
    by (rule ri_input_dim_rename[where G=G and H=H and g=g and e=f and D=D], rule tf, rule typed)
  have target: "ri_input_ewbc k H (ri_rename g e) (ri_rename g f) D \<longleftrightarrow> ri_input_iso k (ri_rename g e) k (ri_rename g f)"
    by (rule ri_paper_finite_input_full_abstraction(1)[where G=H and D=D and e="ri_rename g e" and f="ri_rename g f" and k=k], rule fh, rule eg, rule fg')
  show ?thesis by (rule target[THEN iffD2], rule new)
qed

theorem d6_typed_observational_naturality:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and fh: "finite (dom H)"
    and te: "ri_input_dim G e D" and typed: "ri_typed_map G H g"
  shows "d6_typed_act k H D g (d6_obs_class k G D e) = d6_obs_class k H D (ri_rename g e)"
proof -
  have eg: "ri_input_dim H (ri_rename g e) D"
    by (rule ri_input_dim_rename[where G=G and H=H and g=g and e=e and D=D], rule te, rule typed)
  have old: "d6_obs_class k G D e = d6_typed_class k G D e" by (rule d6_obs_class_bridge[OF fg te])
  have new: "d6_obs_class k H D (ri_rename g e) = d6_typed_class k H D (ri_rename g e)"
    by (rule d6_obs_class_bridge[OF fh eg])
  show ?thesis unfolding old new by (rule d6_typed_act_class[OF te])
qed

lemma d6_typed_act_id:
  fixes G :: "'d::ab_group_add ri_nctx"
  assumes te: "ri_input_dim G e D"
  shows "d6_typed_act k G D id (d6_typed_class k G D e) = d6_typed_class k G D e"
  using d6_typed_act_class[where H=G and g=id and k=k, OF te]
  by (simp only: d6_rename_identity)

lemma d6_typed_act_comp:
  fixes G H J :: "'d::ab_group_add ri_nctx"
  assumes te: "ri_input_dim G e D" and typed: "ri_typed_map G H g"
  shows "d6_typed_act k J D h (d6_typed_act k H D g (d6_typed_class k G D e)) =
    d6_typed_act k J D (h \<circ> g) (d6_typed_class k G D e)"
proof -
  have eg: "ri_input_dim H (ri_rename g e) D"
    by (rule ri_input_dim_rename[where G=G and H=H and g=g and e=e and D=D], rule te, rule typed)
  have first: "d6_typed_act k H D g (d6_typed_class k G D e) = d6_typed_class k H D (ri_rename g e)"
    by (rule d6_typed_act_class[OF te])
  have second: "d6_typed_act k J D h (d6_typed_class k H D (ri_rename g e)) = d6_typed_class k J D (ri_rename h (ri_rename g e))"
    by (rule d6_typed_act_class[OF eg])
  have composite: "d6_typed_act k J D (h \<circ> g) (d6_typed_class k G D e) = d6_typed_class k J D (ri_rename (h \<circ> g) e)"
    by (rule d6_typed_act_class[OF te])
  show ?thesis unfolding first second composite d6_rename_composition by (rule refl)
qed

text \<open>Uniform unit fragment. The common finite context is chosen for each
pair, rather than requiring an endomorphism of a fixed finite context.
The existing observers of T2 are not restricted.\<close>

definition d6_unit_context :: "ri_name set \<Rightarrow> 'd::ab_group_add ri_nctx" where
  "d6_unit_context B = (\<lambda>a. if a \<in> B then Some (RIValueKind ri_dim_one) else None)"

lemma d6_unit_context_dom: "dom (d6_unit_context B :: 'd::ab_group_add ri_nctx) = B"
  unfolding d6_unit_context_def dom_def by auto

lemma d6_unit_typable:
  fixes G :: "'d::ab_group_add ri_nctx"
  assumes decl: "\<forall>a\<in>ri_input_names e. G a = Some (RIValueKind ri_dim_one)"
  shows "ri_input_dim G e ri_dim_one"
  using decl
proof (nominal_induct e rule: ri_input.strong_induct)
  case (RILeaf a)
  have "G a = Some (RIValueKind ri_dim_one)"
    using RILeaf.prems by (simp add: ri_public_input_names_simps)
  then show ?case by (rule ri_input_dim.Leaf)
next
  case (RIAdd e f)
  have both: "\<forall>a\<in>ri_input_names e \<union> ri_input_names f. G a = Some (RIValueKind ri_dim_one)"
    by (fact RIAdd.prems[unfolded ri_public_input_names_simps(2)])
  have dl: "\<forall>a\<in>ri_input_names e. G a = Some (RIValueKind ri_dim_one)"
  proof (rule ballI)
    fix a assume a: "a \<in> ri_input_names e"
    have mem: "a \<in> ri_input_names e \<union> ri_input_names f" by (rule UnI1, fact a)
    show "G a = Some (RIValueKind ri_dim_one)" by (rule both[THEN bspec[where x=a]], fact mem)
  qed
  have dr: "\<forall>a\<in>ri_input_names f. G a = Some (RIValueKind ri_dim_one)"
  proof (rule ballI)
    fix a assume a: "a \<in> ri_input_names f"
    have mem: "a \<in> ri_input_names e \<union> ri_input_names f" by (rule UnI2, fact a)
    show "G a = Some (RIValueKind ri_dim_one)" by (rule both[THEN bspec[where x=a]], fact mem)
  qed
  have l: "ri_input_dim G e ri_dim_one" by (rule RIAdd.hyps(1), fact dl)
  have r: "ri_input_dim G f ri_dim_one" by (rule RIAdd.hyps(2), fact dr)
  show ?case by (rule ri_input_dim.Add, fact l, fact r)
next
  case (RIMul e f)
  have both: "\<forall>a\<in>ri_input_names e \<union> ri_input_names f. G a = Some (RIValueKind ri_dim_one)"
    by (fact RIMul.prems[unfolded ri_public_input_names_simps(3)])
  have dl: "\<forall>a\<in>ri_input_names e. G a = Some (RIValueKind ri_dim_one)"
  proof (rule ballI)
    fix a assume a: "a \<in> ri_input_names e"
    have mem: "a \<in> ri_input_names e \<union> ri_input_names f" by (rule UnI1, fact a)
    show "G a = Some (RIValueKind ri_dim_one)" by (rule both[THEN bspec[where x=a]], fact mem)
  qed
  have dr: "\<forall>a\<in>ri_input_names f. G a = Some (RIValueKind ri_dim_one)"
  proof (rule ballI)
    fix a assume a: "a \<in> ri_input_names f"
    have mem: "a \<in> ri_input_names e \<union> ri_input_names f" by (rule UnI2, fact a)
    show "G a = Some (RIValueKind ri_dim_one)" by (rule both[THEN bspec[where x=a]], fact mem)
  qed
  have l: "ri_input_dim G e ri_dim_one" by (rule RIMul.hyps(1), fact dl)
  have r: "ri_input_dim G f ri_dim_one" by (rule RIMul.hyps(2), fact dr)
  have prod_ty: "ri_input_dim G (RIMul e f) (ri_dim_mul ri_dim_one ri_dim_one)" by (rule ri_input_dim.Mul, fact l, fact r)
  have unit_mul: "ri_dim_mul (ri_dim_one :: 'd ri_dim) ri_dim_one = ri_dim_one"
    by (simp add: ri_dim_mul_def ri_dim_one_def)
  show ?case using prod_ty by (simp only: unit_mul)
next
  case (RINeg e)
  have de: "\<forall>a\<in>ri_input_names e. G a = Some (RIValueKind ri_dim_one)"
    by (fact RINeg.prems[unfolded ri_public_input_names_simps(4)])
  have l: "ri_input_dim G e ri_dim_one" by (rule RINeg.hyps, fact de)
  show ?case by (rule ri_input_dim.Neg, fact l)
qed

definition d6_unit_equiv :: "'d::{fs,ab_group_add} itself \<Rightarrow> ri_discipline \<Rightarrow> ri_input \<Rightarrow> ri_input \<Rightarrow> bool" where
  "d6_unit_equiv (T :: 'd itself) k e f \<longleftrightarrow>
    (\<exists>G::'d ri_nctx. finite (dom G) \<and>
       (\<forall>a\<in>dom G. G a = Some (RIValueKind ri_dim_one)) \<and>
       ri_input_dim G e ri_dim_one \<and> ri_input_dim G f ri_dim_one \<and>
       ri_input_ewbc k G e f ri_dim_one)"

theorem d6_unit_equiv_iso:
  "d6_unit_equiv TYPE('d::{fs,ab_group_add}) k e f \<longleftrightarrow> ri_input_iso k e k f"
proof
  assume old: "d6_unit_equiv TYPE('d) k e f"
  obtain G :: "'d ri_nctx" where fg: "finite (dom G)"
    and te: "ri_input_dim G e ri_dim_one" and tf: "ri_input_dim G f ri_dim_one"
    and obs: "ri_input_ewbc k G e f ri_dim_one"
    using old unfolding d6_unit_equiv_def by (elim exE conjE)
  have t2: "ri_input_ewbc k G e f ri_dim_one \<longleftrightarrow> ri_input_iso k e k f"
    by (rule ri_paper_finite_input_full_abstraction(1)[OF fg te tf])
  show "ri_input_iso k e k f" by (rule t2[THEN iffD1], rule obs)
next
  assume iso: "ri_input_iso k e k f"
  let ?B = "ri_input_names e \<union> ri_input_names f"
  let ?G = "d6_unit_context ?B :: 'd ri_nctx"
  have fin: "finite ?B" by (simp add: ri_input_names_finite)
  have fg: "finite (dom ?G)" using fin by (simp only: d6_unit_context_dom)
  have uniform: "\<forall>a\<in>dom ?G. ?G a = Some (RIValueKind ri_dim_one)"
  proof (rule ballI)
    fix a assume a: "a \<in> dom ?G"
    have mem: "a \<in> ?B" by (fact a[unfolded d6_unit_context_dom])
    show "?G a = Some (RIValueKind ri_dim_one)"
      unfolding d6_unit_context_def by (rule if_P, fact mem)
  qed
  have te: "ri_input_dim ?G e ri_dim_one"
    by (rule d6_unit_typable) (simp add: d6_unit_context_def)
  have tf: "ri_input_dim ?G f ri_dim_one"
    by (rule d6_unit_typable) (simp add: d6_unit_context_def)
  have t2: "ri_input_ewbc k ?G e f ri_dim_one \<longleftrightarrow> ri_input_iso k e k f"
    by (rule ri_paper_finite_input_full_abstraction(1)[OF fg te tf])
  have obs: "ri_input_ewbc k ?G e f ri_dim_one" by (rule t2[THEN iffD2], rule iso)
  show "d6_unit_equiv TYPE('d) k e f" unfolding d6_unit_equiv_def
    by (rule exI[where x="?G"], rule conjI, rule fg, rule conjI, rule uniform,
        rule conjI, rule te, rule conjI, rule tf, rule obs)
qed

lemma d6_unit_obs_class:
  "{f. d6_unit_equiv TYPE('d::{fs,ab_group_add}) k e f} = d6_class k e"
  unfolding d6_class_def by (simp only: d6_unit_equiv_iso)

theorem d6_unit_observational_relevance:
  shows "d6_least_support k {f. d6_unit_equiv TYPE('d::{fs,ab_group_add}) k e f} = ri_input_names e"
  and "d6_act k g {f. d6_unit_equiv TYPE('d::{fs,ab_group_add}) k e f} =
    {f. d6_unit_equiv TYPE('d) k (ri_rename g e) f}"
  and "d6_least_support k {f. d6_unit_equiv TYPE('d::{fs,ab_group_add}) k (ri_rename g e) f} =
    g ` d6_least_support k {f. d6_unit_equiv TYPE('d) k e f}"
  by (simp only: d6_unit_obs_class d6_exact_support d6_act_class d6_names_image)+

end
