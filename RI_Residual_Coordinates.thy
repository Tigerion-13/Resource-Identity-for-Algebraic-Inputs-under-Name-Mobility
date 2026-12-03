theory RI_Residual_Coordinates
  imports RI_Semantic_NB_Transport
begin

text \<open>Only the declared coordinate is renamed. Values outside the
extended domain do not affect the world action. This map is not required
to be injective on the entire atom sort.\<close>
definition ri_single_move :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a" where
  "ri_single_move a b x = (if x = a then b else x)"

lemma ri_single_move_at [simp]: "ri_single_move a b a = b"
  by (simp add: ri_single_move_def)

lemma ri_single_move_other:
  "x \<noteq> a \<Longrightarrow> ri_single_move a b x = x"
  by (simp add: ri_single_move_def)

lemma ri_single_move_id: "ri_single_move a a = id"
  by (rule ext) (simp add: ri_single_move_def)

lemma ri_single_move_bij:
  assumes a: "a \<notin> A" and b: "b \<notin> A"
  shows "bij_betw (ri_single_move a b) (insert a A) (insert b A)"
proof -
  have fixed: "\<And>x. x \<in> A \<Longrightarrow> ri_single_move a b x = x"
  proof -
    fix x assume x: "x \<in> A"
    have ne: "x \<noteq> a" using a x by auto
    show "ri_single_move a b x = x" by (rule ri_single_move_other, fact ne)
  qed
  have im0: "ri_single_move a b ` A = id ` A"
  proof (rule image_cong, rule refl)
    fix x assume x: "x \<in> A"
    show "ri_single_move a b x = id x" unfolding id_apply by (rule fixed, fact x)
  qed
  have im: "ri_single_move a b ` A = A" using im0 by simp
  have inj: "inj_on (ri_single_move a b) (insert a A)"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> insert a A" and y: "y \<in> insert a A"
      and eq: "ri_single_move a b x = ri_single_move a b y"
    show "x = y"
    proof (cases "x = a")
      case True
      note xa = True
      show ?thesis
      proof (cases "y = a")
        case True
        show ?thesis unfolding xa True by (rule refl)
      next
        case False
        have ym: "y \<in> A" using y False by auto
        have yy: "ri_single_move a b y = y" by (rule fixed, fact ym)
        have by_eq: "b = y" by (fact eq[unfolded xa ri_single_move_at yy])
        have bad: "b \<in> A" by (fact ym[unfolded by_eq[symmetric]])
        from b bad show ?thesis by contradiction
      qed
    next
      case False
      have xm: "x \<in> A" using x False by auto
      have xx: "ri_single_move a b x = x" by (rule fixed, fact xm)
      show ?thesis
      proof (cases "y = a")
        case True
        have xb: "x = b" by (fact eq[unfolded True ri_single_move_at xx])
        have bad: "b \<in> A" by (fact xm[unfolded xb])
        from b bad show ?thesis by contradiction
      next
        case False
        have ym: "y \<in> A" using y False by auto
        have yy: "ri_single_move a b y = y" by (rule fixed, fact ym)
        show ?thesis by (fact eq[unfolded xx yy])
      qed
    qed
  qed
  show ?thesis unfolding bij_betw_def
    by (rule conjI, fact inj, simp only: image_insert ri_single_move_at im)
qed

lemma ri_single_move_comp_on:
  assumes a: "a \<notin> A" and b: "b \<notin> A" and x: "x \<in> insert a A"
  shows "(ri_single_move b c \<circ> ri_single_move a b) x = ri_single_move a c x"
  using a b x unfolding comp_apply ri_single_move_def by auto

lemma ri_single_move_declarations:
  assumes a: "a \<notin> dom C" and b: "b \<notin> dom C"
  shows "\<forall>x\<in>dom (C(a := Some K)). (C(b := Some K)) (ri_single_move a b x) = (C(a := Some K)) x"
  unfolding ri_scope_dom_update
proof (rule ballI)
  fix x assume x: "x \<in> insert a (dom C)"
  show "(C(b := Some K)) (ri_single_move a b x) = (C(a := Some K)) x"
  proof (cases "x = a")
    case True
    show ?thesis unfolding True ri_single_move_at by (simp only: fun_upd_same)
  next
    case False
    have m: "x \<in> dom C" using x False by (elim insertE) auto
    have xb: "x \<noteq> b" using m b by auto
    show ?thesis by (simp add: ri_single_move_def False xb)
  qed
qed

lemma ri_world_action_agree:
  assumes act: "ri_world_action G H T J L f g X Y"
    and iso: "ri_world_iso G H J L f' g'"
    and pub: "\<And>a. a \<in> dom G \<Longrightarrow> f a = f' a"
    and han: "\<And>h. h \<in> dom H \<Longrightarrow> g h = g' h"
  shows "ri_world_action G H T J L f' g' X Y"
proof -
  from act obtain c P d p where cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p"
    and X: "X = ri_config_class G H T c P" and Y: "Y = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have r: "ri_iso_realizes G H f' g' c d p"
  proof (unfold ri_iso_realizes_def, rule conjI)
    show "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact p)
    show "\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f' g' u)"
    proof (rule ballI)
      fix u assume u: "u \<in> ri_refs G H"
      have eq: "ri_iso_ref f g u = ri_iso_ref f' g' u"
      proof (cases u)
        case (RIPublic a)
        have a: "a \<in> dom G" using u unfolding RIPublic ri_refs_def by auto
        show ?thesis unfolding RIPublic ri_iso_ref.simps pub[OF a] by (rule refl)
      next
        case (RIHandle h)
        have h: "h \<in> dom H" using u unfolding RIHandle ri_refs_def by auto
        show ?thesis unfolding RIHandle ri_iso_ref.simps han[OF h] by (rule refl)
      qed
      have at: "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u)"
        by (rule ri_iso_realizes_at, fact p, fact u)
      show "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f' g' u)" by (fact at[unfolded eq])
    qed
  qed
  show ?thesis unfolding X Y by (rule ri_world_action_intro, fact iso, fact cp, fact d, fact r)
qed

end
