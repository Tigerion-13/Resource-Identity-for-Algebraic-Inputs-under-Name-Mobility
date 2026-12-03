theory RI_Promotion_World_Naturality
  imports RI_Promotion_Seal_Naturality
begin

text \<open>Coordinate form of a realizing permutation. The facts below
are used to retain exactly the same concrete permutation on both routes
of the naturality squares.\<close>
lemma ri_iso_realizes_name_at:
  assumes r: "ri_iso_realizes G H f g c d p" and a: "a \<in> dom G"
  shows "p \<bullet> a = f a"
proof -
  have m: "RIPublic a \<in> ri_refs G H" unfolding ri_refs_def
    by (rule UnI1, rule imageI, fact a)
  have eq: "p \<bullet> ri_realize_ref c (RIPublic a) = ri_realize_ref d (ri_iso_ref f g (RIPublic a))"
    by (rule ri_iso_realizes_at, fact r, fact m)
  show ?thesis by (fact eq[unfolded ri_realize_ref.simps ri_iso_ref.simps])
qed

lemma ri_iso_realizes_handle_at:
  assumes r: "ri_iso_realizes G H f g c d p" and a: "a \<in> dom H"
  shows "p \<bullet> c a = d (g a)"
proof -
  have m: "RIHandle a \<in> ri_refs G H" unfolding ri_refs_def
    by (rule UnI2, rule imageI, fact a)
  have eq: "p \<bullet> ri_realize_ref c (RIHandle a) = ri_realize_ref d (ri_iso_ref f g (RIHandle a))"
    by (rule ri_iso_realizes_at, fact r, fact m)
  show ?thesis by (fact eq[unfolded ri_realize_ref.simps ri_iso_ref.simps])
qed

lemma ri_iso_realizes_coordsI:
  assumes names_only: "ri_name_only_perm p"
    and names: "\<And>a::ri_name. a \<in> dom G \<Longrightarrow> p \<bullet> a = f a"
    and handles: "\<And>a::ri_handle. a \<in> dom H \<Longrightarrow> p \<bullet> c a = d (g a)"
  shows "ri_iso_realizes G H f g c d p"
proof (unfold ri_iso_realizes_def, rule conjI, fact names_only, rule ballI)
  fix u :: ri_reference
  assume u: "u \<in> ri_refs G H"
  show "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u)"
  proof (cases u)
    case (RIPublic a)
    have a: "a \<in> dom G" using u unfolding RIPublic ri_refs_def by auto
    show ?thesis unfolding RIPublic ri_realize_ref.simps ri_iso_ref.simps
      by (rule names, fact a)
  next
    case (RIHandle a)
    have a: "a \<in> dom H" using u unfolding RIHandle ri_refs_def by auto
    show ?thesis unfolding RIHandle ri_realize_ref.simps ri_iso_ref.simps
      by (rule handles, fact a)
  qed
qed

lemma ri_prom_realizes_world:
  assumes r: "ri_iso_realizes (G(n := Some K)) H (f(n := m)) g c d p"
    and n: "n \<notin> dom G" and h: "h \<notin> dom H"
    and cn: "c h = n" and dm: "d j = m"
  shows "ri_iso_realizes G (H(h := Some K)) f (g(h := j)) c d p"
proof (rule ri_iso_realizes_coordsI, rule ri_iso_realizes_only, fact r)
  fix a :: ri_name
  assume a: "a \<in> dom G"
  have an: "a \<noteq> n" using a n by auto
  have mem: "a \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI2, fact a)
  have eq: "p \<bullet> a = (f(n := m)) a" by (rule ri_iso_realizes_name_at, fact r, fact mem)
  show "p \<bullet> a = f a" using eq an by simp
next
  fix a :: ri_handle
  assume a: "a \<in> dom (H(h := Some K))"
  show "p \<bullet> c a = d ((g(h := j)) a)"
  proof (cases "a = h")
    case True
    have mem: "n \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
    have eq: "p \<bullet> n = (f(n := m)) n" by (rule ri_iso_realizes_name_at, fact r, fact mem)
    have pn: "p \<bullet> n = m" by (fact eq[unfolded fun_upd_same])
    show ?thesis unfolding True cn fun_upd_same dm by (fact pn)
  next
    case False
    have ins: "a \<in> insert h (dom H)" by (fact a[unfolded ri_scope_dom_update])
    have mem: "a \<in> dom H" using ins False by (elim insertE) auto
    have eq: "p \<bullet> c a = d (g a)" by (rule ri_iso_realizes_handle_at, fact r, fact mem)
    show ?thesis using False eq by simp
  qed
qed

lemma ri_prom_normalized_chart_exists:
  assumes w: "ri_world_wf (G(n := Some K)) H T" and h: "h \<notin> dom H"
  shows "\<exists>c. ri_chart_ok (G(n := Some K)) H c \<and> c h = n"
proof -
  have ex: "\<exists>c. ri_chart_ok (G(n := Some K)) H c"
    by (rule ri_chart_exists, rule ri_world_finite_parts(1), fact w, rule ri_world_finite_parts(2), fact w)
  from ex obtain c where c: "ri_chart_ok (G(n := Some K)) H c" by (elim exE)
  have d: "ri_chart_ok (G(n := Some K)) H (c(h := n))" by (rule ri_prom_chart_update, fact c, fact h)
  show ?thesis by (rule exI[where x="c(h := n)"], rule conjI, fact d, rule fun_upd_same)
qed

text \<open>FV157 (B.98). The maps f and g are the old coordinate maps;
the two actual world actions certify their respective extended
isomorphisms. No equality of maps outside declared domains is needed.\<close>
lemma ri_promotion_world_naturality:
  fixes G J :: "'d::fs ri_nctx"
  assumes prom: "ri_promotion G H T n h K X Y"
    and pub_act: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) L (f(n := m)) g X U"
    and han_act: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y V"
    and prom_after: "ri_promotion J L T m j K U Z"
  shows "V = Z"
proof -
  from prom obtain c P where n: "n \<notin> dom G" and h: "h \<notin> dom H" and cn: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and x: "X = ri_config_class (G(n := Some K)) H T c P"
    and y: "Y = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have m: "m \<notin> dom J" by (fact prom_after[unfolded ri_promotion_def, THEN conjunct1])
  have j: "j \<notin> dom L" by (fact prom_after[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have ip: "ri_world_iso (G(n := Some K)) H (J(m := Some K)) L (f(n := m)) g"
    by (fact pub_act[unfolded ri_world_action_def, THEN conjunct1])
  have ih: "ri_world_iso G (H(h := Some K)) J (L(j := Some K)) f (g(h := j))"
    by (fact han_act[unfolded ri_world_action_def, THEN conjunct1])
  have w: "ri_world_wf (G(n := Some K)) H T" by (rule ri_config_rep_world, fact cp)
  have wt: "ri_world_wf (J(m := Some K)) L T" by (rule ri_world_iso_world, fact ip, fact w)
  have ex: "\<exists>d. ri_chart_ok (J(m := Some K)) L d \<and> d j = m"
    by (rule ri_prom_normalized_chart_exists, fact wt, fact j)
  from ex obtain d where dc: "ri_chart_ok (J(m := Some K)) L d" and dm: "d j = m" by (elim exE conjE)
  have perms: "\<exists>p. ri_iso_realizes (G(n := Some K)) H (f(n := m)) g c d p"
    by (rule ri_iso_realizes_exists, fact ip, fact w, rule ri_config_rep_chart, fact cp, fact dc)
  from perms obtain p where p: "ri_iso_realizes (G(n := Some K)) H (f(n := m)) g c d p" by (elim exE)
  have raw_pub: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) L (f(n := m)) g X
    (ri_config_class (J(m := Some K)) L T d (p \<bullet> P))"
    unfolding x by (rule ri_world_action_intro, fact ip, fact cp, fact dc, fact p)
  have u: "U = ri_config_class (J(m := Some K)) L T d (p \<bullet> P)"
    by (rule ri_world_action_unique, fact pub_act, fact raw_pub)
  have dp: "ri_config_rep (J(m := Some K)) L T d (p \<bullet> P)"
    by (rule ri_iso_config_rep, fact ip, fact cp, fact dc, fact p)
  have hp: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact cn, fact cp)
  have hc: "ri_chart_ok J (L(j := Some K)) d"
    by (rule ri_prom_chart_iff[THEN iffD1], fact m, fact j, fact dm, fact dc)
  have pr: "ri_iso_realizes G (H(h := Some K)) f (g(h := j)) c d p"
    by (rule ri_prom_realizes_world, fact p, fact n, fact h, fact cn, fact dm)
  have raw_han: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y
    (ri_config_class J (L(j := Some K)) T d (p \<bullet> P))"
    unfolding y by (rule ri_world_action_intro, fact ih, fact hp, fact hc, fact pr)
  have v: "V = ri_config_class J (L(j := Some K)) T d (p \<bullet> P)"
    by (rule ri_world_action_unique, fact han_act, fact raw_han)
  have z: "Z = ri_config_class J (L(j := Some K)) T d (p \<bullet> P)"
    by (rule ri_promotion_rep, fact prom_after, fact dp, fact dm, fact u)
  show ?thesis by (rule trans, fact v, fact z[symmetric])
qed

lemma ri_promotion_world_square_total:
  fixes G J :: "'d::fs ri_nctx"
  assumes x: "X \<in> ri_config_carrier (G(n := Some K)) H T"
    and n: "n \<notin> dom G" and h: "h \<notin> dom H"
    and m: "m \<notin> dom J" and j: "j \<notin> dom L"
    and ip: "ri_world_iso (G(n := Some K)) H (J(m := Some K)) L (f(n := m)) g"
    and ih: "ri_world_iso G (H(h := Some K)) J (L(j := Some K)) f (g(h := j))"
  shows "\<exists>Y U V. ri_promotion G H T n h K X Y \<and>
    ri_world_action (G(n := Some K)) H T (J(m := Some K)) L (f(n := m)) g X U \<and>
    ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y V \<and>
    ri_promotion J L T m j K U V"
proof -
  have ex_y: "\<exists>Y. ri_promotion G H T n h K X Y" by (rule ri_promotion_total, fact n, fact h, fact x)
  from ex_y obtain Y where y: "ri_promotion G H T n h K X Y" by (elim exE)
  have yc: "Y \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_promotion_carriers(2), fact y)
  have ex_u: "\<exists>U. ri_world_action (G(n := Some K)) H T (J(m := Some K)) L (f(n := m)) g X U"
    by (rule ri_world_action_total, fact ip, fact x)
  from ex_u obtain U where u: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) L (f(n := m)) g X U" by (elim exE)
  have uc: "U \<in> ri_config_carrier (J(m := Some K)) L T" by (rule ri_world_action_target, fact u)
  have ex_v: "\<exists>V. ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y V"
    by (rule ri_world_action_total, fact ih, fact yc)
  from ex_v obtain V where v: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y V" by (elim exE)
  have ex_z: "\<exists>Z. ri_promotion J L T m j K U Z" by (rule ri_promotion_total, fact m, fact j, fact uc)
  from ex_z obtain Z where z: "ri_promotion J L T m j K U Z" by (elim exE)
  have eq: "V = Z" by (rule ri_promotion_world_naturality, fact y, fact u, fact v, fact z)
  have zv: "ri_promotion J L T m j K U V" by (fact z[unfolded eq[symmetric]])
  show ?thesis by (rule exI[where x=Y], rule exI[where x=U], rule exI[where x=V],
      rule conjI, fact y, rule conjI, fact u, rule conjI, fact v, fact zv)
qed

end
