theory RI_R11_Matching_Count
  imports RI_R11_Executability
begin

text \<open>Finite normalized indexed assignments. The count is not a count
  of SC classes, values, or reductions. In particular no old selected
  matching is fixed.\<close>

definition r11_matchings where
  "r11_matchings R J rho s = {t. ext_match R J rho s t \<and> (\<forall>x. x \<notin> R \<longrightarrow> t x = undefined)}"

lemma r11_matchings_match:
  assumes "t \<in> r11_matchings R J rho s" shows "ext_match R J rho s t"
  using assms by (simp add: r11_matchings_def)

lemma r11_matchings_outside:
  assumes "t \<in> r11_matchings R J rho s" "x \<notin> R"
  shows "t x = undefined"
proof -
  have data: "ext_match R J rho s t \<and> (\<forall>x. x \<notin> R \<longrightarrow> t x = undefined)"
    by (fact assms(1)[unfolded r11_matchings_def mem_Collect_eq])
  note norm = data[THEN conjunct2, rule_format]
  show ?thesis by (rule norm, fact assms(2))
qed

lemma r11_matchings_intro:
  assumes m: "ext_match R J rho s t" and norm: "\<And>x. x \<notin> R \<Longrightarrow> t x = undefined"
  shows "t \<in> r11_matchings R J rho s"
  unfolding r11_matchings_def by (rule CollectI, rule conjI, fact m, intro allI impI, rule norm, assumption)

lemma r11_matchings_finite:
  assumes "finite R" "finite J"
  shows "finite (r11_matchings R J rho s)"
proof (rule finite_subset[OF _ ext_finite_functions[OF assms]])
  show "r11_matchings R J rho s \<subseteq> {t. (\<forall>x\<in>R. t x \<in> J) \<and> (\<forall>x. x \<notin> R \<longrightarrow> t x = undefined)}"
  proof (rule subsetI)
    fix t assume t: "t \<in> r11_matchings R J rho s"
    have m: "ext_match R J rho s t" by (rule r11_matchings_match, fact t)
    show "t \<in> {t. (\<forall>x\<in>R. t x \<in> J) \<and> (\<forall>x. x \<notin> R \<longrightarrow> t x = undefined)}"
    proof (rule CollectI, rule conjI)
      have im: "t ` R \<subseteq> J" by (rule r11_match_image[where rho=rho and s=s], fact m)
      show "\<forall>x\<in>R. t x \<in> J"
      proof (rule ballI)
        fix x assume x: "x \<in> R"
        have tx: "t x \<in> t ` R" by (rule imageI, fact x)
        show "t x \<in> J" by (rule subsetD, fact im, fact tx)
      qed
      show "\<forall>x. x \<notin> R \<longrightarrow> t x = undefined"
      proof (intro allI impI)
        fix x assume x: "x \<notin> R"
        show "t x = undefined"
          by (rule r11_matchings_outside[where R=R and J=J and rho=rho and s=s], fact t, fact x)
      qed
    qed
  qed
qed

lemma r11_matching_normalize:
  assumes "ext_match R J rho s t"
  shows "(\<lambda>x. if x \<in> R then t x else undefined) \<in> r11_matchings R J rho s"
proof -
  let ?u = "\<lambda>x. if x \<in> R then t x else undefined"
  have inj: "inj_on t R" by (rule r11_match_inj, fact assms)
  have at: "?u x = t x" if "x \<in> R" for x using that by simp
  have m: "ext_match R J rho s ?u"
  proof (rule r11_match_intro)
    show "inj_on ?u R"
    proof (rule inj_onI)
      fix x y assume x: "x \<in> R" and y: "y \<in> R" and eq: "?u x = ?u y"
      show "x = y" by (rule inj_onD, fact inj, fact eq[unfolded at[OF x] at[OF y]], fact x, fact y)
    qed
    have im: "?u ` R = t ` R" by (rule r11_image_eq_on, rule at, assumption)
    show "?u ` R \<subseteq> J" unfolding im by (rule r11_match_image, fact assms)
    fix x assume x: "x \<in> R"
    show "s (?u x) = rho x" unfolding at[OF x] by (rule r11_match_at, fact assms, fact x)
  qed
  show ?thesis by (rule r11_matchings_intro, fact m, simp)
qed

lemma r11_matching_nonempty:
  "r11_matchings R J rho s \<noteq> {} \<longleftrightarrow> ext_enabled R J rho s"
proof
  assume ne: "r11_matchings R J rho s \<noteq> {}"
  obtain t where t: "t \<in> r11_matchings R J rho s" using ne by auto
  have m: "ext_match R J rho s t" by (rule r11_matchings_match, fact t)
  show "ext_enabled R J rho s" unfolding ext_enabled_def by (rule exI[where x=t], fact m)
next
  assume en: "ext_enabled R J rho s"
  obtain t where t: "ext_match R J rho s t" using en unfolding ext_enabled_def by blast
  have mem: "(\<lambda>x. if x \<in> R then t x else undefined) \<in> r11_matchings R J rho s"
    by (rule r11_matching_normalize, fact t)
  show "r11_matchings R J rho s \<noteq> {}" using mem by auto
qed

lemma r11_card_disjoint_union:
  assumes fin: "finite A" and fs: "\<And>a. a \<in> A \<Longrightarrow> finite (F a)"
    and dis: "\<And>a b. a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> a \<noteq> b \<Longrightarrow> F a \<inter> F b = {}"
  shows "card (\<Union>a\<in>A. F a) = (\<Sum>a\<in>A. card (F a))"
proof (rule card_UN_disjoint)
  show "finite A" by (fact fin)
  show "\<forall>a\<in>A. finite (F a)"
  proof (rule ballI)
    fix a assume a: "a \<in> A"
    show "finite (F a)" by (rule fs, fact a)
  qed
  show "\<forall>a\<in>A. \<forall>b\<in>A. a \<noteq> b \<longrightarrow> F a \<inter> F b = {}"
  proof (intro ballI impI)
    fix a b assume a: "a \<in> A" and b: "b \<in> A" and ne: "a \<noteq> b"
    show "F a \<inter> F b = {}" by (rule dis, fact a, fact b, fact ne)
  qed
qed

lemma r11_card_pairs:
  assumes fin: "finite A" and fs: "\<And>a. a \<in> A \<Longrightarrow> finite (F a)"
  shows "card {(a,x). a \<in> A \<and> x \<in> F a} = (\<Sum>a\<in>A. card (F a))"
proof -
  have c: "card (Sigma A F) = (\<Sum>a\<in>A. card (F a))"
  proof (rule card_SigmaI)
    show "finite A" by (fact fin)
    show "\<forall>a\<in>A. finite (F a)"
    proof (rule ballI)
      fix a assume a: "a \<in> A"
      show "finite (F a)" by (rule fs, fact a)
    qed
  qed
  have sets: "{(a,x). a \<in> A \<and> x \<in> F a} = Sigma A F"
    by (auto simp: Sigma_def)
  show ?thesis unfolding sets by (fact c)
qed

lemma r11_matchings_insert_bij:
  assumes fresh: "r \<notin> R"
  shows "bij_betw (\<lambda>(j,t). t(r := j))
    {(j,t). j \<in> ext_fibre J s (rho r) \<and> t \<in> r11_matchings R (J - {j}) rho s}
    (r11_matchings (insert r R) J rho s)"
proof (unfold bij_betw_def, intro conjI)
  let ?D = "{(j,t). j \<in> ext_fibre J s (rho r) \<and> t \<in> r11_matchings R (J - {j}) rho s}"
  let ?f = "\<lambda>(j,t). t(r := j)"
  show "inj_on ?f ?D"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> ?D" and y: "y \<in> ?D" and eq: "?f x = ?f y"
    obtain j t where xt: "x = (j,t)" by (cases x) auto
    obtain i u where yu: "y = (i,u)" by (cases y) auto
    have upd: "t(r := j) = u(r := i)" using eq unfolding xt yu by simp
    have ji: "j = i" using fun_cong[OF upd, of r] by simp
    have t: "t \<in> r11_matchings R (J - {j}) rho s" using x unfolding xt by simp
    have u: "u \<in> r11_matchings R (J - {i}) rho s" using y unfolding yu by simp
    have tr: "t r = undefined" by (rule r11_matchings_outside, fact t, fact fresh)
    have ur: "u r = undefined" by (rule r11_matchings_outside, fact u, fact fresh)
    have tu: "t = u"
    proof (rule ext)
      fix z show "t z = u z" using fun_cong[OF upd, of z] tr ur by (cases "z = r") auto
    qed
    show "x = y" by (simp only: xt yu ji tu)
  qed
  show "?f ` ?D = r11_matchings (insert r R) J rho s"
  proof (rule equalityI)
    show "?f ` ?D \<subseteq> r11_matchings (insert r R) J rho s"
    proof (rule subsetI)
      fix h assume h: "h \<in> ?f ` ?D"
      obtain z where z: "z \<in> ?D" and hz: "h = ?f z" using h by auto
      obtain j t where zt: "z = (j,t)" by (cases z) auto
      have j: "j \<in> ext_fibre J s (rho r)" and t: "t \<in> r11_matchings R (J - {j}) rho s" using z unfolding zt by simp_all
      have jJ: "j \<in> J" and js: "s j = rho r" using j unfolding ext_fibre_def by simp_all
      have m: "ext_match R (J - {j}) rho s t" by (rule r11_matchings_match, fact t)
      have ti: "inj_on t R" by (rule r11_match_inj, fact m)
      have mem: "t x \<in> J - {j}" if "x \<in> R" for x by (rule r11_match_member, fact m, fact that)
      have at: "s (t x) = rho x" if "x \<in> R" for x by (rule r11_match_at, fact m, fact that)
      have mt: "ext_match (insert r R) J rho s (t(r := j))"
      proof (rule r11_match_intro)
        show "inj_on (t(r := j)) (insert r R)"
        proof (rule inj_onI)
          fix x y assume x: "x \<in> insert r R" and y: "y \<in> insert r R"
            and eq: "(t(r := j)) x = (t(r := j)) y"
          show "x = y"
          proof (cases "x = r")
            case True
            note xr = True
            show ?thesis
            proof (cases "y = r")
              case True then show ?thesis using xr by simp
            next
              case False
              have yr: "y \<in> R" using y False by simp
              have ne: "t y \<noteq> j" using mem[OF yr] by simp
              have same: "j = t y" using eq xr False by simp
              show ?thesis using ne same by simp
            qed
          next
            case False
            note xr = False
            have xx: "x \<in> R" using x xr by simp
            show ?thesis
            proof (cases "y = r")
              case True
              have ne: "t x \<noteq> j" using mem[OF xx] by simp
              have same: "t x = j" using eq xr True by simp
              show ?thesis using ne same by simp
            next
              case False
              have yy: "y \<in> R" using y False by simp
              have same: "t x = t y" using eq xr False by simp
              show ?thesis by (rule inj_onD, fact ti, fact same, fact xx, fact yy)
            qed
          qed
        qed
        show "(t(r := j)) ` insert r R \<subseteq> J" using jJ mem fresh by auto
        fix x assume x: "x \<in> insert r R"
        show "s ((t(r := j)) x) = rho x" using x js at by (cases "x = r") auto
      qed
      have norm: "(t(r := j)) x = undefined" if x: "x \<notin> insert r R" for x
      proof -
        have xr: "x \<noteq> r" and xR: "x \<notin> R" using x by simp_all
        have "t x = undefined" by (rule r11_matchings_outside, fact t, fact xR)
        then show ?thesis using xr by simp
      qed
      have ht: "h = t(r := j)" unfolding hz zt by simp
      show "h \<in> r11_matchings (insert r R) J rho s" unfolding ht
        by (rule r11_matchings_intro, fact mt, rule norm, assumption)
    qed
    show "r11_matchings (insert r R) J rho s \<subseteq> ?f ` ?D"
    proof
      fix h assume h: "h \<in> r11_matchings (insert r R) J rho s"
      have m: "ext_match (insert r R) J rho s h" by (rule r11_matchings_match, fact h)
      have hi: "inj_on h (insert r R)" by (rule r11_match_inj, fact m)
      have rr: "r \<in> insert r R" by simp
      have hr: "h r \<in> J" by (rule r11_match_member, fact m, fact rr)
      have at: "s (h r) = rho r" by (rule r11_match_at, fact m, fact rr)
      have j: "h r \<in> ext_fibre J s (rho r)" using hr at unfolding ext_fibre_def by simp
      have mem: "h x \<in> J - {h r}" if x: "x \<in> R" for x
      proof -
        have xi: "x \<in> insert r R" using x by simp
        have xJ: "h x \<in> J" by (rule r11_match_member, fact m, fact xi)
        have ne: "h x \<noteq> h r"
        proof
          assume eq: "h x = h r"
          have xr: "x = r" by (rule inj_onD, fact hi, fact eq, fact xi, fact rr)
          have rr': "r \<in> R" using x by (simp only: xr)
          show False by (rule notE, fact fresh, fact rr')
        qed
        show ?thesis using xJ ne by simp
      qed
      have mt: "ext_match R (J - {h r}) rho s (h(r := undefined))"
      proof (rule r11_match_intro)
        show "inj_on (h(r := undefined)) R"
        proof (rule inj_onI)
          fix x y assume x: "x \<in> R" and y: "y \<in> R" and eq: "(h(r := undefined)) x = (h(r := undefined)) y"
          have xi: "x \<in> insert r R" and yi: "y \<in> insert r R" using x y by simp_all
          have xr: "x \<noteq> r"
          proof
            assume xr: "x = r"
            have rr': "r \<in> R" using x by (simp only: xr)
            show False by (rule notE, fact fresh, fact rr')
          qed
          have yr: "y \<noteq> r"
          proof
            assume yr: "y = r"
            have rr': "r \<in> R" using y by (simp only: yr)
            show False by (rule notE, fact fresh, fact rr')
          qed
          have hx: "(h(r := undefined)) x = h x" using xr by simp
          have hy: "(h(r := undefined)) y = h y" using yr by simp
          have same: "h x = h y" by (fact eq[unfolded hx hy])
          show "x = y" by (rule inj_onD, fact hi, fact same, fact xi, fact yi)
        qed
        show "(h(r := undefined)) ` R \<subseteq> J - {h r}"
        proof (rule subsetI)
          fix z assume z: "z \<in> (h(r := undefined)) ` R"
          from z obtain v where v: "v \<in> R" and zv: "z = (h(r := undefined)) v"
            by (elim imageE)
          have vr: "v \<noteq> r" using v fresh by auto
          have zv': "z = h v" using zv vr by simp
          show "z \<in> J - {h r}" unfolding zv' by (rule mem, fact v)
        qed
        fix x assume x: "x \<in> R"
        have xi: "x \<in> insert r R" using x by simp
        have xa: "s (h x) = rho x" by (rule r11_match_at, fact m, fact xi)
        have xr: "x \<noteq> r" using x fresh by auto
        show "s ((h(r := undefined)) x) = rho x" using xr xa by simp
      qed
      have t: "(h(r := undefined)) \<in> r11_matchings R (J - {h r}) rho s"
      proof (rule r11_matchings_intro, fact mt)
        fix x assume x: "x \<notin> R"
        show "(h(r := undefined)) x = undefined"
        proof (cases "x = r")
          case True then show ?thesis by simp
        next
          case False
          have xi: "x \<notin> insert r R" using x False by simp
          have "h x = undefined" by (rule r11_matchings_outside, fact h, fact xi)
          then show ?thesis using False by simp
        qed
      qed
      have pair: "(h r, h(r := undefined)) \<in> ?D" using j t by simp
      have eq: "(h(r := undefined))(r := h r) = h" by (rule ext) auto
      have "?f (h r, h(r := undefined)) \<in> ?f ` ?D" by (rule imageI[OF pair])
      then show "h \<in> ?f ` ?D" by (simp only: split_conv eq)
    qed
  qed
qed

lemma r11_matching_insert_count:
  assumes fR: "finite R" and fJ: "finite J" and fresh: "r \<notin> R"
  shows "card (r11_matchings (insert r R) J rho s) =
    (\<Sum>j\<in>ext_fibre J s (rho r). card (r11_matchings R (J - {j}) rho s))"
proof -
  have eq: "card (r11_matchings (insert r R) J rho s) =
    card {(j,t). j \<in> ext_fibre J s (rho r) \<and> t \<in> r11_matchings R (J - {j}) rho s}"
    by (rule sym, rule bij_betw_same_card, rule r11_matchings_insert_bij[OF fresh])
  have count: "card {(j,t). j \<in> ext_fibre J s (rho r) \<and> t \<in> r11_matchings R (J - {j}) rho s} =
    (\<Sum>j\<in>ext_fibre J s (rho r). card (r11_matchings R (J - {j}) rho s))"
  proof (rule r11_card_pairs)
    show "finite (ext_fibre J s (rho r))" by (rule ext_fibre_finite, fact fJ)
    fix j assume "j \<in> ext_fibre J s (rho r)"
    have fj: "finite (J - {j})" using fJ by simp
    show "finite (r11_matchings R (J - {j}) rho s)"
      by (rule r11_matchings_finite, fact fR, fact fj)
  qed
  show ?thesis by (rule trans, fact eq, fact count)
qed

fun r11_falling :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "r11_falling n 0 = 1"
| "r11_falling n (Suc k) = n * r11_falling (n - 1) k"

lemma r11_falling_zero:
  assumes "n < k"
  shows "r11_falling n k = 0"
  using assms
proof (induction k arbitrary: n)
  case 0 then show ?case by simp
next
  case (Suc k)
  note ih = Suc.IH
  note lt = Suc.prems
  show ?case
  proof (cases n)
    case 0 then show ?thesis by simp
  next
    case (Suc m)
    have "m < k" using lt unfolding Suc by simp
    then show ?thesis unfolding Suc by (simp add: ih)
  qed
qed

lemma r11_fibre_delete:
  assumes j: "j \<in> ext_fibre J s c" and fin: "finite J"
  shows "card (ext_fibre (J - {j}) s a) =
     (if a = c then card (ext_fibre J s a) - 1 else card (ext_fibre J s a))"
proof (cases "a = c")
  case True
  have eq: "ext_fibre (J - {j}) s c = ext_fibre J s c - {j}"
    unfolding ext_fibre_def by auto
  have count: "card (ext_fibre J s c - {j}) = card (ext_fibre J s c) - 1"
    by (rule card_Diff_singleton, fact j)
  have deleted: "card (ext_fibre (J - {j}) s c) = card (ext_fibre J s c) - 1"
    unfolding eq by (fact count)
  have rhs: "(if c = c then card (ext_fibre J s c) - 1 else card (ext_fibre J s c)) =
    card (ext_fibre J s c) - 1" by simp
  show ?thesis unfolding True rhs by (fact deleted)
next
  case False
  have eq: "ext_fibre (J - {j}) s a = ext_fibre J s a"
    using j False unfolding ext_fibre_def by auto
  have card_eq: "card (ext_fibre (J - {j}) s a) = card (ext_fibre J s a)"
    by (simp only: eq)
  have branch_eq: "(if a = c then card (ext_fibre J s a) - 1 else card (ext_fibre J s a)) =
    card (ext_fibre J s a)" using False by simp
  show ?thesis by (rule trans, fact card_eq, rule sym, fact branch_eq)
qed

lemma r11_fibre_insert_card:
  assumes fin: "finite R" and fresh: "r \<notin> R"
  shows "card (ext_fibre (insert r R) rho a) =
    (if rho r = a then Suc (card (ext_fibre R rho a)) else card (ext_fibre R rho a))"
proof (cases "rho r = a")
  case True
  have n: "r \<notin> ext_fibre R rho a" using fresh unfolding ext_fibre_def by simp
  show ?thesis using True n fin by (simp add: ext_fibre_insert[OF fresh])
next
  case False then show ?thesis by (simp add: ext_fibre_insert[OF fresh])
qed

lemma r11_matching_count_on:
  fixes R :: "'r set" and J :: "'j set" and C :: "'a set"
  assumes fR: "finite R" and fC: "finite C" and sub: "rho ` R \<subseteq> C" and fJ: "finite J"
  shows "card (r11_matchings R J rho s) =
    (\<Prod>a\<in>C. r11_falling (card (ext_fibre J s a)) (card (ext_fibre R rho a)))"
  using fR sub fJ
proof (induction R arbitrary: J rule: finite_induct)
  case empty
  have eq: "r11_matchings ({}::'r set) J rho s = {\<lambda>_::'r. undefined}"
    unfolding r11_matchings_def ext_match_def by (auto simp: fun_eq_iff)
  show ?case by (simp add: eq ext_fibre_def)
next
  case (insert r R)
  let ?c = "rho r"
  let ?n = "card (ext_fibre J s ?c)"
  let ?k = "card (ext_fibre R rho ?c)"
  let ?P = "\<Prod>a\<in>C - {?c}. r11_falling (card (ext_fibre J s a)) (card (ext_fibre R rho a))"
  have c: "?c \<in> C" and sub: "rho ` R \<subseteq> C" using insert.prems(1) by auto
  have insert_count: "card (r11_matchings (insert r R) J rho s) =
    (\<Sum>j\<in>ext_fibre J s ?c. card (r11_matchings R (J - {j}) rho s))"
    by (rule r11_matching_insert_count[OF insert.hyps(1) insert.prems(2) insert.hyps(2)])
  have deleted_count: "card (r11_matchings R (J - {j}) rho s) = r11_falling (?n - 1) ?k * ?P"
    if j: "j \<in> ext_fibre J s ?c" for j
  proof -
    have fj: "finite (J - {j})" using insert.prems(2) by simp
    have ih: "card (r11_matchings R (J - {j}) rho s) =
      (\<Prod>a\<in>C. r11_falling (card (ext_fibre (J - {j}) s a)) (card (ext_fibre R rho a)))"
      by (rule insert.IH[OF sub fj])
    let ?F = "\<lambda>a. r11_falling (card (ext_fibre (J - {j}) s a)) (card (ext_fibre R rho a))"
    have out: "(\<Prod>a\<in>C - {?c}. ?F a) = ?P"
    proof (rule prod.cong)
      show "C - {?c} = C - {?c}" by (rule refl)
      fix a assume a: "a \<in> C - {?c}"
      have ne: "a \<noteq> ?c" using a by simp
      have delete_eq: "card (ext_fibre (J - {j}) s a) =
        (if a = ?c then card (ext_fibre J s a) - 1 else card (ext_fibre J s a))"
        by (rule r11_fibre_delete[where c="rho r" and a=a], fact j, fact insert.prems(2))
      have branch_eq: "(if a = ?c then card (ext_fibre J s a) - 1 else card (ext_fibre J s a)) =
        card (ext_fibre J s a)" using ne by simp
      have d: "card (ext_fibre (J - {j}) s a) = card (ext_fibre J s a)"
        by (rule trans, fact delete_eq, fact branch_eq)
      show "?F a = r11_falling (card (ext_fibre J s a)) (card (ext_fibre R rho a))"
        by (simp only: d)
    qed
    have delete_c: "card (ext_fibre (J - {j}) s ?c) =
      (if ?c = ?c then ?n - 1 else ?n)"
      by (rule r11_fibre_delete[where c="rho r" and a="rho r"], fact j, fact insert.prems(2))
    have branch_c: "(if ?c = ?c then ?n - 1 else ?n) = ?n - 1" by simp
    have dc: "card (ext_fibre (J - {j}) s ?c) = ?n - 1"
      by (rule trans, fact delete_c, fact branch_c)
    have split: "(\<Prod>a\<in>C. ?F a) = ?F ?c * (\<Prod>a\<in>C - {?c}. ?F a)"
      by (rule prod.remove, fact fC, fact c)
    have first_factor: "?F ?c = r11_falling (?n - 1) ?k"
      by (simp only: dc)
    have product_eq: "?F ?c * (\<Prod>a\<in>C - {?c}. ?F a) = r11_falling (?n - 1) ?k * ?P"
      by (simp only: first_factor out)
    show ?thesis by (rule trans, fact ih, rule trans, fact split, fact product_eq)
  qed
  have lhs: "card (r11_matchings (insert r R) J rho s) = ?n * (r11_falling (?n - 1) ?k * ?P)"
  proof -
    let ?v = "r11_falling (?n - 1) ?k * ?P"
    have eq: "(\<Sum>j\<in>ext_fibre J s ?c. card (r11_matchings R (J - {j}) rho s)) =
      (\<Sum>j\<in>ext_fibre J s ?c. ?v)"
    proof (rule sum.cong)
      show "ext_fibre J s ?c = ext_fibre J s ?c" by (rule refl)
      fix j assume j: "j \<in> ext_fibre J s ?c"
      show "card (r11_matchings R (J - {j}) rho s) = ?v" by (rule deleted_count, fact j)
    qed
    have "card (r11_matchings (insert r R) J rho s) =
      (\<Sum>j\<in>ext_fibre J s ?c. card (r11_matchings R (J - {j}) rho s))" by (fact insert_count)
    also have "... = (\<Sum>j\<in>ext_fibre J s ?c. ?v)" by (fact eq)
    also have "... = ?n * ?v" by simp
    finally show ?thesis .
  qed
  let ?F = "\<lambda>a. r11_falling (card (ext_fibre J s a)) (card (ext_fibre (insert r R) rho a))"
  have out: "(\<Prod>a\<in>C - {?c}. ?F a) = ?P"
  proof (rule prod.cong)
    show "C - {?c} = C - {?c}" by (rule refl)
    fix a assume a: "a \<in> C - {?c}"
    have ne: "?c \<noteq> a" using a by auto
    have insert_eq: "card (ext_fibre (insert r R) rho a) =
      (if ?c = a then Suc (card (ext_fibre R rho a)) else card (ext_fibre R rho a))"
      by (rule r11_fibre_insert_card, fact insert.hyps(1), fact insert.hyps(2))
    have branch_eq: "(if ?c = a then Suc (card (ext_fibre R rho a)) else card (ext_fibre R rho a)) =
      card (ext_fibre R rho a)" using ne by simp
    have d: "card (ext_fibre (insert r R) rho a) = card (ext_fibre R rho a)"
      by (rule trans, fact insert_eq, fact branch_eq)
    show "?F a = r11_falling (card (ext_fibre J s a)) (card (ext_fibre R rho a))" by (simp only: d)
  qed
  have insert_c: "card (ext_fibre (insert r R) rho ?c) = (if ?c = ?c then Suc ?k else ?k)"
    by (rule r11_fibre_insert_card, fact insert.hyps(1), fact insert.hyps(2))
  have branch_c: "(if ?c = ?c then Suc ?k else ?k) = Suc ?k" by simp
  have dc: "card (ext_fibre (insert r R) rho ?c) = Suc ?k"
    by (rule trans, fact insert_c, fact branch_c)
  have split: "(\<Prod>a\<in>C. ?F a) = ?F ?c * (\<Prod>a\<in>C - {?c}. ?F a)"
    by (rule prod.remove, fact fC, fact c)
  have rhs: "(\<Prod>a\<in>C. ?F a) = r11_falling ?n (Suc ?k) * ?P"
  proof -
    have first_factor: "?F ?c = r11_falling ?n (Suc ?k)" by (simp only: dc)
    have product_eq: "?F ?c * (\<Prod>a\<in>C - {?c}. ?F a) = r11_falling ?n (Suc ?k) * ?P"
      by (simp only: first_factor out)
    show ?thesis by (rule trans, fact split, fact product_eq)
  qed
  have mid: "?n * (r11_falling (?n - 1) ?k * ?P) = r11_falling ?n (Suc ?k) * ?P"
    by (simp only: r11_falling.simps(2) mult.assoc)
  show ?case by (rule trans, fact lhs, rule trans, fact mid, rule sym, fact rhs)
qed

lemma ri_r11_ambient_matching_count:
  assumes "finite R" "finite J"
  shows "card (r11_matchings R J rho s) =
    (\<Prod>a\<in>rho ` R. r11_falling (card (ext_fibre J s a)) (card (ext_fibre R rho a)))"
  by (rule r11_matching_count_on[OF assms(1)]) (simp_all add: assms(1,2))

lemma ri_r11_sharing_ambient_count:
  assumes "finite J"
  shows "card (r11_matchings (ri_resources Sharing e) J (ri_rho e) s) =
    (\<Prod>a\<in>ri_input_names e. card (ext_fibre J s a))"
proof -
  have count: "card (r11_matchings (ri_resources Sharing e) J (ri_rho e) s) =
    (\<Prod>a\<in>ri_rho e ` ri_resources Sharing e. r11_falling (card (ext_fibre J s a))
      (card (ext_fibre (ri_resources Sharing e) (ri_rho e) a)))"
    by (rule ri_r11_ambient_matching_count, rule ri_resources_finite, fact assms)
  have "card (r11_matchings (ri_resources Sharing e) J (ri_rho e) s) =
    (\<Prod>a\<in>ri_input_names e. r11_falling (card (ext_fibre J s a))
      (card (ext_fibre (ri_resources Sharing e) (ri_rho e) a)))"
    by (fact count[unfolded ri_rho_image])
  also have "... = (\<Prod>a\<in>ri_input_names e. card (ext_fibre J s a))"
  proof (rule prod.cong)
    show "ri_input_names e = ri_input_names e" by (rule refl)
    fix a assume a: "a \<in> ri_input_names e"
    have d: "card (ext_fibre (ri_resources Sharing e) (ri_rho e) a) = 1"
      using a by (simp add: ri_ext_sharing_demand)
    show "r11_falling (card (ext_fibre J s a)) (card (ext_fibre (ri_resources Sharing e) (ri_rho e) a)) = card (ext_fibre J s a)"
      by (simp add: d)
  qed
  finally show ?thesis .
qed

lemma r11_fibre_union:
  "ext_fibre R (g \<circ> rho) b = (\<Union>a\<in>{a\<in>rho ` R. g a = b}. ext_fibre R rho a)"
  unfolding ext_fibre_def by auto

lemma ri_r11_occ_moved_demand:
  "card (ext_fibre (ri_resources Occurrence (ri_rename g e)) (ri_rho (ri_rename g e)) b) =
    (\<Sum>a\<in>{a\<in>ri_input_names e. g a = b}. card (ext_fibre (ri_resources Occurrence e) (ri_rho e) a))"
proof -
  let ?R = "ri_resources Occurrence e"
  let ?C = "{a\<in>ri_rho e ` ?R. g a = b}"
  have fin: "finite ?C" using ri_resources_finite[of Occurrence e] by simp
  have fs: "finite (ext_fibre ?R (ri_rho e) a)" for a by (rule ext_fibre_finite[OF ri_resources_finite])
  have dj: "ext_fibre ?R (ri_rho e) a \<inter> ext_fibre ?R (ri_rho e) c = {}" if "a \<noteq> c" for a c
    using that unfolding ext_fibre_def by auto
  have eq: "card (\<Union>a\<in>?C. ext_fibre ?R (ri_rho e) a) =
    (\<Sum>a\<in>?C. card (ext_fibre ?R (ri_rho e) a))"
  proof (rule r11_card_disjoint_union)
    show "finite ?C" by (fact fin)
    fix a assume "a \<in> ?C"
    show "finite (ext_fibre ?R (ri_rho e) a)" by (rule fs)
  next
    fix a c assume "a \<in> ?C" "c \<in> ?C" and ne: "a \<noteq> c"
    show "ext_fibre ?R (ri_rho e) a \<inter> ext_fibre ?R (ri_rho e) c = {}"
      by (rule dj, fact ne)
  qed
  have fibres: "ext_fibre (ri_resources Occurrence (ri_rename g e)) (ri_rho (ri_rename g e)) b =
    (\<Union>a\<in>?C. ext_fibre ?R (ri_rho e) a)"
    by (rule trans, rule r11_occ_moved_fibre, rule r11_fibre_union)
  have count_eq: "card (ext_fibre (ri_resources Occurrence (ri_rename g e)) (ri_rho (ri_rename g e)) b) =
    card (\<Union>a\<in>?C. ext_fibre ?R (ri_rho e) a)"
    by (rule arg_cong[where f=card], fact fibres)
  have total: "card (ext_fibre (ri_resources Occurrence (ri_rename g e)) (ri_rho (ri_rename g e)) b) =
    (\<Sum>a\<in>?C. card (ext_fibre ?R (ri_rho e) a))"
    by (rule trans, fact count_eq, fact eq)
  show ?thesis by (fact total[unfolded ri_rho_image])
qed


lemma ri_r11_moved_sharing_count:
  assumes "finite J"
  shows "card (r11_matchings (ri_resources Sharing (ri_rename g e)) J (ri_rho (ri_rename g e)) (g \<circ> s)) =
    (\<Prod>b\<in>g ` ri_input_names e. card (ext_fibre J (g \<circ> s) b))"
  by (simp only: ri_r11_sharing_ambient_count[OF assms] d6_names_image)

lemma ri_r11_moved_occurrence_count:
  assumes "finite J"
  shows "card (r11_matchings (ri_resources Occurrence (ri_rename g e)) J (ri_rho (ri_rename g e)) (g \<circ> s)) =
    (\<Prod>b\<in>g ` ri_input_names e. r11_falling (card (ext_fibre J (g \<circ> s) b))
      (\<Sum>a\<in>{a\<in>ri_input_names e. g a = b}. card (ext_fibre (ri_resources Occurrence e) (ri_rho e) a)))"
  by (simp only: ri_r11_ambient_matching_count[OF ri_resources_finite assms] ri_rho_image d6_names_image ri_r11_occ_moved_demand)

end
