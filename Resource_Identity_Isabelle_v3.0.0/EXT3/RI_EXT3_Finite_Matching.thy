theory RI_EXT3_Finite_Matching
  imports "RI_EXT1_Dimension.RI_EXT1_Dimension"
begin

section \<open>Finite indexed matching\<close>

definition ext_match where
  "ext_match R J rho s t \<longleftrightarrow>
    inj_on t R \<and> t ` R \<subseteq> J \<and> (\<forall>r\<in>R. s (t r) = rho r)"
definition ext_enabled where
  "ext_enabled R J rho s \<longleftrightarrow> (\<exists>t. ext_match R J rho s t)"
definition ext_fibre where
  "ext_fibre R f a = {r\<in>R. f r = a}"

lemma ext_fibre_finite [simp]: "finite R \<Longrightarrow> finite (ext_fibre R f a)"
  unfolding ext_fibre_def by simp

lemma ext_match_fibre_card:
  assumes fJ: "finite J" and h: "ext_match R J rho s t"
  shows "card (ext_fibre R rho a) \<le> card (ext_fibre J s a)"
proof -
  have inj: "inj_on t (ext_fibre R rho a)"
    using h unfolding ext_match_def ext_fibre_def inj_on_def by blast
  have sub: "t ` ext_fibre R rho a \<subseteq> ext_fibre J s a"
    using h unfolding ext_match_def ext_fibre_def by blast
  have "card (t ` ext_fibre R rho a) \<le> card (ext_fibre J s a)"
    by (rule card_mono[OF ext_fibre_finite[OF fJ] sub])
  then show ?thesis using card_image[OF inj] by simp
qed

lemma ext_fibre_insert:
  assumes "r \<notin> R"
  shows "ext_fibre (insert r R) f a =
    (if f r = a then insert r (ext_fibre R f a) else ext_fibre R f a)"
  unfolding ext_fibre_def by auto

lemma ext_match_from_card:
  assumes fR: "finite R" and fJ: "finite J"
    and bound: "\<forall>a. card (ext_fibre R rho a) \<le> card (ext_fibre J s a)"
  shows "ext_enabled R J rho s"
  using fR fJ bound
proof (induction R arbitrary: J rule: finite_induct)
  case empty
  show ?case unfolding ext_enabled_def ext_match_def by simp
next
  case (insert r R)
  have fb: "finite (ext_fibre J s (rho r))" by (rule ext_fibre_finite[OF insert.prems(1)])
  have fr: "finite (ext_fibre R rho (rho r))" by (rule ext_fibre_finite[OF insert.hyps(1)])
  have nr: "r \<notin> ext_fibre R rho (rho r)" using insert.hyps(2) unfolding ext_fibre_def by blast
  have h: "Suc (card (ext_fibre R rho (rho r))) \<le> card (ext_fibre J s (rho r))"
    using insert.prems(2)[rule_format, of "rho r"] fr nr
    by (simp add: ext_fibre_insert[OF insert.hyps(2)])
  obtain j where j: "j \<in> ext_fibre J s (rho r)" using h by (cases "ext_fibre J s (rho r) = {}") auto
  have jJ: "j \<in> J" and sj: "s j = rho r" using j unfolding ext_fibre_def by auto
  have fJ': "finite (J - {j})" using insert.prems(1) by simp
  have newbound: "\<forall>a. card (ext_fibre R rho a) \<le> card (ext_fibre (J - {j}) s a)"
  proof
    fix a
    show "card (ext_fibre R rho a) \<le> card (ext_fibre (J - {j}) s a)"
    proof (cases "a = rho r")
      case True
      have eq: "ext_fibre J s a = insert j (ext_fibre (J - {j}) s a)"
        using jJ sj True unfolding ext_fibre_def by auto
      have n: "j \<notin> ext_fibre (J - {j}) s a" unfolding ext_fibre_def by simp
      have c: "card (ext_fibre J s a) = Suc (card (ext_fibre (J - {j}) s a))"
        using ext_fibre_finite[OF fJ', of s a] n by (simp add: eq)
      show ?thesis using h c True by simp
    next
      case False
      have eq1: "ext_fibre (insert r R) rho a = ext_fibre R rho a"
        using False by (simp add: ext_fibre_insert[OF insert.hyps(2)])
      have eq2: "ext_fibre (J - {j}) s a = ext_fibre J s a"
        using sj False unfolding ext_fibre_def by auto
      show ?thesis using insert.prems(2)[rule_format, of a] by (simp only: eq1 eq2)
    qed
  qed
  obtain t where t: "ext_match R (J - {j}) rho s t"
    using insert.IH[OF fJ' newbound] unfolding ext_enabled_def by blast
  have "ext_match (insert r R) J rho s (t(r := j))"
    using t insert.hyps(2) jJ sj unfolding ext_match_def inj_on_def by auto
  then show ?case unfolding ext_enabled_def by blast
qed

theorem ext_enabled_iff_fibre_card:
  assumes "finite R" "finite J"
  shows "ext_enabled R J rho s \<longleftrightarrow>
    (\<forall>a. card (ext_fibre R rho a) \<le> card (ext_fibre J s a))"
proof
  assume en: "ext_enabled R J rho s"
  obtain t where t: "ext_match R J rho s t"
    using en unfolding ext_enabled_def by blast
  show "\<forall>a. card (ext_fibre R rho a) \<le> card (ext_fibre J s a)"
  proof (intro allI)
    fix a
    show "card (ext_fibre R rho a) \<le> card (ext_fibre J s a)"
      by (rule ext_match_fibre_card[where t=t], fact assms(2), fact t)
  qed
next
  assume bound: "\<forall>a. card (ext_fibre R rho a) \<le> card (ext_fibre J s a)"
  show "ext_enabled R J rho s"
    by (rule ext_match_from_card, fact assms(1), fact assms(2), fact bound)
qed

section \<open>Sections on finite carriers\<close>

text \<open>Canonical totalization outside S is essential: unrestricted HOL
functions agreeing only on S do not form a finite set of representatives.\<close>
definition ext_sections where
  "ext_sections R S m = {j. (\<forall>c\<in>S. j c \<in> R \<and> m (j c) = c) \<and>
      (\<forall>c. c \<notin> S \<longrightarrow> j c = undefined)}"

lemma ext_section_at:
  "j \<in> ext_sections R S m \<Longrightarrow> c \<in> S \<Longrightarrow> j c \<in> R \<and> m (j c) = c"
  unfolding ext_sections_def by blast
lemma ext_section_inj:
  assumes j: "j \<in> ext_sections R S m"
  shows "inj_on j S"
proof (rule inj_onI)
  fix c d
  assume c: "c \<in> S" and d: "d \<in> S" and eq: "j c = j d"
  have mc: "m (j c) = c" using ext_section_at[OF j c] by (rule conjunct2)
  have md: "m (j d) = d" using ext_section_at[OF j d] by (rule conjunct2)
  have "c = m (j c)" by (rule sym, fact mc)
  also have "... = m (j d)" by (simp only: eq)
  also have "... = d" by (fact md)
  finally show "c = d" .
qed
lemma ext_section_image:
  "j \<in> ext_sections R S m \<Longrightarrow> j ` S \<subseteq> R"
  unfolding ext_sections_def by blast
lemma ext_section_normalize:
  assumes "\<And>c. c \<in> S \<Longrightarrow> j c \<in> R \<and> m (j c) = c"
  shows "(\<lambda>c. if c \<in> S then j c else undefined) \<in> ext_sections R S m"
  using assms unfolding ext_sections_def by auto
lemma ext_section_exists:
  assumes onto: "m ` R = S"
  shows "ext_sections R S m \<noteq> {}"
proof -
  let ?j = "inv_into R m"
  have at: "?j c \<in> R \<and> m (?j c) = c" if "c \<in> S" for c
  proof -
    have mem: "c \<in> m ` R" using that onto by simp
    show ?thesis using inv_into_into[OF mem] f_inv_into_f[OF mem] by blast
  qed
  have "(\<lambda>c. if c \<in> S then ?j c else undefined) \<in> ext_sections R S m"
    by (rule ext_section_normalize[OF at])
  then show ?thesis by blast
qed

lemma ext_finite_functions:
  fixes S :: "'s set" and R :: "'r set"
  assumes "finite S" "finite R"
  shows "finite {j. (\<forall>c\<in>S. j c \<in> R) \<and> (\<forall>c. c \<notin> S \<longrightarrow> j c = undefined)}"
  using assms(1)
proof (induction S rule: finite_induct)
  case empty
  have sub: "{j::'s \<Rightarrow> 'r. (\<forall>c\<in>{}. j c \<in> R) \<and> (\<forall>c. c \<notin> {} \<longrightarrow> j c = undefined)} \<subseteq> {\<lambda>_. undefined}"
    by (auto simp: fun_eq_iff)
  show ?case by (rule finite_subset[OF sub]) simp
next
  case (insert c S)
  let ?F = "{j. (\<forall>b\<in>S. j b \<in> R) \<and> (\<forall>b. b \<notin> S \<longrightarrow> j b = undefined)}"
  let ?G = "{j. (\<forall>b\<in>insert c S. j b \<in> R) \<and> (\<forall>b. b \<notin> insert c S \<longrightarrow> j b = undefined)}"
  have sub: "?G \<subseteq> (\<lambda>(j,r). j(c := r)) ` (?F \<times> R)"
  proof
    fix j assume j: "j \<in> ?G"
    have p: "(j(c := undefined), j c) \<in> ?F \<times> R" using j insert.hyps(2) by auto
    have eq: "(j(c := undefined))(c := j c) = j" by (rule ext) auto
    have mem: "(\<lambda>(h,r). h(c := r)) (j(c := undefined), j c)
        \<in> (\<lambda>(h,r). h(c := r)) ` (?F \<times> R)"
      by (rule imageI, fact p)
    show "j \<in> (\<lambda>(j,r). j(c := r)) ` (?F \<times> R)"
      using mem by (simp only: split_conv eq)
  qed
  show ?case by (rule finite_subset[OF sub]) (simp add: insert.IH assms(2))
qed

lemma ext_sections_finite:
  assumes "finite R" "finite S"
  shows "finite (ext_sections R S m)"
  unfolding ext_sections_def
  by (rule finite_subset[OF _ ext_finite_functions[OF assms(2,1)]]) blast

lemma ext_section_contains_iff:
  assumes onto: "m ` R = S" and E: "E \<subseteq> R"
  shows "(\<exists>j\<in>ext_sections R S m. E \<subseteq> j ` S) \<longleftrightarrow> inj_on m E"
proof
  assume "\<exists>j\<in>ext_sections R S m. E \<subseteq> j ` S"
  then obtain j where j: "j \<in> ext_sections R S m" and sub: "E \<subseteq> j ` S" by blast
  show "inj_on m E"
  proof (rule inj_onI)
    fix x y
    assume x: "x \<in> E" and y: "y \<in> E" and eq: "m x = m y"
    have xi: "x \<in> j ` S" by (rule subsetD, fact sub, fact x)
    have yi: "y \<in> j ` S" by (rule subsetD, fact sub, fact y)
    from xi obtain c where xc: "x = j c" and c: "c \<in> S" by (elim imageE)
    from yi obtain d where yd: "y = j d" and d: "d \<in> S" by (elim imageE)
    have mc: "m (j c) = c" using ext_section_at[OF j c] by (rule conjunct2)
    have md: "m (j d) = d" using ext_section_at[OF j d] by (rule conjunct2)
    have cd: "c = d" using eq unfolding xc yd mc md .
    show "x = y" unfolding xc yd cd by (rule refl)
  qed
next
  assume inj: "inj_on m E"
  let ?j = "\<lambda>c. if c \<in> m ` E then inv_into E m c else inv_into R m c"
  have at: "?j c \<in> R \<and> m (?j c) = c" if c: "c \<in> S" for c
  proof (cases "c \<in> m ` E")
    case True
    have "inv_into E m c \<in> E" by (rule inv_into_into[OF True])
    moreover have "m (inv_into E m c) = c" by (rule f_inv_into_f[OF True])
    ultimately show ?thesis using E True by auto
  next
    case False
    have mem: "c \<in> m ` R" using c onto by simp
    show ?thesis using inv_into_into[OF mem] f_inv_into_f[OF mem] False by simp
  qed
  let ?h = "\<lambda>c. if c \<in> S then ?j c else undefined"
  have h: "?h \<in> ext_sections R S m" by (rule ext_section_normalize[OF at])
  have sub: "E \<subseteq> ?h ` S"
  proof
    fix r assume r: "r \<in> E"
    have ms: "m r \<in> S" using r E onto by blast
    have me: "m r \<in> m ` E" using r by blast
    have eq: "?h (m r) = r" using ms me inv_into_f_f[OF inj r] by simp
    have mem: "?h (m r) \<in> ?h ` S" by (rule imageI, fact ms)
    show "r \<in> ?h ` S" using mem by (simp only: eq)
  qed
  show "\<exists>j\<in>ext_sections R S m. E \<subseteq> j ` S" using h sub by blast
qed

section \<open>Transport of a selected acquisition\<close>

lemma ext_thin_match:
  assumes old: "ext_match R J rho s t" and j: "j \<in> ext_sections R S m"
    and compat: "\<And>r. r \<in> R \<Longrightarrow> s' (t r) = rho' (m r)"
  shows "ext_match S (t ` R) rho' s' (t \<circ> j)"
proof -
  have ti: "inj_on t R" using old unfolding ext_match_def by (rule conjunct1)
  have at: "j c \<in> R" if c: "c \<in> S" for c
    using ext_section_at[OF j c] by (rule conjunct1)
  have mc: "m (j c) = c" if c: "c \<in> S" for c
    using ext_section_at[OF j c] by (rule conjunct2)
  have ji: "inj_on j S" by (rule ext_section_inj, fact j)
  show ?thesis unfolding ext_match_def
  proof (intro conjI)
    show "inj_on (t \<circ> j) S"
    proof (rule inj_onI)
      fix c d
      assume c: "c \<in> S" and d: "d \<in> S"
        and eq: "(t \<circ> j) c = (t \<circ> j) d"
      have teq: "t (j c) = t (j d)" using eq by (simp only: comp_apply)
      have jeq: "j c = j d"
        by (rule inj_onD[OF ti teq at[OF c] at[OF d]])
      show "c = d" by (rule inj_onD[OF ji jeq c d])
    qed
    show "(t \<circ> j) ` S \<subseteq> t ` R"
    proof (rule subsetI)
      fix b assume b: "b \<in> (t \<circ> j) ` S"
      from b obtain c where bc: "b = (t \<circ> j) c" and c: "c \<in> S" by (elim imageE)
      have "t (j c) \<in> t ` R" by (rule imageI, rule at[OF c])
      then show "b \<in> t ` R" by (simp only: bc comp_apply)
    qed
    show "\<forall>c\<in>S. s' ((t \<circ> j) c) = rho' c"
    proof (rule ballI)
      fix c assume c: "c \<in> S"
      have eq: "s' (t (j c)) = rho' (m (j c))" by (rule compat, rule at[OF c])
      show "s' ((t \<circ> j) c) = rho' c" using eq by (simp only: comp_apply mc[OF c])
    qed
  qed
qed

lemma ext_thin_characterization:
  assumes old: "ext_match R J rho s t" and compat: "\<And>r. r \<in> R \<Longrightarrow> s' (t r) = rho' (m r)"
    and inj: "inj_on rho' S" and onto: "m ` R = S"
  shows "ext_match S (t ` R) rho' s' v \<longleftrightarrow>
    (\<exists>j\<in>ext_sections R S m. \<forall>c\<in>S. v c = t (j c))"
proof
  assume new: "ext_match S (t ` R) rho' s' v"
  let ?j = "inv_into R t \<circ> v"
  have at: "?j c \<in> R \<and> m (?j c) = c \<and> t (?j c) = v c" if c: "c \<in> S" for c
  proof -
    have mem: "v c \<in> t ` R" and sv: "s' (v c) = rho' c"
      using new c unfolding ext_match_def by auto
    have jr: "?j c \<in> R" using inv_into_into[OF mem] by simp
    have tj: "t (?j c) = v c" using f_inv_into_f[OF mem] by simp
    have eq: "rho' (m (?j c)) = rho' c" using compat[OF jr] tj sv by simp
    have mc: "m (?j c) \<in> S" using onto jr by blast
    have "m (?j c) = c" using inj mc c eq unfolding inj_on_def by blast
    then show ?thesis using jr tj by blast
  qed
  let ?h = "\<lambda>c. if c \<in> S then ?j c else undefined"
  have h: "?h \<in> ext_sections R S m" by (rule ext_section_normalize) (use at in blast)
  show "\<exists>j\<in>ext_sections R S m. \<forall>c\<in>S. v c = t (j c)"
  proof (rule bexI[where x="?h"])
    show "\<forall>c\<in>S. v c = t (?h c)"
    proof (rule ballI)
      fix c assume c: "c \<in> S"
      have rest: "m (?j c) = c \<and> t (?j c) = v c" using at[OF c] by (rule conjunct2)
      have eq: "t (?j c) = v c" using rest by (rule conjunct2)
      show "v c = t (?h c)" using c eq by simp
    qed
    show "?h \<in> ext_sections R S m" by (fact h)
  qed
next
  assume "\<exists>j\<in>ext_sections R S m. \<forall>c\<in>S. v c = t (j c)"
  then obtain j where j: "j \<in> ext_sections R S m" and eq: "\<forall>c\<in>S. v c = t (j c)" by blast
  have h: "ext_match S (t ` R) rho' s' (t \<circ> j)"
  proof (rule ext_thin_match[where J=J and rho=rho and s=s and m=m])
    show "ext_match R J rho s t" by (fact old)
    show "j \<in> ext_sections R S m" by (fact j)
    fix r assume r: "r \<in> R"
    show "s' (t r) = rho' (m r)" by (rule compat, fact r)
  qed
  have hi: "inj_on (t \<circ> j) S" and him: "(t \<circ> j) ` S \<subseteq> t ` R"
    and ha: "\<forall>c\<in>S. s' ((t \<circ> j) c) = rho' c"
    using h unfolding ext_match_def by auto
  have at: "v c = (t \<circ> j) c" if c: "c \<in> S" for c
    using eq c by simp
  show "ext_match S (t ` R) rho' s' v" unfolding ext_match_def
  proof (intro conjI)
    show "inj_on v S"
    proof (rule inj_onI)
      fix c d
      assume c: "c \<in> S" and d: "d \<in> S" and vd: "v c = v d"
      have same: "(t \<circ> j) c = (t \<circ> j) d" using vd unfolding at[OF c] at[OF d] .
      show "c = d" by (rule inj_onD[OF hi same c d])
    qed
    show "v ` S \<subseteq> t ` R"
    proof (rule subsetI)
      fix b assume b: "b \<in> v ` S"
      from b obtain c where bc: "b = v c" and c: "c \<in> S" by (elim imageE)
      have mem: "(t \<circ> j) c \<in> (t \<circ> j) ` S" by (rule imageI, fact c)
      have "(t \<circ> j) c \<in> t ` R" by (rule subsetD[OF him mem])
      then show "b \<in> t ` R" by (simp only: bc at[OF c])
    qed
    show "\<forall>c\<in>S. s' (v c) = rho' c"
    proof (rule ballI)
      fix c assume c: "c \<in> S"
      have "s' ((t \<circ> j) c) = rho' c" by (rule bspec[OF ha c])
      then show "s' (v c) = rho' c" by (simp only: at[OF c])
    qed
  qed
qed

lemma ext_thin_residual:
  assumes old: "ext_match R J rho s t" and j: "j \<in> ext_sections R S m"
  shows "J - (t \<circ> j) ` S = (J - t ` R) \<union> t ` (R - j ` S)"
    and "(J - t ` R) \<inter> t ` (R - j ` S) = {}"
  using old ext_section_image[OF j] unfolding ext_match_def inj_on_def by (auto simp: image_comp)

lemma ext_thin_exact_iff:
  assumes old: "ext_match R J rho s t" and j: "j \<in> ext_sections R S m"
    and onto: "m ` R = S"
  shows "((t \<circ> j) ` S = t ` R) \<longleftrightarrow> inj_on m R"
proof -
  have sub: "j ` S \<subseteq> R" by (rule ext_section_image[OF j])
  have injt: "inj_on t R" using old unfolding ext_match_def by blast
  have eq: "t ` (j ` S) = t ` R \<longleftrightarrow> j ` S = R"
    using injt sub unfolding inj_on_def by blast
  have "j ` S = R \<longleftrightarrow> inj_on m R"
  proof
    assume jr: "j ` S = R"
    have witness: "\<exists>h\<in>ext_sections R S m. R \<subseteq> h ` S"
    proof (rule bexI[where x=j])
      show "R \<subseteq> j ` S" by (simp only: jr)
      show "j \<in> ext_sections R S m" by (fact j)
    qed
    have iff: "(\<exists>h\<in>ext_sections R S m. R \<subseteq> h ` S) \<longleftrightarrow> inj_on m R"
      by (rule ext_section_contains_iff, fact onto, rule subset_refl)
    show "inj_on m R" by (rule iffD1[OF iff witness])
  next
    assume im: "inj_on m R"
    show "j ` S = R"
    proof (rule equalityI)
      show "j ` S \<subseteq> R" by (fact sub)
      show "R \<subseteq> j ` S"
      proof (rule subsetI)
        fix r assume r: "r \<in> R"
        have mem: "m r \<in> m ` R" by (rule imageI, fact r)
        have ms: "m r \<in> S" using mem by (simp only: onto)
        have at: "j (m r) \<in> R \<and> m (j (m r)) = m r"
          by (rule ext_section_at, fact j, fact ms)
        have jr: "j (m r) \<in> R" by (rule conjunct1[OF at])
        have mr: "m (j (m r)) = m r" by (rule conjunct2[OF at])
        have eqr: "j (m r) = r" by (rule inj_onD[OF im mr jr r])
        have "j (m r) \<in> j ` S" by (rule imageI, fact ms)
        then show "r \<in> j ` S" by (simp only: eqr)
      qed
    qed
  qed
  then show ?thesis using eq by (simp add: image_comp)
qed


lemma ext_thin_omitted_card:
  assumes fr: "finite R" and fs: "finite S" and old: "ext_match R J rho s t" and j: "j \<in> ext_sections R S m"
  shows "card (t ` (R - j ` S)) = card R - card S"
proof -
  have sub: "j ` S \<subseteq> R" by (rule ext_section_image[OF j])
  have inj: "inj_on t (R - j ` S)" using old unfolding ext_match_def inj_on_def by blast
  have cj: "card (j ` S) = card S" by (rule card_image[OF ext_section_inj[OF j]])
  have fj: "finite (j ` S)" using fs by (rule finite_imageI)
  have fd: "finite (R - j ` S)" using fr by simp
  have dis: "(R - j ` S) \<inter> j ` S = {}"
  proof (rule equalityI)
    show "(R - j ` S) \<inter> j ` S \<subseteq> {}"
    proof (rule subsetI)
      fix x assume x: "x \<in> (R - j ` S) \<inter> j ` S"
      have left: "x \<in> R - j ` S" by (rule IntD1, fact x)
      have right: "x \<in> j ` S" by (rule IntD2, fact x)
      have parts: "x \<in> R \<and> x \<notin> j ` S"
        by (fact left[unfolded Diff_iff])
      have not_right: "x \<notin> j ` S" by (fact conjunct2[OF parts])
      show "x \<in> {}" by (rule notE[OF not_right right])
    qed
    show "{} \<subseteq> (R - j ` S) \<inter> j ` S" by (rule empty_subsetI)
  qed
  have un: "(R - j ` S) \<union> j ` S = R" using sub by blast
  have sum: "card ((R - j ` S) \<union> j ` S) = card (R - j ` S) + card (j ` S)"
    by (rule card_Un_disjoint, fact fd, fact fj, fact dis)
  have total: "card R = card (R - j ` S) + card (j ` S)"
    using sum by (simp only: un)
  have diff: "card R - card (j ` S) = card (R - j ` S)"
    by (subst total) simp
  have "card (t ` (R - j ` S)) = card (R - j ` S)"
    by (rule card_image[OF inj])
  also have "... = card R - card (j ` S)" by (rule sym, fact diff)
  also have "... = card R - card S" by (simp only: cj)
  finally show ?thesis .
qed

text \<open>Composition up to equality on the final carrier (rather than
on irrelevant off-carrier totalizations).\<close>
lemma ext_section_compose:
  assumes j: "j \<in> ext_sections R S m" and k: "k \<in> ext_sections S U n"
  shows "(\<lambda>c. if c \<in> U then j (k c) else undefined) \<in> ext_sections R U (n \<circ> m)"
proof (rule ext_section_normalize)
  fix c assume c: "c \<in> U"
  have kc: "k c \<in> S" and nk: "n (k c) = c" using ext_section_at[OF k c] by auto
  show "j (k c) \<in> R \<and> (n \<circ> m) (j (k c)) = c" using ext_section_at[OF j kc] nk by simp
qed

lemma ext_section_factor:
  assumes m: "m ` R = S" and n: "n ` S = U" and l: "l \<in> ext_sections R U (n \<circ> m)"
  shows "\<exists>j\<in>ext_sections R S m. \<exists>k\<in>ext_sections S U n. \<forall>c\<in>U. l c = j (k c)"
proof -
  let ?E = "l ` U"
  have E: "?E \<subseteq> R" by (rule ext_section_image[OF l])
  have inj: "inj_on m ?E"
  proof (rule inj_onI)
    fix a b assume a: "a \<in> ?E" and b: "b \<in> ?E" and eq: "m a = m b"
    from a obtain x where ax: "a = l x" and x: "x \<in> U" by (elim imageE)
    from b obtain y where by_: "b = l y" and y: "y \<in> U" by (elim imageE)
    have lx: "l x \<in> R \<and> (n \<circ> m) (l x) = x"
      by (rule ext_section_at, fact l, fact x)
    have ly: "l y \<in> R \<and> (n \<circ> m) (l y) = y"
      by (rule ext_section_at, fact l, fact y)
    have nx: "n (m (l x)) = x" using conjunct2[OF lx] by (simp only: comp_apply)
    have ny: "n (m (l y)) = y" using conjunct2[OF ly] by (simp only: comp_apply)
    have meq: "m (l x) = m (l y)" using eq by (simp only: ax by_)
    have "x = n (m (l x))" by (rule sym, fact nx)
    also have "... = n (m (l y))" by (simp only: meq)
    also have "... = y" by (fact ny)
    finally have xy: "x = y" .
    show "a = b" by (simp only: ax by_ xy)
  qed
  have iff: "(\<exists>j\<in>ext_sections R S m. ?E \<subseteq> j ` S) \<longleftrightarrow> inj_on m ?E"
    by (rule ext_section_contains_iff, fact m, fact E)
  have ex: "\<exists>j\<in>ext_sections R S m. ?E \<subseteq> j ` S"
    by (rule iffD2[OF iff inj])
  from ex obtain j where j: "j \<in> ext_sections R S m" and sub: "?E \<subseteq> j ` S"
    by (elim bexE)
  let ?k = "\<lambda>c. if c \<in> U then m (l c) else undefined"
  have k: "?k \<in> ext_sections S U n"
  proof (rule ext_section_normalize)
    fix c assume c: "c \<in> U"
    have lc: "l c \<in> R \<and> (n \<circ> m) (l c) = c"
      by (rule ext_section_at, fact l, fact c)
    have mem: "m (l c) \<in> m ` R" by (rule imageI, rule conjunct1[OF lc])
    have ms: "m (l c) \<in> S" using mem by (simp only: m)
    have nc: "n (m (l c)) = c" using conjunct2[OF lc] by (simp only: comp_apply)
    show "m (l c) \<in> S \<and> n (m (l c)) = c"
      by (rule conjI, fact ms, fact nc)
  qed
  have eq: "l c = j (?k c)" if c: "c \<in> U" for c
  proof -
    have mem: "l c \<in> ?E" by (rule imageI, fact c)
    have mem': "l c \<in> j ` S" by (rule subsetD[OF sub mem])
    from mem' obtain b where lb: "l c = j b" and b: "b \<in> S" by (elim imageE)
    have at: "j b \<in> R \<and> m (j b) = b" by (rule ext_section_at, fact j, fact b)
    have ml: "m (l c) = b" using conjunct2[OF at] by (simp only: lb)
    have kb: "?k c = b" by (simp only: c if_True ml)
    show ?thesis unfolding kb by (fact lb)
  qed
  show ?thesis
  proof (rule bexI[where x=j])
    show "\<exists>k\<in>ext_sections S U n. \<forall>c\<in>U. l c = j (k c)"
    proof (rule bexI[where x="?k"])
      show "\<forall>c\<in>U. l c = j (?k c)" by (rule ballI, rule eq)
      show "?k \<in> ext_sections S U n" by (fact k)
    qed
    show "j \<in> ext_sections R S m" by (fact j)
  qed
qed


lemma ext_sections_insert_bij:
  assumes fresh: "c \<notin> S"
  shows "bij_betw (\<lambda>(j,r). j(c := r)) (ext_sections R S m \<times> ext_fibre R m c) (ext_sections R (insert c S) m)"
proof (unfold bij_betw_def, intro conjI)
  show "inj_on (\<lambda>(j,r). j(c := r)) (ext_sections R S m \<times> ext_fibre R m c)"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> ext_sections R S m \<times> ext_fibre R m c" and y: "y \<in> ext_sections R S m \<times> ext_fibre R m c"
      and eq: "(\<lambda>(j,r). j(c := r)) x = (\<lambda>(j,r). j(c := r)) y"
    obtain j r where xr: "x = (j,r)" by (cases x) auto
    obtain k q where yq: "y = (k,q)" by (cases y) auto
    have eq': "j(c := r) = k(c := q)" using eq xr yq by simp
    have rq: "r = q" using fun_cong[OF eq', of c] by simp
    have jk: "j = k"
    proof (rule ext)
      fix b
      show "j b = k b"
      proof (cases "b = c")
        case True
        then show ?thesis using x y xr yq fresh unfolding ext_sections_def by auto
      next
        case False
        then show ?thesis using fun_cong[OF eq', of b] by simp
      qed
    qed
    show "x = y" using xr yq rq jk by simp
  qed
  show "(\<lambda>(j,r). j(c := r)) ` (ext_sections R S m \<times> ext_fibre R m c) = ext_sections R (insert c S) m"
  proof (rule equalityI)
    show "(\<lambda>(j,r). j(c := r)) ` (ext_sections R S m \<times> ext_fibre R m c) \<subseteq> ext_sections R (insert c S) m"
      using fresh unfolding ext_sections_def ext_fibre_def by auto
    show "ext_sections R (insert c S) m \<subseteq> (\<lambda>(j,r). j(c := r)) ` (ext_sections R S m \<times> ext_fibre R m c)"
    proof
      fix h assume h: "h \<in> ext_sections R (insert c S) m"
      have pair: "(h(c := undefined), h c) \<in> ext_sections R S m \<times> ext_fibre R m c"
        using h fresh unfolding ext_sections_def ext_fibre_def by auto
      have eq: "(h(c := undefined))(c := h c) = h" by (rule ext) auto
      have mem: "(\<lambda>(j,r). j(c := r)) (h(c := undefined), h c)
          \<in> (\<lambda>(j,r). j(c := r)) ` (ext_sections R S m \<times> ext_fibre R m c)"
        by (rule imageI, fact pair)
      show "h \<in> (\<lambda>(j,r). j(c := r)) ` (ext_sections R S m \<times> ext_fibre R m c)"
        using mem by (simp only: split_conv eq)
    qed
  qed
qed

lemma ext_sections_card:
  fixes R :: "'r set" and S :: "'s set" and m :: "'r \<Rightarrow> 's"
  assumes fr: "finite R" and fs: "finite S"
  shows "card (ext_sections R S m) = (\<Prod>c\<in>S. card (ext_fibre R m c))"
  using fs
proof (induction S rule: finite_induct)
  case empty
  have eq: "ext_sections R ({}::'s set) m = {\<lambda>_::'s. undefined}"
    unfolding ext_sections_def by (auto simp: fun_eq_iff)
  show ?case by (simp add: eq)
next
  case (insert c S)
  have bij: "bij_betw (\<lambda>(j,r). j(c := r)) (ext_sections R S m \<times> ext_fibre R m c) (ext_sections R (insert c S) m)"
    by (rule ext_sections_insert_bij[OF insert.hyps(2)])
  have eq: "card (ext_sections R (insert c S) m) = card (ext_sections R S m \<times> ext_fibre R m c)"
    by (rule sym, rule bij_betw_same_card[OF bij])
  show ?case unfolding eq using insert.hyps insert.IH by (simp add: card_cartesian_product mult.commute)
qed

end
