theory RI_Finite_Resource_Maps
  imports RI_Weak_Equivariance
begin

text \<open>Finite carriers do not imply finiteness of the HOL type of total
  functions. Fix the otherwise irrelevant off-carrier coordinates before
  taking an image of a set of candidate resource bijections.\<close>

definition ri_finite_maps :: "'a set \<Rightarrow> 'b set \<Rightarrow> ('a \<Rightarrow> 'b) set" where
  "ri_finite_maps A B = {h. h ` A \<subseteq> B \<and> (\<forall>x. x \<notin> A \<longrightarrow> h x = undefined)}"

lemma ri_finite_maps_finite:
  fixes A :: "'a set" and B :: "'b set"
  assumes fa: "finite A" and fb: "finite B"
  shows "finite (ri_finite_maps A B)"
  using fa
proof (induction A rule: finite_induct)
  case empty
  have sub: "ri_finite_maps ({} :: 'a set) B \<subseteq> {\<lambda>_. undefined}"
  proof (rule subsetI)
    fix h assume h: "h \<in> ri_finite_maps ({} :: 'a set) B"
    have eq: "h = (\<lambda>_. undefined)"
    proof (rule ext)
      fix x
      show "h x = undefined" using h unfolding ri_finite_maps_def by simp
    qed
    show "h \<in> {\<lambda>_. undefined}" by (simp add: eq)
  qed
  show ?case by (rule finite_subset[OF sub]) simp
next
  case (insert a A)
  let ?F = "(\<lambda>(b,h). h(a := b)) ` (B \<times> ri_finite_maps A B)"
  have fin: "finite ?F" using fb insert.IH by simp
  have sub: "ri_finite_maps (insert a A) B \<subseteq> ?F"
  proof (rule subsetI)
    fix h assume h: "h \<in> ri_finite_maps (insert a A) B"
    have hb: "h a \<in> B" using h unfolding ri_finite_maps_def by auto
    have off: "h x = undefined" if "x \<notin> insert a A" for x
      using h that unfolding ri_finite_maps_def by auto
    have img: "h x \<in> B" if "x \<in> A" for x
      using h that unfolding ri_finite_maps_def by auto
    let ?g = "h(a := undefined)"
    have g: "?g \<in> ri_finite_maps A B"
      unfolding ri_finite_maps_def
    proof (rule CollectI, rule conjI)
      show "?g ` A \<subseteq> B" using insert.hyps(2) img by auto
      show "\<forall>x. x \<notin> A \<longrightarrow> ?g x = undefined"
      proof (intro allI impI)
        fix x assume x: "x \<notin> A"
        show "?g x = undefined"
        proof (cases "x = a")
          case True then show ?thesis by simp
        next
          case False
          have nx: "x \<notin> insert a A" using x False by simp
          show ?thesis using off[OF nx] False by simp
        qed
      qed
    qed
    have pair: "(h a, ?g) \<in> B \<times> ri_finite_maps A B"
      by (rule SigmaI, rule hb, rule g)
    have mem: "(\<lambda>(b,h). h(a := b)) (h a, ?g) \<in> ?F"
      by (rule imageI, rule pair)
    have restore: "(?g(a := h a)) = h"
      by (rule ext) (simp add: fun_upd_apply)
    show "h \<in> ?F" using mem by (simp only: case_prod_conv restore)
  qed
  show ?case by (rule finite_subset[OF sub fin])
qed

lemma ri_finite_maps_normalize:
  assumes img: "h ` A \<subseteq> B"
  shows "(\<lambda>x. if x \<in> A then h x else undefined) \<in> ri_finite_maps A B"
  unfolding ri_finite_maps_def using img by auto

lemma ri_bij_normalize:
  assumes b: "bij_betw h A B"
  shows "bij_betw (\<lambda>x. if x \<in> A then h x else undefined) A B"
proof -
  let ?g = "\<lambda>x. if x \<in> A then h x else undefined"
  have inj: "inj_on h A" using b unfolding bij_betw_def by (rule conjunct1)
  have img: "h ` A = B" using b unfolding bij_betw_def by (rule conjunct2)
  have inj': "inj_on ?g A"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> A" and y: "y \<in> A" and eq: "?g x = ?g y"
    have same: "h x = h y" using eq x y by simp
    show "x = y" by (rule inj_onD[OF inj same x y])
  qed
  have eq: "?g ` A = h ` A"
    by (rule image_cong[OF refl]) simp
  have img': "?g ` A = B" by (rule trans[OF eq img])
  show ?thesis unfolding bij_betw_def by (rule conjI[OF inj' img'])
qed

lemma ri_injection_card_bound:
  assumes fb: "finite B" and inj: "inj_on h A" and img: "h ` A \<subseteq> B"
  shows "card A \<le> card B"
proof -
  have eq: "card (h ` A) = card A" by (rule card_image[OF inj])
  have le: "card (h ` A) \<le> card B" by (rule card_mono[OF fb img])
  show ?thesis using le by (simp only: eq)
qed

lemma ri_equal_card_injection_bij:
  assumes fb: "finite B" and inj: "inj_on h A" and img: "h ` A \<subseteq> B"
    and card: "card A = card B"
  shows "bij_betw h A B"
proof -
  have eq: "card (h ` A) = card A" by (rule card_image[OF inj])
  have same: "card (h ` A) = card B" by (rule trans[OF eq card])
  have onto: "h ` A = B" by (rule card_subset_eq[OF fb img same])
  show ?thesis unfolding bij_betw_def by (rule conjI[OF inj onto])
qed

end
