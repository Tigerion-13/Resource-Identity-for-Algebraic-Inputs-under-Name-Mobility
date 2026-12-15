theory RI_R15_F1_Arrows
  imports "RI_R11_Resource_Identity.RI_R11_Reflection"
begin

text \<open>Arrow representatives are normalized off their source carrier.
  The underlying morphisms, polynomial equality, and generatedness are
  the definitions of R11. No restriction on the ambient carrier type
  is imposed here. These are the concrete arrow laws, not yet a
  formalization of the functor-category localization theorem.\<close>

definition r15_norm :: "'a set \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "r15_norm R f x = (if x \<in> R then f x else undefined)"

lemma r15_norm_on [simp]:
  "x \<in> R \<Longrightarrow> r15_norm R f x = f x"
  by (simp add: r15_norm_def)

lemma r15_norm_off [simp]:
  "x \<notin> R \<Longrightarrow> r15_norm R f x = undefined"
  by (simp add: r15_norm_def)

lemma r15_norm_eq_iff:
  "r15_norm R f = r15_norm R g \<longleftrightarrow> (\<forall>x\<in>R. f x = g x)"
proof
  assume eq: "r15_norm R f = r15_norm R g"
  show "\<forall>x\<in>R. f x = g x"
  proof (intro ballI)
    fix x assume x: "x \<in> R"
    have "r15_norm R f x = r15_norm R g x" using eq by (rule fun_cong)
    then show "f x = g x" using x by simp
  qed
next
  assume eq: "\<forall>x\<in>R. f x = g x"
  show "r15_norm R f = r15_norm R g"
    by (rule ext) (use eq in \<open>auto simp: r15_norm_def\<close>)
qed

lemma r15_norm_idem [simp]:
  "r15_norm R (r15_norm R f) = r15_norm R f"
  by (rule ext) (simp add: r15_norm_def)

definition r15_hom where
  "r15_hom R rho p S sig q =
    {h. r11_morphism R rho p S sig q h \<and> r15_norm R h = h}"

definition r15_ident where
  "r15_ident R = r15_norm R id"

definition r15_comp where
  "r15_comp R g f = r15_norm R (g \<circ> f)"

lemma r15_generated_vars:
  "r11_generated G D R rho p \<Longrightarrow> ri_expr_vars p \<subseteq> R"
  by (simp add: r11_generated_def)

lemma r15_hom_norm:
  assumes pv: "ri_expr_vars p \<subseteq> R"
    and m: "r11_morphism R rho p S sig q h"
  shows "r15_norm R h \<in> r15_hom R rho p S sig q"
proof -
  have m': "r11_morphism R rho p S sig q (r15_norm R h)"
    by (rule r11_morphism_cong[OF pv m]) simp
  show ?thesis unfolding r15_hom_def using m' by simp
qed

lemma r15_hom_morphism:
  "h \<in> r15_hom R rho p S sig q \<Longrightarrow> r11_morphism R rho p S sig q h"
  by (simp add: r15_hom_def)

lemma r15_hom_fixed:
  "h \<in> r15_hom R rho p S sig q \<Longrightarrow> r15_norm R h = h"
  by (simp add: r15_hom_def)

lemma r15_morphism_image:
  "r11_morphism R rho p S sig q h \<Longrightarrow> h ` R \<subseteq> S"
  by (simp add: r11_morphism_def)

lemma r15_hom_into:
  assumes h: "h \<in> r15_hom R rho p S sig q" and x: "x \<in> R"
  shows "h x \<in> S"
proof -
  have "h ` R \<subseteq> S"
    by (rule r15_morphism_image[OF r15_hom_morphism[OF h]])
  moreover have "h x \<in> h ` R" by (rule imageI[OF x])
  ultimately show ?thesis by (rule subsetD)
qed

lemma r15_hom_identity:
  assumes pv: "ri_expr_vars p \<subseteq> R"
  shows "r15_ident R \<in> r15_hom R rho p R rho p"
  unfolding r15_ident_def by (rule r15_hom_norm[OF pv r11_morphism_id])

lemma r15_hom_comp:
  assumes pv: "ri_expr_vars p \<subseteq> R"
    and f: "f \<in> r15_hom R rho p S sig q"
    and g: "g \<in> r15_hom S sig q U tau v"
  shows "r15_comp R g f \<in> r15_hom R rho p U tau v"
proof -
  have f': "r11_morphism R rho p S sig q f" by (rule r15_hom_morphism[OF f])
  have g': "r11_morphism S sig q U tau v g" by (rule r15_hom_morphism[OF g])
  have gf: "r11_morphism R rho p U tau v (g \<circ> f)" by (rule r11_morphism_comp[OF f' g'])
  show ?thesis unfolding r15_comp_def by (rule r15_hom_norm[OF pv gf])
qed

lemma r15_comp_left_identity:
  assumes f: "f \<in> r15_hom R rho p S sig q"
  shows "r15_comp R (r15_ident S) f = f"
proof -
  have eq: "r15_norm R (r15_ident S \<circ> f) = r15_norm R f"
  proof (rule r15_norm_eq_iff[THEN iffD2], intro ballI)
    fix x assume x: "x \<in> R"
    have fx: "f x \<in> S" by (rule r15_hom_into[OF f x])
    show "(r15_ident S \<circ> f) x = f x" using fx by (simp add: r15_ident_def)
  qed
  show ?thesis unfolding r15_comp_def eq by (rule r15_hom_fixed[OF f])
qed

lemma r15_comp_right_identity:
  assumes f: "f \<in> r15_hom R rho p S sig q"
  shows "r15_comp R f (r15_ident R) = f"
proof -
  have eq: "r15_norm R (f \<circ> r15_ident R) = r15_norm R f"
    by (rule r15_norm_eq_iff[THEN iffD2]) (simp add: r15_ident_def)
  show ?thesis unfolding r15_comp_def eq by (rule r15_hom_fixed[OF f])
qed

lemma r15_comp_assoc:
  assumes f: "f \<in> r15_hom R rho p S sig q"
  shows "r15_comp R h (r15_comp R g f) = r15_comp R (r15_comp S h g) f"
  unfolding r15_comp_def
proof (rule r15_norm_eq_iff[THEN iffD2], intro ballI)
  fix x assume x: "x \<in> R"
  have fx: "f x \<in> S" by (rule r15_hom_into[OF f x])
  show "(h \<circ> r15_norm R (g \<circ> f)) x = (r15_norm S (h \<circ> g) \<circ> f) x"
    using x fx by simp
qed

lemma r15_generated_hom_identity:
  assumes "r11_generated G D R rho p"
  shows "r15_ident R \<in> r15_hom R rho p R rho p"
  by (rule r15_hom_identity[OF r15_generated_vars[OF assms]])

lemma r15_generated_hom_comp:
  assumes gen: "r11_generated G D R rho p"
    and f: "f \<in> r15_hom R rho p S sig q"
    and g: "g \<in> r15_hom S sig q U tau v"
  shows "r15_comp R g f \<in> r15_hom R rho p U tau v"
  by (rule r15_hom_comp[OF r15_generated_vars[OF gen] f g])

end
