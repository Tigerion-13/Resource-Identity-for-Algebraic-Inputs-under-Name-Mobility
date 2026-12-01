theory RI_Canonical_Resources
  imports RI_Input_Mobility
begin

text \<open>FV157 (A.12)--(A.15), restricted here to the carrier and
  incidence maps. Polynomial presentations and typed dimensions follow
  in RI2. A class is represented by its set of role paths.\<close>

definition ri_mu :: "ri_discipline \<Rightarrow> ri_input \<Rightarrow> ri_role \<Rightarrow> ri_role set" where
  "ri_mu k e p = role_class k (ri_roles e) (ri_incidence e) p"

definition ri_resources :: "ri_discipline \<Rightarrow> ri_input \<Rightarrow> ri_role set set" where
  "ri_resources k e = resources k (ri_roles e) (ri_incidence e)"

definition ri_rho :: "ri_input \<Rightarrow> ri_role set \<Rightarrow> ri_name" where
  "ri_rho e C = (THE a. \<exists>p\<in>C. ri_incidence e p = a)"

lemma ri_mu_image: "ri_mu k e ` ri_roles e = ri_resources k e"
  by (simp add: ri_mu_def ri_resources_def resources_def)

lemma ri_mu_member:
  "p \<in> ri_roles e \<Longrightarrow> p \<in> ri_mu k e p"
  unfolding ri_mu_def by (rule role_class_member)

lemma ri_mu_in_resources:
  "p \<in> ri_roles e \<Longrightarrow> ri_mu k e p \<in> ri_resources k e"
  using ri_mu_image[of k e] by (metis imageI)

lemma ri_mu_occ [simp]:
  "p \<in> ri_roles e \<Longrightarrow> ri_mu Occurrence e p = {p}"
  unfolding ri_mu_def by (rule occurrence_singleton)

lemma ri_mu_sharing_eq:
  "p \<in> ri_roles e \<Longrightarrow> q \<in> ri_roles e \<Longrightarrow>
   (ri_mu Sharing e p = ri_mu Sharing e q) \<longleftrightarrow> (ri_incidence e p = ri_incidence e q)"
  unfolding ri_mu_def by (rule sharing_class_eq_iff)

lemma ri_resources_finite: "finite (ri_resources k e)"
  unfolding ri_resources_def by (rule finite_resources, rule ri_roles_finite)

lemma ri_resources_nonempty: "ri_resources k e \<noteq> {}"
  using ri_mu_image[of k e] ri_roles_nonempty[of e] by auto

lemma ri_mu_incidence_constant:
  assumes "q \<in> ri_mu k e p"
  shows "ri_incidence e q = ri_incidence e p"
  using assms by (cases k) (auto simp: ri_mu_def role_class_def)

lemma ri_rho_mu:
  assumes "p \<in> ri_roles e"
  shows "ri_rho e (ri_mu k e p) = ri_incidence e p"
  unfolding ri_rho_def
proof (rule the_equality)
  show "\<exists>q\<in>ri_mu k e p. ri_incidence e q = ri_incidence e p"
    using ri_mu_member[OF assms, of k] by blast
next
  fix a assume "\<exists>q\<in>ri_mu k e p. ri_incidence e q = a"
  then obtain q where q: "q \<in> ri_mu k e p" and a: "ri_incidence e q = a" by blast
  show "a = ri_incidence e p" using a ri_mu_incidence_constant[OF q] by simp
qed

lemma ri_rho_image: "ri_rho e ` ri_resources k e = ri_input_names e"
proof -
  have eq: "ri_rho e ` (ri_mu k e ` ri_roles e) = ri_incidence e ` ri_roles e"
    unfolding image_image
    by (rule image_cong[OF refl], rule ri_rho_mu)
  show ?thesis using eq by (simp only: ri_mu_image ri_input_names_def)
qed

lemma ri_occ_bij: "bij_betw (ri_mu Occurrence e) (ri_roles e) (ri_resources Occurrence e)"
proof -
  have inj: "inj_on (ri_mu Occurrence e) (ri_roles e)"
  proof (rule inj_onI)
    fix p q
    assume p: "p \<in> ri_roles e" and q: "q \<in> ri_roles e"
       and eq: "ri_mu Occurrence e p = ri_mu Occurrence e q"
    have "{p} = {q}"
      using eq ri_mu_occ[OF p] ri_mu_occ[OF q] by simp
    then show "p = q" by simp
  qed
  have image: "ri_mu Occurrence e ` ri_roles e = ri_resources Occurrence e"
    by (rule ri_mu_image)
  show ?thesis unfolding bij_betw_def
    by (rule conjI[OF inj image])
qed

lemma ri_sharing_bij: "bij_betw (ri_rho e) (ri_resources Sharing e) (ri_input_names e)"
proof -
  have inj: "inj_on (ri_rho e) (ri_resources Sharing e)"
  proof (rule inj_onI)
    fix C D
    assume C: "C \<in> ri_resources Sharing e" and D: "D \<in> ri_resources Sharing e"
       and eq: "ri_rho e C = ri_rho e D"
    obtain p where p: "p \<in> ri_roles e" and Cp: "C = ri_mu Sharing e p"
      using C ri_mu_image[of Sharing e] by blast
    obtain q where q: "q \<in> ri_roles e" and Dq: "D = ri_mu Sharing e q"
      using D ri_mu_image[of Sharing e] by blast
    have "ri_incidence e p = ri_incidence e q"
      using eq Cp Dq ri_rho_mu[OF p, of Sharing] ri_rho_mu[OF q, of Sharing] by simp
    then show "C = D" using Cp Dq ri_mu_sharing_eq[OF p q] by simp
  qed
  show ?thesis using inj ri_rho_image[of e Sharing] unfolding bij_betw_def by simp
qed

lemma ri_mu_occ_mobility:
  "p \<in> ri_roles e \<Longrightarrow> ri_mu Occurrence (ri_rename g e) p = ri_mu Occurrence e p"
  by simp

lemma ri_mu_chart:
  assumes inj: "inj_on g (ri_input_names e)" and p: "p \<in> ri_roles e"
  shows "ri_mu k (ri_rename g e) p = ri_mu k e p"
proof (cases k)
  case Occurrence
  then show ?thesis using ri_mu_occ_mobility[OF p, of g] by simp
next
  case Sharing
  have refl: "(ri_incidence (ri_rename g e) q = ri_incidence (ri_rename g e) p) =
      (ri_incidence e q = ri_incidence e p)" if "q \<in> ri_roles e" for q
    by (rule ri_current_kernel_reflection[OF inj that p])
  show ?thesis unfolding Sharing ri_mu_def role_class_def
    by (auto simp: refl)
qed

lemma ri_resources_chart:
  assumes "inj_on g (ri_input_names e)"
  shows "ri_resources k (ri_rename g e) = ri_resources k e"
proof -
  have same: "ri_mu k (ri_rename g e) p = ri_mu k e p" if "p \<in> ri_roles e" for p
    by (rule ri_mu_chart[OF assms that])
  have "ri_mu k (ri_rename g e) ` ri_roles e = ri_mu k e ` ri_roles e"
    by (rule image_cong[OF refl], rule same)
  then show ?thesis using ri_mu_image[of k "ri_rename g e"] ri_mu_image[of k e] by simp
qed

lemma ri_mu_mobility_compatible:
  assumes p: "p \<in> ri_roles e" and q: "q \<in> ri_roles e"
      and eq: "ri_mu k e p = ri_mu k e q"
  shows "ri_mu k (ri_rename g e) p = ri_mu k (ri_rename g e) q"
proof (cases k)
  case Occurrence
  then show ?thesis using p q eq by simp
next
  case Sharing
  have old: "ri_incidence e p = ri_incidence e q"
    using eq Sharing ri_mu_sharing_eq[OF p q] by simp
  have new: "ri_incidence (ri_rename g e) p = ri_incidence (ri_rename g e) q"
    using old by (simp add: ri_incidence_mobility[OF p] ri_incidence_mobility[OF q])
  have p': "p \<in> ri_roles (ri_rename g e)" using p by simp
  have q': "q \<in> ri_roles (ri_rename g e)" using q by simp
  show ?thesis using Sharing new ri_mu_sharing_eq[OF p' q'] by simp
qed

text \<open>The induced mobility map is defined only semantically on old
  resources. Its HOL totalization outside that carrier is not used.\<close>
definition ri_move_rel :: "ri_discipline \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> ri_input \<Rightarrow> ri_role set \<Rightarrow> ri_role set \<Rightarrow> bool" where
  "ri_move_rel k g e C D \<longleftrightarrow>
   (\<exists>p\<in>ri_roles e. C = ri_mu k e p \<and> D = ri_mu k (ri_rename g e) p)"

definition ri_move :: "ri_discipline \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> ri_input \<Rightarrow> ri_role set \<Rightarrow> ri_role set" where
  "ri_move k g e C = (THE D. ri_move_rel k g e C D)"

lemma ri_move_mu:
  assumes p: "p \<in> ri_roles e"
  shows "ri_move k g e (ri_mu k e p) = ri_mu k (ri_rename g e) p"
  unfolding ri_move_def
proof (rule the_equality)
  show "ri_move_rel k g e (ri_mu k e p) (ri_mu k (ri_rename g e) p)"
    using p unfolding ri_move_rel_def by blast
next
  fix D assume "ri_move_rel k g e (ri_mu k e p) D"
  then obtain q where q: "q \<in> ri_roles e" and eq: "ri_mu k e p = ri_mu k e q"
    and D: "D = ri_mu k (ri_rename g e) q" unfolding ri_move_rel_def by blast
  show "D = ri_mu k (ri_rename g e) p"
    using D ri_mu_mobility_compatible[OF p q eq, where g=g] by simp
qed

lemma ri_move_onto:
  "ri_move k g e ` ri_resources k e = ri_resources k (ri_rename g e)"
proof -
  have eq: "ri_move k g e ` (ri_mu k e ` ri_roles e) = ri_mu k (ri_rename g e) ` ri_roles e"
    unfolding image_image
    by (rule image_cong[OF refl], rule ri_move_mu)
  show ?thesis using eq ri_mu_image[of k e] ri_mu_image[of k "ri_rename g e"] by simp
qed

lemma ri_move_incidence:
  assumes "C \<in> ri_resources k e"
  shows "ri_rho (ri_rename g e) (ri_move k g e C) = g (ri_rho e C)"
proof -
  obtain p where p: "p \<in> ri_roles e" and C: "C = ri_mu k e p"
    using assms ri_mu_image[of k e] by blast
  have p': "p \<in> ri_roles (ri_rename g e)" using p by simp
  show ?thesis unfolding C ri_move_mu[OF p] ri_rho_mu[OF p'] ri_rho_mu[OF p]
    by (rule ri_incidence_mobility[OF p])
qed

lemma ri_move_comp:
  assumes "C \<in> ri_resources k e"
  shows "ri_move k (h \<circ> g) e C = ri_move k h (ri_rename g e) (ri_move k g e C)"
proof -
  obtain p where p: "p \<in> ri_roles e" and C: "C = ri_mu k e p"
    using assms ri_mu_image[of k e] by blast
  have p': "p \<in> ri_roles (ri_rename g e)" using p by simp
  show ?thesis unfolding C ri_move_mu[OF p] ri_move_mu[OF p']
    by (simp add: ri_rename_comp)
qed

lemma ri_move_chart_id:
  assumes "inj_on g (ri_input_names e)" "C \<in> ri_resources k e"
  shows "ri_move k g e C = C"
proof -
  obtain p where p: "p \<in> ri_roles e" and C: "C = ri_mu k e p"
    using assms(2) ri_mu_image[of k e] by blast
  show ?thesis unfolding C ri_move_mu[OF p] by (rule ri_mu_chart[OF assms(1) p])
qed

end
