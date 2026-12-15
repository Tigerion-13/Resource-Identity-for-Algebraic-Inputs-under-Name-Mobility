theory RI_IF9C_R16_Test_Reindex
  imports "DIM2_D_group.RI_Integer_Test_Data"
begin

section \<open>Provider test indices are not demand binders\<close>

lemma ri_if9c_test_valid_reindex:
  assumes b: "bij_betw h I J" and rows: "\<And>i. i \<in> I \<Longrightarrow> subj' (h i) = subj i"
  shows "ri_test_valid A I subj \<longleftrightarrow> ri_test_valid A J subj'"
proof -
  have img: "h ` I = J" using b unfolding bij_betw_def by blast
  have inj: "inj_on h I" using b unfolding bij_betw_def by blast
  have fin: "finite I \<longleftrightarrow> finite J"
  proof
    assume "finite I"
    then show "finite J" unfolding img[symmetric] by (rule finite_imageI)
  next
    assume "finite J"
    then have "finite (h ` I)" by (simp only: img)
    then show "finite I" by (rule finite_imageD[OF _ inj])
  qed
  have ne: "I \<noteq> {} \<longleftrightarrow> J \<noteq> {}" unfolding img[symmetric] by simp
  have subjects: "subj' ` J = subj ` I" unfolding img[symmetric] image_image
    by (rule image_cong) (simp_all add: rows)
  show ?thesis unfolding ri_test_valid_def fin ne subjects by (rule refl)
qed

lemma ri_if9c_models_reindex_forward:
  assumes m: "ri_pres_models R rho p I subj z c"
    and vars: "ri_expr_vars p \<subseteq> R" and b: "bij_betw h I J"
    and s: "\<And>i. i \<in> I \<Longrightarrow> subj' (h i) = subj i"
    and pay: "\<And>i. i \<in> I \<Longrightarrow> z' (h i) = z i"
  shows "ri_pres_models R rho p J subj' z' c"
proof -
  from m obtain i where inj: "inj_on i R" and into: "i ` R \<subseteq> I"
    and inc: "\<forall>r\<in>R. subj (i r) = rho r" and ev: "ri_eval (z \<circ> i) p = c"
    unfolding ri_pres_models_def by blast
  have hi: "inj_on h I" and hm: "h ` I = J" using b unfolding bij_betw_def by auto
  have mem: "i r \<in> I" if "r \<in> R" for r using into that by blast
  have ji: "inj_on (h \<circ> i) R"
    using inj hi mem unfolding inj_on_def by auto
  have jm: "(h \<circ> i) ` R \<subseteq> J" using into hm by auto
  have js: "\<forall>r\<in>R. subj' ((h \<circ> i) r) = rho r"
    using inc mem s by auto
  have eval: "ri_eval (z' \<circ> (h \<circ> i)) p = ri_eval (z \<circ> i) p"
  proof (rule ri_eval_cong)
    fix r assume "r \<in> ri_expr_vars p"
    then have "r \<in> R" using vars by blast
    then show "(z' \<circ> (h \<circ> i)) r = (z \<circ> i) r" using pay mem by simp
  qed
  show ?thesis by (rule ri_pres_modelsI[OF ji jm js], simp only: eval ev)
qed

lemma ri_if9c_test_reindex:
  assumes vars: "ri_expr_vars p \<subseteq> R" and b: "bij_betw h I J"
    and s: "\<And>i. i \<in> I \<Longrightarrow> subj' (h i) = subj i"
    and pay: "\<And>i. i \<in> I \<Longrightarrow> z' (h i) = z i"
  shows "ri_pres_models R rho p I subj z c \<longleftrightarrow> ri_pres_models R rho p J subj' z' c"
proof
  assume m: "ri_pres_models R rho p I subj z c"
  show "ri_pres_models R rho p J subj' z' c" by (rule ri_if9c_models_reindex_forward[OF m vars b s pay])
next
  assume m: "ri_pres_models R rho p J subj' z' c"
  let ?g = "inv_into I h"
  have img: "h ` I = J" using b unfolding bij_betw_def by blast
  have gb: "bij_betw ?g J I" by (rule bij_betw_inv_into[OF b])
  have gi: "?g j \<in> I" if "j \<in> J" for j
    by (rule inv_into_into) (use that in \<open>simp only: img\<close>)
  have hg: "h (?g j) = j" if "j \<in> J" for j
    by (rule f_inv_into_f) (use that in \<open>simp only: img\<close>)
  have ss: "subj (?g j) = subj' j" if "j \<in> J" for j
    using s[OF gi[OF that]] hg[OF that] by simp
  have pp: "z (?g j) = z' j" if "j \<in> J" for j
    using pay[OF gi[OF that]] hg[OF that] by simp
  show "ri_pres_models R rho p I subj z c" by (rule ri_if9c_models_reindex_forward[OF m vars gb ss pp])
qed

lemma ri_if9c_finite_index_embedding:
  fixes I :: "'a set" and K :: "'b set"
  assumes fin: "finite I" and inf: "infinite K"
  shows "\<exists>J h. finite J \<and> J \<subseteq> K \<and> bij_betw h I J"
  using fin
proof (induction I rule: finite_induct)
  case empty
  show ?case by (rule exI[where x="{} :: 'b set"], rule exI[where x="\<lambda>x::'a. undefined :: 'b"]) (simp add: bij_betw_def)
next
  case (insert x I)
  from insert.IH obtain J h where fj: "finite J" and sub: "J \<subseteq> K" and b: "bij_betw h I J" by blast
  obtain j where j: "j \<in> K" "j \<notin> J" using inf fj by (meson finite_subset subsetI)
  have x: "x \<notin> I" by (rule insert.hyps(2))
  have hi: "inj_on h I" and hm: "h ` I = J" using b unfolding bij_betw_def by auto
  let ?g = "h(x := j)"
  have tail: "?g ` I = h ` I" by (rule image_cong[OF refl]) (use x in auto)
  have im: "?g ` insert x I = insert j J" by (simp only: image_insert fun_upd_same tail hm)
  have inj: "inj_on ?g (insert x I)"
    using x j(2) hi hm unfolding inj_on_def by auto
  have bb: "bij_betw ?g (insert x I) (insert j J)" unfolding bij_betw_def using inj im by blast
  have step_fin: "finite (insert j J)" using fj by simp
  have step_sub: "insert j J \<subseteq> K" using sub j(1) by blast
  show ?case
  proof (rule exI[where x="insert j J"], rule exI[where x="?g"], rule conjI)
    show "finite (insert j J)" by (rule step_fin)
    show "insert j J \<subseteq> K \<and> bij_betw ?g (insert x I) (insert j J)"
      by (rule conjI[OF step_sub bb])
  qed
qed

lemma ri_if9c_role_set_index_infinite:
  "infinite (UNIV :: ri_role set set)"
proof
  assume fin: "finite (UNIV :: ri_role set set)"
  let ?f = "\<lambda>n::nat. {replicate n False} :: ri_role set"
  have inj: "inj_on ?f (UNIV :: nat set)"
  proof (rule inj_onI)
    fix n m :: nat assume "n \<in> UNIV" "m \<in> UNIV" and eq: "?f n = ?f m"
    have "replicate n False = replicate m False" using eq by simp
    then have "length (replicate n False) = length (replicate m False)" by simp
    then show "n = m" by simp
  qed
  have f: "finite (range ?f)" by (rule finite_subset[OF _ fin]) simp
  have "finite (UNIV :: nat set)" by (rule finite_imageD[OF f inj])
  then show False by simp
qed

text \<open>Concrete transport of every finite provider index carrier into
 the existing role-set index type. Off-carrier function values do not enter
 the matching witness or evaluation.\<close>
lemma ri_if9c_test_to_role_indices:
  fixes I :: "'i set" and p :: "('r,int) ri_expr"
  assumes fin: "finite I" and vars: "ri_expr_vars p \<subseteq> R"
  shows "\<exists>(J :: ri_role set set) subj' z'.
     (ri_test_valid A I subj \<longleftrightarrow> ri_test_valid A J subj') \<and>
     (\<forall>c. ri_pres_models R rho p I subj z c \<longleftrightarrow> ri_pres_models R rho p J subj' z' c)"
proof -
  from ri_if9c_finite_index_embedding[OF fin ri_if9c_role_set_index_infinite]
  obtain J h where b: "bij_betw h I (J :: ri_role set set)" by blast
  let ?s = "subj \<circ> inv_into I h"
  let ?z = "z \<circ> inv_into I h"
  have inj: "inj_on h I" using b unfolding bij_betw_def by blast
  have ss: "?s (h i) = subj i" if "i \<in> I" for i using inv_into_f_f[OF inj that] by simp
  have pp: "?z (h i) = z i" if "i \<in> I" for i using inv_into_f_f[OF inj that] by simp
  have valid: "ri_test_valid A I subj \<longleftrightarrow> ri_test_valid A J ?s"
    by (rule ri_if9c_test_valid_reindex[where h=h], fact b, rule ss)
  have models: "ri_pres_models R rho p I subj z c \<longleftrightarrow> ri_pres_models R rho p J ?s ?z c" for c
  proof (rule ri_if9c_test_reindex[where R=R and rho=rho and p=p
      and I=I and J=J and h=h and subj=subj and subj'="?s"
      and z=z and z'="?z" and c=c])
    show "ri_expr_vars p \<subseteq> R" by (fact vars)
    show "bij_betw h I J" by (fact b)
    fix i assume i: "i \<in> I"
    show "?s (h i) = subj i" by (rule ss[OF i])
  next
    fix i assume i: "i \<in> I"
    show "?z (h i) = z i" by (rule pp[OF i])
  qed
  show ?thesis by (rule exI[where x=J], rule exI[where x="?s"], rule exI[where x="?z"]) (use valid models in blast)
qed

text \<open>Any infinite fixed index type suffices for the finite test theorem.
In the forward direction the old polymorphic model-transport lemma is enough.
In the reverse direction transport the SAME test for both presentations.\<close>
theorem ri_if9c_finite_separation_infinite_index:
  fixes K :: "'i set"
  assumes ea: "ri_input_names e \<subseteq> A" and fa: "ri_input_names f \<subseteq> A"
    and inf: "infinite K"
  shows "ri_input_iso k e j f \<longleftrightarrow>
    (\<forall>(I :: 'i set) subj z c. I \<subseteq> K \<longrightarrow> ri_test_valid A I subj \<longrightarrow>
       (ri_input_models k e I subj z c \<longleftrightarrow> ri_input_models j f I subj z c))"
proof
  assume iso: "ri_input_iso k e j f"
  show "\<forall>(I :: 'i set) subj z c. I \<subseteq> K \<longrightarrow> ri_test_valid A I subj \<longrightarrow>
       (ri_input_models k e I subj z c \<longleftrightarrow> ri_input_models j f I subj z c)"
    using ri_input_iso_models_iff[OF iso] by blast
next
  assume all: "\<forall>(I :: 'i set) subj z c. I \<subseteq> K \<longrightarrow> ri_test_valid A I subj \<longrightarrow>
       (ri_input_models k e I subj z c \<longleftrightarrow> ri_input_models j f I subj z c)"
  show "ri_input_iso k e j f"
  proof (rule ri_input_finite_separation[OF ea fa, THEN iffD2], intro allI impI)
    fix I :: "ri_role set set" and subj :: "ri_role set \<Rightarrow> ri_name" and z :: "ri_role set \<Rightarrow> int" and c :: int
    assume valid: "ri_test_valid A I subj"
    have fin: "finite I" using valid unfolding ri_test_valid_def by blast
    have emb: "\<exists>(J :: 'i set) h. finite J \<and> J \<subseteq> K \<and> bij_betw h I J"
      by (rule ri_if9c_finite_index_embedding[OF fin inf])
    from emb obtain J h where fj: "finite J" and sub: "J \<subseteq> K"
      and b: "bij_betw h I J"
      by (elim exE conjE) (rule that; assumption)
    let ?s = "subj \<circ> inv_into I h"
    let ?z = "z \<circ> inv_into I h"
    have inj: "inj_on h I" using b unfolding bij_betw_def by blast
    have ss: "?s (h i) = subj i" if "i \<in> I" for i using inv_into_f_f[OF inj that] by simp
    have pp: "?z (h i) = z i" if "i \<in> I" for i using inv_into_f_f[OF inj that] by simp
    have valid_iff: "ri_test_valid A I subj \<longleftrightarrow> ri_test_valid A J ?s"
      by (rule ri_if9c_test_valid_reindex[where h=h], fact b, rule ss)
    have vj: "ri_test_valid A J ?s"
      by (rule iffD1[OF valid_iff valid])
    have eq: "ri_input_models k e J ?s ?z c \<longleftrightarrow> ri_input_models j f J ?s ?z c" using all sub vj by blast
    have ve: "ri_expr_vars (ri_res_expr k e) \<subseteq> ri_resources k e" by (simp only: ri_res_vars subset_refl)
    have vf: "ri_expr_vars (ri_res_expr j f) \<subseteq> ri_resources j f" by (simp only: ri_res_vars subset_refl)
    have le: "ri_input_models k e I subj z c \<longleftrightarrow> ri_input_models k e J ?s ?z c"
    proof (rule ri_if9c_test_reindex[where R="ri_resources k e"
        and rho="ri_rho e" and p="ri_res_expr k e"
        and I=I and J=J and h=h and subj=subj and subj'="?s"
        and z=z and z'="?z" and c=c])
      show "ri_expr_vars (ri_res_expr k e) \<subseteq> ri_resources k e" by (fact ve)
      show "bij_betw h I J" by (fact b)
      fix i assume i: "i \<in> I"
      show "?s (h i) = subj i" by (rule ss[OF i])
    next
      fix i assume i: "i \<in> I"
      show "?z (h i) = z i" by (rule pp[OF i])
    qed
    have lf: "ri_input_models j f I subj z c \<longleftrightarrow> ri_input_models j f J ?s ?z c"
    proof (rule ri_if9c_test_reindex[where R="ri_resources j f"
        and rho="ri_rho f" and p="ri_res_expr j f"
        and I=I and J=J and h=h and subj=subj and subj'="?s"
        and z=z and z'="?z" and c=c])
      show "ri_expr_vars (ri_res_expr j f) \<subseteq> ri_resources j f" by (fact vf)
      show "bij_betw h I J" by (fact b)
      fix i assume i: "i \<in> I"
      show "?s (h i) = subj i" by (rule ss[OF i])
    next
      fix i assume i: "i \<in> I"
      show "?z (h i) = z i" by (rule pp[OF i])
    qed
    show "ri_input_models k e I subj z c \<longleftrightarrow> ri_input_models j f I subj z c" using le lf eq by blast
  qed
qed


lemma ri_if9c_typed_separation_infinite_index:
  fixes K :: "'i set"
  assumes e: "ri_input_dim G e D" and f: "ri_input_dim G f D"
    and ea: "ri_input_names e \<subseteq> A" and fa: "ri_input_names f \<subseteq> A"
    and base: "\<forall>a\<in>A. \<exists>E. G a = Some (RIValueKind E)" and fin: "finite A" and fg: "finite (dom G)"
    and inf: "infinite K"
  shows "ri_input_iso k e k f \<longleftrightarrow>
    (\<forall>(I :: 'i set) subj z c. I \<subseteq> K \<longrightarrow> ri_test_valid A I subj \<longrightarrow>
       (ri_input_models k e I subj z c \<longleftrightarrow> ri_input_models k f I subj z c))"
  by (rule ri_if9c_finite_separation_infinite_index[OF ea fa inf])

end
