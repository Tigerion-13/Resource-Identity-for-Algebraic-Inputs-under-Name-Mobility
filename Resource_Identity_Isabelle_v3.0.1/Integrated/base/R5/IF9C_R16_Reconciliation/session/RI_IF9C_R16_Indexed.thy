theory RI_IF9C_R16_Indexed
  imports "DIM2_D_group.RI_Semantic_Demand_Orbit"
begin

section \<open>Index sets and binder-indexed partial maps\<close>

text \<open>The paper uses an abstract finite index set I with distinct
  value binders z. The formalization uses the binders as indices. The
  following generic encoding applies to both concrete names and semantic
  references. It identifies enumerations, not repeated subjects. It does
  not quotient a binder independently of its residual process.\<close>

definition ri_encode_indexed :: "'i set \<Rightarrow> ('i \<Rightarrow> ri_vvar) \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> (ri_vvar \<Rightarrow> 'a option)" where
  "ri_encode_indexed I z a = (\<lambda>x. if x \<in> z ` I then Some (a (inv_into I z x)) else None)"

lemma ri_if8_indexed_dom [simp]:
  "dom (ri_encode_indexed I z a) = z ` I"
  unfolding ri_encode_indexed_def dom_def by auto

lemma ri_if8_indexed_at:
  assumes inj: "inj_on z I" and i: "i \<in> I"
  shows "ri_encode_indexed I z a (z i) = Some (a i)"
proof -
  have mem: "z i \<in> z ` I" by (rule imageI[OF i])
  have inv: "inv_into I z (z i) = i" by (rule inv_into_f_f[OF inj i])
  show ?thesis unfolding ri_encode_indexed_def by (simp only: mem if_True inv)
qed

lemma ri_if8_indexed_graph_iff:
  assumes inj: "inj_on z I"
  shows "ri_encode_indexed I z a x = Some u \<longleftrightarrow> (\<exists>i\<in>I. z i = x \<and> a i = u)"
proof
  assume at: "ri_encode_indexed I z a x = Some u"
  have mem: "x \<in> z ` I" using at unfolding ri_encode_indexed_def by (auto split: if_splits)
  obtain i where i: "i \<in> I" and x: "x = z i" using mem by blast
  have au: "a i = u" using at ri_if8_indexed_at[OF inj i, of a] unfolding x by simp
  show "\<exists>i\<in>I. z i = x \<and> a i = u" using i x au by blast
next
  assume ex: "\<exists>i\<in>I. z i = x \<and> a i = u"
  obtain i where i: "i \<in> I" and x: "z i = x" and a: "a i = u" using ex by blast
  show "ri_encode_indexed I z a x = Some u" using ri_if8_indexed_at[OF inj i, of a] by (simp only: x a)
qed

lemma ri_if8_indexed_card:
  assumes "inj_on z I"
  shows "card (dom (ri_encode_indexed I z a)) = card I"
  unfolding ri_if8_indexed_dom by (rule card_image[OF assms])

lemma ri_if8_indexed_decode:
  "ri_encode_indexed (dom d) id (\<lambda>x. the (d x)) = d"
proof (rule ext)
  fix x
  show "ri_encode_indexed (dom d) id (\<lambda>x. the (d x)) x = d x"
  proof (cases "d x")
    case None
    have "x \<notin> dom d" using None unfolding dom_def by simp
    then show ?thesis unfolding ri_encode_indexed_def None by simp
  next
    case (Some a)
    have mem: "x \<in> dom d" using Some unfolding dom_def by simp
    have inj: "inj_on id (dom d)" by simp
    have at: "ri_encode_indexed (dom d) id (\<lambda>x. the (d x)) (id x) = Some (the (d x))"
      by (rule ri_if8_indexed_at[OF inj mem])
    show ?thesis using at by (simp add: Some)
  qed
qed

lemma ri_if8_indexed_reindex:
  assumes bij: "bij_betw h I J" and iz: "inj_on z I" and jz: "inj_on w J"
    and z: "\<And>i. i \<in> I \<Longrightarrow> w (h i) = z i"
    and a: "\<And>i. i \<in> I \<Longrightarrow> b (h i) = a i"
  shows "ri_encode_indexed I z a = ri_encode_indexed J w b"
proof (rule ext)
  fix x
  have onto: "h ` I = J" using bij unfolding bij_betw_def by (rule conjunct2)
  show "ri_encode_indexed I z a x = ri_encode_indexed J w b x"
  proof (cases "x \<in> z ` I")
    case True
    obtain i where i: "i \<in> I" and xi: "x = z i"
      using True by (elim imageE)
    have hi: "h i \<in> h ` I" by (rule imageI[OF i])
    have hj: "h i \<in> J" using hi unfolding onto .
    have left: "ri_encode_indexed I z a x = Some (a i)"
      unfolding xi by (rule ri_if8_indexed_at[OF iz i])
    have right_at: "ri_encode_indexed J w b (w (h i)) = Some (b (h i))"
      by (rule ri_if8_indexed_at[OF jz hj])
    have right: "ri_encode_indexed J w b x = Some (a i)"
      using right_at unfolding z[OF i] a[OF i] xi .
    show ?thesis by (rule trans[OF left sym[OF right]])
  next
    case False
    have absent: "x \<notin> w ` J"
    proof (rule notI)
      assume mem: "x \<in> w ` J"
      obtain j where j: "j \<in> J" and xj: "x = w j"
        using mem by (elim imageE)
      have jimg: "j \<in> h ` I" using j unfolding onto .
      obtain i where i: "i \<in> I" and ji: "j = h i"
        using jimg by (elim imageE)
      have xi: "x = z i" using xj unfolding ji z[OF i] .
      have mem_left: "x \<in> z ` I" unfolding xi by (rule imageI[OF i])
      show False by (rule notE[OF False mem_left])
    qed
    show ?thesis unfolding ri_encode_indexed_def
      by (simp only: False absent if_False)
  qed
qed

lemma ri_if8_indexed_all_iff:
  assumes inj: "inj_on z I"
  shows "(\<forall>x u. ri_encode_indexed I z a x = Some u \<longrightarrow> P u)
    \<longleftrightarrow> (\<forall>i\<in>I. P (a i))"
proof
  assume h: "\<forall>x u. ri_encode_indexed I z a x = Some u \<longrightarrow> P u"
  show "\<forall>i\<in>I. P (a i)"
  proof (rule ballI)
    fix i
    assume i: "i \<in> I"
    have at: "ri_encode_indexed I z a (z i) = Some (a i)"
      by (rule ri_if8_indexed_at[OF inj i])
    show "P (a i)" by (rule h[rule_format, OF at])
  qed
next
  assume h: "\<forall>i\<in>I. P (a i)"
  show "\<forall>x u. ri_encode_indexed I z a x = Some u \<longrightarrow> P u"
  proof (intro allI impI)
    fix x u
    assume at: "ri_encode_indexed I z a x = Some u"
    obtain i where i: "i \<in> I" and au: "a i = u"
      using at[THEN ri_if8_indexed_graph_iff[OF inj, THEN iffD1]] by blast
    have "P (a i)" by (rule h[rule_format, OF i])
    then show "P u" unfolding au .
  qed
qed

section \<open>Action formation and target contexts\<close>

lemma ri_if8_concrete_demand_formation:
  assumes inj: "inj_on z I"
  shows "ri_action_wf G T (RIADemand (ri_encode_indexed I z a)) \<longleftrightarrow>
    finite I \<and> I \<noteq> {} \<and> z ` I \<inter> dom T = {} \<and>
    (\<forall>i\<in>I. \<exists>D. G (a i) = Some (RIValueKind D))"
proof -
  have fin: "finite (z ` I) \<longleftrightarrow> finite I"
    by (rule finite_image_iff[OF inj])
  have ne: "(z ` I \<noteq> {}) \<longleftrightarrow> (I \<noteq> {})" by auto
  show ?thesis
    unfolding ri_action_wf.simps ri_demand_ok_def ri_if8_indexed_dom
      ri_if8_indexed_all_iff[OF inj] fin ne
    by blast
qed

lemma ri_if8_semantic_demand_formation:
  assumes inj: "inj_on z I"
  shows "ri_sem_demand_ok G H T (ri_encode_indexed I z a) \<longleftrightarrow>
    finite I \<and> I \<noteq> {} \<and> z ` I \<inter> dom T = {} \<and>
    (\<forall>i\<in>I. \<exists>D. ri_ref_kind G H (a i) = Some (RIValueKind D))"
proof -
  have fin: "finite (z ` I) \<longleftrightarrow> finite I"
    by (rule finite_image_iff[OF inj])
  have ne: "(z ` I \<noteq> {}) \<longleftrightarrow> (I \<noteq> {})" by auto
  show ?thesis
    unfolding ri_sem_demand_ok_def ri_if8_indexed_dom
      ri_if8_indexed_all_iff[OF inj] fin ne
    by blast
qed

lemma ri_if8_demand_target_at:
  assumes inj: "inj_on z I" and i: "i \<in> I" and decl: "G (a i) = Some (RIValueKind D)"
  shows "ri_demand_target G T (ri_encode_indexed I z a) (z i) = Some D"
  by (rule ri_demand_target_new, rule ri_if8_indexed_at[OF inj i], fact decl)

lemma ri_if8_demand_target_outside:
  assumes "x \<notin> z ` I"
  shows "ri_demand_target G T (ri_encode_indexed I z a) x = T x"
proof (rule ri_demand_target_old)
  show "x \<notin> dom (ri_encode_indexed I z a)"
    unfolding ri_if8_indexed_dom
    by (rule assms)
qed

lemma ri_if8_canonical_demand_encoding:
  "ri_canonical_demand k e z = ri_encode_indexed (ri_resources k e) z (ri_rho e)"
  unfolding ri_canonical_demand_def ri_encode_indexed_def by (rule refl)

lemma ri_if8_realization_encoding:
  "ri_realize_demand c (ri_encode_indexed I z a) = ri_encode_indexed I z (ri_realize_ref c \<circ> a)"
  by (rule ext) (simp add: ri_realize_demand_def ri_encode_indexed_def split: if_splits)

text \<open>For simultaneous changes of the binders the core supplies a
  dependent residual quotient and discharge transport, not just the
  enumeration equality above. See RI_Demand_Alpha_Discharge.\<close>

thm_oracles ri_if8_indexed_reindex
thm_oracles ri_if8_concrete_demand_formation
thm_oracles ri_if8_semantic_demand_formation

end
