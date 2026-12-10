theory RI_Typed_Aggregation
  imports RI_Static_Typing
begin

text \<open>Each acquired value is checked at the dimension of its current
  interface. The aggregate has the input's result dimension, including
  when the sharing discipline identifies several acquisition roles.\<close>

definition ri_payload_roles where
  "ri_payload_roles G T e u \<longleftrightarrow>
    (\<forall>p\<in>ri_roles e. \<exists>E. G (ri_incidence e p) = Some (RIValueKind E) \<and>
       ri_value_adm T (u p) E)"

lemma ri_payload_at:
  assumes payload: "ri_payload_roles G T e u" and p: "p \<in> ri_roles e"
  shows "\<exists>E. G (ri_incidence e p) = Some (RIValueKind E) \<and> ri_value_adm T (u p) E"
  using assms unfolding ri_payload_roles_def by blast

lemma ri_payload_Add_left:
  assumes a: "ri_payload_roles G T (RIAdd e f) u"
  shows "ri_payload_roles G T e (u \<circ> Cons False)"
proof (unfold ri_payload_roles_def, intro ballI)
  fix p assume p: "p \<in> ri_roles e"
  have inr: "False # p \<in> ri_roles (RIAdd e f)" using p by simp
  show "\<exists>E. G (ri_incidence e p) = Some (RIValueKind E) \<and> ri_value_adm T ((u \<circ> Cons False) p) E"
    using ri_payload_at[OF a inr] by (simp only: ri_incidence_Add_left[OF p] comp_apply)
qed
lemma ri_payload_Add_right:
  assumes a: "ri_payload_roles G T (RIAdd e f) u"
  shows "ri_payload_roles G T f (u \<circ> Cons True)"
proof (unfold ri_payload_roles_def, intro ballI)
  fix p assume p: "p \<in> ri_roles f"
  have inr: "True # p \<in> ri_roles (RIAdd e f)" using p by simp
  show "\<exists>E. G (ri_incidence f p) = Some (RIValueKind E) \<and> ri_value_adm T ((u \<circ> Cons True) p) E"
    using ri_payload_at[OF a inr] by (simp only: ri_incidence_Add_right[OF p] comp_apply)
qed
lemma ri_payload_Mul_left:
  assumes a: "ri_payload_roles G T (RIMul e f) u"
  shows "ri_payload_roles G T e (u \<circ> Cons False)"
proof (unfold ri_payload_roles_def, intro ballI)
  fix p assume p: "p \<in> ri_roles e"
  have inr: "False # p \<in> ri_roles (RIMul e f)" using p by simp
  show "\<exists>E. G (ri_incidence e p) = Some (RIValueKind E) \<and> ri_value_adm T ((u \<circ> Cons False) p) E"
    using ri_payload_at[OF a inr] by (simp only: ri_incidence_Mul_left[OF p] comp_apply)
qed
lemma ri_payload_Mul_right:
  assumes a: "ri_payload_roles G T (RIMul e f) u"
  shows "ri_payload_roles G T f (u \<circ> Cons True)"
proof (unfold ri_payload_roles_def, intro ballI)
  fix p assume p: "p \<in> ri_roles f"
  have inr: "True # p \<in> ri_roles (RIMul e f)" using p by simp
  show "\<exists>E. G (ri_incidence f p) = Some (RIValueKind E) \<and> ri_value_adm T ((u \<circ> Cons True) p) E"
    using ri_payload_at[OF a inr] by (simp only: ri_incidence_Mul_right[OF p] comp_apply)
qed
lemma ri_payload_Neg:
  "ri_payload_roles G T (RINeg e) u \<Longrightarrow> ri_payload_roles G T e u"
  by (simp only: ri_payload_roles_def ri_roles_Neg ri_incidence_Neg)

lemma ri_aggregate_occ_adm:
  assumes dim: "ri_input_dim G e D" and payload: "ri_payload_roles G T e u"
  shows "ri_value_adm T (ri_aggregate_occ e u) D"
  using dim payload
proof (induction arbitrary: u rule: ri_input_dim.induct)
  case (Leaf G a D)
  have p: "[] \<in> ri_roles (RILeaf a)" by simp
  have ex: "\<exists>E. G a = Some (RIValueKind E) \<and> ri_value_adm T (u []) E"
    using ri_payload_at[OF Leaf.prems p] by (simp only: ri_incidence_Leaf)
  from ex obtain E where
    kind: "G a = Some (RIValueKind E)" and adm: "ri_value_adm T (u []) E"
    by blast
  have "E = D" using kind Leaf.hyps by simp
  then have "ri_value_adm T (u []) D" using adm by simp
  then show ?case by simp
next
  case (Add G e D f)
  have l: "ri_value_adm T (ri_aggregate_occ e (u \<circ> Cons False)) D"
    by (rule Add.IH(1)[OF ri_payload_Add_left[OF Add.prems]])
  have r: "ri_value_adm T (ri_aggregate_occ f (u \<circ> Cons True)) D"
    by (rule Add.IH(2)[OF ri_payload_Add_right[OF Add.prems]])
  show ?case unfolding ri_aggregate_Add by (rule ri_value_adm.Add[OF l r])
next
  case (Mul G e D f E)
  have l: "ri_value_adm T (ri_aggregate_occ e (u \<circ> Cons False)) D"
    by (rule Mul.IH(1)[OF ri_payload_Mul_left[OF Mul.prems]])
  have r: "ri_value_adm T (ri_aggregate_occ f (u \<circ> Cons True)) E"
    by (rule Mul.IH(2)[OF ri_payload_Mul_right[OF Mul.prems]])
  show ?case unfolding ri_aggregate_Mul by (rule ri_value_adm.Mul[OF l r])
next
  case (Neg G e D)
  have a: "ri_value_adm T (ri_aggregate_occ e u) D"
    by (rule Neg.IH[OF ri_payload_Neg[OF Neg.prems]])
  show ?case unfolding ri_aggregate_Neg by (rule ri_value_adm.Neg[OF a])
qed

definition ri_payload_resources where
  "ri_payload_resources G T k e u \<longleftrightarrow>
    (\<forall>r\<in>ri_resources k e. \<exists>E. G (ri_rho e r) = Some (RIValueKind E) \<and>
       ri_value_adm T (u r) E)"
lemma ri_payload_to_roles:
  assumes a: "ri_payload_resources G T k e u"
  shows "ri_payload_roles G T e (u \<circ> ri_mu k e)"
proof (unfold ri_payload_roles_def, intro ballI)
  fix p assume p: "p \<in> ri_roles e"
  have r: "ri_mu k e p \<in> ri_resources k e" by (rule ri_mu_in_resources[OF p])
  have "\<exists>E. G (ri_rho e (ri_mu k e p)) = Some (RIValueKind E) \<and> ri_value_adm T (u (ri_mu k e p)) E"
    using a r unfolding ri_payload_resources_def by blast
  then show "\<exists>E. G (ri_incidence e p) = Some (RIValueKind E) \<and> ri_value_adm T ((u \<circ> ri_mu k e) p) E"
    by (simp only: ri_rho_mu[OF p] comp_apply)
qed
lemma ri_aggregate_adm:
  assumes dim: "ri_input_dim G e D" and payload: "ri_payload_resources G T k e u"
  shows "ri_value_adm T (ri_aggregate k e u) D"
  unfolding ri_aggregate_def by (rule ri_aggregate_occ_adm[OF dim ri_payload_to_roles[OF payload]])

end
