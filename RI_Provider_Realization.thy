theory RI_Provider_Realization
  imports RI_SC_Strengthening RI_Typed_Aggregation
begin

text \<open>Finite parallel realization is indexed by distinct resource
  classes, not by subjects or by output processes. Two classes giving
  identical outputs still contribute two parallel components. The list
  witness makes the chosen order explicit. The trailing zero is the
  parallel unit. No quotient by output equality or cancellation of
  polynomial variables is performed.\<close>
definition ri_provider_enum :: "ri_discipline \<Rightarrow> ri_input \<Rightarrow> ri_role set list \<Rightarrow> bool" where
  "ri_provider_enum k e rs \<longleftrightarrow> distinct rs \<and> set rs = ri_resources k e"

fun ri_provider_list :: "ri_input \<Rightarrow> (ri_role set \<Rightarrow> ri_value_expression) \<Rightarrow> ri_role set list \<Rightarrow> 'd::fs ri_proc" where
  "ri_provider_list e u [] = RIPZero"
| "ri_provider_list e u (r # rs) = RIPPar (RIPVOut (ri_rho e r) (u r)) (ri_provider_list e u rs)"

lemma ri_finite_enum:
  assumes fin: "finite A"
  shows "\<exists>rs. distinct rs \<and> set rs = A"
  using fin
proof (induction A rule: finite_induct)
  case empty
  show ?case by (rule exI[where x="[]"], simp)
next
  case (insert a A)
  obtain rs where d: "distinct rs" and s: "set rs = A"
    using insert.IH by (elim exE conjE)
  have d': "distinct (a # rs)" using insert.hyps(2) d by (simp add: s)
  have s': "set (a # rs) = insert a A" by (simp add: s)
  show ?case by (rule exI[where x="a # rs"], rule conjI[OF d' s'])
qed

lemma ri_provider_enum_exists:
  "\<exists>rs. ri_provider_enum k e rs"
proof -
  have fin: "finite (ri_resources k e)" by (rule ri_resources_finite)
  obtain rs where s: "set rs = ri_resources k e" and d: "distinct rs"
    using ri_finite_enum[OF fin] by (elim exE conjE)
  have en: "ri_provider_enum k e rs" unfolding ri_provider_enum_def by (rule conjI[OF d s])
  show ?thesis by (rule exI[where x=rs], rule en)
qed

lemma ri_provider_enum_length:
  assumes en: "ri_provider_enum k e rs"
  shows "length rs = card (ri_resources k e)"
proof -
  have d: "distinct rs" and s: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by auto
  have card: "card (set rs) = length rs" by (rule distinct_card[OF d])
  show ?thesis by (rule sym, rule card[unfolded s])
qed

lemma ri_provider_output_wf:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_payload_resources G T k e u" and r: "r \<in> ri_resources k e"
  shows "ri_proc_wf G T (RIPVOut (ri_rho e r) (u r))"
proof -
  have ex: "\<exists>E. G (ri_rho e r) = Some (RIValueKind E) \<and> ri_value_adm T (u r) E"
    using pay r unfolding ri_payload_resources_def by auto
  obtain E where dec: "G (ri_rho e r) = Some (RIValueKind E)" and adm: "ri_value_adm T (u r) E"
    using ex by (elim exE conjE)
  show ?thesis by (rule ri_proc_wf.WFVOut[OF fg ft dec adm])
qed

lemma ri_provider_list_wf:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_payload_resources G T k e u" and sub: "set rs \<subseteq> ri_resources k e"
  shows "ri_proc_wf G T (ri_provider_list e u rs)"
  using sub
proof (induction rs)
  case Nil
  show ?case unfolding ri_provider_list.simps by (rule ri_proc_wf.WFZero[OF fg ft])
next
  case (Cons r rs)
  have mem: "r \<in> ri_resources k e" using Cons.prems by simp
  have tail: "set rs \<subseteq> ri_resources k e" using Cons.prems by simp
  have head: "ri_proc_wf G T (RIPVOut (ri_rho e r) (u r))" by (rule ri_provider_output_wf[OF fg ft pay mem])
  show ?case unfolding ri_provider_list.simps by (rule ri_proc_wf.WFPar[OF fg ft head Cons.IH[OF tail]])
qed

lemma ri_provider_wf:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_payload_resources G T k e u" and en: "ri_provider_enum k e rs"
  shows "ri_proc_wf G T (ri_provider_list e u rs)"
proof -
  have sub: "set rs \<subseteq> ri_resources k e" using en unfolding ri_provider_enum_def by simp
  show ?thesis by (rule ri_provider_list_wf[OF fg ft pay sub])
qed

end
