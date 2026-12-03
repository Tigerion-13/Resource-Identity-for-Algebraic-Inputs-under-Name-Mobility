theory RI_Process_Actions
  imports RI_Demand_Providers
begin

text \<open>Raw representatives of the six FV157 actions. Demand indices
are identified with their binders. A residual alpha quotient must bind
names/variables jointly in the action and the derivative, not just in
this datatype. That quotient and its comparison laws are later tasks.\<close>
datatype 'd ri_action = RITau
  | RIANIn ri_name ri_name "'d ri_kind"
  | RIADemand ri_demand
  | RIAVOut ri_name ri_value_expression
  | RIANOut ri_name ri_name
  | RIABOut ri_name ri_name "'d ri_kind"

fun ri_action_bn :: "'d ri_action \<Rightarrow> ri_name set" where
  "ri_action_bn (RIANIn a n K) = {n}"
| "ri_action_bn (RIABOut a n K) = {n}"
| "ri_action_bn _ = {}"

fun ri_action_bv :: "'d ri_action \<Rightarrow> ri_vvar set" where
  "ri_action_bv (RIADemand d) = dom d"
| "ri_action_bv _ = {}"

fun ri_action_names :: "'d ri_action \<Rightarrow> ri_name set" where
  "ri_action_names RITau = {}"
| "ri_action_names (RIANIn a n K) = {a,n}"
| "ri_action_names (RIADemand d) = ri_demand_subjects d"
| "ri_action_names (RIAVOut a v) = {a}"
| "ri_action_names (RIANOut a b) = {a,b}"
| "ri_action_names (RIABOut a b K) = {a,b}"

fun ri_action_nctx :: "'d ri_nctx \<Rightarrow> 'd ri_action \<Rightarrow> 'd ri_nctx" where
  "ri_action_nctx G (RIANIn a n K) = G(n := Some K)"
| "ri_action_nctx G (RIABOut a n K) = G(n := Some K)"
| "ri_action_nctx G _ = G"

fun ri_action_vctx :: "'d ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_action \<Rightarrow> 'd ri_vctx" where
  "ri_action_vctx G T (RIADemand d) = ri_demand_target G T d"
| "ri_action_vctx G T _ = T"

fun ri_action_wf :: "'d ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_action \<Rightarrow> bool" where
  "ri_action_wf G T RITau = True"
| "ri_action_wf G T (RIANIn a n K) = (G a = Some RINameKind \<and> n \<notin> dom G)"
| "ri_action_wf G T (RIADemand d) = (ri_demand_ok G T d \<and> dom d \<noteq> {})"
| "ri_action_wf G T (RIAVOut a v) = (\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T v D)"
| "ri_action_wf G T (RIANOut a b) = (G a = Some RINameKind \<and> b \<in> dom G)"
| "ri_action_wf G T (RIABOut a b K) = (G a = Some RINameKind \<and> b \<notin> dom G)"

lemma ri_action_target_extends:
  assumes w: "ri_action_wf G T l"
  shows "ri_ctx_extends G (ri_action_nctx G l) \<and> ri_ctx_extends T (ri_action_vctx G T l)"
proof -
  have gg: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have tt: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show ?thesis using w gg tt
    by (cases l) (auto intro: ri_ctx_fresh_extend ri_demand_target_extends)
qed

lemma ri_action_target_finite:
  assumes w: "ri_action_wf G T l" and fg: "finite (dom G)" and ft: "finite (dom T)"
  shows "finite (dom (ri_action_nctx G l)) \<and> finite (dom (ri_action_vctx G T l))"
  using w fg ft by (cases l) (auto intro: ri_ctx_update_finite ri_demand_target_finite)

lemma ri_action_binders_fresh:
  assumes w: "ri_action_wf G T l"
  shows "ri_action_bn l \<inter> dom G = {} \<and> ri_action_bv l \<inter> dom T = {}"
  using w by (cases l) (auto simp: ri_demand_ok_def)

lemma ri_action_par_fresh:
  assumes l: "ri_action_wf G T l" and wf: "ri_proc_wf G T Q"
  shows "ri_action_bn l \<inter> ri_proc_names Q = {} \<and> ri_action_bv l \<inter> ri_proc_vars Q = {}"
proof -
  have n: "ri_proc_names Q \<subseteq> dom G" by (rule ri_proc_wf_names, rule wf)
  have v: "ri_proc_vars Q \<subseteq> dom T" by (rule ri_proc_wf_vars, rule wf)
  have fr: "ri_action_bn l \<inter> dom G = {} \<and> ri_action_bv l \<inter> dom T = {}"
    by (rule ri_action_binders_fresh, rule l)
  show ?thesis using n v fr by auto
qed

end
