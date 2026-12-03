theory RI_Indexed_Demand
  imports RI_Input_Full_Abstraction
begin

text \<open>FV157 Action-Support, Action-Target and Demand-Realization.
An index is represented by its distinct value binder. The finite partial
map retains different binders with the same subject. Index reordering
is therefore immaterial. Alpha conversion of a residual must act on
both the demand and its derivative; this theory does not quotient a
label separately from its derivative. Empty restrictions are permitted
as auxiliary data, but not as observable demand actions.\<close>

type_synonym ri_demand = "ri_vvar \<Rightarrow> ri_name option"

definition ri_demand_subjects :: "ri_demand \<Rightarrow> ri_name set" where
  "ri_demand_subjects d = {a. \<exists>z. d z = Some a}"

definition ri_demand_restrict :: "ri_demand \<Rightarrow> ri_vvar set \<Rightarrow> ri_demand" where
  "ri_demand_restrict d J = (\<lambda>z. if z \<in> J then d z else None)"

definition ri_value_dim_at :: "'d ri_nctx \<Rightarrow> ri_name \<Rightarrow> 'd ri_dim option" where
  "ri_value_dim_at G a = (case G a of Some (RIValueKind D) \<Rightarrow> Some D | _ \<Rightarrow> None)"

lemma ri_value_dim_at_iff:
  "ri_value_dim_at G a = Some D \<longleftrightarrow> G a = Some (RIValueKind D)"
  unfolding ri_value_dim_at_def by (cases "G a") (auto split: ri_kind.splits)

definition ri_demand_ok :: "'d ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_demand \<Rightarrow> bool" where
  "ri_demand_ok G T d \<longleftrightarrow>
    finite (dom d) \<and> dom d \<inter> dom T = {} \<and>
    (\<forall>z a. d z = Some a \<longrightarrow> (\<exists>D. G a = Some (RIValueKind D)))"

definition ri_demand_target :: "'d ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_demand \<Rightarrow> 'd ri_vctx" where
  "ri_demand_target G T d = (\<lambda>z. case d z of None \<Rightarrow> T z | Some a \<Rightarrow> ri_value_dim_at G a)"

lemma ri_demand_restrict_dom:
  "dom (ri_demand_restrict d J) = dom d \<inter> J"
  unfolding ri_demand_restrict_def dom_def by auto

lemma ri_demand_restrict_at:
  "z \<in> J \<Longrightarrow> ri_demand_restrict d J z = d z"
  unfolding ri_demand_restrict_def by simp

lemma ri_demand_ok_restrict:
  assumes ok: "ri_demand_ok G T d"
  shows "ri_demand_ok G T (ri_demand_restrict d J)"
proof -
  have fd: "finite (dom d)" by (rule ok[unfolded ri_demand_ok_def, THEN conjunct1])
  have dis: "dom d \<inter> dom T = {}"
    by (rule ok[unfolded ri_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have decl: "\<forall>z a. d z = Some a \<longrightarrow> (\<exists>D. G a = Some (RIValueKind D))"
    by (rule ok[unfolded ri_demand_ok_def, THEN conjunct2, THEN conjunct2])
  have sub: "dom (ri_demand_restrict d J) \<subseteq> dom d"
    unfolding ri_demand_restrict_dom by simp
  have fin: "finite (dom (ri_demand_restrict d J))"
    by (rule finite_subset, rule sub, rule fd)
  have dj: "dom (ri_demand_restrict d J) \<inter> dom T = {}"
    using sub dis by auto
  have at: "\<forall>z a. ri_demand_restrict d J z = Some a \<longrightarrow>
    (\<exists>D. G a = Some (RIValueKind D))"
  proof (intro allI impI)
    fix z a assume sel: "ri_demand_restrict d J z = Some a"
    have orig: "d z = Some a"
      using sel unfolding ri_demand_restrict_def by (cases "z \<in> J") auto
    show "\<exists>D. G a = Some (RIValueKind D)"
      using decl orig by blast
  qed
  show ?thesis unfolding ri_demand_ok_def
    by (rule conjI, rule fin, rule conjI, rule dj, rule at)
qed

lemma ri_demand_target_old:
  assumes absent: "z \<notin> dom d"
  shows "ri_demand_target G T d z = T z"
proof -
  have none: "d z = None" using absent unfolding dom_def by (cases "d z") auto
  show ?thesis unfolding ri_demand_target_def none by simp
qed

lemma ri_demand_target_new:
  assumes at: "d z = Some a" and dec: "G a = Some (RIValueKind D)"
  shows "ri_demand_target G T d z = Some D"
proof -
  have dim: "ri_value_dim_at G a = Some D" by (rule ri_value_dim_at_iff[THEN iffD2], rule dec)
  show ?thesis unfolding ri_demand_target_def at by (simp add: dim)
qed

lemma ri_demand_target_dom:
  assumes ok: "ri_demand_ok G T d"
  shows "dom (ri_demand_target G T d) = dom T \<union> dom d"
proof (rule set_eqI)
  fix z
  show "(z \<in> dom (ri_demand_target G T d)) = (z \<in> dom T \<union> dom d)"
  proof (cases "d z")
    case None
    then show ?thesis unfolding ri_demand_target_def dom_def by simp
  next
    case (Some a)
    have ex: "\<exists>D. G a = Some (RIValueKind D)"
      using ok Some unfolding ri_demand_ok_def by auto
    obtain D where dec: "G a = Some (RIValueKind D)" using ex by (elim exE)
    have new: "ri_demand_target G T d z = Some D"
      by (rule ri_demand_target_new, rule Some, rule dec)
    show ?thesis unfolding dom_def using new Some by simp
  qed
qed

lemma ri_demand_target_finite:
  assumes ok: "ri_demand_ok G T d" and ft: "finite (dom T)"
  shows "finite (dom (ri_demand_target G T d))"
proof -
  have fd: "finite (dom d)" by (rule ok[unfolded ri_demand_ok_def, THEN conjunct1])
  show ?thesis unfolding ri_demand_target_dom[OF ok] using ft fd by simp
qed

lemma ri_demand_target_extends:
  assumes ok: "ri_demand_ok G T d"
  shows "ri_ctx_extends T (ri_demand_target G T d)"
proof (unfold ri_ctx_extends_def, intro allI impI)
  fix z D assume dec: "T z = Some D"
  have z: "z \<in> dom T" using dec unfolding dom_def by simp
  have absent: "z \<notin> dom d" using ok z unfolding ri_demand_ok_def by auto
  show "ri_demand_target G T d z = Some D"
    by (rule trans, rule ri_demand_target_old, rule absent, rule dec)
qed

text \<open>Assignments are indexed by binders, not subjects. Different
indices with equal subjects can receive different admissible values.\<close>
definition ri_demand_assignment where
  "ri_demand_assignment G T d u \<longleftrightarrow>
    (\<forall>z a. d z = Some a \<longrightarrow>
      (\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T (u z) D))"

definition ri_demand_subst :: "ri_vvar set \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vvar \<Rightarrow> ri_value_expression" where
  "ri_demand_subst J u = (\<lambda>z. if z \<in> J then u z else RI_X z)"

lemma ri_demand_assignment_restrict:
  assumes a: "ri_demand_assignment G T d u"
  shows "ri_demand_assignment G T (ri_demand_restrict d J) u"
  using a unfolding ri_demand_assignment_def ri_demand_restrict_def by auto

lemma ri_demand_subst_empty:
  "ri_demand_subst {} u = RI_X"
  unfolding ri_demand_subst_def by (rule ext) simp

lemma ri_demand_subst_split:
  assumes dis: "J \<inter> E = {}"
  shows "ri_demand_subst (J \<union> E) u = (\<lambda>z. if z \<in> J then ri_demand_subst J u z else ri_demand_subst E u z)"
  unfolding ri_demand_subst_def by (rule ext) auto

text \<open>Partial discharge removes precisely J from the target context.
Payloads are typed at the original environment, so they cannot mention
any of the action binders. This is a typed simultaneous substitution,
not a sequence of textual replacements. J may be empty or full here.\<close>
lemma ri_demand_fill_map:
  assumes ok: "ri_demand_ok G T d" and ft: "finite (dom T)"
    and sub: "J \<subseteq> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d J) u"
  shows "ri_typed_vsubst (ri_demand_target G T d)
    (ri_demand_target G T (ri_demand_restrict d (dom d - J))) (ri_demand_subst J u)"
proof -
  let ?E = "ri_demand_restrict d (dom d - J)"
  let ?U = "ri_demand_target G T ?E"
  have eok: "ri_demand_ok G T ?E" by (rule ri_demand_ok_restrict, rule ok)
  have f: "finite (dom (ri_demand_target G T d))" by (rule ri_demand_target_finite, rule ok, rule ft)
  have fu: "finite (dom ?U)" by (rule ri_demand_target_finite, rule eok, rule ft)
  have ext: "ri_ctx_extends T ?U" by (rule ri_demand_target_extends, rule eok)
  show ?thesis unfolding ri_typed_vsubst_def
  proof (rule conjI, rule f, rule conjI, rule fu, intro allI impI)
    fix z D assume decl: "ri_demand_target G T d z = Some D"
    show "ri_value_adm ?U (ri_demand_subst J u z) D"
    proof (cases "z \<in> J")
      case True
      have mem: "z \<in> dom d" by (rule subsetD, rule sub, rule True)
      obtain a where at: "d z = Some a" using mem by (auto simp: dom_def)
      have sel: "ri_demand_restrict d J z = Some a"
        by (rule trans, rule ri_demand_restrict_at, rule True, rule at)
      have ex: "\<exists>F. G a = Some (RIValueKind F) \<and> ri_value_adm T (u z) F"
        using pay sel unfolding ri_demand_assignment_def by blast
      obtain F where kind: "G a = Some (RIValueKind F)" and adm: "ri_value_adm T (u z) F"
        using ex by (elim exE conjE)
      have n: "ri_demand_target G T d z = Some F"
        by (rule ri_demand_target_new, rule at, rule kind)
      have eq: "F = D" using decl n by simp
      have v: "ri_value_adm ?U (u z) F" by (rule ri_value_adm_weaken, rule adm, rule ext)
      have v': "ri_value_adm ?U (u z) D" by (fact v[unfolded eq])
      show ?thesis unfolding ri_demand_subst_def using True v' by simp
    next
      case False
      have same: "?E z = d z" using False unfolding ri_demand_restrict_def dom_def by (cases "d z") auto
      have d': "?U z = Some D" using decl unfolding ri_demand_target_def same by assumption
      have v: "ri_value_adm ?U (RI_X z) D" by (rule ri_value_adm.Var, rule d')
      show ?thesis unfolding ri_demand_subst_def using False v by simp
    qed
  qed
qed

lemma ri_demand_fill_total:
  fixes G :: "'d::fs ri_nctx"
  assumes ok: "ri_demand_ok G T d" and ft: "finite (dom T)" and fg: "finite (dom G)"
    and sub: "J \<subseteq> dom d" and pay: "ri_demand_assignment G T (ri_demand_restrict d J) u"
    and wf: "ri_proc_wf G (ri_demand_target G T d) P"
  shows "\<exists>Q. ri_proc_subst G (ri_demand_target G T d) G
    (ri_demand_target G T (ri_demand_restrict d (dom d - J))) id (ri_demand_subst J u) P Q"
proof -
  have n: "ri_typed_map G G id" by (rule ri_typed_map_id, rule fg)
  have v: "ri_typed_vsubst (ri_demand_target G T d)
    (ri_demand_target G T (ri_demand_restrict d (dom d - J))) (ri_demand_subst J u)"
    by (rule ri_demand_fill_map, rule ok, rule ft, rule sub, rule pay)
  have pair: "ri_subst_pair G (ri_demand_target G T d) G
    (ri_demand_target G T (ri_demand_restrict d (dom d - J))) id (ri_demand_subst J u)"
    unfolding ri_subst_pair_def by (rule conjI, rule n, rule v)
  show ?thesis by (rule ri_proc_subst_total, rule wf, rule pair)
qed

end
