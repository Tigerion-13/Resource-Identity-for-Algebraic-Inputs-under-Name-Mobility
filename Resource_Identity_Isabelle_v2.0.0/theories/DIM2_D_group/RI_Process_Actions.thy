theory RI_Process_Actions
  imports RI_Input_Full_Abstraction
begin

section \<open>Indexed Demand\<close>

(* Source theory: RI_Indexed_Demand (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Canonical Demand\<close>

(* Source theory: RI_Canonical_Demand (v1.1.0). Original body follows. *)

text \<open>Canonical boundary data. A resource is mapped to a fresh action
variable; distinct resources have distinct binders, including when their
subjects coincide. No resource is dropped when its coefficient vanishes.\<close>
lemma ri_finite_fresh_binders:
  fixes R :: "'r set" and F :: "ri_vvar set"
  assumes fin: "finite R" and ff: "finite F"
  shows "\<exists>z :: 'r \<Rightarrow> ri_vvar. inj_on z R \<and> z ` R \<inter> F = {}"
  using fin
proof (induction R rule: finite_induct)
  case empty
  show ?case by (rule exI[where x="\<lambda>_. undefined"], simp add: inj_on_def)
next
  case (insert r R)
  obtain z :: "'r \<Rightarrow> ri_vvar" where inj: "inj_on z R" and fr: "z ` R \<inter> F = {}"
    using insert.IH by (elim exE conjE)
  have fi: "finite (z ` R)" by (rule finite_imageI, rule insert.hyps(1))
  have forb: "finite (atom ` (F \<union> z ` R))" using ff fi by simp
  obtain y :: ri_vvar where fresh: "atom y \<notin> atom ` (F \<union> z ` R)"
    by (rule obtain_at_base[OF forb])
  have y: "y \<notin> F" "y \<notin> z ` R" using fresh by auto
  have r: "r \<notin> R" by (rule insert.hyps(2))
  let ?z = "z(r := y)"
  have ij: "inj_on ?z (insert r R)"
  proof (rule inj_onI)
    fix a b assume a: "a \<in> insert r R" and b: "b \<in> insert r R" and eq: "?z a = ?z b"
    show "a = b"
    proof (cases "a = r")
      case True
      show ?thesis
      proof (cases "b = r")
        case True with \<open>a = r\<close> show ?thesis by simp
      next
        case False
        have br: "b \<in> R" using b False by simp
        have ea: "?z a = y" using \<open>a = r\<close> by simp
        have eb: "?z b = z b" using False by simp
        have same: "y = z b" by (rule eq[unfolded ea eb])
        have mem: "z b \<in> z ` R" by (rule imageI, rule br)
        have "y \<in> z ` R" by (subst same, rule mem)
        with y(2) show ?thesis by contradiction
      qed
    next
      case False
      have ar: "a \<in> R" using a False by simp
      have ea: "?z a = z a" using False by simp
      show ?thesis
      proof (cases "b = r")
        case True
        have eb: "?z b = y" using True by simp
        have same: "z a = y" by (rule eq[unfolded ea eb])
        have mem: "z a \<in> z ` R" by (rule imageI, rule ar)
        have "y \<in> z ` R" by (subst same[symmetric], rule mem)
        with y(2) show ?thesis by contradiction
      next
        case False
        have br: "b \<in> R" using b False by simp
        have eb: "?z b = z b" using False by simp
        have same: "z a = z b" by (rule eq[unfolded ea eb])
        show ?thesis by (rule inj_onD, rule inj, rule same, rule ar, rule br)
      qed
    qed
  qed
  have tail: "?z ` R = z ` R"
  proof (rule image_cong, rule refl)
    fix a assume a: "a \<in> R"
    have ne: "a \<noteq> r" using a r by auto
    show "?z a = z a" using ne by simp
  qed
  have im: "?z ` insert r R = insert y (z ` R)"
    by (simp only: image_insert fun_upd_same tail)
  have dis: "?z ` insert r R \<inter> F = {}" unfolding im using fr y(1) by auto
  show ?case by (rule exI[where x="?z"], rule conjI, rule ij, rule dis)
qed

definition ri_canonical_demand :: "ri_discipline \<Rightarrow> ri_input \<Rightarrow> (ri_role set \<Rightarrow> ri_vvar) \<Rightarrow> ri_demand" where
  "ri_canonical_demand k e z = (\<lambda>x. if x \<in> z ` ri_resources k e
    then Some (ri_rho e (inv_into (ri_resources k e) z x)) else None)"

lemma ri_canonical_demand_dom:
  "dom (ri_canonical_demand k e z) = z ` ri_resources k e"
  unfolding ri_canonical_demand_def dom_def by auto

lemma ri_canonical_demand_at:
  assumes inj: "inj_on z (ri_resources k e)" and r: "r \<in> ri_resources k e"
  shows "ri_canonical_demand k e z (z r) = Some (ri_rho e r)"
proof -
  have mem: "z r \<in> z ` ri_resources k e" by (rule imageI, rule r)
  have inv: "inv_into (ri_resources k e) z (z r) = r"
    by (rule inv_into_f_f, rule inj, rule r)
  show ?thesis unfolding ri_canonical_demand_def by (simp only: mem if_True inv)
qed

lemma ri_canonical_demand_nonempty:
  "dom (ri_canonical_demand k e z) \<noteq> {}"
  unfolding ri_canonical_demand_dom using ri_resources_nonempty[of k e] by auto

lemma ri_canonical_demand_card:
  assumes inj: "inj_on z (ri_resources k e)"
  shows "card (dom (ri_canonical_demand k e z)) = card (ri_resources k e)"
  unfolding ri_canonical_demand_dom by (rule card_image, rule inj)

lemma ri_canonical_demand_subjects:
  assumes inj: "inj_on z (ri_resources k e)"
  shows "ri_demand_subjects (ri_canonical_demand k e z) = ri_input_names e"
proof (rule set_eqI)
  fix a
  show "(a \<in> ri_demand_subjects (ri_canonical_demand k e z)) = (a \<in> ri_input_names e)"
  proof
    assume m: "a \<in> ri_demand_subjects (ri_canonical_demand k e z)"
    obtain x where x: "ri_canonical_demand k e z x = Some a"
      using m unfolding ri_demand_subjects_def by (elim CollectE exE)
    have mem: "x \<in> dom (ri_canonical_demand k e z)" using x unfolding dom_def by simp
    obtain r where r: "r \<in> ri_resources k e" and xr: "x = z r"
      using mem unfolding ri_canonical_demand_dom by (elim imageE) simp
    have at: "ri_canonical_demand k e z (z r) = Some (ri_rho e r)"
      by (rule ri_canonical_demand_at, rule inj, rule r)
    have eq: "a = ri_rho e r" using x[unfolded xr] at by simp
    have "ri_rho e r \<in> ri_rho e ` ri_resources k e" by (rule imageI, rule r)
    then have "ri_rho e r \<in> ri_input_names e" by (simp only: ri_rho_image)
    then show "a \<in> ri_input_names e" unfolding eq by assumption
  next
    assume m: "a \<in> ri_input_names e"
    have mem: "a \<in> ri_rho e ` ri_resources k e" by (fact m[unfolded ri_rho_image[where e=e and k=k, symmetric]])
    obtain r where r: "r \<in> ri_resources k e" and ar: "a = ri_rho e r"
      using mem by (elim imageE) simp
    have at: "ri_canonical_demand k e z (z r) = Some (ri_rho e r)"
      by (rule ri_canonical_demand_at, rule inj, rule r)
    show "a \<in> ri_demand_subjects (ri_canonical_demand k e z)"
      unfolding ri_demand_subjects_def ar by (rule CollectI, rule exI[where x="z r"], rule at)
  qed
qed

lemma ri_canonical_resource_kind:
  assumes dim: "ri_input_dim G e D" and r: "r \<in> ri_resources k e"
  shows "\<exists>E. G (ri_rho e r) = Some (RIValueKind E)"
proof -
  have mem: "ri_rho e r \<in> ri_rho e ` ri_resources k e" by (rule imageI, rule r)
  have n: "ri_rho e r \<in> ri_input_names e" by (fact mem[unfolded ri_rho_image])
  have b: "ri_rho e r \<in> ri_value_base G"
    by (rule subsetD, rule ri_input_names_value_base, rule dim, rule n)
  show ?thesis using b unfolding ri_value_base_def by (rule CollectD)
qed

lemma ri_canonical_demand_ok:
  assumes dim: "ri_input_dim G e D" and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> dom T = {}"
  shows "ri_demand_ok G T (ri_canonical_demand k e z)"
proof -
  have fin: "finite (z ` ri_resources k e)" by (rule finite_imageI, rule ri_resources_finite)
  have at: "\<forall>x a. ri_canonical_demand k e z x = Some a \<longrightarrow> (\<exists>E. G a = Some (RIValueKind E))"
  proof (intro allI impI)
    fix x a assume at: "ri_canonical_demand k e z x = Some a"
    have mem: "x \<in> dom (ri_canonical_demand k e z)" using at unfolding dom_def by simp
    obtain r where r: "r \<in> ri_resources k e" and xr: "x = z r"
      using mem unfolding ri_canonical_demand_dom by (elim imageE) simp
    have n: "ri_canonical_demand k e z (z r) = Some (ri_rho e r)"
      by (rule ri_canonical_demand_at, rule inj, rule r)
    have eq: "a = ri_rho e r" using at[unfolded xr] n by simp
    show "\<exists>E. G a = Some (RIValueKind E)" unfolding eq
      by (rule ri_canonical_resource_kind, rule dim, rule r)
  qed
  show ?thesis unfolding ri_demand_ok_def ri_canonical_demand_dom
    by (rule conjI, rule fin, rule conjI, rule fr, rule at)
qed

lemma ri_canonical_demand_fresh_exists:
  fixes x :: ri_vvar and T :: "'d ri_vctx"
  assumes ft: "finite (dom T)"
  shows "\<exists>z. inj_on z (ri_resources k e) \<and>
    z ` ri_resources k e \<inter> insert x (dom T) = {}"
proof -
  have f: "finite (insert x (dom T))" using ft by simp
  show ?thesis
    by (rule ri_finite_fresh_binders[where R="ri_resources k e" and F="insert x (dom T)"],
        rule ri_resources_finite, rule f)
qed

lemma ri_canonical_aggregate_adm:
  assumes dim: "ri_input_dim G e D" and inj: "inj_on z (ri_resources k e)"
  shows "ri_value_adm (ri_demand_target G T (ri_canonical_demand k e z))
    (ri_aggregate k e (RI_X \<circ> z)) D"
proof (rule ri_aggregate_adm, rule dim)
  show "ri_payload_resources G (ri_demand_target G T (ri_canonical_demand k e z)) k e (RI_X \<circ> z)"
    unfolding ri_payload_resources_def
  proof (rule ballI)
    fix r assume r: "r \<in> ri_resources k e"
    have ex: "\<exists>E. G (ri_rho e r) = Some (RIValueKind E)"
      by (rule ri_canonical_resource_kind[where k=k], rule dim, rule r)
    obtain E where dec: "G (ri_rho e r) = Some (RIValueKind E)" using ex by (elim exE)
    have at: "ri_canonical_demand k e z (z r) = Some (ri_rho e r)"
      by (rule ri_canonical_demand_at, rule inj, rule r)
    have d: "ri_demand_target G T (ri_canonical_demand k e z) (z r) = Some E"
      by (rule ri_demand_target_new, rule at, rule dec)
    have adm: "ri_value_adm (ri_demand_target G T (ri_canonical_demand k e z)) (RI_X (z r)) E"
      by (rule ri_value_adm.Var, rule d)
    show "\<exists>E. G (ri_rho e r) = Some (RIValueKind E) \<and>
      ri_value_adm (ri_demand_target G T (ri_canonical_demand k e z)) ((RI_X \<circ> z) r) E"
      unfolding comp_apply by (rule exI[where x=E], rule conjI, rule dec, rule adm)
  qed
qed

text \<open>The V-In receive graph exists in the action target environment,
not the original value environment. Old variables retain their declarations;
only the input binder is replaced by the canonical aggregate.\<close>
lemma ri_canonical_receive_exists:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dim: "ri_input_dim G e D" and ft: "finite (dom T)"
    and inj: "inj_on z (ri_resources k e)"
    and fresh: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and wf: "ri_proc_wf G (T(x := Some D)) P"
  shows "\<exists>Q. ri_proc_subst G (T(x := Some D)) G
    (ri_demand_target G T (ri_canonical_demand k e z)) id
    (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
proof -
  let ?U = "ri_demand_target G T (ri_canonical_demand k e z)"
  let ?v = "ri_aggregate k e (RI_X \<circ> z)"
  have fin: "finite (dom G) \<and> finite (dom (T(x := Some D)))"
    by (rule ri_proc_wf_finite, rule wf)
  have fg: "finite (dom G)" by (rule fin[THEN conjunct1])
  have fr: "z ` ri_resources k e \<inter> dom T = {}" using fresh by auto
  have ok: "ri_demand_ok G T (ri_canonical_demand k e z)"
    by (rule ri_canonical_demand_ok, rule dim, rule inj, rule fr)
  have fu: "finite (dom ?U)" by (rule ri_demand_target_finite, rule ok, rule ft)
  have ext: "ri_ctx_extends T ?U" by (rule ri_demand_target_extends, rule ok)
  have adm: "ri_value_adm ?U ?v D" by (rule ri_canonical_aggregate_adm, rule dim, rule inj)
  have vals: "ri_typed_vsubst (T(x := Some D)) ?U (RI_X(x := ?v))"
    unfolding ri_typed_vsubst_def
  proof (rule conjI, rule fin[THEN conjunct2], rule conjI, rule fu, intro allI impI)
    fix y E assume dec: "(T(x := Some D)) y = Some E"
    show "ri_value_adm ?U ((RI_X(x := ?v)) y) E"
    proof (cases "y = x")
      case True
      have eq: "E = D" using dec True by simp
      show ?thesis using True adm unfolding eq by simp
    next
      case False
      have old: "T y = Some E" using dec False by simp
      have new: "?U y = Some E" by (rule ri_ctx_extends_at, rule ext, rule old)
      have v: "ri_value_adm ?U (RI_X y) E" by (rule ri_value_adm.Var, rule new)
      show ?thesis using False v by simp
    qed
  qed
  have names: "ri_typed_map G G id" by (rule ri_typed_map_id, rule fg)
  have pair: "ri_subst_pair G (T(x := Some D)) G ?U id (RI_X(x := ?v))"
    unfolding ri_subst_pair_def by (rule conjI, rule names, rule vals)
  show ?thesis by (rule ri_proc_subst_total, rule wf, rule pair)
qed


section \<open>Demand Providers\<close>

(* Source theory: RI_Demand_Providers (v1.1.0). Original body follows. *)

text \<open>Demand-Realization and Demand-Split. Only indices in dom d
are used. the is not a choice of provider: d is a partial function and
the selected index has a declaration. Lists are enumeration witnesses.\<close>
definition ri_demand_providers :: "ri_demand \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vvar list \<Rightarrow> 'd::fs ri_proc" where
  "ri_demand_providers d u zs = ri_test_list (\<lambda>z. RIPVOut (the (d z)) (u z)) zs"

lemma ri_demand_provider_wf:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_demand_assignment G T d u" and mem: "z \<in> dom d"
  shows "ri_proc_wf G T (RIPVOut (the (d z)) (u z))"
proof -
  obtain a where at: "d z = Some a" using mem by (auto simp: dom_def)
  have ex: "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T (u z) D"
    using pay at unfolding ri_demand_assignment_def by blast
  obtain D where dec: "G a = Some (RIValueKind D)" and adm: "ri_value_adm T (u z) D"
    using ex by (elim exE conjE)
  have w: "ri_proc_wf G T (RIPVOut a (u z))"
    by (rule ri_proc_wf.WFVOut, rule fg, rule ft, rule dec, rule adm)
  show ?thesis unfolding at using w by simp
qed

lemma ri_demand_providers_wf:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_demand_assignment G T d u" and sub: "set zs \<subseteq> dom d"
  shows "ri_proc_wf G T (ri_demand_providers d u zs)"
  unfolding ri_demand_providers_def
  by (rule ri_test_list_wf[where B="dom d"], rule fg, rule ft,
      rule ballI, rule ri_demand_provider_wf, rule fg, rule ft, rule pay, assumption, rule sub)

lemma ri_demand_providers_order:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_demand_assignment G T d u"
    and a: "distinct zs" and b: "distinct ws" and sets: "set zs = set ws"
    and sub: "set zs \<subseteq> dom d"
  shows "ri_sc G T (ri_demand_providers d u zs) (ri_demand_providers d u ws)"
  unfolding ri_demand_providers_def
  by (rule ri_test_list_order[where B="dom d"], rule fg, rule ft,
      rule ballI, rule ri_demand_provider_wf, rule fg, rule ft, rule pay, assumption,
      rule a, rule b, rule sets, rule sub)

lemma ri_demand_providers_restrict:
  assumes sub: "set zs \<subseteq> J"
  shows "ri_demand_providers (ri_demand_restrict d J) u zs = ri_demand_providers d u zs"
  using sub unfolding ri_demand_providers_def
proof (induction zs)
  case Nil show ?case by (simp only: ri_test_list.simps)
next
  case (Cons z zs)
  have z: "z \<in> J" using Cons.prems by simp
  have sub: "set zs \<subseteq> J" using Cons.prems by simp
  have at: "ri_demand_restrict d J z = d z" by (rule ri_demand_restrict_at, rule z)
  show ?case unfolding ri_test_list.simps at Cons.IH[OF sub] by (rule refl)
qed

lemma ri_demand_providers_partition:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_demand_assignment G T d u"
    and enum: "distinct zs" "set zs = dom d"
    and sel: "distinct js" "set js \<subseteq> dom d"
    and rem: "es = filter (\<lambda>z. z \<notin> set js) zs"
  shows "ri_sc G T (ri_demand_providers d u zs)
    (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js)
      (ri_demand_providers (ri_demand_restrict d (dom d - set js)) u es))"
    and "distinct es" and "set es = dom d - set js"
proof -
  let ?F = "\<lambda>z. RIPVOut (the (d z)) (u z) :: 'd ri_proc"
  have wf: "\<forall>z\<in>dom d. ri_proc_wf G T (?F z)"
    by (rule ballI, rule ri_demand_provider_wf, rule fg, rule ft, rule pay, assumption)
  have sc: "ri_sc G T (ri_test_list ?F zs) (RIPPar (ri_test_list ?F js) (ri_test_list ?F es))"
    by (rule ri_test_partition(1)[where B="dom d" and F="?F" and os=zs and xs=js and ys=es],
        rule fg, rule ft, rule wf, rule enum(1), rule enum(2), rule sel(1), rule sel(2), rule rem)
  have de: "distinct es" unfolding rem using enum(1) by simp
  have se0: "set es = set zs - set js" unfolding rem by auto
  have se: "set es = dom d - set js" by (fact se0[unfolded enum(2)])
  have j: "ri_demand_providers (ri_demand_restrict d (set js)) u js = (ri_demand_providers d u js :: 'd ri_proc)"
    by (rule ri_demand_providers_restrict, rule subset_refl)
  have e: "ri_demand_providers (ri_demand_restrict d (dom d - set js)) u es = (ri_demand_providers d u es :: 'd ri_proc)"
    by (rule ri_demand_providers_restrict, unfold se, rule subset_refl)
  have sc0: "ri_sc G T (ri_demand_providers d u zs)
    (RIPPar (ri_demand_providers d u js) (ri_demand_providers d u es))"
    unfolding ri_demand_providers_def by (fact sc)
  show "ri_sc G T (ri_demand_providers d u zs)
    (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js)
      (ri_demand_providers (ri_demand_restrict d (dom d - set js)) u es))"
    by (subst j, subst e, rule sc0)
  show "distinct es" by (rule de)
  show "set es = dom d - set js" by (rule se)
qed

lemma ri_canonical_provider_exact:
  assumes inj: "inj_on z (ri_resources k e)" and sub: "set rs \<subseteq> ri_resources k e"
  shows "ri_demand_providers (ri_canonical_demand k e z) u (map z rs) =
    (ri_provider_list e (u \<circ> z) rs :: 'd::fs ri_proc)"
  using sub unfolding ri_demand_providers_def
proof (induction rs)
  case Nil show ?case by (simp add: ri_test_list.simps ri_provider_list.simps)
next
  case (Cons r rs)
  have r: "r \<in> ri_resources k e" using Cons.prems by simp
  have sub: "set rs \<subseteq> ri_resources k e" using Cons.prems by simp
  have at: "ri_canonical_demand k e z (z r) = Some (ri_rho e r)"
    by (rule ri_canonical_demand_at, rule inj, rule r)
  have ml: "map z (r # rs) = z r # map z rs" by simp
  have tail: "ri_test_list (\<lambda>x. RIPVOut (the (ri_canonical_demand k e z x)) (u x)) (map z rs) =
    (ri_provider_list e (u \<circ> z) rs :: 'd ri_proc)" by (rule Cons.IH, rule sub)
  have hd: "(RIPVOut (the (ri_canonical_demand k e z (z r))) (u (z r)) :: 'd ri_proc) =
    RIPVOut (ri_rho e r) ((u \<circ> z) r)" using at by simp
  show ?case unfolding ml ri_test_list.simps ri_provider_list.simps
    by (simp only: hd tail)
qed


section \<open>Process Actions\<close>

(* Source theory: RI_Process_Actions (v1.1.0). Original body follows. *)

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

fun ri_action_wf :: "'d::ab_group_add ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_action \<Rightarrow> bool" where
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
