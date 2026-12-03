theory RI_Canonical_Demand
  imports RI_Indexed_Demand
begin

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
  fixes G :: "'d::fs ri_nctx"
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

end
