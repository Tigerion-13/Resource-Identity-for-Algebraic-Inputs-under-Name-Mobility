theory RI_Substitution_Maps
  imports RI_Process_Scope
begin

text \<open>Simultaneous name and value maps are typed only on the declared
  finite domains. No injectivity or finite support of the total HOL maps
  is assumed. The two binder lifts change exactly one component.\<close>

definition ri_subst_pair :: "'d ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> bool" where
  "ri_subst_pair G T H U g s \<longleftrightarrow> ri_typed_map G H g \<and> ri_typed_vsubst T U s"

lemma ri_subst_pair_name:
  "ri_subst_pair G T H U g s \<Longrightarrow> ri_typed_map G H g"
  unfolding ri_subst_pair_def by (rule conjunct1)
lemma ri_subst_pair_value:
  "ri_subst_pair G T H U g s \<Longrightarrow> ri_typed_vsubst T U s"
  unfolding ri_subst_pair_def by (rule conjunct2)
lemma ri_subst_pair_finite:
  assumes p: "ri_subst_pair G T H U g s"
  shows "finite (dom G)" and "finite (dom T)" and "finite (dom H)" and "finite (dom U)"
  using p unfolding ri_subst_pair_def ri_typed_map_def ri_typed_vsubst_def by auto

lemma ri_subst_pair_name_lift:
  assumes p: "ri_subst_pair G T H U g s"
    and a: "a \<notin> dom G" and b: "b \<notin> dom H"
  shows "ri_subst_pair (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s"
proof -
  have n: "ri_typed_map (G(a := Some K)) (H(b := Some K)) (g(a := b))"
    by (rule ri_typed_map_binder, rule ri_subst_pair_name[OF p], rule a, rule b)
  have v: "ri_typed_vsubst T U s" by (rule ri_subst_pair_value[OF p])
  show ?thesis unfolding ri_subst_pair_def by (rule conjI[OF n v])
qed
lemma ri_subst_pair_value_lift:
  assumes p: "ri_subst_pair G T H U g s"
    and x: "x \<notin> dom T" and y: "y \<notin> dom U"
  shows "ri_subst_pair G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y))"
proof -
  have n: "ri_typed_map G H g" by (rule ri_subst_pair_name[OF p])
  have v: "ri_typed_vsubst (T(x := Some D)) (U(y := Some D)) (s(x := RI_X y))"
    by (rule ri_typed_vsubst_binder, rule ri_subst_pair_value[OF p], rule x, rule y)
  show ?thesis unfolding ri_subst_pair_def by (rule conjI[OF n v])
qed

lemma ri_subst_fresh_decl:
  fixes C :: "'a::Nominal2_Base.at \<Rightarrow> 'b option"
  assumes fin: "finite (dom C)"
  shows "\<exists>x. x \<notin> dom C"
proof -
  have f: "finite (atom ` dom C)" using fin by (rule finite_imageI)
  obtain x :: 'a where x: "atom x \<notin> atom ` dom C"
    by (rule obtain_at_base[OF f])
  have absent: "x \<notin> dom C" using x by auto
  show ?thesis
    by (rule exI[where x = x], rule absent)
qed

lemma ri_typed_vsubst_id:
  fixes T :: "'d ri_vctx"
  assumes fin: "finite (dom T)"
  shows "ri_typed_vsubst T T RI_X"
proof -
  have ext: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show ?thesis by (rule ri_typed_vsubst_extension, rule fin, rule fin, rule ext)
qed
lemma ri_subst_pair_id:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
  shows "ri_subst_pair G T G T id RI_X"
proof -
  have n: "ri_typed_map G G id" by (rule ri_typed_map_id[OF fg])
  have v: "ri_typed_vsubst T T RI_X" by (rule ri_typed_vsubst_id[OF ft])
  show ?thesis unfolding ri_subst_pair_def by (rule conjI[OF n v])
qed

text \<open>Single communication substitutions. The received name may
  coincide with an already declared name, and its kind is arbitrary.\<close>
lemma ri_name_receive_map:
  fixes G :: "'d ri_nctx"
  assumes fin: "finite (dom G)" and fresh: "a \<notin> dom G"
    and decl: "G b = Some K"
  shows "ri_typed_map (G(a := Some K)) G (id(a := b))"
proof -
  have f: "finite (dom (G(a := Some K)))" by (rule ri_ctx_update_finite[OF fin])
  have at: "\<forall>x L. (G(a := Some K)) x = Some L \<longrightarrow> G ((id(a := b)) x) = Some L"
  proof (intro allI impI)
    fix x L assume h: "(G(a := Some K)) x = Some L"
    show "G ((id(a := b)) x) = Some L"
    proof (cases "x = a")
      case True
      have eq: "L = K" using h True by simp
      show ?thesis using decl True eq by simp
    next
      case False
      show ?thesis using h False by simp
    qed
  qed
  show ?thesis unfolding ri_typed_map_def by (rule conjI[OF f conjI[OF fin at]])
qed
lemma ri_value_receive_map:
  fixes T :: "'d ri_vctx"
  assumes fin: "finite (dom T)" and fresh: "x \<notin> dom T"
    and adm: "ri_value_adm T v D"
  shows "ri_typed_vsubst (T(x := Some D)) T (RI_X(x := v))"
proof -
  have f: "finite (dom (T(x := Some D)))" by (rule ri_ctx_update_finite[OF fin])
  have at: "\<forall>y E. (T(x := Some D)) y = Some E \<longrightarrow> ri_value_adm T ((RI_X(x := v)) y) E"
  proof (intro allI impI)
    fix y E assume h: "(T(x := Some D)) y = Some E"
    show "ri_value_adm T ((RI_X(x := v)) y) E"
    proof (cases "y = x")
      case True
      have eq: "E = D" using h True by simp
      show ?thesis using adm True eq by simp
    next
      case False
      have dec: "T y = Some E" using h False by simp
      have av: "ri_value_adm T (RI_X y) E" by (rule ri_value_adm.Var, rule dec)
      show ?thesis using av False by simp
    qed
  qed
  show ?thesis unfolding ri_typed_vsubst_def by (rule conjI[OF f conjI[OF fin at]])
qed

end
