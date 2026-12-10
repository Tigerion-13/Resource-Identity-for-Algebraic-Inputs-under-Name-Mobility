theory RI_Guard_Transport
  imports RI_Guard_Semantics
begin

section \<open>Context Extension\<close>

(* Source theory: RI_Context_Extension (v1.1.0). Original body follows. *)

text \<open>Finite contexts, disjoint extension and binder lifting. Total HOL
  functions implement maps on the declared domain only. No injectivity of
  the original name map and no global finite-support assumption on maps.\<close>

lemma ri_ctx_support_exact:
  fixes C :: "'a::Nominal2_Base.at \<Rightarrow> 'b::pure option"
  assumes fin: "finite (dom C)"
  shows "supp C = atom ` dom C"
proof (rule subset_antisym)
  show "supp C \<subseteq> atom ` dom C" by (rule ri_ctx_support_bound[OF fin])
  show "atom ` dom C \<subseteq> supp C"
  proof (rule subsetI)
    fix a :: atom
    assume "a \<in> atom ` dom C"
    then obtain x :: 'a where x: "x \<in> dom C" and a: "a = atom x" by (elim imageE) auto
    show "a \<in> supp C"
    proof (rule ccontr)
      assume absent: "a \<notin> supp C"
      have fs: "finite (supp C)" by (rule ri_ctx_supp_finite[OF fin])
      have f: "finite (supp C \<union> atom ` dom C)" using fs fin by simp
      obtain y :: 'a where y: "atom y \<notin> supp C \<union> atom ` dom C"
        by (rule obtain_at_base[OF f])
      have frx: "atom x \<sharp> C" using absent unfolding a fresh_def by assumption
      have fry: "atom y \<sharp> C" using y unfolding fresh_def by simp
      have yn: "y \<notin> dom C" using y by auto
      let ?p = "(atom x \<rightleftharpoons> atom y)"
      have pc: "?p \<bullet> C = C" by (rule swap_fresh_fresh[OF frx fry])
      have px: "?p \<bullet> x = y"
        by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
      have at: "(?p \<bullet> C) (?p \<bullet> x) = C x" by (rule ri_ctx_perm_at)
      have "C y = C x" using at by (simp only: pc px)
      with x yn show False by (simp add: dom_def)
    qed
  qed
qed

lemma ri_ctx_fresh_iff:
  fixes C :: "'a::Nominal2_Base.at \<Rightarrow> 'b::pure option"
  assumes "finite (dom C)"
  shows "atom x \<sharp> C \<longleftrightarrow> x \<notin> dom C"
  by (auto simp: fresh_def ri_ctx_support_exact[OF assms])

lemma ri_ctx_update_perm:
  fixes C :: "'a::pt \<Rightarrow> 'b::pure option"
  shows "p \<bullet> (C(x := Some K)) = (p \<bullet> C)(p \<bullet> x := Some K)"
proof (rule ext)
  fix y :: 'a
  have at: "(p \<bullet> (C(x := Some K))) y = (C(x := Some K)) ((-p) \<bullet> y)"
    by (simp add: permute_fun_def permute_pure)
  have orig: "(p \<bullet> C) y = C ((-p) \<bullet> y)"
    by (simp add: permute_fun_def permute_pure)
  have eq: "((-p) \<bullet> y = x) = (y = p \<bullet> x)"
  proof
    assume h: "(-p) \<bullet> y = x"
    have "p \<bullet> ((-p) \<bullet> y) = p \<bullet> x" by (simp only: h)
    then show "y = p \<bullet> x" by simp
  next
    assume h: "y = p \<bullet> x"
    show "(-p) \<bullet> y = x" unfolding h by simp
  qed
  show "(p \<bullet> (C(x := Some K))) y = ((p \<bullet> C)(p \<bullet> x := Some K)) y"
    by (simp only: at orig fun_upd_apply eq)
qed

definition ri_ctx_extends :: "('a \<Rightarrow> 'b option) \<Rightarrow> ('a \<Rightarrow> 'b option) \<Rightarrow> bool" where
  "ri_ctx_extends C E \<longleftrightarrow> (\<forall>x K. C x = Some K \<longrightarrow> E x = Some K)"

lemma ri_ctx_extends_at:
  "ri_ctx_extends C E \<Longrightarrow> C x = Some K \<Longrightarrow> E x = Some K"
  by (simp add: ri_ctx_extends_def)

lemma ri_ctx_fresh_extend:
  assumes fresh: "x \<notin> dom C"
  shows "ri_ctx_extends C (C(x := Some K))"
proof (unfold ri_ctx_extends_def, intro allI impI)
  fix y L assume y: "C y = Some L"
  have "y \<noteq> x" using y fresh by (auto simp: dom_def)
  then show "(C(x := Some K)) y = Some L" using y by simp
qed

lemma ri_ctx_update_finite:
  assumes "finite (dom C)"
  shows "finite (dom (C(x := Some K)))"
  using assms by simp

lemma ri_value_adm_weaken:
  assumes adm: "ri_value_adm T v D" and ext: "ri_ctx_extends T U"
  shows "ri_value_adm U v D"
  using adm ext
proof (induction rule: ri_value_adm.induct)
  case (Var T x D)
  have "U x = Some D" by (rule ri_ctx_extends_at[OF Var.prems Var.hyps])
  then show ?case by (rule ri_value_adm.Var)
next
  case Lit show ?case by (rule ri_value_adm.Lit)
next
  case Add show ?case by (rule ri_value_adm.Add[OF Add.IH(1)[OF Add.prems] Add.IH(2)[OF Add.prems]])
next
  case Mul show ?case by (rule ri_value_adm.Mul[OF Mul.IH(1)[OF Mul.prems] Mul.IH(2)[OF Mul.prems]])
next
  case Neg show ?case by (rule ri_value_adm.Neg[OF Neg.IH[OF Neg.prems]])
qed

lemma ri_input_dim_weaken:
  assumes dim: "ri_input_dim G e D" and ext: "ri_ctx_extends G H"
  shows "ri_input_dim H e D"
  using dim ext
proof (induction rule: ri_input_dim.induct)
  case (Leaf G a D)
  have "H a = Some (RIValueKind D)" by (rule ri_ctx_extends_at[OF Leaf.prems Leaf.hyps])
  then show ?case by (rule ri_input_dim.Leaf)
next
  case Add show ?case by (rule ri_input_dim.Add[OF Add.IH(1)[OF Add.prems] Add.IH(2)[OF Add.prems]])
next
  case Mul show ?case by (rule ri_input_dim.Mul[OF Mul.IH(1)[OF Mul.prems] Mul.IH(2)[OF Mul.prems]])
next
  case Neg show ?case by (rule ri_input_dim.Neg[OF Neg.IH[OF Neg.prems]])
qed

lemma ri_typed_map_binder:
  fixes G H :: "'d ri_nctx"
  assumes typed: "ri_typed_map G H g"
      and src: "a \<notin> dom G" and dst: "b \<notin> dom H"
  shows "ri_typed_map (G(a := Some K)) (H(b := Some K)) (g(a := b))"
proof -
  from typed have fg: "finite (dom G)" and fh: "finite (dom H)"
    unfolding ri_typed_map_def by auto
  have f1: "finite (dom (G(a := Some K)))" by (rule ri_ctx_update_finite[OF fg])
  have f2: "finite (dom (H(b := Some K)))" by (rule ri_ctx_update_finite[OF fh])
  have at: "\<forall>x L. (G(a := Some K)) x = Some L \<longrightarrow>
      (H(b := Some K)) ((g(a := b)) x) = Some L"
  proof (intro allI impI)
    fix x L assume h: "(G(a := Some K)) x = Some L"
    show "(H(b := Some K)) ((g(a := b)) x) = Some L"
    proof (cases "x = a")
      case True with h show ?thesis by simp
    next
      case False
      have gx: "G x = Some L" using h False by simp
      have hx: "H (g x) = Some L" by (rule ri_typed_map_kind[OF typed gx])
      have nb: "g x \<noteq> b" using hx dst by (auto simp: dom_def)
      show ?thesis using False nb hx by simp
    qed
  qed
  show ?thesis unfolding ri_typed_map_def by (rule conjI[OF f1 conjI[OF f2 at]])
qed

lemma ri_typed_vsubst_binder:
  fixes T U :: "'d::ab_group_add ri_vctx"
  assumes typed: "ri_typed_vsubst T U s"
      and src: "x \<notin> dom T" and dst: "y \<notin> dom U"
  shows "ri_typed_vsubst (T(x := Some D)) (U(y := Some D)) (s(x := RI_X y))"
proof -
  from typed have ft: "finite (dom T)" and fu: "finite (dom U)"
    unfolding ri_typed_vsubst_def by auto
  have f1: "finite (dom (T(x := Some D)))" by (rule ri_ctx_update_finite[OF ft])
  have f2: "finite (dom (U(y := Some D)))" by (rule ri_ctx_update_finite[OF fu])
  have ext: "ri_ctx_extends U (U(y := Some D))" by (rule ri_ctx_fresh_extend[OF dst])
  have at: "\<forall>z E. (T(x := Some D)) z = Some E \<longrightarrow>
      ri_value_adm (U(y := Some D)) ((s(x := RI_X y)) z) E"
  proof (intro allI impI)
    fix z E assume h: "(T(x := Some D)) z = Some E"
    show "ri_value_adm (U(y := Some D)) ((s(x := RI_X y)) z) E"
    proof (cases "z = x")
      case True
      have e: "E = D" using h True by simp
      have v: "ri_value_adm (U(y := Some D)) (RI_X y) D"
        by (rule ri_value_adm.Var, simp)
      show ?thesis using v by (simp only: True e fun_upd_same)
    next
      case False
      have tz: "T z = Some E" using h False by simp
      have adm: "ri_value_adm U (s z) E" by (rule ri_typed_vsubst_at[OF typed tz])
      have adm': "ri_value_adm (U(y := Some D)) (s z) E" by (rule ri_value_adm_weaken[OF adm ext])
      show ?thesis using adm' False by simp
    qed
  qed
  show ?thesis unfolding ri_typed_vsubst_def by (rule conjI[OF f1 conjI[OF f2 at]])
qed

lemma ri_binder_image_fresh:
  assumes typed: "ri_typed_map G H g" and b: "b \<notin> dom H"
  shows "b \<notin> g ` dom G"
proof
  assume "b \<in> g ` dom G"
  then obtain a where a: "a \<in> dom G" and eq: "b = g a" by (elim imageE) auto
  from a obtain K where k: "G a = Some K" by (auto simp: dom_def)
  have "H (g a) = Some K" by (rule ri_typed_map_kind[OF typed k])
  with b show False unfolding eq by (simp add: dom_def)
qed

lemma ri_binder_value_fresh:
  assumes typed: "ri_typed_vsubst T U s" and x: "x \<in> dom T" and y: "y \<notin> dom U"
  shows "atom y \<sharp> s x"
proof -
  from x obtain D where d: "T x = Some D" by (auto simp: dom_def)
  have adm: "ri_value_adm U (s x) D" by (rule ri_typed_vsubst_at[OF typed d])
  have sub: "ri_expr_vars (s x) \<subseteq> dom U" by (rule ri_value_vars_declared[OF adm])
  show ?thesis unfolding ri_value_fresh using sub y by auto
qed


section \<open>Static Equivariance\<close>

(* Source theory: RI_Static_Equivariance (v1.1.0). Original body follows. *)

text \<open>Transport of the static judgements along a permutation, and its
  inverse. Finite contexts are retained as explicit hypotheses. The
  permutations here witness a special case of the general typed maps.\<close>

lemma ri_typed_map_perm:
  fixes G :: "'d ri_nctx"
  assumes fin: "finite (dom G)"
  shows "ri_typed_map G (p \<bullet> G) (\<lambda>a. p \<bullet> a)"
proof -
  have fp: "finite (dom (p \<bullet> G))" by (rule ri_ctx_perm_finite[OF fin])
  have at: "\<forall>a K. G a = Some K \<longrightarrow> (p \<bullet> G) (p \<bullet> a) = Some K"
    by (intro allI impI, simp only: ri_ctx_perm_at)
  show ?thesis unfolding ri_typed_map_def by (rule conjI[OF fin conjI[OF fp at]])
qed

lemma ri_typed_vsubst_perm:
  fixes T :: "'d::ab_group_add ri_vctx"
  assumes fin: "finite (dom T)"
  shows "ri_typed_vsubst T (p \<bullet> T) (\<lambda>x. RI_X (p \<bullet> x))"
proof -
  have fp: "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite[OF fin])
  have at: "\<forall>x D. T x = Some D \<longrightarrow> ri_value_adm (p \<bullet> T) (RI_X (p \<bullet> x)) D"
  proof (intro allI impI)
    fix x D assume h: "T x = Some D"
    show "ri_value_adm (p \<bullet> T) (RI_X (p \<bullet> x)) D"
      by (rule ri_value_adm.Var, simp only: ri_ctx_perm_at h)
  qed
  show ?thesis unfolding ri_typed_vsubst_def by (rule conjI[OF fin conjI[OF fp at]])
qed

lemma ri_value_subst_perm:
  fixes v :: ri_value_expression
  shows "ri_subst_expr (\<lambda>x. RI_X (p \<bullet> x)) id v = p \<bullet> v"
  by (induction v) (simp_all only: ri_subst_expr.simps ri_expr_perm id_apply)

lemma ri_vcond_subst_perm:
  fixes c :: ri_vcond
  shows "ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) c = p \<bullet> c"
proof -
  have at: "ri_vatom_subst (\<lambda>x. RI_X (p \<bullet> x)) a = p \<bullet> a"
    for a :: ri_vatom
  proof -
    obtain b v w where a: "a = (b,(v,w))" by (cases a) (auto split: prod.splits)
    show ?thesis unfolding a by (simp add: permute_prod.simps permute_pure ri_value_subst_perm)
  qed
  have funs: "(ri_vatom_subst (\<lambda>x. RI_X (p \<bullet> x)) :: ri_vatom \<Rightarrow> ri_vatom) =
      (\<lambda>a. p \<bullet> a)"
  proof (rule ext)
    fix a :: ri_vatom
    show "ri_vatom_subst (\<lambda>x. RI_X (p \<bullet> x)) a = p \<bullet> a"
      by (rule at)
  qed
  show ?thesis
    unfolding ri_vcond_subst_def permute_ri_guard_def funs by (rule refl)
qed

lemma ri_input_dim_perm_forward:
  assumes fin: "finite (dom G)" and d: "ri_input_dim G e D"
  shows "ri_input_dim (p \<bullet> G) (p \<bullet> e) D"
proof -
  have h: "ri_input_dim (p \<bullet> G) (ri_rename (\<lambda>a. p \<bullet> a) e) D"
    by (rule ri_input_dim_rename, rule d, rule ri_typed_map_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_rename_permutation])
qed
lemma ri_value_adm_perm_forward:
  assumes fin: "finite (dom T)" and d: "ri_value_adm T v D"
  shows "ri_value_adm (p \<bullet> T) (p \<bullet> v) D"
proof -
  have h: "ri_value_adm (p \<bullet> T) (ri_subst_expr (\<lambda>x. RI_X (p \<bullet> x)) id v) D"
    by (rule ri_value_adm_subst, rule d, rule ri_typed_vsubst_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_value_subst_perm])
qed
lemma ri_value_eq_perm_forward:
  assumes fin: "finite (dom T)" and d: "ri_value_eq T D v w"
  shows "ri_value_eq (p \<bullet> T) D (p \<bullet> v) (p \<bullet> w)"
proof -
  have h: "ri_value_eq (p \<bullet> T) D
      (ri_subst_expr (\<lambda>x. RI_X (p \<bullet> x)) id v)
      (ri_subst_expr (\<lambda>x. RI_X (p \<bullet> x)) id w)"
    by (rule ri_value_eq_subst, rule d, rule ri_typed_vsubst_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_value_subst_perm])
qed

lemma ri_ncond_wf_perm_forward:
  assumes fin: "finite (dom G)" and d: "ri_ncond_wf G c"
  shows "ri_ncond_wf (p \<bullet> G) (p \<bullet> c)"
proof -
  have h: "ri_ncond_wf (p \<bullet> G) (ri_ncond_rename (\<lambda>a. p \<bullet> a) c)"
    by (rule ri_ncond_wf_rename, rule d, rule ri_typed_map_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_ncond_rename_perm])
qed
lemma ri_vcond_wf_perm_forward:
  assumes fin: "finite (dom T)" and d: "ri_vcond_wf T c"
  shows "ri_vcond_wf (p \<bullet> T) (p \<bullet> c)"
proof -
  have h: "ri_vcond_wf (p \<bullet> T) (ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) c)"
    by (rule ri_vcond_wf_subst, rule d, rule ri_typed_vsubst_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_vcond_subst_perm])
qed
lemma ri_ncond_eq_perm_forward:
  assumes fin: "finite (dom G)" and d: "ri_ncond_eq G c d"
  shows "ri_ncond_eq (p \<bullet> G) (p \<bullet> c) (p \<bullet> d)"
proof -
  have h: "ri_ncond_eq (p \<bullet> G) (ri_ncond_rename (\<lambda>a. p \<bullet> a) c)
      (ri_ncond_rename (\<lambda>a. p \<bullet> a) d)"
    by (rule ri_ncond_eq_rename, rule d, rule ri_typed_map_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_ncond_rename_perm])
qed
lemma ri_vcond_eq_perm_forward:
  assumes fin: "finite (dom T)" and d: "ri_vcond_eq T c d"
  shows "ri_vcond_eq (p \<bullet> T) (p \<bullet> c) (p \<bullet> d)"
proof -
  have h: "ri_vcond_eq (p \<bullet> T) (ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) c)
      (ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) d)"
    by (rule ri_vcond_eq_subst, rule d, rule ri_typed_vsubst_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_vcond_subst_perm])
qed

lemma ri_input_dim_perm_iff:
  fixes G :: "'d::ab_group_add ri_nctx"
  assumes fin: "finite (dom G)"
  shows "ri_input_dim (p \<bullet> G) (p \<bullet> e) D \<longleftrightarrow> ri_input_dim G e D"
proof (rule iffI)
  assume h: "ri_input_dim (p \<bullet> G) (p \<bullet> e) D"
  have fp: "finite (dom (p \<bullet> G))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_input_dim ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> e)) D"
    by (rule ri_input_dim_perm_forward, rule fp, rule h)
  show "ri_input_dim G e D" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_input_dim G e D"
  show "ri_input_dim (p \<bullet> G) (p \<bullet> e) D" by (rule ri_input_dim_perm_forward, rule fin, rule h)
qed

lemma ri_value_adm_perm_iff:
  fixes T :: "'d::ab_group_add ri_vctx"
  assumes fin: "finite (dom T)"
  shows "ri_value_adm (p \<bullet> T) (p \<bullet> v) D \<longleftrightarrow> ri_value_adm T v D"
proof (rule iffI)
  assume h: "ri_value_adm (p \<bullet> T) (p \<bullet> v) D"
  have fp: "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_value_adm ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> v)) D"
    by (rule ri_value_adm_perm_forward, rule fp, rule h)
  show "ri_value_adm T v D" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_value_adm T v D"
  show "ri_value_adm (p \<bullet> T) (p \<bullet> v) D" by (rule ri_value_adm_perm_forward, rule fin, rule h)
qed

lemma ri_value_eq_perm_iff:
  fixes T :: "'d::ab_group_add ri_vctx"
  assumes fin: "finite (dom T)"
  shows "ri_value_eq (p \<bullet> T) D (p \<bullet> v) (p \<bullet> w) \<longleftrightarrow> ri_value_eq T D v w"
proof (rule iffI)
  assume h: "ri_value_eq (p \<bullet> T) D (p \<bullet> v) (p \<bullet> w)"
  have fp: "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_value_eq ((-p) \<bullet> (p \<bullet> T)) D ((-p) \<bullet> (p \<bullet> v)) ((-p) \<bullet> (p \<bullet> w))"
    by (rule ri_value_eq_perm_forward, rule fp, rule h)
  show "ri_value_eq T D v w" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_value_eq T D v w"
  show "ri_value_eq (p \<bullet> T) D (p \<bullet> v) (p \<bullet> w)" by (rule ri_value_eq_perm_forward, rule fin, rule h)
qed

lemma ri_ncond_wf_perm_iff:
  fixes G :: "'d ri_nctx"
  assumes fin: "finite (dom G)"
  shows "ri_ncond_wf (p \<bullet> G) (p \<bullet> c) \<longleftrightarrow> ri_ncond_wf G c"
proof (rule iffI)
  assume h: "ri_ncond_wf (p \<bullet> G) (p \<bullet> c)"
  have fp: "finite (dom (p \<bullet> G))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_ncond_wf ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> c))"
    by (rule ri_ncond_wf_perm_forward, rule fp, rule h)
  show "ri_ncond_wf G c" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_ncond_wf G c"
  show "ri_ncond_wf (p \<bullet> G) (p \<bullet> c)" by (rule ri_ncond_wf_perm_forward, rule fin, rule h)
qed

lemma ri_vcond_wf_perm_iff:
  fixes T :: "'d::ab_group_add ri_vctx"
  assumes fin: "finite (dom T)"
  shows "ri_vcond_wf (p \<bullet> T) (p \<bullet> c) \<longleftrightarrow> ri_vcond_wf T c"
proof (rule iffI)
  assume h: "ri_vcond_wf (p \<bullet> T) (p \<bullet> c)"
  have fp: "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_vcond_wf ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> c))"
    by (rule ri_vcond_wf_perm_forward, rule fp, rule h)
  show "ri_vcond_wf T c" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_vcond_wf T c"
  show "ri_vcond_wf (p \<bullet> T) (p \<bullet> c)" by (rule ri_vcond_wf_perm_forward, rule fin, rule h)
qed

lemma ri_ncond_eq_perm_iff:
  fixes G :: "'d ri_nctx"
  assumes fin: "finite (dom G)"
  shows "ri_ncond_eq (p \<bullet> G) (p \<bullet> c) (p \<bullet> d) \<longleftrightarrow> ri_ncond_eq G c d"
proof (rule iffI)
  assume h: "ri_ncond_eq (p \<bullet> G) (p \<bullet> c) (p \<bullet> d)"
  have fp: "finite (dom (p \<bullet> G))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_ncond_eq ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> c)) ((-p) \<bullet> (p \<bullet> d))"
    by (rule ri_ncond_eq_perm_forward, rule fp, rule h)
  show "ri_ncond_eq G c d" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_ncond_eq G c d"
  show "ri_ncond_eq (p \<bullet> G) (p \<bullet> c) (p \<bullet> d)" by (rule ri_ncond_eq_perm_forward, rule fin, rule h)
qed

lemma ri_vcond_eq_perm_iff:
  fixes T :: "'d::ab_group_add ri_vctx"
  assumes fin: "finite (dom T)"
  shows "ri_vcond_eq (p \<bullet> T) (p \<bullet> c) (p \<bullet> d) \<longleftrightarrow> ri_vcond_eq T c d"
proof (rule iffI)
  assume h: "ri_vcond_eq (p \<bullet> T) (p \<bullet> c) (p \<bullet> d)"
  have fp: "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_vcond_eq ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> c)) ((-p) \<bullet> (p \<bullet> d))"
    by (rule ri_vcond_eq_perm_forward, rule fp, rule h)
  show "ri_vcond_eq T c d" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_vcond_eq T c d"
  show "ri_vcond_eq (p \<bullet> T) (p \<bullet> c) (p \<bullet> d)" by (rule ri_vcond_eq_perm_forward, rule fin, rule h)
qed


section \<open>Guard Transport\<close>

(* Source theory: RI_Guard_Transport (v1.1.0). Original body follows. *)

text \<open>Verdict transport, and finite-context extension. The name
  verdict is invariant under bijections, not under arbitrary name maps.\<close>

lemma ri_nsat_id_perm:
  fixes c :: ri_ncond
  shows "ri_nsat id (p \<bullet> c) = ri_nsat id c"
  unfolding ri_nsat_def
  by (induction c) (auto simp: permute_prod.simps)

lemma ri_nverdict_perm:
  "ri_nverdict (p \<bullet> G) (p \<bullet> c) = ri_nverdict G c"
  unfolding ri_nverdict_def ri_nsat_id_perm by (rule refl)

lemma ri_vverdict_true_perm_forward:
  assumes fin: "finite (dom T)" and h: "ri_vverdict T c = RITrue"
  shows "ri_vverdict (p \<bullet> T) (p \<bullet> c) = RITrue"
proof -
  have tr: "ri_vverdict (p \<bullet> T) (ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) c) = RITrue"
    by (rule ri_vverdict_true_subst, rule h, rule ri_typed_vsubst_perm, rule fin)
  show ?thesis by (rule tr[unfolded ri_vcond_subst_perm])
qed
lemma ri_vverdict_false_perm_forward:
  assumes fin: "finite (dom T)" and h: "ri_vverdict T c = RIFalse"
  shows "ri_vverdict (p \<bullet> T) (p \<bullet> c) = RIFalse"
proof -
  have fl: "ri_vverdict (p \<bullet> T) (ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) c) = RIFalse"
    by (rule ri_vverdict_false_subst, rule h, rule ri_typed_vsubst_perm, rule fin)
  show ?thesis by (rule fl[unfolded ri_vcond_subst_perm])
qed

lemma ri_vverdict_perm:
  assumes fin: "finite (dom T)"
  shows "ri_vverdict (p \<bullet> T) (p \<bullet> c) = ri_vverdict T c"
proof (cases "ri_vverdict T c")
  case RITrue
  have "ri_vverdict (p \<bullet> T) (p \<bullet> c) = RITrue"
    by (rule ri_vverdict_true_perm_forward, rule fin, rule RITrue)
  then show ?thesis using RITrue by simp
next
  case RIFalse
  have "ri_vverdict (p \<bullet> T) (p \<bullet> c) = RIFalse"
    by (rule ri_vverdict_false_perm_forward, rule fin, rule RIFalse)
  then show ?thesis using RIFalse by simp
next
  case RIUnknown
  note orig = RIUnknown
  have fp: "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite[OF fin])
  show ?thesis
  proof (cases "ri_vverdict (p \<bullet> T) (p \<bullet> c)")
    case RITrue
    have inverse_step: "ri_vverdict ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> c)) = RITrue"
      by (rule ri_vverdict_true_perm_forward, rule fp, rule RITrue)
    have "ri_vverdict T c = RITrue" using inverse_step by (simp only: permute_minus_cancel)
    with orig show ?thesis by simp
  next
    case RIFalse
    have inverse_step: "ri_vverdict ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> c)) = RIFalse"
      by (rule ri_vverdict_false_perm_forward, rule fp, rule RIFalse)
    have "ri_vverdict T c = RIFalse" using inverse_step by (simp only: permute_minus_cancel)
    with orig show ?thesis by simp
  next
    case RIUnknown
    show ?thesis using orig RIUnknown by simp
  qed
qed

lemma ri_typed_map_extension:
  assumes fg: "finite (dom G)" and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
  shows "ri_typed_map G H id"
  using fg fh ext by (simp add: ri_typed_map_def ri_ctx_extends_def)

lemma ri_typed_vsubst_extension:
  fixes T U :: "'d::ab_group_add ri_vctx"
  assumes ft: "finite (dom T)" and fu: "finite (dom U)" and ext: "ri_ctx_extends T U"
  shows "ri_typed_vsubst T U RI_X"
proof -
  have at: "\<forall>x D. T x = Some D \<longrightarrow> ri_value_adm U (RI_X x) D"
  proof (intro allI impI)
    fix x D assume d: "T x = Some D"
    show "ri_value_adm U (RI_X x) D"
      by (rule ri_value_adm.Var, rule ri_ctx_extends_at[OF ext d])
  qed
  show ?thesis unfolding ri_typed_vsubst_def by (rule conjI[OF ft conjI[OF fu at]])
qed

lemma ri_value_subst_identity [simp]:
  fixes v :: ri_value_expression
  shows "ri_subst_expr RI_X id v = v"
  by (induction v) (simp_all only: ri_subst_expr.simps id_apply)
lemma ri_ncond_rename_identity [simp]: "ri_ncond_rename id c = c"
  unfolding ri_ncond_rename_def
  by (induction c) (auto split: prod.splits)
lemma ri_vcond_subst_identity [simp]: "ri_vcond_subst RI_X c = c"
  unfolding ri_vcond_subst_def
  by (induction c) (auto split: prod.splits)

lemma ri_ncond_eq_weaken:
  assumes fg: "finite (dom G)" and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
      and eq: "ri_ncond_eq G c d"
  shows "ri_ncond_eq H c d"
proof -
  have m: "ri_typed_map G H id" by (rule ri_typed_map_extension[OF fg fh ext])
  have h: "ri_ncond_eq H (ri_ncond_rename id c) (ri_ncond_rename id d)"
    by (rule ri_ncond_eq_rename[OF eq m])
  show ?thesis by (rule h[unfolded ri_ncond_rename_identity])
qed
lemma ri_vcond_eq_weaken:
  assumes ft: "finite (dom T)" and fu: "finite (dom U)" and ext: "ri_ctx_extends T U"
      and eq: "ri_vcond_eq T c d"
  shows "ri_vcond_eq U c d"
proof -
  have m: "ri_typed_vsubst T U RI_X" by (rule ri_typed_vsubst_extension[OF ft fu ext])
  have h: "ri_vcond_eq U (ri_vcond_subst RI_X c) (ri_vcond_subst RI_X d)"
    by (rule ri_vcond_eq_subst[OF eq m])
  show ?thesis by (rule h[unfolded ri_vcond_subst_identity])
qed


lemma ri_ncond_wf_weaken:
  assumes fg: "finite (dom G)" and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
      and wf: "ri_ncond_wf G c"
  shows "ri_ncond_wf H c"
proof -
  have m: "ri_typed_map G H id" by (rule ri_typed_map_extension[OF fg fh ext])
  have h: "ri_ncond_wf H (ri_ncond_rename id c)"
    by (rule ri_ncond_wf_rename[OF wf m])
  show ?thesis by (rule h[unfolded ri_ncond_rename_identity])
qed
lemma ri_vcond_wf_weaken:
  assumes ft: "finite (dom T)" and fu: "finite (dom U)" and ext: "ri_ctx_extends T U"
      and wf: "ri_vcond_wf T c"
  shows "ri_vcond_wf U c"
proof -
  have m: "ri_typed_vsubst T U RI_X" by (rule ri_typed_vsubst_extension[OF ft fu ext])
  have h: "ri_vcond_wf U (ri_vcond_subst RI_X c)"
    by (rule ri_vcond_wf_subst[OF wf m])
  show ?thesis by (rule h[unfolded ri_vcond_subst_identity])
qed
lemma ri_value_eq_weaken:
  assumes ft: "finite (dom T)" and fu: "finite (dom U)" and ext: "ri_ctx_extends T U"
      and eq: "ri_value_eq T D v w"
  shows "ri_value_eq U D v w"
proof -
  have m: "ri_typed_vsubst T U RI_X" by (rule ri_typed_vsubst_extension[OF ft fu ext])
  have h: "ri_value_eq U D (ri_subst_expr RI_X id v) (ri_subst_expr RI_X id w)"
    by (rule ri_value_eq_subst[OF eq m])
  show ?thesis by (rule h[unfolded ri_value_subst_identity])
qed

end
