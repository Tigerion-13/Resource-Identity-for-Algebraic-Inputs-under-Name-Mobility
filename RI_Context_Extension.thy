theory RI_Context_Extension
  imports RI_Guard_Semantics
begin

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
  fixes T U :: "'d ri_vctx"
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

end
