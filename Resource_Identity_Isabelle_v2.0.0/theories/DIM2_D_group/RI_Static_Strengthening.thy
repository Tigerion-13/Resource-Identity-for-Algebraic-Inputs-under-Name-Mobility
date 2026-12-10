theory RI_Static_Strengthening
  imports RI_Substitution_Composition_Properties
begin

text \<open>Agreement on the actual syntactic support. No semantic
  cancellation of variables is used. The atom set may contain other sorts.\<close>
definition ri_ctx_on :: "('a::at_base \<Rightarrow> 'b option) \<Rightarrow> ('a \<Rightarrow> 'b option) \<Rightarrow> atom set \<Rightarrow> bool" where
  "ri_ctx_on C E S \<longleftrightarrow> (\<forall>x. atom x \<in> S \<longrightarrow> C x = E x)"

lemma ri_ctx_on_at:
  "ri_ctx_on C E S \<Longrightarrow> atom x \<in> S \<Longrightarrow> C x = E x"
  unfolding ri_ctx_on_def by auto
lemma ri_ctx_on_mono:
  "ri_ctx_on C E S \<Longrightarrow> A \<subseteq> S \<Longrightarrow> ri_ctx_on C E A"
  unfolding ri_ctx_on_def by auto
lemma ri_ctx_on_left:
  "ri_ctx_on C E (A \<union> B) \<Longrightarrow> ri_ctx_on C E A"
  by (rule ri_ctx_on_mono, assumption, rule Un_upper1)
lemma ri_ctx_on_right:
  "ri_ctx_on C E (A \<union> B) \<Longrightarrow> ri_ctx_on C E B"
  by (rule ri_ctx_on_mono, assumption, rule Un_upper2)
lemma ri_ctx_on_update:
  "ri_ctx_on C E (S - {atom x}) \<Longrightarrow> ri_ctx_on (C(x := Some K)) (E(x := Some K)) S"
  unfolding ri_ctx_on_def by auto
lemma ri_ctx_extends_dom:
  "ri_ctx_extends C E \<Longrightarrow> dom C \<subseteq> dom E"
  unfolding ri_ctx_extends_def dom_def by auto
lemma ri_ctx_extends_finite_small:
  "ri_ctx_extends C E \<Longrightarrow> finite (dom E) \<Longrightarrow> finite (dom C)"
  by (rule finite_subset, rule ri_ctx_extends_dom, assumption, assumption)
lemma ri_ctx_extends_update_same:
  "ri_ctx_extends C E \<Longrightarrow> ri_ctx_extends (C(x := Some K)) (E(x := Some K))"
  unfolding ri_ctx_extends_def by auto
lemma ri_ctx_extends_absent_small:
  assumes ext: "ri_ctx_extends C E" and absent: "x \<notin> dom E"
  shows "x \<notin> dom C"
proof
  assume m: "x \<in> dom C"
  have "x \<in> dom E" by (rule subsetD[OF ri_ctx_extends_dom[OF ext] m])
  then show False by (rule notE[OF absent])
qed
lemma ri_ctx_on_restrict:
  fixes C E :: "'a::at_base \<Rightarrow> 'b option"
  assumes ext: "ri_ctx_extends E C" and sub: "S \<inter> range (atom :: 'a::at_base \<Rightarrow> atom) \<subseteq> atom ` dom E"
  shows "ri_ctx_on C E S"
proof (unfold ri_ctx_on_def, intro allI impI)
  fix x :: 'a assume mem: "atom x \<in> S"
  have inside: "atom x \<in> S \<inter> range (atom :: 'a \<Rightarrow> atom)"
    by (rule IntI, rule mem, rule rangeI)
  have m: "atom x \<in> atom ` dom E" by (rule subsetD[OF sub inside])
  have d: "x \<in> dom E" using m by auto
  obtain K where k: "E x = Some K" using d by (auto simp: dom_def)
  have "C x = Some K" by (rule ri_ctx_extends_at[OF ext k])
  then show "C x = E x" unfolding k .
qed

lemma ri_input_supp_add_local: "supp (RIAdd e f) = supp e \<union> supp f"
  by (simp add: ri_input.supp supp_Pair)
lemma ri_input_supp_mul_local: "supp (RIMul e f) = supp e \<union> supp f"
  by (simp add: ri_input.supp supp_Pair)
lemma ri_input_supp_neg_local: "supp (RINeg e) = supp e"
  by (simp add: ri_input.supp)

lemma ri_value_supp_add_local:
  fixes v w :: ri_value_expression
  shows "supp (RI_Plus v w) = supp v \<union> supp w"
  by (simp only: ri_value_support ri_expr_vars.simps image_Un)
lemma ri_value_supp_mul_local:
  fixes v w :: ri_value_expression
  shows "supp (RI_Times v w) = supp v \<union> supp w"
  by (simp only: ri_value_support ri_expr_vars.simps image_Un)
lemma ri_value_supp_neg_local:
  fixes v :: ri_value_expression
  shows "supp (RI_Minus v) = supp v"
  by (simp only: ri_value_support ri_expr_vars.simps)

lemma ri_input_dim_local:
  assumes dim: "ri_input_dim G e D" and ag: "ri_ctx_on G H (supp e)"
  shows "ri_input_dim H e D"
  using dim ag
proof (induction rule: ri_input_dim.induct)
  case (Leaf G a D)
  have eq: "G a = H a" by (rule ri_ctx_on_at[OF Leaf.prems], simp add: ri_input.supp supp_at_base)
  show ?case by (rule ri_input_dim.Leaf, rule Leaf.hyps[unfolded eq])
next
  case Add
  note ag = Add.prems[unfolded ri_input_supp_add_local]
  show ?case by (rule ri_input_dim.Add, rule Add.IH(1), rule ri_ctx_on_left[OF ag],
      rule Add.IH(2), rule ri_ctx_on_right[OF ag])
next
  case Mul
  note ag = Mul.prems[unfolded ri_input_supp_mul_local]
  show ?case by (rule ri_input_dim.Mul, rule Mul.IH(1), rule ri_ctx_on_left[OF ag],
      rule Mul.IH(2), rule ri_ctx_on_right[OF ag])
next
  case Neg
  show ?case by (rule ri_input_dim.Neg, rule Neg.IH, rule Neg.prems[unfolded ri_input_supp_neg_local])
qed

lemma ri_value_adm_local:
  assumes adm: "ri_value_adm T v D" and ag: "ri_ctx_on T U (supp v)"
  shows "ri_value_adm U v D"
  using adm ag
proof (induction rule: ri_value_adm.induct)
  case (Var T x D)
  have eq: "T x = U x" by (rule ri_ctx_on_at[OF Var.prems], simp add: ri_value_support)
  show ?case by (rule ri_value_adm.Var, rule Var.hyps[unfolded eq])
next
  case Lit show ?case by (rule ri_value_adm.Lit)
next
  case Add
  note ag = Add.prems[unfolded ri_value_supp_add_local]
  show ?case by (rule ri_value_adm.Add, rule Add.IH(1),
    rule ri_ctx_on_left[OF ag], rule Add.IH(2), rule ri_ctx_on_right[OF ag])
next
  case Mul
  note ag = Mul.prems[unfolded ri_value_supp_mul_local]
  show ?case by (rule ri_value_adm.Mul, rule Mul.IH(1),
    rule ri_ctx_on_left[OF ag], rule Mul.IH(2), rule ri_ctx_on_right[OF ag])
next
  case Neg
  show ?case by (rule ri_value_adm.Neg, rule Neg.IH,
    rule Neg.prems[unfolded ri_value_supp_neg_local])
qed

lemma ri_ncond_wf_local:
  assumes wf: "ri_ncond_wf G c" and ag: "ri_ctx_on G H (supp c)"
  shows "ri_ncond_wf H c"
proof (unfold ri_ncond_wf_def, rule ballI)
  fix a :: "ri_name \<times> ri_name" assume mem: "a \<in> ri_guard_atoms c"
  have aw: "ri_natom_wf G a" by (rule bspec[OF wf[unfolded ri_ncond_wf_def] mem])
  have sub: "supp a \<subseteq> supp c" unfolding ri_guard_support
    by (rule UN_upper[OF mem])
  have loc: "ri_ctx_on G H (supp a)" by (rule ri_ctx_on_mono[OF ag sub])
  obtain n m where a: "a = (n,m)" by (cases a) auto
  have n: "G n = H n" by (rule ri_ctx_on_at[OF loc], simp add: a supp_Pair supp_at_base)
  have m: "G m = H m" by (rule ri_ctx_on_at[OF loc], simp add: a supp_Pair supp_at_base)
  show "ri_natom_wf H a" using aw unfolding a ri_natom_wf.simps n m .
qed

lemma ri_vcond_wf_local:
  assumes wf: "ri_vcond_wf T c" and ag: "ri_ctx_on T U (supp c)"
  shows "ri_vcond_wf U c"
proof (unfold ri_vcond_wf_def, rule ballI)
  fix a :: ri_vatom assume mem: "a \<in> ri_guard_atoms c"
  have aw: "ri_vatom_wf T a" by (rule bspec[OF wf[unfolded ri_vcond_wf_def] mem])
  have sub: "supp a \<subseteq> supp c" unfolding ri_guard_support
    by (rule UN_upper[OF mem])
  obtain b vw where a: "a = (b,vw)" by (cases a) auto
  obtain v w where vw: "vw = (v,w)" by (cases vw) auto
  have sv: "supp v \<subseteq> supp a" unfolding a vw by (simp add: supp_Pair pure_supp)
  have sw: "supp w \<subseteq> supp a" unfolding a vw by (simp add: supp_Pair pure_supp)
  have av: "ri_ctx_on T U (supp v)" by (rule ri_ctx_on_mono[OF ag subset_trans[OF sv sub]])
  have bw: "ri_ctx_on T U (supp w)" by (rule ri_ctx_on_mono[OF ag subset_trans[OF sw sub]])
  obtain D where v: "ri_value_adm T v D" and w: "ri_value_adm T w D"
    using aw unfolding a vw ri_vatom_wf.simps by (elim exE conjE)
  show "ri_vatom_wf U a" unfolding a vw ri_vatom_wf.simps
    by (rule exI[where x = D], rule conjI, rule ri_value_adm_local[OF v av], rule ri_value_adm_local[OF w bw])
qed

end
