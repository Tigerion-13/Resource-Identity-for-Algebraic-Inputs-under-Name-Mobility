theory RI_Process_Substitution_Typing
  imports RI_Process_Scope
begin

section \<open>Substitution Maps\<close>

(* Source theory: RI_Substitution_Maps (v1.1.0). Original body follows. *)

text \<open>Simultaneous name and value maps are typed only on the declared
  finite domains. No injectivity or finite support of the total HOL maps
  is assumed. The two binder lifts change exactly one component.\<close>

definition ri_subst_pair :: "'d::ab_group_add ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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
  fixes T :: "'d::ab_group_add ri_vctx"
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
  fixes T :: "'d::ab_group_add ri_vctx"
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


section \<open>Process Substitution\<close>

(* Source theory: RI_Process_Substitution (v1.1.0). Original body follows. *)

text \<open>A typed relational presentation of simultaneous capture-avoiding
  substitution on the existing alpha quotient. Each clause has a typed
  map pair and only the source's local formation premises. At a binder
  choose a source representative fresh for its source context and a
  target binder fresh for its target context. The lifted maps are used
  only in the continuation; the subject is transformed by the old map.
  Output typing is a theorem, not a premise. Functionality on alpha
  classes is a separate obligation, not asserted by this definition.\<close>

inductive ri_proc_subst :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow>
    'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  PSZero: "ri_subst_pair G T H U g s \<Longrightarrow>
    ri_proc_subst G T H U g s RIPZero RIPZero"
| PSPar: "ri_subst_pair G T H U g s \<Longrightarrow>
    ri_proc_subst G T H U g s P P' \<Longrightarrow> ri_proc_subst G T H U g s Q Q' \<Longrightarrow>
    ri_proc_subst G T H U g s (RIPPar P Q) (RIPPar P' Q')"
| PSRep: "ri_subst_pair G T H U g s \<Longrightarrow> ri_proc_subst G T H U g s P P' \<Longrightarrow>
    ri_proc_subst G T H U g s (RIPRep P) (RIPRep P')"
| PSNew: "ri_subst_pair G T H U g s \<Longrightarrow> a \<notin> dom G \<Longrightarrow> b \<notin> dom H \<Longrightarrow>
    ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<Longrightarrow>
    ri_proc_subst G T H U g s (RIPNew a K P) (RIPNew b K P')"
| PSNIn: "ri_subst_pair G T H U g s \<Longrightarrow> G a = Some RINameKind \<Longrightarrow>
    n \<notin> dom G \<Longrightarrow> m \<notin> dom H \<Longrightarrow>
    ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<Longrightarrow>
    ri_proc_subst G T H U g s (RIPNIn a n K P) (RIPNIn (g a) m K P')"
| PSNOut: "ri_subst_pair G T H U g s \<Longrightarrow> G a = Some RINameKind \<Longrightarrow> G n = Some K \<Longrightarrow>
    ri_proc_subst G T H U g s (RIPNOut a n) (RIPNOut (g a) (g n))"
| PSVIn: "ri_subst_pair G T H U g s \<Longrightarrow> ri_input_dim G e D \<Longrightarrow>
    x \<notin> dom T \<Longrightarrow> y \<notin> dom U \<Longrightarrow>
    ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<Longrightarrow>
    ri_proc_subst G T H U g s (RIPVIn e x P) (RIPVIn (ri_rename g e) y P')"
| PSVOut: "ri_subst_pair G T H U g s \<Longrightarrow> G a = Some (RIValueKind D) \<Longrightarrow>
    ri_value_adm T v D \<Longrightarrow>
    ri_proc_subst G T H U g s (RIPVOut a v) (RIPVOut (g a) (ri_subst_expr s id v))"
| PSNGuard: "ri_subst_pair G T H U g s \<Longrightarrow> ri_ncond_wf G c \<Longrightarrow>
    ri_proc_subst G T H U g s P P' \<Longrightarrow>
    ri_proc_subst G T H U g s (RIPNGuard c P) (RIPNGuard (ri_ncond_rename g c) P')"
| PSVGuard: "ri_subst_pair G T H U g s \<Longrightarrow> ri_vcond_wf T c \<Longrightarrow>
    ri_proc_subst G T H U g s P P' \<Longrightarrow>
    ri_proc_subst G T H U g s (RIPVGuard c P) (RIPVGuard (ri_vcond_subst s c) P')"

lemma ri_proc_subst_pair:
  assumes r: "ri_proc_subst G T H U g s P Q"
  shows "ri_subst_pair G T H U g s"
  using r by (cases rule: ri_proc_subst.cases) assumption+

text \<open>Transport of the two sorts of input abstractions, complementing
  ri_proc_new_alpha. Only the continuation is swapped. These equations
  will be used when comparing derivations with different representatives.\<close>
lemma ri_proc_nin_alpha:
  fixes P :: "'d::fs ri_proc"
  assumes fr: "atom b \<sharp> P"
  shows "RIPNIn a n K P = RIPNIn a b K ((atom n \<rightleftharpoons> atom b) \<bullet> P)"
proof -
  let ?p = "(atom n \<rightleftharpoons> atom b)"
  have eq: "RIPNew n K P = RIPNew b K (?p \<bullet> P)" by (rule ri_proc_new_alpha[OF fr])
  text \<open>The same abstraction equality is exposed in both constructors.\<close>
  show ?thesis using eq by (simp add: ri_proc.eq_iff)
qed
lemma ri_proc_vin_alpha:
  fixes P :: "'d::fs ri_proc"
  assumes fr: "atom y \<sharp> P"
  shows "RIPVIn e x P = RIPVIn e y ((atom x \<rightleftharpoons> atom y) \<bullet> P)"
proof -
  let ?p = "(atom x \<rightleftharpoons> atom y)"
  have en: "supp e \<subseteq> atom ` (UNIV :: ri_name set)"
    by (nominal_induct e rule: ri_input.strong_induct) (auto simp: ri_input.supp supp_at_base)
  have ex: "atom x \<sharp> e" using en by (auto simp: fresh_def)
  have ey: "atom y \<sharp> e" using en by (auto simp: fresh_def)
  have fx: "atom x \<sharp> RIPVIn e x P"
    using ex by (simp add: fresh_def ri_proc_supp_vin)
  have fy: "atom y \<sharp> RIPVIn e x P"
    using ey fr by (auto simp: fresh_def ri_proc_supp_vin)
  have fixed: "?p \<bullet> RIPVIn e x P = RIPVIn e x P"
    by (rule swap_fresh_fresh[OF fx fy])
  have moved: "?p \<bullet> x = y" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have e_fixed: "?p \<bullet> e = e" by (rule swap_fresh_fresh[OF ex ey])
  have eq: "RIPVIn e y (?p \<bullet> P) = RIPVIn e x P"
    using fixed by (simp only: ri_proc.perm_simps moved e_fixed)
  show ?thesis by (rule eq[symmetric])
qed


section \<open>Process Substitution Typing\<close>

(* Source theory: RI_Process_Substitution_Typing (v1.1.0). Original body follows. *)

text \<open>Source and target typing are consequences of the relational
  clauses. These are two separate inductions over actual derivations;
  no result-typing premise is hidden in the relation.\<close>
lemma ri_proc_subst_source:
  assumes r: "ri_proc_subst G T H U g s P Q"
  shows "ri_proc_wf G T P"
  using r
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case
    by (rule ri_proc_wf.WFZero,
        rule ri_subst_pair_finite(1), rule PSZero.hyps(1),
        rule ri_subst_pair_finite(2), rule PSZero.hyps(1))
next
  case PSPar
  show ?case
    by (rule ri_proc_wf.WFPar,
        rule ri_subst_pair_finite(1), rule PSPar.hyps(1),
        rule ri_subst_pair_finite(2), rule PSPar.hyps(1),
        rule PSPar.IH(1),
        rule PSPar.IH(2))
next
  case PSRep
  show ?case
    by (rule ri_proc_wf.WFRep,
        rule ri_subst_pair_finite(1), rule PSRep.hyps(1),
        rule ri_subst_pair_finite(2), rule PSRep.hyps(1),
        rule PSRep.IH)
next
  case PSNew
  show ?case
    by (rule ri_proc_wf.WFNew,
        rule ri_subst_pair_finite(1), rule PSNew.hyps(1),
        rule ri_subst_pair_finite(2), rule PSNew.hyps(1),
        rule PSNew.hyps(2),
        rule PSNew.IH)
next
  case PSNIn
  show ?case
    by (rule ri_proc_wf.WFNIn,
        rule ri_subst_pair_finite(1), rule PSNIn.hyps(1),
        rule ri_subst_pair_finite(2), rule PSNIn.hyps(1),
        rule PSNIn.hyps(2),
        rule PSNIn.hyps(3),
        rule PSNIn.IH)
next
  case PSNOut
  show ?case
    by (rule ri_proc_wf.WFNOut,
        rule ri_subst_pair_finite(1), rule PSNOut.hyps(1),
        rule ri_subst_pair_finite(2), rule PSNOut.hyps(1),
        rule PSNOut.hyps(2),
        rule PSNOut.hyps(3))
next
  case PSVIn
  show ?case
    by (rule ri_proc_wf.WFVIn,
        rule ri_subst_pair_finite(1), rule PSVIn.hyps(1),
        rule ri_subst_pair_finite(2), rule PSVIn.hyps(1),
        rule PSVIn.hyps(2),
        rule PSVIn.hyps(3),
        rule PSVIn.IH)
next
  case PSVOut
  show ?case
    by (rule ri_proc_wf.WFVOut,
        rule ri_subst_pair_finite(1), rule PSVOut.hyps(1),
        rule ri_subst_pair_finite(2), rule PSVOut.hyps(1),
        rule PSVOut.hyps(2),
        rule PSVOut.hyps(3))
next
  case PSNGuard
  show ?case
    by (rule ri_proc_wf.WFNGuard,
        rule ri_subst_pair_finite(1), rule PSNGuard.hyps(1),
        rule ri_subst_pair_finite(2), rule PSNGuard.hyps(1),
        rule PSNGuard.hyps(2),
        rule PSNGuard.IH)
next
  case PSVGuard
  show ?case
    by (rule ri_proc_wf.WFVGuard,
        rule ri_subst_pair_finite(1), rule PSVGuard.hyps(1),
        rule ri_subst_pair_finite(2), rule PSVGuard.hyps(1),
        rule PSVGuard.hyps(2),
        rule PSVGuard.IH)
qed

lemma ri_proc_subst_target:
  assumes r: "ri_proc_subst G T H U g s P Q"
  shows "ri_proc_wf H U Q"
  using r
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case
    by (rule ri_proc_wf.WFZero,
        rule ri_subst_pair_finite(3), rule PSZero.hyps(1),
        rule ri_subst_pair_finite(4), rule PSZero.hyps(1))
next
  case PSPar
  show ?case
    by (rule ri_proc_wf.WFPar,
        rule ri_subst_pair_finite(3), rule PSPar.hyps(1),
        rule ri_subst_pair_finite(4), rule PSPar.hyps(1),
        rule PSPar.IH(1),
        rule PSPar.IH(2))
next
  case PSRep
  show ?case
    by (rule ri_proc_wf.WFRep,
        rule ri_subst_pair_finite(3), rule PSRep.hyps(1),
        rule ri_subst_pair_finite(4), rule PSRep.hyps(1),
        rule PSRep.IH)
next
  case PSNew
  show ?case
    by (rule ri_proc_wf.WFNew,
        rule ri_subst_pair_finite(3), rule PSNew.hyps(1),
        rule ri_subst_pair_finite(4), rule PSNew.hyps(1),
        rule PSNew.hyps(3),
        rule PSNew.IH)
next
  case PSNIn
  show ?case
    by (rule ri_proc_wf.WFNIn,
        rule ri_subst_pair_finite(3), rule PSNIn.hyps(1),
        rule ri_subst_pair_finite(4), rule PSNIn.hyps(1),
        rule ri_typed_map_kind,
        rule ri_subst_pair_name,
        rule PSNIn.hyps(1),
        rule PSNIn.hyps(2),
        rule PSNIn.hyps(4),
        rule PSNIn.IH)
next
  case PSNOut
  show ?case
    by (rule ri_proc_wf.WFNOut,
        rule ri_subst_pair_finite(3), rule PSNOut.hyps(1),
        rule ri_subst_pair_finite(4), rule PSNOut.hyps(1),
        rule ri_typed_map_kind,
        rule ri_subst_pair_name,
        rule PSNOut.hyps(1),
        rule PSNOut.hyps(2),
        rule ri_typed_map_kind,
        rule ri_subst_pair_name,
        rule PSNOut.hyps(1),
        rule PSNOut.hyps(3))
next
  case PSVIn
  show ?case
    by (rule ri_proc_wf.WFVIn,
        rule ri_subst_pair_finite(3), rule PSVIn.hyps(1),
        rule ri_subst_pair_finite(4), rule PSVIn.hyps(1),
        rule ri_input_dim_rename,
        rule PSVIn.hyps(2),
        rule ri_subst_pair_name,
        rule PSVIn.hyps(1),
        rule PSVIn.hyps(4),
        rule PSVIn.IH)
next
  case PSVOut
  show ?case
    by (rule ri_proc_wf.WFVOut,
        rule ri_subst_pair_finite(3), rule PSVOut.hyps(1),
        rule ri_subst_pair_finite(4), rule PSVOut.hyps(1),
        rule ri_typed_map_kind,
        rule ri_subst_pair_name,
        rule PSVOut.hyps(1),
        rule PSVOut.hyps(2),
        rule ri_value_adm_subst,
        rule PSVOut.hyps(3),
        rule ri_subst_pair_value,
        rule PSVOut.hyps(1))
next
  case PSNGuard
  show ?case
    by (rule ri_proc_wf.WFNGuard,
        rule ri_subst_pair_finite(3), rule PSNGuard.hyps(1),
        rule ri_subst_pair_finite(4), rule PSNGuard.hyps(1),
        rule ri_ncond_wf_rename,
        rule PSNGuard.hyps(2),
        rule ri_subst_pair_name,
        rule PSNGuard.hyps(1),
        rule PSNGuard.IH)
next
  case PSVGuard
  show ?case
    by (rule ri_proc_wf.WFVGuard,
        rule ri_subst_pair_finite(3), rule PSVGuard.hyps(1),
        rule ri_subst_pair_finite(4), rule PSVGuard.hyps(1),
        rule ri_vcond_wf_subst,
        rule PSVGuard.hyps(2),
        rule ri_subst_pair_value,
        rule PSVGuard.hyps(1),
        rule PSVGuard.IH)
qed

text \<open>Any target name or value variable outside its declared
  context is fresh for the result. These are useful for refreshing
  both sides of a binder comparison without imposing support bounds
  on the total substitution functions.\<close>
lemma ri_proc_subst_target_name_fresh:
  assumes r: "ri_proc_subst G T H U g s P Q" and a: "a \<notin> dom H"
  shows "atom a \<sharp> Q"
proof -
  have wf: "ri_proc_wf H U Q" by (rule ri_proc_subst_target[OF r])
  have sub: "ri_proc_names Q \<subseteq> dom H" by (rule ri_proc_wf_names[OF wf])
  have absent: "a \<notin> ri_proc_names Q" using sub a by auto
  show ?thesis by (rule ri_proc_name_fresh[THEN iffD2], rule absent)
qed
lemma ri_proc_subst_target_value_fresh:
  assumes r: "ri_proc_subst G T H U g s P Q" and x: "x \<notin> dom U"
  shows "atom x \<sharp> Q"
proof -
  have wf: "ri_proc_wf H U Q" by (rule ri_proc_subst_target[OF r])
  have sub: "ri_proc_vars Q \<subseteq> dom U" by (rule ri_proc_wf_vars[OF wf])
  have absent: "x \<notin> ri_proc_vars Q" using sub x by auto
  show ?thesis by (rule ri_proc_var_fresh[THEN iffD2], rule absent)
qed

text \<open>Totality is an induction on source typing, with target contexts
  and both maps generalized. In binder cases the recursive call is at the
  extended environments, not at the original environments. Freshness of
  the target binder follows from finite target contexts.\<close>
lemma ri_proc_subst_total:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "\<exists>Q. ri_proc_subst G T H U g s P Q"
  using wf pair
proof (induction arbitrary: H U g s rule: ri_proc_wf.induct)
  case WFZero
  show ?case by (rule exI[where x=RIPZero], rule ri_proc_subst.PSZero, rule WFZero.prems)
next
  case (WFPar G T P Q)
  have exists_p: "\<exists>P'. ri_proc_subst G T H U g s P P'"
    by (rule WFPar.IH(1), rule WFPar.prems)
  obtain P' where p: "ri_proc_subst G T H U g s P P'"
    using exists_p by (elim exE)
  have exists_q: "\<exists>Q'. ri_proc_subst G T H U g s Q Q'"
    by (rule WFPar.IH(2), rule WFPar.prems)
  obtain Q' where q: "ri_proc_subst G T H U g s Q Q'"
    using exists_q by (elim exE)
  show ?case by (rule exI[where x="RIPPar P' Q'"], rule ri_proc_subst.PSPar,
      rule WFPar.prems, rule p, rule q)
next
  case (WFRep G T P)
  have exists_p: "\<exists>P'. ri_proc_subst G T H U g s P P'"
    by (rule WFRep.IH, rule WFRep.prems)
  obtain P' where p: "ri_proc_subst G T H U g s P P'"
    using exists_p by (elim exE)
  show ?case by (rule exI[where x="RIPRep P'"], rule ri_proc_subst.PSRep,
      rule WFRep.prems, rule p)
next
  case (WFNew G T n K P)
  have fin: "finite (dom H)" by (rule ri_subst_pair_finite(3)[OF WFNew.prems])
  obtain b :: ri_name where b: "b \<notin> dom H"
    using ri_subst_fresh_decl[OF fin] by (elim exE)
  have lifted: "ri_subst_pair (G(n := Some K)) T (H(b := Some K)) U (g(n := b)) s"
    by (rule ri_subst_pair_name_lift, rule WFNew.prems, rule WFNew.hyps(3), rule b)
  have exists_p: "\<exists>P'. ri_proc_subst (G(n := Some K)) T (H(b := Some K)) U (g(n := b)) s P P'"
    by (rule WFNew.IH, rule lifted)
  obtain P' where p: "ri_proc_subst (G(n := Some K)) T (H(b := Some K)) U (g(n := b)) s P P'"
    using exists_p by (elim exE)
  show ?case by (rule exI[where x="RIPNew b K P'"], rule ri_proc_subst.PSNew,
      rule WFNew.prems, rule WFNew.hyps(3), rule b, rule p)
next
  case (WFNIn G T a n K P)
  have fin: "finite (dom H)" by (rule ri_subst_pair_finite(3)[OF WFNIn.prems])
  obtain b :: ri_name where b: "b \<notin> dom H"
    using ri_subst_fresh_decl[OF fin] by (elim exE)
  have lifted: "ri_subst_pair (G(n := Some K)) T (H(b := Some K)) U (g(n := b)) s"
    by (rule ri_subst_pair_name_lift, rule WFNIn.prems, rule WFNIn.hyps(4), rule b)
  have exists_p: "\<exists>P'. ri_proc_subst (G(n := Some K)) T (H(b := Some K)) U (g(n := b)) s P P'"
    by (rule WFNIn.IH, rule lifted)
  obtain P' where p: "ri_proc_subst (G(n := Some K)) T (H(b := Some K)) U (g(n := b)) s P P'"
    using exists_p by (elim exE)
  show ?case by (rule exI[where x="RIPNIn (g a) b K P'"], rule ri_proc_subst.PSNIn,
      rule WFNIn.prems, rule WFNIn.hyps(3), rule WFNIn.hyps(4), rule b, rule p)
next
  case (WFNOut G T a n K)
  show ?case by (rule exI[where x="RIPNOut (g a) (g n)"], rule ri_proc_subst.PSNOut,
      rule WFNOut.prems, rule WFNOut.hyps(3), rule WFNOut.hyps(4))
next
  case (WFVIn G T e D x P)
  have fin: "finite (dom U)" by (rule ri_subst_pair_finite(4)[OF WFVIn.prems])
  obtain y :: ri_vvar where y: "y \<notin> dom U"
    using ri_subst_fresh_decl[OF fin] by (elim exE)
  have lifted: "ri_subst_pair G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y))"
    by (rule ri_subst_pair_value_lift, rule WFVIn.prems, rule WFVIn.hyps(4), rule y)
  have exists_p: "\<exists>P'. ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P'"
    by (rule WFVIn.IH, rule lifted)
  obtain P' where p: "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P'"
    using exists_p by (elim exE)
  show ?case by (rule exI[where x="RIPVIn (ri_rename g e) y P'"], rule ri_proc_subst.PSVIn,
      rule WFVIn.prems, rule WFVIn.hyps(3), rule WFVIn.hyps(4), rule y, rule p)
next
  case (WFVOut G T a D v)
  show ?case by (rule exI[where x="RIPVOut (g a) (ri_subst_expr s id v)"], rule ri_proc_subst.PSVOut,
      rule WFVOut.prems, rule WFVOut.hyps(3), rule WFVOut.hyps(4))
next
  case (WFNGuard G T c P)
  have exists_p: "\<exists>P'. ri_proc_subst G T H U g s P P'"
    by (rule WFNGuard.IH, rule WFNGuard.prems)
  obtain P' where p: "ri_proc_subst G T H U g s P P'"
    using exists_p by (elim exE)
  show ?case by (rule exI[where x="RIPNGuard (ri_ncond_rename g c) P'"], rule ri_proc_subst.PSNGuard,
      rule WFNGuard.prems, rule WFNGuard.hyps(3), rule p)
next
  case (WFVGuard G T c P)
  have exists_p: "\<exists>P'. ri_proc_subst G T H U g s P P'"
    by (rule WFVGuard.IH, rule WFVGuard.prems)
  obtain P' where p: "ri_proc_subst G T H U g s P P'"
    using exists_p by (elim exE)
  show ?case by (rule exI[where x="RIPVGuard (ri_vcond_subst s c) P'"], rule ri_proc_subst.PSVGuard,
      rule WFVGuard.prems, rule WFVGuard.hyps(3), rule p)
qed

lemma ri_proc_subst_total_typed:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "\<exists>Q. ri_proc_subst G T H U g s P Q \<and> ri_proc_wf H U Q"
proof -
  obtain Q where r: "ri_proc_subst G T H U g s P Q"
    using ri_proc_subst_total[OF wf pair] by (elim exE)
  have wf': "ri_proc_wf H U Q" by (rule ri_proc_subst_target[OF r])
  show ?thesis by (rule exI[where x=Q], rule conjI[OF r wf'])
qed

text \<open>These are the substitution obligations in the continuation of
  N-Com and V-Sync, respectively. They do not yet assert a reduction.\<close>
lemma ri_proc_name_receive:
  assumes wf: "ri_proc_wf (G(a := Some K)) T P"
    and fg: "finite (dom G)" and fresh: "a \<notin> dom G" and decl: "G b = Some K"
  shows "\<exists>Q. ri_proc_subst (G(a := Some K)) T G T (id(a := b)) RI_X P Q \<and> ri_proc_wf G T Q"
proof -
  have both: "finite (dom (G(a := Some K))) \<and> finite (dom T)"
    by (rule ri_proc_wf_finite[OF wf])
  have ft: "finite (dom T)" by (rule conjunct2[OF both])
  have m: "ri_typed_map (G(a := Some K)) G (id(a := b))"
    by (rule ri_name_receive_map[OF fg fresh decl])
  have s: "ri_typed_vsubst T T RI_X" by (rule ri_typed_vsubst_id[OF ft])
  have pair: "ri_subst_pair (G(a := Some K)) T G T (id(a := b)) RI_X"
    unfolding ri_subst_pair_def by (rule conjI[OF m s])
  show ?thesis by (rule ri_proc_subst_total_typed[OF wf pair])
qed
lemma ri_proc_value_receive:
  assumes wf: "ri_proc_wf G (T(x := Some D)) P"
    and ft: "finite (dom T)" and fresh: "x \<notin> dom T" and adm: "ri_value_adm T v D"
  shows "\<exists>Q. ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P Q \<and> ri_proc_wf G T Q"
proof -
  have both: "finite (dom G) \<and> finite (dom (T(x := Some D)))"
    by (rule ri_proc_wf_finite[OF wf])
  have fg: "finite (dom G)" by (rule conjunct1[OF both])
  have m: "ri_typed_map G G id" by (rule ri_typed_map_id[OF fg])
  have s: "ri_typed_vsubst (T(x := Some D)) T (RI_X(x := v))"
    by (rule ri_value_receive_map, rule ft, rule fresh, rule adm)
  have pair: "ri_subst_pair G (T(x := Some D)) G T id (RI_X(x := v))"
    unfolding ri_subst_pair_def by (rule conjI[OF m s])
  show ?thesis by (rule ri_proc_subst_total_typed[OF wf pair])
qed

end
