theory RI_Process_Substitution
  imports RI_Substitution_Maps
begin

text \<open>A typed relational presentation of simultaneous capture-avoiding
  substitution on the existing alpha quotient. Each clause has a typed
  map pair and only the source's local formation premises. At a binder
  choose a source representative fresh for its source context and a
  target binder fresh for its target context. The lifted maps are used
  only in the continuation; the subject is transformed by the old map.
  Output typing is a theorem, not a premise. Functionality on alpha
  classes is a separate obligation, not asserted by this definition.\<close>

inductive ri_proc_subst :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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

end
