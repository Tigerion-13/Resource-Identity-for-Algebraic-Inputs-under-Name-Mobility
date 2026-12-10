theory RI_Process_Syntax
  imports RI_Guard_Transport
begin

text \<open>FV157 (Proc). Separate name and value output constructors
  implement the disjoint payload sum, without introducing output continuations.
  A restriction or input binds only its continuation, never its subject.
  Nominal2 constructs the alpha quotient and its strong induction principle.
  The semantic grade type is a nominal fs parameter (use a pure adapter if needed);
  its semantic kind annotations have the pure action established in RI2c1.\<close>

nominal_datatype 'd ri_proc =
    RIPZero
  | RIPPar "'d ri_proc" "'d ri_proc"
  | RIPRep "'d ri_proc"
  | RIPNew n::ri_name "'d ri_kind" body::"'d ri_proc" binds n in body
  | RIPNIn ri_name n::ri_name "'d ri_kind" body::"'d ri_proc" binds n in body
  | RIPNOut ri_name ri_name
  | RIPVIn ri_input x::ri_vvar body::"'d ri_proc" binds x in body
  | RIPVOut ri_name ri_value_expression
  | RIPNGuard ri_ncond "'d ri_proc"
  | RIPVGuard ri_vcond "'d ri_proc"

text \<open>Both free-variable sets are projections of the support of the
  alpha class. In particular no syntactic choice of binder is needed.\<close>

definition ri_proc_names :: "'d::fs ri_proc \<Rightarrow> ri_name set" where
  "ri_proc_names P = atom -` supp P"
definition ri_proc_vars :: "'d::fs ri_proc \<Rightarrow> ri_vvar set" where
  "ri_proc_vars P = atom -` supp P"

lemma ri_proc_names_finite:
  fixes P :: "'d::fs ri_proc"
  shows "finite (ri_proc_names P)"
proof -
  have inj: "inj (atom :: ri_name \<Rightarrow> atom)" by (simp add: inj_on_def)
  show ?thesis unfolding ri_proc_names_def
    by (rule finite_vimageI, rule finite_supp, rule inj)
qed
lemma ri_proc_vars_finite:
  fixes P :: "'d::fs ri_proc"
  shows "finite (ri_proc_vars P)"
proof -
  have inj: "inj (atom :: ri_vvar \<Rightarrow> atom)" by (simp add: inj_on_def)
  show ?thesis unfolding ri_proc_vars_def
    by (rule finite_vimageI, rule finite_supp, rule inj)
qed

lemma ri_proc_name_fresh:
  "atom (a::ri_name) \<sharp> P \<longleftrightarrow> a \<notin> ri_proc_names P"
  by (simp add: ri_proc_names_def fresh_def)
lemma ri_proc_var_fresh:
  "atom (x::ri_vvar) \<sharp> P \<longleftrightarrow> x \<notin> ri_proc_vars P"
  by (simp add: ri_proc_vars_def fresh_def)

lemma ri_proc_supp_zero: "supp (RIPZero :: 'd::fs ri_proc) = {}"
  by (simp add: ri_proc.supp)
lemma ri_proc_supp_par:
  "supp (RIPPar P Q) = supp P \<union> supp Q"
  by (simp add: ri_proc.supp)
lemma ri_proc_supp_rep: "supp (RIPRep P) = supp P"
  by (simp add: ri_proc.supp)
lemma ri_proc_supp_new:
  "supp (RIPNew a K P) = supp P - {atom a}"
  by (simp add: ri_proc.supp pure_supp)
lemma ri_proc_supp_nin:
  "supp (RIPNIn a n K P) = {atom a} \<union> (supp P - {atom n})"
  by (simp add: ri_proc.supp supp_at_base pure_supp Un_commute)
lemma ri_proc_supp_nout:
  "supp (RIPNOut a n :: 'd::fs ri_proc) = {atom a, atom n}"
  by (simp add: ri_proc.supp supp_at_base insert_commute)
lemma ri_proc_supp_vin:
  "supp (RIPVIn e x P) = supp e \<union> (supp P - {atom x})"
  by (simp add: ri_proc.supp Un_commute)
lemma ri_proc_supp_vout:
  "supp (RIPVOut a v :: 'd::fs ri_proc) = {atom a} \<union> atom ` ri_expr_vars v"
  by (simp add: ri_proc.supp supp_at_base ri_value_support Un_commute)
lemma ri_proc_supp_ng:
  "supp (RIPNGuard c P) = atom ` ri_ncond_names c \<union> supp P"
  by (simp add: ri_proc.supp ri_ncond_support Un_commute)
lemma ri_proc_supp_vg:
  "supp (RIPVGuard c P) = atom ` ri_vcond_vars c \<union> supp P"
  by (simp add: ri_proc.supp ri_vcond_support Un_commute)

lemmas ri_proc_support_simps = ri_proc_supp_zero ri_proc_supp_par ri_proc_supp_rep
  ri_proc_supp_new ri_proc_supp_nin ri_proc_supp_nout ri_proc_supp_vin
  ri_proc_supp_vout ri_proc_supp_ng ri_proc_supp_vg

lemma ri_proc_new_alpha:
  fixes P :: "'d::fs ri_proc"
  assumes fresh_b: "atom b \<sharp> P"
  shows "RIPNew a K P = RIPNew b K ((atom a \<rightleftharpoons> atom b) \<bullet> P)"
proof -
  have fa: "atom a \<sharp> RIPNew a K P"
    by (simp add: fresh_def ri_proc_supp_new)
  have fb: "atom b \<sharp> RIPNew a K P"
    using fresh_b by (auto simp: fresh_def ri_proc_supp_new)
  let ?p = "(atom a \<rightleftharpoons> atom b)"
  have fixed: "?p \<bullet> RIPNew a K P = RIPNew a K P"
    by (rule swap_fresh_fresh[OF fa fb])
  have moved: "?p \<bullet> a = b"
    by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have "RIPNew b K (?p \<bullet> P) = RIPNew a K P"
    using fixed by (simp only: ri_proc.perm_simps moved permute_pure)
  then show ?thesis by (rule sym)
qed

end
