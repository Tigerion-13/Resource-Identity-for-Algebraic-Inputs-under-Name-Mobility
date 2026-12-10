theory RI_Process_Scope
  imports RI_Process_Typing
begin

text \<open>Scope bounds for the static judgements and process typing.
  These are support bounds, not a quotient of value syntax by polynomial
  equality. In particular a cancelled occurrence can still be free.\<close>

lemma ri_input_dim_support:
  assumes dim: "ri_input_dim G e D"
  shows "supp e \<subseteq> atom ` dom G"
  using dim by (induction rule: ri_input_dim.induct)
    (auto simp: ri_input.supp supp_at_base dom_def)

lemma ri_ncond_wf_names:
  assumes wf: "ri_ncond_wf G c"
  shows "ri_ncond_names c \<subseteq> dom G"
proof (unfold ri_ncond_names_def, rule UN_least)
  fix a :: "ri_name \<times> ri_name"
  assume mem: "a \<in> ri_guard_atoms c"
  have all_wf: "\<forall>b\<in>ri_guard_atoms c. ri_natom_wf G b"
    using wf unfolding ri_ncond_wf_def .
  have one_wf: "ri_natom_wf G a" by (rule bspec[OF all_wf mem])
  show "ri_natom_names a \<subseteq> dom G"
    using one_wf by (cases a) (auto simp: dom_def)
qed

lemma ri_vcond_wf_vars:
  assumes wf: "ri_vcond_wf T c"
  shows "ri_vcond_vars c \<subseteq> dom T"
proof (unfold ri_vcond_vars_def, rule UN_least)
  fix a :: ri_vatom
  assume mem: "a \<in> ri_guard_atoms c"
  have all_wf: "\<forall>b\<in>ri_guard_atoms c. ri_vatom_wf T b"
    using wf unfolding ri_vcond_wf_def .
  have one_wf: "ri_vatom_wf T a" by (rule bspec[OF all_wf mem])
  obtain b vw where aa: "a = (b,vw)" by (cases a) auto
  obtain v w where vv: "vw = (v,w)" by (cases vw) auto
  have exists_dim: "\<exists>D. ri_value_adm T v D \<and> ri_value_adm T w D"
    using one_wf by (simp only: aa vv ri_vatom_wf.simps)
  from exists_dim obtain D where dv: "ri_value_adm T v D" and dw: "ri_value_adm T w D" by auto
  have vsub: "ri_expr_vars v \<subseteq> dom T" by (rule ri_value_vars_declared[OF dv])
  have wsub: "ri_expr_vars w \<subseteq> dom T" by (rule ri_value_vars_declared[OF dw])
  show "ri_vatom_vars a \<subseteq> dom T" unfolding aa vv ri_vatom_vars.simps
    by (rule Un_least[OF vsub wsub])
qed

text \<open>Expose the domain of an extension before simplifying a
  support bound. In particular, do not unfold the updated function in
  the induction hypothesis.\<close>
lemma ri_scope_dom_update:
  "dom (C(x := Some K)) = insert x (dom C)"
  by (auto simp: dom_def)

lemma ri_proc_wf_support:
  assumes wf: "ri_proc_wf G T P"
  shows "supp P \<subseteq> atom ` dom G \<union> atom ` dom T"
  using wf
proof (induction rule: ri_proc_wf.induct)
  case WFZero show ?case by (simp only: ri_proc_supp_zero empty_subsetI)
next
  case WFPar show ?case unfolding ri_proc_supp_par by (rule Un_least[OF WFPar.IH])
next
  case WFRep show ?case unfolding ri_proc_supp_rep by (rule WFRep.IH)
next
  case WFNew
  note body_bound = WFNew.IH[unfolded ri_scope_dom_update image_insert]
  show ?case unfolding ri_proc_supp_new
    using body_bound by auto
next
  case WFNIn
  show ?case using WFNIn.IH WFNIn.hyps(3) by (auto simp: ri_proc_supp_nin dom_def)
next
  case WFNOut
  show ?case using WFNOut.hyps(3,4) by (auto simp: ri_proc_supp_nout dom_def)
next
  case WFVIn
  note e_sub = ri_input_dim_support[OF WFVIn.hyps(3)]
  note body_bound = WFVIn.IH[unfolded ri_scope_dom_update image_insert]
  show ?case unfolding ri_proc_supp_vin
    using body_bound e_sub by auto
next
  case WFVOut
  note v_sub = ri_value_vars_declared[OF WFVOut.hyps(4)]
  show ?case using WFVOut.hyps(3) v_sub by (auto simp: ri_proc_supp_vout dom_def)
next
  case WFNGuard
  note c_sub = ri_ncond_wf_names[OF WFNGuard.hyps(3)]
  show ?case using WFNGuard.IH c_sub by (auto simp: ri_proc_supp_ng)
next
  case WFVGuard
  note c_sub = ri_vcond_wf_vars[OF WFVGuard.hyps(3)]
  show ?case using WFVGuard.IH c_sub by (auto simp: ri_proc_supp_vg)
qed

text \<open>The two sorts are disjoint by atom_decl. The following local
  lemmas expose the consequences needed for well-formed free names/variables.\<close>
lemma ri_name_var_atom_distinct [simp]:
  "atom (a::ri_name) \<noteq> atom (x::ri_vvar)"
  by simp
lemma ri_var_name_atom_distinct [simp]:
  "atom (x::ri_vvar) \<noteq> atom (a::ri_name)"
  using ri_name_var_atom_distinct[of a x] by (rule not_sym)

lemma ri_proc_wf_names:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_proc_names P \<subseteq> dom G"
  using ri_proc_wf_support[OF wf] unfolding ri_proc_names_def by auto
lemma ri_proc_wf_vars:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_proc_vars P \<subseteq> dom T"
  using ri_proc_wf_support[OF wf] unfolding ri_proc_vars_def by auto
lemma ri_proc_wf_closed:
  assumes wf: "ri_proc_wf G (\<lambda>x. None) P"
  shows "ri_proc_vars P = {}"
  using ri_proc_wf_vars[OF wf] by simp
lemma ri_proc_wf_empty_support:
  assumes wf: "ri_proc_wf (\<lambda>a. None) (\<lambda>x. None) P"
  shows "supp P = {}"
  using ri_proc_wf_support[OF wf] by simp

end
