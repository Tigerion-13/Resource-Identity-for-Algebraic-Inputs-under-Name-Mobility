theory DIM2_D_Static_Replay
  imports DIM2_D_Algebra_Transport RI_Process_Substitution_Typing
begin

text \<open>Legacy source: RI_Dimensions.thy, declaration ri_typed_map. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_typed_map :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> bool" where
  "dim2_d_typed_map G H g \<longleftrightarrow> finite (dom G) \<and> finite (dom H) \<and>
     (\<forall>a K. G a = Some K \<longrightarrow> H (g a) = Some K)"
lemma dim2_d_typed_map_eq: "dim2_d_typed_map = ri_typed_map"
  unfolding dim2_d_typed_map_def ri_typed_map_def
  by (rule refl)

text \<open>Legacy source: RI_Static_Typing.thy, declaration ri_input_dim. Shared syntax; free-vector coordinates.\<close>
inductive dim2_d_input_dim :: "'b dim2_free_grade ri_nctx \<Rightarrow> ri_input \<Rightarrow> 'b dim2_free_grade ri_dim \<Rightarrow> bool" where
  Leaf: "G a = Some (RIValueKind D) \<Longrightarrow> dim2_d_input_dim G (RILeaf a) D"
| Add: "dim2_d_input_dim G e D \<Longrightarrow> dim2_d_input_dim G f D \<Longrightarrow> dim2_d_input_dim G (RIAdd e f) D"
| Mul: "dim2_d_input_dim G e D \<Longrightarrow> dim2_d_input_dim G f E \<Longrightarrow> dim2_d_input_dim G (RIMul e f) (dim2_d_vector_mul D E)"
| Neg: "dim2_d_input_dim G e D \<Longrightarrow> dim2_d_input_dim G (RINeg e) D"
lemma dim2_d_input_dim_eq: "dim2_d_input_dim = ri_input_dim"
  apply (intro ext iffI)
   apply (erule dim2_d_input_dim.induct[unfolded dim2_d_vector_mul_eq])
  apply (rule ri_input_dim.Leaf; assumption)
  apply (rule ri_input_dim.Add; assumption)
  apply (rule ri_input_dim.Mul; assumption)
  apply (rule ri_input_dim.Neg; assumption)
  apply (erule ri_input_dim.induct)
  apply (rule dim2_d_input_dim.Leaf[unfolded dim2_d_vector_mul_eq]; assumption)
  apply (rule dim2_d_input_dim.Add[unfolded dim2_d_vector_mul_eq]; assumption)
  apply (rule dim2_d_input_dim.Mul[unfolded dim2_d_vector_mul_eq]; assumption)
  apply (rule dim2_d_input_dim.Neg[unfolded dim2_d_vector_mul_eq]; assumption)
  done

text \<open>Legacy source: RI_Static_Typing.thy, declaration ri_value_adm. Shared syntax; free-vector coordinates.\<close>
inductive dim2_d_value_adm :: "'b dim2_free_grade ri_vctx \<Rightarrow> ri_value_expression \<Rightarrow> 'b dim2_free_grade ri_dim \<Rightarrow> bool" where
  Var: "T x = Some D \<Longrightarrow> dim2_d_value_adm T (RI_X x) D"
| Lit: "dim2_d_value_adm T (RI_C r) D"
| Add: "dim2_d_value_adm T v D \<Longrightarrow> dim2_d_value_adm T w D \<Longrightarrow> dim2_d_value_adm T (RI_Plus v w) D"
| Mul: "dim2_d_value_adm T v D \<Longrightarrow> dim2_d_value_adm T w E \<Longrightarrow> dim2_d_value_adm T (RI_Times v w) (dim2_d_vector_mul D E)"
| Neg: "dim2_d_value_adm T v D \<Longrightarrow> dim2_d_value_adm T (RI_Minus v) D"
lemma dim2_d_value_adm_eq: "dim2_d_value_adm = ri_value_adm"
  apply (intro ext iffI)
   apply (erule dim2_d_value_adm.induct[unfolded dim2_d_vector_mul_eq])
  apply (rule ri_value_adm.Var; assumption)
  apply (rule ri_value_adm.Lit; assumption)
  apply (rule ri_value_adm.Add; assumption)
  apply (rule ri_value_adm.Mul; assumption)
  apply (rule ri_value_adm.Neg; assumption)
  apply (erule ri_value_adm.induct)
  apply (rule dim2_d_value_adm.Var[unfolded dim2_d_vector_mul_eq]; assumption)
  apply (rule dim2_d_value_adm.Lit[unfolded dim2_d_vector_mul_eq]; assumption)
  apply (rule dim2_d_value_adm.Add[unfolded dim2_d_vector_mul_eq]; assumption)
  apply (rule dim2_d_value_adm.Mul[unfolded dim2_d_vector_mul_eq]; assumption)
  apply (rule dim2_d_value_adm.Neg[unfolded dim2_d_vector_mul_eq]; assumption)
  done

text \<open>Legacy source: RI_Static_Typing.thy, declaration ri_typed_vsubst. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_typed_vsubst :: "'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> bool" where
  "dim2_d_typed_vsubst T U s \<longleftrightarrow> finite (dom T) \<and> finite (dom U) \<and>
    (\<forall>x D. T x = Some D \<longrightarrow> dim2_d_value_adm U (s x) D)"
lemma dim2_d_typed_vsubst_eq: "dim2_d_typed_vsubst = ri_typed_vsubst"
  unfolding dim2_d_typed_vsubst_def ri_typed_vsubst_def dim2_d_value_adm_eq
  by (rule refl)

text \<open>Legacy source: RI_Value_Equality.thy, declaration ri_value_eq. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_value_eq where
  "dim2_d_value_eq T D v w \<longleftrightarrow>
    dim2_d_value_adm T v D \<and> dim2_d_value_adm T w D \<and> ri_poly_eq v w"
lemma dim2_d_value_eq_eq: "dim2_d_value_eq = ri_value_eq"
  unfolding dim2_d_value_eq_def ri_value_eq_def dim2_d_value_adm_eq
  by (rule refl)

text \<open>Legacy source: RI_Value_Equality.thy, declaration ri_closed_eval. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_closed_eval :: "ri_value_expression \<Rightarrow> real" where
  "dim2_d_closed_eval v = ri_eval (\<lambda>_. 0) v"
lemma dim2_d_closed_eval_eq: "dim2_d_closed_eval = ri_closed_eval"
  unfolding dim2_d_closed_eval_def ri_closed_eval_def
  by (rule refl)

text \<open>Legacy source: RI_Guard_Syntax.thy, declaration ri_ncond_names. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_ncond_names :: "ri_ncond \<Rightarrow> ri_name set" where
  "dim2_d_ncond_names c = (\<Union>a\<in>ri_guard_atoms c. ri_natom_names a)"
lemma dim2_d_ncond_names_eq: "dim2_d_ncond_names = ri_ncond_names"
  unfolding dim2_d_ncond_names_def ri_ncond_names_def
  by (rule refl)

text \<open>Legacy source: RI_Guard_Syntax.thy, declaration ri_vatom_wf. Shared syntax; free-vector coordinates.\<close>
fun dim2_d_vatom_wf :: "'b dim2_free_grade ri_vctx \<Rightarrow> ri_vatom \<Rightarrow> bool" where
  "dim2_d_vatom_wf T (b,(v,w)) = (\<exists>D. dim2_d_value_adm T v D \<and> dim2_d_value_adm T w D)"
lemma dim2_d_vatom_wf_point: "dim2_d_vatom_wf T a = ri_vatom_wf T a"
  by (induction T a rule: dim2_d_vatom_wf.induct)
     (simp_all only: dim2_d_vatom_wf.simps ri_vatom_wf.simps dim2_d_value_adm_eq)
lemma dim2_d_vatom_wf_eq: "dim2_d_vatom_wf = ri_vatom_wf"
  by (intro ext, rule dim2_d_vatom_wf_point)

text \<open>Legacy source: RI_Guard_Syntax.thy, declaration ri_ncond_wf. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_ncond_wf where
  "dim2_d_ncond_wf G c \<longleftrightarrow> (\<forall>a\<in>ri_guard_atoms c. ri_natom_wf G a)"
lemma dim2_d_ncond_wf_eq: "dim2_d_ncond_wf = ri_ncond_wf"
  unfolding dim2_d_ncond_wf_def ri_ncond_wf_def
  by (rule refl)

text \<open>Legacy source: RI_Guard_Syntax.thy, declaration ri_vcond_wf. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_vcond_wf where
  "dim2_d_vcond_wf T c \<longleftrightarrow> (\<forall>a\<in>ri_guard_atoms c. dim2_d_vatom_wf T a)"
lemma dim2_d_vcond_wf_eq: "dim2_d_vcond_wf = ri_vcond_wf"
  unfolding dim2_d_vcond_wf_def ri_vcond_wf_def dim2_d_vatom_wf_eq
  by (rule refl)

text \<open>Legacy source: RI_Guard_Syntax.thy, declaration ri_ncond_rename. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_ncond_rename :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> ri_ncond \<Rightarrow> ri_ncond" where
  "dim2_d_ncond_rename g c = ri_guard_map (ri_natom_rename g) c"
lemma dim2_d_ncond_rename_eq: "dim2_d_ncond_rename = ri_ncond_rename"
  unfolding dim2_d_ncond_rename_def ri_ncond_rename_def
  by (rule refl)

text \<open>Legacy source: RI_Guard_Syntax.thy, declaration ri_vcond_subst. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_vcond_subst :: "(ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vcond \<Rightarrow> ri_vcond" where
  "dim2_d_vcond_subst s c = ri_guard_map (ri_vatom_subst s) c"
lemma dim2_d_vcond_subst_eq: "dim2_d_vcond_subst = ri_vcond_subst"
  unfolding dim2_d_vcond_subst_def ri_vcond_subst_def
  by (rule refl)

text \<open>Legacy source: RI_Guard_Semantics.thy, declaration ri_nsat. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nsat where "dim2_d_nsat g c = ri_guard_eval (ri_natom_sat g) c"
lemma dim2_d_nsat_eq: "dim2_d_nsat = ri_nsat"
  unfolding dim2_d_nsat_def ri_nsat_def
  by (rule refl)

text \<open>Legacy source: RI_Guard_Semantics.thy, declaration ri_vtruth. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_vtruth where "dim2_d_vtruth u c = ri_guard_eval (ri_vatom_truth u) c"
lemma dim2_d_vtruth_eq: "dim2_d_vtruth = ri_vtruth"
  unfolding dim2_d_vtruth_def ri_vtruth_def
  by (rule refl)

text \<open>Legacy source: RI_Guard_Semantics.thy, declaration ri_vsat. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_vsat :: "(ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vcond \<Rightarrow> bool" where
  "dim2_d_vsat s c = dim2_d_vtruth (\<lambda>x. dim2_d_closed_eval (s x)) c"
lemma dim2_d_vsat_eq: "dim2_d_vsat = ri_vsat"
  unfolding dim2_d_vsat_def ri_vsat_def dim2_d_vtruth_eq dim2_d_closed_eval_eq
  by (rule refl)

text \<open>Legacy source: RI_Guard_Semantics.thy, declaration ri_vverdict. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_vverdict :: "'b dim2_free_grade ri_vctx \<Rightarrow> ri_vcond \<Rightarrow> ri_verdict" where
  "dim2_d_vverdict T c =
    (if (\<forall>s. dim2_d_typed_vsubst T Map.empty s \<longrightarrow> dim2_d_vsat s c) then RITrue
     else if (\<forall>s. dim2_d_typed_vsubst T Map.empty s \<longrightarrow> \<not> dim2_d_vsat s c) then RIFalse
     else RIUnknown)"
lemma dim2_d_vverdict_eq: "dim2_d_vverdict = ri_vverdict"
  unfolding dim2_d_vverdict_def ri_vverdict_def dim2_d_typed_vsubst_eq dim2_d_vsat_eq
  by (rule refl)

text \<open>Legacy source: RI_Guard_Semantics.thy, declaration ri_nverdict. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nverdict :: "'b dim2_free_grade ri_nctx \<Rightarrow> ri_ncond \<Rightarrow> ri_verdict" where
  "dim2_d_nverdict G c = (if dim2_d_nsat id c then RITrue else RIFalse)"
lemma dim2_d_nverdict_eq: "dim2_d_nverdict = ri_nverdict"
  unfolding dim2_d_nverdict_def ri_nverdict_def dim2_d_nsat_eq
  by (rule refl)

text \<open>Legacy source: RI_Guard_Semantics.thy, declaration ri_ncond_eq. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_ncond_eq :: "'b dim2_free_grade ri_nctx \<Rightarrow> ri_ncond \<Rightarrow> ri_ncond \<Rightarrow> bool" where
  "dim2_d_ncond_eq G c d \<longleftrightarrow>
   dim2_d_ncond_wf G c \<and> dim2_d_ncond_wf G d \<and> dim2_d_ncond_names c = dim2_d_ncond_names d \<and>
   (\<forall>H g. dim2_d_typed_map G H g \<longrightarrow> dim2_d_nsat g c = dim2_d_nsat g d)"
lemma dim2_d_ncond_eq_eq: "dim2_d_ncond_eq = ri_ncond_eq"
  unfolding dim2_d_ncond_eq_def ri_ncond_eq_def dim2_d_nsat_eq dim2_d_ncond_names_eq dim2_d_typed_map_eq dim2_d_ncond_wf_eq
  by (rule refl)

text \<open>Legacy source: RI_Guard_Semantics.thy, declaration ri_vcond_eq. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_vcond_eq :: "'b dim2_free_grade ri_vctx \<Rightarrow> ri_vcond \<Rightarrow> ri_vcond \<Rightarrow> bool" where
  "dim2_d_vcond_eq T c d \<longleftrightarrow> dim2_d_vcond_wf T c \<and> dim2_d_vcond_wf T d \<and>
   (\<forall>s. dim2_d_typed_vsubst T Map.empty s \<longrightarrow> dim2_d_vsat s c = dim2_d_vsat s d)"
lemma dim2_d_vcond_eq_eq: "dim2_d_vcond_eq = ri_vcond_eq"
  unfolding dim2_d_vcond_eq_def ri_vcond_eq_def dim2_d_typed_vsubst_eq dim2_d_vsat_eq dim2_d_vcond_wf_eq
  by (rule refl)

text \<open>Legacy source: RI_Guard_Transport.thy, declaration ri_ctx_extends. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_ctx_extends :: "('a \<Rightarrow> 'b option) \<Rightarrow> ('a \<Rightarrow> 'b option) \<Rightarrow> bool" where
  "dim2_d_ctx_extends C E \<longleftrightarrow> (\<forall>x K. C x = Some K \<longrightarrow> E x = Some K)"
lemma dim2_d_ctx_extends_eq: "dim2_d_ctx_extends = ri_ctx_extends"
  unfolding dim2_d_ctx_extends_def ri_ctx_extends_def
  by (rule refl)

text \<open>Legacy source: RI_Process_Syntax.thy, declaration ri_proc_names. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_proc_names :: "'b dim2_free_grade ri_proc \<Rightarrow> ri_name set" where
  "dim2_d_proc_names P = atom -` supp P"
lemma dim2_d_proc_names_eq: "dim2_d_proc_names = ri_proc_names"
  unfolding dim2_d_proc_names_def ri_proc_names_def
  by (rule refl)

text \<open>Legacy source: RI_Process_Syntax.thy, declaration ri_proc_vars. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_proc_vars :: "'b dim2_free_grade ri_proc \<Rightarrow> ri_vvar set" where
  "dim2_d_proc_vars P = atom -` supp P"
lemma dim2_d_proc_vars_eq: "dim2_d_proc_vars = ri_proc_vars"
  unfolding dim2_d_proc_vars_def ri_proc_vars_def
  by (rule refl)

text \<open>Legacy source: RI_Process_Typing.thy, declaration ri_proc_wf. Shared syntax; free-vector coordinates.\<close>
inductive dim2_d_proc_wf :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  WFZero: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> dim2_d_proc_wf G T RIPZero"
| WFPar: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    dim2_d_proc_wf G T P \<Longrightarrow> dim2_d_proc_wf G T Q \<Longrightarrow> dim2_d_proc_wf G T (RIPPar P Q)"
| WFRep: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    dim2_d_proc_wf G T P \<Longrightarrow> dim2_d_proc_wf G T (RIPRep P)"
| WFNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    dim2_d_proc_wf (G(n := Some K)) T P \<Longrightarrow> dim2_d_proc_wf G T (RIPNew n K P)"
| WFNIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    G a = Some RINameKind \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    dim2_d_proc_wf (G(n := Some K)) T P \<Longrightarrow> dim2_d_proc_wf G T (RIPNIn a n K P)"
| WFNOut: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    G a = Some RINameKind \<Longrightarrow> G n = Some K \<Longrightarrow> dim2_d_proc_wf G T (RIPNOut a n)"
| WFVIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    dim2_d_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow>
    dim2_d_proc_wf G (T(x := Some D)) P \<Longrightarrow> dim2_d_proc_wf G T (RIPVIn e x P)"
| WFVOut: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    G a = Some (RIValueKind D) \<Longrightarrow> dim2_d_value_adm T v D \<Longrightarrow>
    dim2_d_proc_wf G T (RIPVOut a v)"
| WFNGuard: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    dim2_d_ncond_wf G c \<Longrightarrow> dim2_d_proc_wf G T P \<Longrightarrow> dim2_d_proc_wf G T (RIPNGuard c P)"
| WFVGuard: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    dim2_d_vcond_wf T c \<Longrightarrow> dim2_d_proc_wf G T P \<Longrightarrow> dim2_d_proc_wf G T (RIPVGuard c P)"
lemma dim2_d_proc_wf_eq: "dim2_d_proc_wf = ri_proc_wf"
  apply (intro ext iffI)
   apply (erule dim2_d_proc_wf.induct[unfolded dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq])
  apply (rule ri_proc_wf.WFZero; assumption)
  apply (rule ri_proc_wf.WFPar; assumption)
  apply (rule ri_proc_wf.WFRep; assumption)
  apply (rule ri_proc_wf.WFNew; assumption)
  apply (rule ri_proc_wf.WFNIn; assumption)
  apply (rule ri_proc_wf.WFNOut; assumption)
  apply (rule ri_proc_wf.WFVIn; assumption)
  apply (rule ri_proc_wf.WFVOut; assumption)
  apply (rule ri_proc_wf.WFNGuard; assumption)
  apply (rule ri_proc_wf.WFVGuard; assumption)
  apply (erule ri_proc_wf.induct)
  apply (rule dim2_d_proc_wf.WFZero[unfolded dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_wf.WFPar[unfolded dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_wf.WFRep[unfolded dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_wf.WFNew[unfolded dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_wf.WFNIn[unfolded dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_wf.WFNOut[unfolded dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_wf.WFVIn[unfolded dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_wf.WFVOut[unfolded dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_wf.WFNGuard[unfolded dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_wf.WFVGuard[unfolded dim2_d_vcond_wf_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  done

text \<open>Legacy source: RI_Process_Substitution_Typing.thy, declaration ri_subst_pair. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_subst_pair :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> bool" where
  "dim2_d_subst_pair G T H U g s \<longleftrightarrow> dim2_d_typed_map G H g \<and> dim2_d_typed_vsubst T U s"
lemma dim2_d_subst_pair_eq: "dim2_d_subst_pair = ri_subst_pair"
  unfolding dim2_d_subst_pair_def ri_subst_pair_def dim2_d_typed_vsubst_eq dim2_d_typed_map_eq
  by (rule refl)

text \<open>Legacy source: RI_Process_Substitution_Typing.thy, declaration ri_proc_subst. Shared syntax; free-vector coordinates.\<close>
inductive dim2_d_proc_subst :: "'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow>
    (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow>
    'b dim2_free_grade ri_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool" where
  PSZero: "dim2_d_subst_pair G T H U g s \<Longrightarrow>
    dim2_d_proc_subst G T H U g s RIPZero RIPZero"
| PSPar: "dim2_d_subst_pair G T H U g s \<Longrightarrow>
    dim2_d_proc_subst G T H U g s P P' \<Longrightarrow> dim2_d_proc_subst G T H U g s Q Q' \<Longrightarrow>
    dim2_d_proc_subst G T H U g s (RIPPar P Q) (RIPPar P' Q')"
| PSRep: "dim2_d_subst_pair G T H U g s \<Longrightarrow> dim2_d_proc_subst G T H U g s P P' \<Longrightarrow>
    dim2_d_proc_subst G T H U g s (RIPRep P) (RIPRep P')"
| PSNew: "dim2_d_subst_pair G T H U g s \<Longrightarrow> a \<notin> dom G \<Longrightarrow> b \<notin> dom H \<Longrightarrow>
    dim2_d_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P P' \<Longrightarrow>
    dim2_d_proc_subst G T H U g s (RIPNew a K P) (RIPNew b K P')"
| PSNIn: "dim2_d_subst_pair G T H U g s \<Longrightarrow> G a = Some RINameKind \<Longrightarrow>
    n \<notin> dom G \<Longrightarrow> m \<notin> dom H \<Longrightarrow>
    dim2_d_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P P' \<Longrightarrow>
    dim2_d_proc_subst G T H U g s (RIPNIn a n K P) (RIPNIn (g a) m K P')"
| PSNOut: "dim2_d_subst_pair G T H U g s \<Longrightarrow> G a = Some RINameKind \<Longrightarrow> G n = Some K \<Longrightarrow>
    dim2_d_proc_subst G T H U g s (RIPNOut a n) (RIPNOut (g a) (g n))"
| PSVIn: "dim2_d_subst_pair G T H U g s \<Longrightarrow> dim2_d_input_dim G e D \<Longrightarrow>
    x \<notin> dom T \<Longrightarrow> y \<notin> dom U \<Longrightarrow>
    dim2_d_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P' \<Longrightarrow>
    dim2_d_proc_subst G T H U g s (RIPVIn e x P) (RIPVIn (ri_rename g e) y P')"
| PSVOut: "dim2_d_subst_pair G T H U g s \<Longrightarrow> G a = Some (RIValueKind D) \<Longrightarrow>
    dim2_d_value_adm T v D \<Longrightarrow>
    dim2_d_proc_subst G T H U g s (RIPVOut a v) (RIPVOut (g a) (ri_subst_expr s id v))"
| PSNGuard: "dim2_d_subst_pair G T H U g s \<Longrightarrow> dim2_d_ncond_wf G c \<Longrightarrow>
    dim2_d_proc_subst G T H U g s P P' \<Longrightarrow>
    dim2_d_proc_subst G T H U g s (RIPNGuard c P) (RIPNGuard (dim2_d_ncond_rename g c) P')"
| PSVGuard: "dim2_d_subst_pair G T H U g s \<Longrightarrow> dim2_d_vcond_wf T c \<Longrightarrow>
    dim2_d_proc_subst G T H U g s P P' \<Longrightarrow>
    dim2_d_proc_subst G T H U g s (RIPVGuard c P) (RIPVGuard (dim2_d_vcond_subst s c) P')"
lemma dim2_d_proc_subst_eq: "dim2_d_proc_subst = ri_proc_subst"
  apply (intro ext iffI)
   apply (erule dim2_d_proc_subst.induct[unfolded dim2_d_subst_pair_eq dim2_d_vcond_wf_eq dim2_d_ncond_rename_eq dim2_d_vcond_subst_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq])
  apply (rule ri_proc_subst.PSZero; assumption)
  apply (rule ri_proc_subst.PSPar; assumption)
  apply (rule ri_proc_subst.PSRep; assumption)
  apply (rule ri_proc_subst.PSNew; assumption)
  apply (rule ri_proc_subst.PSNIn; assumption)
  apply (rule ri_proc_subst.PSNOut; assumption)
  apply (rule ri_proc_subst.PSVIn; assumption)
  apply (rule ri_proc_subst.PSVOut; assumption)
  apply (rule ri_proc_subst.PSNGuard; assumption)
  apply (rule ri_proc_subst.PSVGuard; assumption)
  apply (erule ri_proc_subst.induct)
  apply (rule dim2_d_proc_subst.PSZero[unfolded dim2_d_subst_pair_eq dim2_d_vcond_wf_eq dim2_d_ncond_rename_eq dim2_d_vcond_subst_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_subst.PSPar[unfolded dim2_d_subst_pair_eq dim2_d_vcond_wf_eq dim2_d_ncond_rename_eq dim2_d_vcond_subst_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_subst.PSRep[unfolded dim2_d_subst_pair_eq dim2_d_vcond_wf_eq dim2_d_ncond_rename_eq dim2_d_vcond_subst_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_subst.PSNew[unfolded dim2_d_subst_pair_eq dim2_d_vcond_wf_eq dim2_d_ncond_rename_eq dim2_d_vcond_subst_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_subst.PSNIn[unfolded dim2_d_subst_pair_eq dim2_d_vcond_wf_eq dim2_d_ncond_rename_eq dim2_d_vcond_subst_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_subst.PSNOut[unfolded dim2_d_subst_pair_eq dim2_d_vcond_wf_eq dim2_d_ncond_rename_eq dim2_d_vcond_subst_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_subst.PSVIn[unfolded dim2_d_subst_pair_eq dim2_d_vcond_wf_eq dim2_d_ncond_rename_eq dim2_d_vcond_subst_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_subst.PSVOut[unfolded dim2_d_subst_pair_eq dim2_d_vcond_wf_eq dim2_d_ncond_rename_eq dim2_d_vcond_subst_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_subst.PSNGuard[unfolded dim2_d_subst_pair_eq dim2_d_vcond_wf_eq dim2_d_ncond_rename_eq dim2_d_vcond_subst_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  apply (rule dim2_d_proc_subst.PSVGuard[unfolded dim2_d_subst_pair_eq dim2_d_vcond_wf_eq dim2_d_ncond_rename_eq dim2_d_vcond_subst_eq dim2_d_ncond_wf_eq dim2_d_value_adm_eq dim2_d_input_dim_eq]; assumption)
  done

end
