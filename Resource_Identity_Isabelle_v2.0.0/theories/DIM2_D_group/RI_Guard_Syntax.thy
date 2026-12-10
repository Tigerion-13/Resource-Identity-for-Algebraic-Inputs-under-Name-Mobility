theory RI_Guard_Syntax
  imports RI_Nominal_Static
begin

text \<open>Shared Boolean tree grammar for the two distinct condition
  languages of FV157. Atoms of value conditions carry a comparison tag
  (False: equality; True: strict less-than). No truth constants are added
  to either syntax.\<close>

datatype 'a ri_guard = RIGAtom 'a | RIGNot "'a ri_guard"
  | RIGAnd "'a ri_guard" "'a ri_guard" | RIGOr "'a ri_guard" "'a ri_guard"

fun ri_guard_map :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a ri_guard \<Rightarrow> 'b ri_guard" where
  "ri_guard_map f (RIGAtom a) = RIGAtom (f a)"
| "ri_guard_map f (RIGNot c) = RIGNot (ri_guard_map f c)"
| "ri_guard_map f (RIGAnd c d) = RIGAnd (ri_guard_map f c) (ri_guard_map f d)"
| "ri_guard_map f (RIGOr c d) = RIGOr (ri_guard_map f c) (ri_guard_map f d)"

fun ri_guard_eval :: "('a \<Rightarrow> bool) \<Rightarrow> 'a ri_guard \<Rightarrow> bool" where
  "ri_guard_eval f (RIGAtom a) = f a"
| "ri_guard_eval f (RIGNot c) = (\<not> ri_guard_eval f c)"
| "ri_guard_eval f (RIGAnd c d) = (ri_guard_eval f c \<and> ri_guard_eval f d)"
| "ri_guard_eval f (RIGOr c d) = (ri_guard_eval f c \<or> ri_guard_eval f d)"

fun ri_guard_atoms :: "'a ri_guard \<Rightarrow> 'a set" where
  "ri_guard_atoms (RIGAtom a) = {a}"
| "ri_guard_atoms (RIGNot c) = ri_guard_atoms c"
| "ri_guard_atoms (RIGAnd c d) = ri_guard_atoms c \<union> ri_guard_atoms d"
| "ri_guard_atoms (RIGOr c d) = ri_guard_atoms c \<union> ri_guard_atoms d"

lemma ri_guard_atoms_finite [simp]: "finite (ri_guard_atoms c)"
  by (induction c) simp_all
lemma ri_guard_atoms_map:
  "ri_guard_atoms (ri_guard_map f c) = f ` ri_guard_atoms c"
  by (induction c) (simp_all add: image_Un)
lemma ri_guard_eval_map:
  "ri_guard_eval h (ri_guard_map f c) = ri_guard_eval (h \<circ> f) c"
  by (induction c) simp_all
lemma ri_guard_eval_cong:
  assumes "\<And>a. a \<in> ri_guard_atoms c \<Longrightarrow> f a = g a"
  shows "ri_guard_eval f c = ri_guard_eval g c"
  using assms by (induction c) auto

instantiation ri_guard :: (pt) pt
begin
  definition "p \<bullet> (c :: 'a ri_guard) = ri_guard_map (\<lambda>a. p \<bullet> a) c"
  instance
  proof
    fix c :: "'a ri_guard"
    show "0 \<bullet> c = c" by (induction c) (simp_all add: permute_ri_guard_def)
  next
    fix p q :: perm and c :: "'a ri_guard"
    show "(p + q) \<bullet> c = p \<bullet> (q \<bullet> c)"
      by (induction c) (simp_all add: permute_ri_guard_def)
  qed
end

lemma ri_guard_perm [simp]:
  "p \<bullet> RIGAtom a = RIGAtom (p \<bullet> a)"
  "p \<bullet> RIGNot c = RIGNot (p \<bullet> c)"
  "p \<bullet> RIGAnd c d = RIGAnd (p \<bullet> c) (p \<bullet> d)"
  "p \<bullet> RIGOr c d = RIGOr (p \<bullet> c) (p \<bullet> d)"
  by (simp_all add: permute_ri_guard_def)

lemma ri_guard_supp_simps [simp]:
  "supp (RIGAtom a) = supp a"
  "supp (RIGNot c) = supp c"
  "supp (RIGAnd c d) = supp c \<union> supp d"
  "supp (RIGOr c d) = supp c \<union> supp d"
  by (simp_all add: supp_def Collect_imp_eq Collect_neg_eq)

instance ri_guard :: (fs) fs
proof
  fix c :: "'a ri_guard"
  show "finite (supp c)" by (induction c) (simp_all add: finite_supp)
qed

lemma ri_guard_support:
  fixes c :: "'a::pt ri_guard"
  shows "supp c = (\<Union>a\<in>ri_guard_atoms c. supp a)"
  by (induction c) auto

type_synonym ri_ncond = "(ri_name \<times> ri_name) ri_guard"
type_synonym ri_vatom = "bool \<times> (ri_value_expression \<times> ri_value_expression)"
type_synonym ri_vcond = "ri_vatom ri_guard"

abbreviation ri_name_eq_atom :: "ri_name \<Rightarrow> ri_name \<Rightarrow> ri_ncond" where
  "ri_name_eq_atom a b \<equiv> RIGAtom (a,b)"
abbreviation ri_veq_atom :: "ri_value_expression \<Rightarrow> ri_value_expression \<Rightarrow> ri_vcond" where
  "ri_veq_atom v w \<equiv> RIGAtom (False,(v,w))"
abbreviation ri_vlt_atom :: "ri_value_expression \<Rightarrow> ri_value_expression \<Rightarrow> ri_vcond" where
  "ri_vlt_atom v w \<equiv> RIGAtom (True,(v,w))"

fun ri_natom_names :: "ri_name \<times> ri_name \<Rightarrow> ri_name set" where
  "ri_natom_names (a,b) = {a,b}"
fun ri_vatom_vars :: "ri_vatom \<Rightarrow> ri_vvar set" where
  "ri_vatom_vars (b,(v,w)) = ri_expr_vars v \<union> ri_expr_vars w"

definition ri_ncond_names :: "ri_ncond \<Rightarrow> ri_name set" where
  "ri_ncond_names c = (\<Union>a\<in>ri_guard_atoms c. ri_natom_names a)"
definition ri_vcond_vars :: "ri_vcond \<Rightarrow> ri_vvar set" where
  "ri_vcond_vars c = (\<Union>a\<in>ri_guard_atoms c. ri_vatom_vars a)"

lemma ri_ncond_support:
  "supp (c :: ri_ncond) = atom ` ri_ncond_names c"
proof -
  have at: "supp a = atom ` ri_natom_names a" for a :: "ri_name \<times> ri_name"
    by (cases a) (simp add: supp_Pair supp_at_base insert_commute)
  have "supp c = (\<Union>a\<in>ri_guard_atoms c. supp a)"
    by (rule ri_guard_support)
  also have "... = (\<Union>a\<in>ri_guard_atoms c. atom ` ri_natom_names a)"
    by (simp only: at)
  also have "... = atom ` ri_ncond_names c"
    unfolding ri_ncond_names_def by (rule image_UN[symmetric])
  finally show ?thesis .
qed
lemma ri_vcond_support:
  "supp (c :: ri_vcond) = atom ` ri_vcond_vars c"
proof -
  have at: "supp a = atom ` ri_vatom_vars a" for a :: ri_vatom
    by (cases a) (auto simp: supp_Pair pure_supp ri_value_support image_Un split: prod.splits)
  have "supp c = (\<Union>a\<in>ri_guard_atoms c. supp a)"
    by (rule ri_guard_support)
  also have "... = (\<Union>a\<in>ri_guard_atoms c. atom ` ri_vatom_vars a)"
    by (simp only: at)
  also have "... = atom ` ri_vcond_vars c"
    unfolding ri_vcond_vars_def by (rule image_UN[symmetric])
  finally show ?thesis .
qed

fun ri_natom_wf :: "'d ri_nctx \<Rightarrow> (ri_name \<times> ri_name) \<Rightarrow> bool" where
  "ri_natom_wf G (a,b) = (\<exists>K. G a = Some K \<and> G b = Some K)"
fun ri_vatom_wf :: "'d::ab_group_add ri_vctx \<Rightarrow> ri_vatom \<Rightarrow> bool" where
  "ri_vatom_wf T (b,(v,w)) = (\<exists>D. ri_value_adm T v D \<and> ri_value_adm T w D)"

definition ri_ncond_wf where
  "ri_ncond_wf G c \<longleftrightarrow> (\<forall>a\<in>ri_guard_atoms c. ri_natom_wf G a)"
definition ri_vcond_wf where
  "ri_vcond_wf T c \<longleftrightarrow> (\<forall>a\<in>ri_guard_atoms c. ri_vatom_wf T a)"

lemma ri_ncond_wf_rules [simp]:
  "ri_ncond_wf G (RIGAtom a) = ri_natom_wf G a"
  "ri_ncond_wf G (RIGNot c) = ri_ncond_wf G c"
  "ri_ncond_wf G (RIGAnd c d) = (ri_ncond_wf G c \<and> ri_ncond_wf G d)"
  "ri_ncond_wf G (RIGOr c d) = (ri_ncond_wf G c \<and> ri_ncond_wf G d)"
  by (auto simp: ri_ncond_wf_def)
lemma ri_vcond_wf_rules [simp]:
  "ri_vcond_wf T (RIGAtom a) = ri_vatom_wf T a"
  "ri_vcond_wf T (RIGNot c) = ri_vcond_wf T c"
  "ri_vcond_wf T (RIGAnd c d) = (ri_vcond_wf T c \<and> ri_vcond_wf T d)"
  "ri_vcond_wf T (RIGOr c d) = (ri_vcond_wf T c \<and> ri_vcond_wf T d)"
  by (auto simp: ri_vcond_wf_def)

fun ri_natom_rename where "ri_natom_rename g (a,b) = (g a,g b)"
fun ri_vatom_subst where
  "ri_vatom_subst s (b,(v,w)) = (b,(ri_subst_expr s id v,ri_subst_expr s id w))"

definition ri_ncond_rename :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> ri_ncond \<Rightarrow> ri_ncond" where
  "ri_ncond_rename g c = ri_guard_map (ri_natom_rename g) c"
definition ri_vcond_subst :: "(ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vcond \<Rightarrow> ri_vcond" where
  "ri_vcond_subst s c = ri_guard_map (ri_vatom_subst s) c"

lemma ri_ncond_names_rename:
  "ri_ncond_names (ri_ncond_rename g c) = g ` ri_ncond_names c"
proof -
  have at: "ri_natom_names (ri_natom_rename g a) = g ` ri_natom_names a"
    for a :: "ri_name \<times> ri_name" by (cases a) simp
  show ?thesis unfolding ri_ncond_names_def ri_ncond_rename_def ri_guard_atoms_map
    by (auto simp: at)
qed

lemma ri_natom_wf_rename:
  assumes wf: "ri_natom_wf G a" and typed: "ri_typed_map G H g"
  shows "ri_natom_wf H (ri_natom_rename g a)"
proof (cases a)
  case (Pair n m)
  from wf obtain K where n: "G n = Some K" and m: "G m = Some K" unfolding Pair by auto
  have n': "H (g n) = Some K" by (rule ri_typed_map_kind[OF typed n])
  have m': "H (g m) = Some K" by (rule ri_typed_map_kind[OF typed m])
  show ?thesis unfolding Pair ri_natom_rename.simps ri_natom_wf.simps
    by (rule exI[of _ K], rule conjI[OF n' m'])
qed
lemma ri_vatom_wf_subst:
  assumes wf: "ri_vatom_wf T a" and typed: "ri_typed_vsubst T U s"
  shows "ri_vatom_wf U (ri_vatom_subst s a)"
proof -
  obtain b v w where a: "a = (b,(v,w))" by (cases a) (auto split: prod.splits)
  from wf obtain D where v: "ri_value_adm T v D" and w: "ri_value_adm T w D" unfolding a by auto
  have v': "ri_value_adm U (ri_subst_expr s id v) D" by (rule ri_value_adm_subst[OF v typed])
  have w': "ri_value_adm U (ri_subst_expr s id w) D" by (rule ri_value_adm_subst[OF w typed])
  show ?thesis unfolding a ri_vatom_subst.simps ri_vatom_wf.simps
    by (rule exI[of _ D], rule conjI[OF v' w'])
qed
lemma ri_ncond_wf_rename:
  assumes wf: "ri_ncond_wf G c" and typed: "ri_typed_map G H g"
  shows "ri_ncond_wf H (ri_ncond_rename g c)"
  using wf unfolding ri_ncond_wf_def ri_ncond_rename_def ri_guard_atoms_map
  by (auto intro: ri_natom_wf_rename[OF _ typed])
lemma ri_vcond_wf_subst:
  assumes wf: "ri_vcond_wf T c" and typed: "ri_typed_vsubst T U s"
  shows "ri_vcond_wf U (ri_vcond_subst s c)"
  using wf unfolding ri_vcond_wf_def ri_vcond_subst_def ri_guard_atoms_map
  by (auto intro: ri_vatom_wf_subst[OF _ typed])

lemma ri_ncond_rename_perm:
  "ri_ncond_rename (\<lambda>a. p \<bullet> a) c = p \<bullet> c"
  unfolding ri_ncond_rename_def permute_ri_guard_def
  by (rule arg_cong[where f="\<lambda>h. ri_guard_map h c"], rule ext, rename_tac a, case_tac a, simp add: permute_prod.simps)

end
