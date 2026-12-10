theory DIM2_Static_Checks
  imports DIM2_Grade_Instances RI_Static_Typing RI_Nominal_Static RI_Process_Syntax
begin

text \<open>Checks use the actual RI constructors and predicates imported from
  the selected IF8R closure, not DIM1's toy process datatype.\<close>

lemma dim2_literal_all_grades:
  fixes T :: "'d::ab_group_add ri_vctx"
  shows "ri_value_adm T (RI_C r) D"
  by (rule ri_value_adm.Lit)

lemma dim2_empty_new_kind:
  fixes K :: "dim2_empty_grade ri_kind"
  shows "K = RINameKind \<or> K = RIValueKind ri_dim_one"
  by (rule dim2_empty_kind_all)

lemmas dim2_static_replay = ri_input_dim_unique ri_input_dim_rename
  ri_value_adm_subst ri_typed_vsubst_comp ri_closing_closed

declare [[show_sorts = true]]
thm dim2_static_replay


ML \<open>
  val dim2_facts = @{thms dim2_static_replay dim2_literal_all_grades
    ri_grade_bij dim2_empty_dim_all dim2_empty_kind_all
    dim2_abstract_grade_action dim2_abstract_grade_support };
  val dim2_oracles = Thm_Deps.all_oracles dim2_facts;
  val _ = if null dim2_oracles then
    writeln ("DIM2 selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_facts))
    else error "DIM2 selected-fact oracle audit failed";
\<close>

end
