theory RI_RI2c1_Examples
  imports RI_Guard_Semantics RI_RI2b2_Examples
begin

text \<open>Regression tests: structural support is not polynomial support;
  equal present verdicts do not imply equivalence under future aliasing;
  value conditions can be unknown at a finite open interface.\<close>

lemma ri_cancelled_value_support:
  fixes x :: ri_vvar
  shows "supp (RI_Plus (RI_X x) (RI_Minus (RI_X x)) :: ri_value_expression) = {atom x}"
  by (simp add: ri_value_support)

lemma ri_name_aliasing_not_equiv:
  fixes G :: "'d ri_nctx" and a b :: ri_name and K :: "'d ri_kind"
    and c d :: ri_ncond
  assumes ne: "a \<noteq> b" and fin: "finite (dom G)"
    and a: "G a = Some K" and b: "G b = Some K"
  defines "c \<equiv> ri_name_eq_atom a b"
    and "d \<equiv> RIGAnd c (RIGNot c)"
  shows "ri_ncond_wf G c \<and> ri_ncond_wf G d \<and>
     ri_ncond_names c = ri_ncond_names d \<and>
     ri_nverdict G c = ri_nverdict G d \<and> \<not> ri_ncond_eq G c d"
proof -
  let ?g = "\<lambda>x. if x = b then a else x"
  have typed: "ri_typed_map G G ?g"
    unfolding ri_typed_map_def using fin a b by auto
  have wf: "ri_ncond_wf G c" unfolding c_def by (simp add: a b)
  have wf': "ri_ncond_wf G d" unfolding d_def using wf by simp
  have names: "ri_ncond_names c = ri_ncond_names d"
    unfolding d_def ri_ncond_names_def by simp
  have verdict: "ri_nverdict G c = ri_nverdict G d"
    unfolding d_def c_def ri_nverdict_def ri_nsat_def using ne by simp
  have non: "\<not> ri_ncond_eq G c d"
  proof
    assume eq: "ri_ncond_eq G c d"
    from eq have universal: "\<forall>H g. ri_typed_map G H g \<longrightarrow> ri_nsat g c = ri_nsat g d"
      unfolding ri_ncond_eq_def by (elim conjE) assumption
    have at: "ri_typed_map G G ?g \<longrightarrow> ri_nsat ?g c = ri_nsat ?g d"
      by (rule spec[OF spec[OF universal]])
    have sat: "ri_nsat ?g c = ri_nsat ?g d" by (rule mp[OF at typed])
    from sat show False unfolding d_def c_def ri_nsat_def using ne by simp
  qed
  show ?thesis by (rule conjI[OF wf conjI[OF wf' conjI[OF names conjI[OF verdict non]]]])
qed

lemma ri_open_value_unknown:
  fixes T :: "'d ri_vctx" and x :: ri_vvar and D :: "'d ri_dim"
  assumes fin: "finite (dom T)" and decl: "T x = Some D"
  shows "ri_vcond_wf T (ri_veq_atom (RI_X x) (RI_C 0)) \<and>
         ri_vverdict T (ri_veq_atom (RI_X x) (RI_C 0)) = RIUnknown"
proof -
  let ?c = "ri_veq_atom (RI_X x) (RI_C 0)"
  let ?s = "\<lambda>_ :: ri_vvar. RI_C (0::real)"
  let ?t = "\<lambda>_ :: ri_vvar. RI_C (1::real)"
  have s: "ri_typed_vsubst T Map.empty ?s" by (rule ri_literal_closing[OF fin])
  have t: "ri_typed_vsubst T Map.empty ?t" by (rule ri_literal_closing[OF fin])
  have sat: "ri_vsat ?s ?c" by (simp add: ri_literal_sat ri_vtruth_def)
  have nsat: "\<not> ri_vsat ?t ?c" by (simp add: ri_literal_sat ri_vtruth_def)
  have ex1: "\<exists>s. ri_typed_vsubst T Map.empty s \<and> ri_vsat s ?c"
    by (rule exI[of _ ?s], rule conjI[OF s sat])
  have ex2: "\<exists>s. ri_typed_vsubst T Map.empty s \<and> \<not> ri_vsat s ?c"
    by (rule exI[of _ ?t], rule conjI[OF t nsat])
  have verdict: "ri_vverdict T ?c = RIUnknown"
    by (rule iffD2[OF ri_vverdict_unknown_iff conjI[OF ex1 ex2]])
  have v: "ri_value_adm T (RI_X x) D" by (rule ri_value_adm.Var, rule decl)
  have w: "ri_value_adm T (RI_C 0) D" by (rule ri_value_adm.Lit)
  have wf: "ri_vcond_wf T ?c" unfolding ri_vcond_wf_rules ri_vatom_wf.simps
    by (rule exI[of _ D], rule conjI[OF v w])
  show ?thesis by (rule conjI[OF wf verdict])
qed

end
