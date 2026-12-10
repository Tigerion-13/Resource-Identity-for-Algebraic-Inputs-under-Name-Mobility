theory RI_Regression_Input_Full_Abstraction
  imports RI_Input_Full_Abstraction
    RI_Regression_Fixed_Sync_Transport
begin

text \<open>Nonidentical input syntax, with the common continuation and
finite future world universally quantified. Exercise all three relations.\<close>
lemma ri_double_neg_full_abstraction_example:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and d: "ri_input_dim G e D"
  shows "ri_input_sbc k G e (RINeg (RINeg e)) D"
    and "ri_input_wbc k G e (RINeg (RINeg e)) D"
    and "ri_input_ewbc k G e (RINeg (RINeg e)) D"
proof -
  let ?f = "RINeg (RINeg e)"
  have df: "ri_input_dim G ?f D" by (rule ri_input_dim.Neg, rule ri_input_dim.Neg, rule d)
  have iso: "ri_input_iso k e k ?f" by (rule ri_double_neg_input_iso)
  have sb: "ri_input_iso k e k ?f \<longleftrightarrow> ri_input_sbc k G e ?f D"
    by (rule ri_finite_input_full_abstraction(2), rule fg, rule d, rule df)
  have wb: "ri_input_sbc k G e ?f D \<longleftrightarrow> ri_input_wbc k G e ?f D"
    by (rule ri_finite_input_full_abstraction(3), rule fg, rule d, rule df)
  have eb: "ri_input_ewbc k G e ?f D \<longleftrightarrow> ri_input_iso k e k ?f"
    by (rule ri_finite_input_full_abstraction(1), rule fg, rule d, rule df)
  show strong: "ri_input_sbc k G e ?f D" by (rule iffD1, rule sb, rule iso)
  show "ri_input_wbc k G e ?f D" by (rule iffD1, rule wb, rule strong)
  show "ri_input_ewbc k G e ?f D" by (rule iffD2, rule eb, rule iso)
qed

text \<open>Conversely, failure of presentation isomorphism excludes all
three uniform equivalences, without requiring a canonical source trace.\<close>
lemma ri_noniso_no_uniform_equivalence:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
    and no: "\<not> ri_input_iso k e k f"
  shows "\<not> ri_input_wbc k G e f D"
    and "\<not> ri_input_sbc k G e f D"
    and "\<not> ri_input_ewbc k G e f D"
proof -
  show nw: "\<not> ri_input_wbc k G e f D"
  proof (rule notI)
    assume w: "ri_input_wbc k G e f D"
    have iso: "ri_input_iso k e k f"
      by (rule ri_input_uniform_wbc_iso[where G=G and D=D], rule fg, rule de, rule df, rule w)
    show False by (rule notE, rule no, rule iso)
  qed
  show "\<not> ri_input_sbc k G e f D"
  proof (rule notI)
    assume s: "ri_input_sbc k G e f D"
    have w: "ri_input_wbc k G e f D" by (rule ri_input_uniform_sbc_wbc, rule s)
    show False by (rule notE, rule nw, rule w)
  qed
  show "\<not> ri_input_ewbc k G e f D"
  proof (rule notI)
    assume s: "ri_input_ewbc k G e f D"
    have w: "ri_input_wbc k G e f D" by (rule ri_input_uniform_ewbc_wbc, rule s)
    show False by (rule notE, rule nw, rule w)
  qed
qed

end
