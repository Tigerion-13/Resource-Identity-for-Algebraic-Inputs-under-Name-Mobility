theory RI_Guard_Semantics
  imports RI_Guard_Syntax
begin

text \<open>FV157 Guard-Form, V-Sat, V-Verdict, V-Cond-Eq,
  N-Sat, N-Verdict and N-Cond-Eq. Name equivalence quantifies over
  all typed future maps, not just permutations or the current verdict.\<close>

datatype ri_verdict = RITrue | RIFalse | RIUnknown

fun ri_natom_sat :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_name \<times> ri_name) \<Rightarrow> bool" where
  "ri_natom_sat g (a,b) = (g a = g b)"
fun ri_vatom_truth :: "(ri_vvar \<Rightarrow> real) \<Rightarrow> ri_vatom \<Rightarrow> bool" where
  "ri_vatom_truth u (b,(v,w)) = (if b then ri_eval u v < ri_eval u w else ri_eval u v = ri_eval u w)"

definition ri_nsat where "ri_nsat g c = ri_guard_eval (ri_natom_sat g) c"
definition ri_vtruth where "ri_vtruth u c = ri_guard_eval (ri_vatom_truth u) c"
definition ri_vsat :: "(ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vcond \<Rightarrow> bool" where
  "ri_vsat s c = ri_vtruth (\<lambda>x. ri_closed_eval (s x)) c"

lemma ri_closed_subst_eval:
  "ri_closed_eval (ri_subst_expr s id v) = ri_eval (\<lambda>x. ri_closed_eval (s x)) v"
  by (simp only: ri_closed_eval_def ri_eval_subst)

lemma ri_vsat_atoms:
  "ri_vsat s (ri_veq_atom v w) =
     (ri_closed_eval (ri_subst_expr s id v) = ri_closed_eval (ri_subst_expr s id w))"
  "ri_vsat s (ri_vlt_atom v w) =
     (ri_closed_eval (ri_subst_expr s id v) < ri_closed_eval (ri_subst_expr s id w))"
  by (simp_all add: ri_vsat_def ri_vtruth_def ri_closed_subst_eval)

lemma ri_nsat_rename:
  "ri_nsat h (ri_ncond_rename g c) = ri_nsat (h \<circ> g) c"
proof -
  have at: "(ri_natom_sat h \<circ> ri_natom_rename g) a = ri_natom_sat (h \<circ> g) a"
    for a :: "ri_name \<times> ri_name" by (cases a) simp
  show ?thesis unfolding ri_nsat_def ri_ncond_rename_def ri_guard_eval_map
    by (rule ri_guard_eval_cong, rule at)
qed
lemma ri_vtruth_subst:
  "ri_vtruth u (ri_vcond_subst s c) = ri_vtruth (\<lambda>x. ri_eval u (s x)) c"
proof -
  have at: "(ri_vatom_truth u \<circ> ri_vatom_subst s) a = ri_vatom_truth (\<lambda>x. ri_eval u (s x)) a"
    for a :: ri_vatom
    by (cases a) (auto simp: ri_eval_subst split: prod.splits)
  show ?thesis unfolding ri_vtruth_def ri_vcond_subst_def ri_guard_eval_map
    by (rule ri_guard_eval_cong, rule at)
qed
lemma ri_vsat_subst:
  "ri_vsat t (ri_vcond_subst s c) = ri_vsat (\<lambda>x. ri_subst_expr t id (s x)) c"
  unfolding ri_vsat_def ri_vtruth_subst
  by (simp only: ri_closed_subst_eval)

lemma ri_literal_closing:
  fixes T :: "'d::ab_group_add ri_vctx" and u :: "ri_vvar \<Rightarrow> real"
  assumes fin: "finite (dom T)"
  shows "ri_typed_vsubst T Map.empty (\<lambda>x. RI_C (u x))"
proof -
  have empty: "finite (dom (Map.empty :: 'd::ab_group_add ri_vctx))" by simp
  have lit: "\<forall>x D. T x = Some D \<longrightarrow> ri_value_adm (Map.empty :: 'd::ab_group_add ri_vctx) (RI_C (u x)) D"
    by (intro allI impI, rule ri_value_adm.Lit)
  show ?thesis unfolding ri_typed_vsubst_def
    by (rule conjI[OF fin conjI[OF empty lit]])
qed
lemma ri_literal_sat:
  "ri_vsat (\<lambda>x. RI_C (u x)) c = ri_vtruth u c"
  by (simp add: ri_vsat_def ri_closed_eval_def)
lemma ri_closing_exists:
  fixes T :: "'d::ab_group_add ri_vctx"
  assumes fin: "finite (dom T)"
  shows "\<exists>s. ri_typed_vsubst T Map.empty s"
  by (rule exI[of _ "\<lambda>x. RI_C 0"], rule ri_literal_closing[OF fin])

definition ri_vverdict :: "'d::ab_group_add ri_vctx \<Rightarrow> ri_vcond \<Rightarrow> ri_verdict" where
  "ri_vverdict T c =
    (if (\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow> ri_vsat s c) then RITrue
     else if (\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow> \<not> ri_vsat s c) then RIFalse
     else RIUnknown)"
definition ri_nverdict :: "'d ri_nctx \<Rightarrow> ri_ncond \<Rightarrow> ri_verdict" where
  "ri_nverdict G c = (if ri_nsat id c then RITrue else RIFalse)"

lemma ri_vverdict_true_iff:
  "ri_vverdict T c = RITrue \<longleftrightarrow> (\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow> ri_vsat s c)"
proof -
  let ?A = "\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow> ri_vsat s c"
  let ?B = "\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow> \<not> ri_vsat s c"
  show ?thesis
  proof (cases ?A)
    case True
    have verdict: "ri_vverdict T c = RITrue"
      unfolding ri_vverdict_def
      by (rule if_P, rule True)
    show ?thesis
    proof (rule iffI)
      assume "ri_vverdict T c = RITrue"
      show ?A by (rule True)
    next
      assume "?A"
      show "ri_vverdict T c = RITrue" by (rule verdict)
    qed
  next
    case False
    note not_all = False
    have outer: "ri_vverdict T c = (if ?B then RIFalse else RIUnknown)"
      unfolding ri_vverdict_def
      by (rule if_not_P, rule not_all)
    have not_true: "ri_vverdict T c \<noteq> RITrue"
    proof (cases ?B)
      case True
      have inner: "(if ?B then RIFalse else RIUnknown) = RIFalse"
        by (rule if_P, rule True)
      have "ri_vverdict T c = RIFalse"
        by (rule trans[OF outer inner])
      then show ?thesis by simp
    next
      case False
      have inner: "(if ?B then RIFalse else RIUnknown) = RIUnknown"
        by (rule if_not_P, rule False)
      have "ri_vverdict T c = RIUnknown"
        by (rule trans[OF outer inner])
      then show ?thesis by simp
    qed
    show ?thesis
    proof (rule iffI)
      assume yes: "ri_vverdict T c = RITrue"
      have bad: "False" by (rule notE[OF not_true yes])
      from bad show ?A by (rule FalseE)
    next
      assume all: "?A"
      have bad: "False" by (rule notE[OF not_all all])
      from bad show "ri_vverdict T c = RITrue" by (rule FalseE)
    qed
  qed
qed
lemma ri_vverdict_false_iff:
  assumes fin: "finite (dom T)"
  shows "ri_vverdict T c = RIFalse \<longleftrightarrow> (\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow> \<not> ri_vsat s c)"
proof -
  obtain s where s: "ri_typed_vsubst T Map.empty s" using ri_closing_exists[OF fin] by (elim exE) assumption
  show ?thesis using s unfolding ri_vverdict_def by (auto split: if_splits)
qed
lemma ri_vverdict_unknown_iff:
  "ri_vverdict T c = RIUnknown \<longleftrightarrow>
   ((\<exists>s. ri_typed_vsubst T Map.empty s \<and> ri_vsat s c) \<and>
    (\<exists>s. ri_typed_vsubst T Map.empty s \<and> \<not> ri_vsat s c))"
  unfolding ri_vverdict_def by (auto split: if_splits)
lemma ri_nverdict_not_unknown: "ri_nverdict G c \<noteq> RIUnknown"
  by (simp add: ri_nverdict_def split: if_splits)

text \<open>Condition equality is deliberately not syntactic equality. The
  extra equality of structural name supports is essential for scope rules.\<close>
definition ri_ncond_eq :: "'d ri_nctx \<Rightarrow> ri_ncond \<Rightarrow> ri_ncond \<Rightarrow> bool" where
  "ri_ncond_eq G c d \<longleftrightarrow>
   ri_ncond_wf G c \<and> ri_ncond_wf G d \<and> ri_ncond_names c = ri_ncond_names d \<and>
   (\<forall>H g. ri_typed_map G H g \<longrightarrow> ri_nsat g c = ri_nsat g d)"
definition ri_vcond_eq :: "'d::ab_group_add ri_vctx \<Rightarrow> ri_vcond \<Rightarrow> ri_vcond \<Rightarrow> bool" where
  "ri_vcond_eq T c d \<longleftrightarrow> ri_vcond_wf T c \<and> ri_vcond_wf T d \<and>
   (\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow> ri_vsat s c = ri_vsat s d)"

lemma ri_ncond_eq_refl: "ri_ncond_wf G c \<Longrightarrow> ri_ncond_eq G c c"
  by (simp add: ri_ncond_eq_def)
lemma ri_vcond_eq_refl: "ri_vcond_wf T c \<Longrightarrow> ri_vcond_eq T c c"
  by (simp add: ri_vcond_eq_def)
lemma ri_ncond_eq_sym: "ri_ncond_eq G c d \<Longrightarrow> ri_ncond_eq G d c"
  unfolding ri_ncond_eq_def by auto
lemma ri_vcond_eq_sym: "ri_vcond_eq T c d \<Longrightarrow> ri_vcond_eq T d c"
  unfolding ri_vcond_eq_def by auto
lemma ri_ncond_eq_trans: "ri_ncond_eq G c d \<Longrightarrow> ri_ncond_eq G d e \<Longrightarrow> ri_ncond_eq G c e"
  unfolding ri_ncond_eq_def by auto
lemma ri_vcond_eq_trans: "ri_vcond_eq T c d \<Longrightarrow> ri_vcond_eq T d e \<Longrightarrow> ri_vcond_eq T c e"
  unfolding ri_vcond_eq_def by auto

lemma ri_ncond_eq_rename:
  assumes eq: "ri_ncond_eq G c d" and typed: "ri_typed_map G H g"
  shows "ri_ncond_eq H (ri_ncond_rename g c) (ri_ncond_rename g d)"
proof -
  from eq have c: "ri_ncond_wf G c" and d: "ri_ncond_wf G d"
    and names: "ri_ncond_names c = ri_ncond_names d"
    and universal: "\<forall>J h. ri_typed_map G J h \<longrightarrow> ri_nsat h c = ri_nsat h d"
    unfolding ri_ncond_eq_def by auto
  have c': "ri_ncond_wf H (ri_ncond_rename g c)" by (rule ri_ncond_wf_rename[OF c typed])
  have d': "ri_ncond_wf H (ri_ncond_rename g d)" by (rule ri_ncond_wf_rename[OF d typed])
  have names': "ri_ncond_names (ri_ncond_rename g c) = ri_ncond_names (ri_ncond_rename g d)"
    by (simp only: ri_ncond_names_rename names)
  have future: "\<forall>J h. ri_typed_map H J h \<longrightarrow> ri_nsat h (ri_ncond_rename g c) = ri_nsat h (ri_ncond_rename g d)"
  proof (intro allI impI)
    fix J h assume h: "ri_typed_map H J h"
    have comp: "ri_typed_map G J (h \<circ> g)" by (rule ri_typed_map_comp[OF typed h])
    have at: "ri_typed_map G J (h \<circ> g) \<longrightarrow> ri_nsat (h \<circ> g) c = ri_nsat (h \<circ> g) d"
      by (rule spec[OF spec[OF universal]])
    show "ri_nsat h (ri_ncond_rename g c) = ri_nsat h (ri_ncond_rename g d)"
      unfolding ri_nsat_rename by (rule mp[OF at comp])
  qed
  show ?thesis unfolding ri_ncond_eq_def by (rule conjI[OF c' conjI[OF d' conjI[OF names' future]]])
qed

lemma ri_vcond_eq_subst:
  assumes eq: "ri_vcond_eq T c d" and typed: "ri_typed_vsubst T U s"
  shows "ri_vcond_eq U (ri_vcond_subst s c) (ri_vcond_subst s d)"
proof -
  from eq have c: "ri_vcond_wf T c" and d: "ri_vcond_wf T d"
    and universal: "\<forall>t. ri_typed_vsubst T Map.empty t \<longrightarrow> ri_vsat t c = ri_vsat t d"
    unfolding ri_vcond_eq_def by auto
  have c': "ri_vcond_wf U (ri_vcond_subst s c)" by (rule ri_vcond_wf_subst[OF c typed])
  have d': "ri_vcond_wf U (ri_vcond_subst s d)" by (rule ri_vcond_wf_subst[OF d typed])
  have future: "\<forall>t. ri_typed_vsubst U Map.empty t \<longrightarrow> ri_vsat t (ri_vcond_subst s c) = ri_vsat t (ri_vcond_subst s d)"
  proof (intro allI impI)
    fix t assume t: "ri_typed_vsubst U Map.empty t"
    let ?comp = "\<lambda>x. ri_subst_expr t id (s x)"
    have comp: "ri_typed_vsubst T Map.empty ?comp" by (rule ri_typed_vsubst_comp[OF typed t])
    have at: "ri_typed_vsubst T Map.empty ?comp \<longrightarrow> ri_vsat ?comp c = ri_vsat ?comp d"
      by (rule spec[OF universal])
    show "ri_vsat t (ri_vcond_subst s c) = ri_vsat t (ri_vcond_subst s d)"
      unfolding ri_vsat_subst by (rule mp[OF at comp])
  qed
  show ?thesis unfolding ri_vcond_eq_def by (rule conjI[OF c' conjI[OF d' future]])
qed

lemma ri_ncond_eq_verdict:
  assumes eq: "ri_ncond_eq G c d" and fin: "finite (dom G)"
  shows "ri_nverdict G c = ri_nverdict G d"
proof -
  from eq have universal: "\<forall>H g. ri_typed_map G H g \<longrightarrow> ri_nsat g c = ri_nsat g d"
    unfolding ri_ncond_eq_def by (elim conjE) assumption
  have at: "ri_typed_map G G id \<longrightarrow> ri_nsat id c = ri_nsat id d" by (rule spec[OF spec[OF universal]])
  have same: "ri_nsat id c = ri_nsat id d" by (rule mp[OF at ri_typed_map_id[OF fin]])
  show ?thesis unfolding ri_nverdict_def same by (rule refl)
qed
lemma ri_vcond_eq_verdict:
  assumes eq: "ri_vcond_eq T c d"
  shows "ri_vverdict T c = ri_vverdict T d"
proof -
  from eq have universal: "\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow> ri_vsat s c = ri_vsat s d"
    unfolding ri_vcond_eq_def by (elim conjE) assumption
  have t: "(\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow> ri_vsat s c) =
      (\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow> ri_vsat s d)" using universal by auto
  have f: "(\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow> \<not> ri_vsat s c) =
      (\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow> \<not> ri_vsat s d)" using universal by auto
  show ?thesis unfolding ri_vverdict_def t f by (rule refl)
qed

text \<open>Stable verdicts are preserved by typed substitutions. Unknown
  verdicts may become true or false; the converse is not asserted.\<close>
lemma ri_vverdict_true_subst:
  assumes tr: "ri_vverdict T c = RITrue" and typed: "ri_typed_vsubst T U s"
  shows "ri_vverdict U (ri_vcond_subst s c) = RITrue"
proof (rule ri_vverdict_true_iff[THEN iffD2], intro allI impI)
  fix t assume t: "ri_typed_vsubst U Map.empty t"
  have universal: "\<forall>r. ri_typed_vsubst T Map.empty r \<longrightarrow> ri_vsat r c"
    by (rule ri_vverdict_true_iff[THEN iffD1, OF tr])
  have comp: "ri_typed_vsubst T Map.empty (\<lambda>x. ri_subst_expr t id (s x))"
    by (rule ri_typed_vsubst_comp[OF typed t])
  show "ri_vsat t (ri_vcond_subst s c)" unfolding ri_vsat_subst
    by (rule mp[OF spec[OF universal] comp])
qed
lemma ri_vverdict_false_subst:
  assumes fl: "ri_vverdict T c = RIFalse" and typed: "ri_typed_vsubst T U s"
  shows "ri_vverdict U (ri_vcond_subst s c) = RIFalse"
proof -
  from typed have ft: "finite (dom T)" and fu: "finite (dom U)" unfolding ri_typed_vsubst_def by auto
  have universal: "\<forall>r. ri_typed_vsubst T Map.empty r \<longrightarrow> \<not> ri_vsat r c"
    by (rule iffD1[OF ri_vverdict_false_iff[OF ft] fl])
  show ?thesis
  proof (rule iffD2[OF ri_vverdict_false_iff[OF fu]], intro allI impI)
    fix t assume t: "ri_typed_vsubst U Map.empty t"
    have comp: "ri_typed_vsubst T Map.empty (\<lambda>x. ri_subst_expr t id (s x))"
      by (rule ri_typed_vsubst_comp[OF typed t])
    show "\<not> ri_vsat t (ri_vcond_subst s c)" unfolding ri_vsat_subst
      by (rule mp[OF spec[OF universal] comp])
  qed
qed

end
