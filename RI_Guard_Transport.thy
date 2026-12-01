theory RI_Guard_Transport
  imports RI_Static_Equivariance
begin

text \<open>Verdict transport, and finite-context extension. The name
  verdict is invariant under bijections, not under arbitrary name maps.\<close>

lemma ri_nsat_id_perm:
  fixes c :: ri_ncond
  shows "ri_nsat id (p \<bullet> c) = ri_nsat id c"
  unfolding ri_nsat_def
  by (induction c) (auto simp: permute_prod.simps)

lemma ri_nverdict_perm:
  "ri_nverdict (p \<bullet> G) (p \<bullet> c) = ri_nverdict G c"
  unfolding ri_nverdict_def ri_nsat_id_perm by (rule refl)

lemma ri_vverdict_true_perm_forward:
  assumes fin: "finite (dom T)" and h: "ri_vverdict T c = RITrue"
  shows "ri_vverdict (p \<bullet> T) (p \<bullet> c) = RITrue"
proof -
  have tr: "ri_vverdict (p \<bullet> T) (ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) c) = RITrue"
    by (rule ri_vverdict_true_subst, rule h, rule ri_typed_vsubst_perm, rule fin)
  show ?thesis by (rule tr[unfolded ri_vcond_subst_perm])
qed
lemma ri_vverdict_false_perm_forward:
  assumes fin: "finite (dom T)" and h: "ri_vverdict T c = RIFalse"
  shows "ri_vverdict (p \<bullet> T) (p \<bullet> c) = RIFalse"
proof -
  have fl: "ri_vverdict (p \<bullet> T) (ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) c) = RIFalse"
    by (rule ri_vverdict_false_subst, rule h, rule ri_typed_vsubst_perm, rule fin)
  show ?thesis by (rule fl[unfolded ri_vcond_subst_perm])
qed

lemma ri_vverdict_perm:
  assumes fin: "finite (dom T)"
  shows "ri_vverdict (p \<bullet> T) (p \<bullet> c) = ri_vverdict T c"
proof (cases "ri_vverdict T c")
  case RITrue
  have "ri_vverdict (p \<bullet> T) (p \<bullet> c) = RITrue"
    by (rule ri_vverdict_true_perm_forward, rule fin, rule RITrue)
  then show ?thesis using RITrue by simp
next
  case RIFalse
  have "ri_vverdict (p \<bullet> T) (p \<bullet> c) = RIFalse"
    by (rule ri_vverdict_false_perm_forward, rule fin, rule RIFalse)
  then show ?thesis using RIFalse by simp
next
  case RIUnknown
  note orig = RIUnknown
  have fp: "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite[OF fin])
  show ?thesis
  proof (cases "ri_vverdict (p \<bullet> T) (p \<bullet> c)")
    case RITrue
    have inverse_step: "ri_vverdict ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> c)) = RITrue"
      by (rule ri_vverdict_true_perm_forward, rule fp, rule RITrue)
    have "ri_vverdict T c = RITrue" using inverse_step by (simp only: permute_minus_cancel)
    with orig show ?thesis by simp
  next
    case RIFalse
    have inverse_step: "ri_vverdict ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> c)) = RIFalse"
      by (rule ri_vverdict_false_perm_forward, rule fp, rule RIFalse)
    have "ri_vverdict T c = RIFalse" using inverse_step by (simp only: permute_minus_cancel)
    with orig show ?thesis by simp
  next
    case RIUnknown
    show ?thesis using orig RIUnknown by simp
  qed
qed

lemma ri_typed_map_extension:
  assumes fg: "finite (dom G)" and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
  shows "ri_typed_map G H id"
  using fg fh ext by (simp add: ri_typed_map_def ri_ctx_extends_def)

lemma ri_typed_vsubst_extension:
  fixes T U :: "'d ri_vctx"
  assumes ft: "finite (dom T)" and fu: "finite (dom U)" and ext: "ri_ctx_extends T U"
  shows "ri_typed_vsubst T U RI_X"
proof -
  have at: "\<forall>x D. T x = Some D \<longrightarrow> ri_value_adm U (RI_X x) D"
  proof (intro allI impI)
    fix x D assume d: "T x = Some D"
    show "ri_value_adm U (RI_X x) D"
      by (rule ri_value_adm.Var, rule ri_ctx_extends_at[OF ext d])
  qed
  show ?thesis unfolding ri_typed_vsubst_def by (rule conjI[OF ft conjI[OF fu at]])
qed

lemma ri_value_subst_identity [simp]:
  fixes v :: ri_value_expression
  shows "ri_subst_expr RI_X id v = v"
  by (induction v) (simp_all only: ri_subst_expr.simps id_apply)
lemma ri_ncond_rename_identity [simp]: "ri_ncond_rename id c = c"
  unfolding ri_ncond_rename_def
  by (induction c) (auto split: prod.splits)
lemma ri_vcond_subst_identity [simp]: "ri_vcond_subst RI_X c = c"
  unfolding ri_vcond_subst_def
  by (induction c) (auto split: prod.splits)

lemma ri_ncond_eq_weaken:
  assumes fg: "finite (dom G)" and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
      and eq: "ri_ncond_eq G c d"
  shows "ri_ncond_eq H c d"
proof -
  have m: "ri_typed_map G H id" by (rule ri_typed_map_extension[OF fg fh ext])
  have h: "ri_ncond_eq H (ri_ncond_rename id c) (ri_ncond_rename id d)"
    by (rule ri_ncond_eq_rename[OF eq m])
  show ?thesis by (rule h[unfolded ri_ncond_rename_identity])
qed
lemma ri_vcond_eq_weaken:
  assumes ft: "finite (dom T)" and fu: "finite (dom U)" and ext: "ri_ctx_extends T U"
      and eq: "ri_vcond_eq T c d"
  shows "ri_vcond_eq U c d"
proof -
  have m: "ri_typed_vsubst T U RI_X" by (rule ri_typed_vsubst_extension[OF ft fu ext])
  have h: "ri_vcond_eq U (ri_vcond_subst RI_X c) (ri_vcond_subst RI_X d)"
    by (rule ri_vcond_eq_subst[OF eq m])
  show ?thesis by (rule h[unfolded ri_vcond_subst_identity])
qed


lemma ri_ncond_wf_weaken:
  assumes fg: "finite (dom G)" and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
      and wf: "ri_ncond_wf G c"
  shows "ri_ncond_wf H c"
proof -
  have m: "ri_typed_map G H id" by (rule ri_typed_map_extension[OF fg fh ext])
  have h: "ri_ncond_wf H (ri_ncond_rename id c)"
    by (rule ri_ncond_wf_rename[OF wf m])
  show ?thesis by (rule h[unfolded ri_ncond_rename_identity])
qed
lemma ri_vcond_wf_weaken:
  assumes ft: "finite (dom T)" and fu: "finite (dom U)" and ext: "ri_ctx_extends T U"
      and wf: "ri_vcond_wf T c"
  shows "ri_vcond_wf U c"
proof -
  have m: "ri_typed_vsubst T U RI_X" by (rule ri_typed_vsubst_extension[OF ft fu ext])
  have h: "ri_vcond_wf U (ri_vcond_subst RI_X c)"
    by (rule ri_vcond_wf_subst[OF wf m])
  show ?thesis by (rule h[unfolded ri_vcond_subst_identity])
qed
lemma ri_value_eq_weaken:
  assumes ft: "finite (dom T)" and fu: "finite (dom U)" and ext: "ri_ctx_extends T U"
      and eq: "ri_value_eq T D v w"
  shows "ri_value_eq U D v w"
proof -
  have m: "ri_typed_vsubst T U RI_X" by (rule ri_typed_vsubst_extension[OF ft fu ext])
  have h: "ri_value_eq U D (ri_subst_expr RI_X id v) (ri_subst_expr RI_X id w)"
    by (rule ri_value_eq_subst[OF eq m])
  show ?thesis by (rule h[unfolded ri_value_subst_identity])
qed

end
