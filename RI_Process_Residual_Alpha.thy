theory RI_Process_Residual_Alpha
  imports RI_LTS_Equivariance
begin

text \<open>Alpha is an orbit of the joint action/derivative pair under
permutations fixing every declared source name and value variable. It is
not the quotient of the label alone. This is a process-level carrier;
semantic handle worlds and their charts are not introduced here.\<close>
definition ri_base_fixes :: "perm \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> bool" where
  "ri_base_fixes p G T \<longleftrightarrow> (\<forall>a\<in>dom G. p \<bullet> a = a) \<and> (\<forall>x\<in>dom T. p \<bullet> x = x)"

lemma ri_base_fixes_zero: "ri_base_fixes 0 G T"
  unfolding ri_base_fixes_def by (simp add: permute_zero)

lemma ri_base_fixes_plus:
  assumes p: "ri_base_fixes p G T" and q: "ri_base_fixes q G T"
  shows "ri_base_fixes (p + q) G T"
  using p q unfolding ri_base_fixes_def permute_plus by auto

lemma ri_boundary_inverse_fixed:
  fixes a :: "'a::pt"
  assumes eq: "p \<bullet> a = a"
  shows "(-p) \<bullet> a = a"
proof -
  have h: "(-p) \<bullet> (p \<bullet> a) = (-p) \<bullet> a" by (simp only: eq)
  have h': "a = (-p) \<bullet> a" by (fact h[unfolded permute_minus_cancel])
  show ?thesis by (rule sym, rule h')
qed

lemma ri_base_fixes_inverse:
  assumes p: "ri_base_fixes p G T"
  shows "ri_base_fixes (-p) G T"
  using p unfolding ri_base_fixes_def by (auto intro: ri_boundary_inverse_fixed)

lemma ri_boundary_ctx_fixed:
  fixes C :: "'a::pt \<Rightarrow> 'b::pure option"
  assumes fixed: "\<forall>a\<in>dom C. p \<bullet> a = a"
  shows "p \<bullet> C = C"
proof (rule ri_boundary_perm_ext[where p=p])
  fix a :: 'a
  have old: "(p \<bullet> C) (p \<bullet> a) = C a" by (rule ri_ctx_perm_at)
  have same: "C a = C (p \<bullet> a)"
  proof (cases "a \<in> dom C")
    case True
    have eq: "p \<bullet> a = a" by (rule bspec, rule fixed, rule True)
    show ?thesis unfolding eq by (rule refl)
  next
    case False
    have no: "p \<bullet> a \<notin> dom C"
    proof (rule notI)
      assume mem: "p \<bullet> a \<in> dom C"
      have eq: "p \<bullet> (p \<bullet> a) = p \<bullet> a" by (rule bspec, rule fixed, rule mem)
      have eq': "p \<bullet> a = a" by (rule ri_boundary_perm_eq[THEN iffD1], rule eq)
      have "a \<in> dom C" by (fact mem[unfolded eq'])
      with False show False by contradiction
    qed
    have ca: "C a = None" using False unfolding dom_def by (cases "C a") auto
    have cb: "C (p \<bullet> a) = None" using no unfolding dom_def by (cases "C (p \<bullet> a)") auto
    show ?thesis unfolding ca cb by (rule refl)
  qed
  show "(p \<bullet> C) (p \<bullet> a) = C (p \<bullet> a)" by (rule trans, rule old, rule same)
qed

lemma ri_base_contexts_fixed:
  assumes f: "ri_base_fixes p G T"
  shows "p \<bullet> G = G" and "p \<bullet> T = T"
proof -
  show "p \<bullet> G = G" by (rule ri_boundary_ctx_fixed, rule f[unfolded ri_base_fixes_def, THEN conjunct1])
  show "p \<bullet> T = T" by (rule ri_boundary_ctx_fixed, rule f[unfolded ri_base_fixes_def, THEN conjunct2])
qed

lemma ri_base_proc_fixed:
  assumes f: "ri_base_fixes p G T" and wf: "ri_proc_wf G T P"
  shows "p \<bullet> P = P"
proof -
  have id: "ri_proc_subst G T G T id RI_X P P" by (rule ri_proc_subst_identity, rule wf)
  have ag: "ri_maps_agree G T id RI_X (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x))"
    using f unfolding ri_maps_agree_def ri_base_fixes_def by auto
  have eq: "P = p \<bullet> P" by (rule ri_proc_subst_perm_result, rule id, rule ag)
  show ?thesis by (rule sym, rule eq)
qed

definition ri_residual_alpha :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_action \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_action \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_residual_alpha G T l Q m R \<longleftrightarrow> (\<exists>p. ri_base_fixes p G T \<and> m = ri_action_move p l \<and> R = p \<bullet> Q)"

lemma ri_residual_alpha_refl: "ri_residual_alpha G T l Q l Q"
  unfolding ri_residual_alpha_def by (rule exI[where x=0]) (simp add: ri_base_fixes_zero permute_zero)

lemma ri_residual_alpha_sym:
  assumes a: "ri_residual_alpha G T l Q m R"
  shows "ri_residual_alpha G T m R l Q"
proof -
  obtain p where f: "ri_base_fixes p G T" and m: "m = ri_action_move p l" and r: "R = p \<bullet> Q"
    using a unfolding ri_residual_alpha_def by (elim exE conjE)
  have f': "ri_base_fixes (-p) G T" by (rule ri_base_fixes_inverse, rule f)
  have l: "l = ri_action_move (-p) m" unfolding m ri_action_move_inverse by (rule refl)
  have q: "Q = (-p) \<bullet> R" unfolding r permute_minus_cancel by (rule refl)
  show ?thesis unfolding ri_residual_alpha_def by (rule exI[where x="-p"], rule conjI, rule f', rule conjI, rule l, rule q)
qed

lemma ri_residual_alpha_trans:
  assumes a: "ri_residual_alpha G T l Q m R" and b: "ri_residual_alpha G T m R n S"
  shows "ri_residual_alpha G T l Q n S"
proof -
  obtain p where p: "ri_base_fixes p G T" and m: "m = ri_action_move p l" and r: "R = p \<bullet> Q"
    using a unfolding ri_residual_alpha_def by (elim exE conjE)
  obtain q where q: "ri_base_fixes q G T" and n: "n = ri_action_move q m" and s: "S = q \<bullet> R"
    using b unfolding ri_residual_alpha_def by (elim exE conjE)
  have f: "ri_base_fixes (q + p) G T" by (rule ri_base_fixes_plus, rule q, rule p)
  have n': "n = ri_action_move (q + p) l" by (fact n[unfolded m ri_action_move_plus])
  have s': "S = (q + p) \<bullet> Q" unfolding permute_plus by (fact s[unfolded r])
  show ?thesis unfolding ri_residual_alpha_def by (rule exI[where x="q + p"], rule conjI, rule f, rule conjI, rule n', rule s')
qed

lemma ri_lts_residual_alpha:
  assumes st: "ri_lts k G T P l Q" and a: "ri_residual_alpha G T l Q m R"
  shows "ri_lts k G T P m R"
proof -
  obtain p where f: "ri_base_fixes p G T" and m: "m = ri_action_move p l" and r: "R = p \<bullet> Q"
    using a unfolding ri_residual_alpha_def by (elim exE conjE)
  have wf: "ri_proc_wf G T P" by (rule ri_lts_source, rule st)
  have pg: "p \<bullet> G = G" by (rule ri_base_contexts_fixed(1), rule f)
  have pt: "p \<bullet> T = T" by (rule ri_base_contexts_fixed(2), rule f)
  have pp: "p \<bullet> P = P" by (rule ri_base_proc_fixed, rule f, rule wf)
  have moved: "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_action_move p l) (p \<bullet> Q)"
    by (rule ri_lts_move_forward, rule st)
  show ?thesis unfolding m r by (fact moved[unfolded pg pt pp])
qed

lemma ri_lts_residual_alpha_iff:
  assumes a: "ri_residual_alpha G T l Q m R"
  shows "ri_lts k G T P l Q \<longleftrightarrow> ri_lts k G T P m R"
proof (rule iffI)
  assume st: "ri_lts k G T P l Q"
  show "ri_lts k G T P m R" by (rule ri_lts_residual_alpha, rule st, rule a)
next
  assume st: "ri_lts k G T P m R"
  show "ri_lts k G T P l Q" by (rule ri_lts_residual_alpha, rule st, rule ri_residual_alpha_sym, rule a)
qed

text \<open>Sets of joint representatives implement the quotient without
choosing canonical binders. Only classes with a typed representative
are used for a given source transition.\<close>
definition ri_residual_class where
  "ri_residual_class G T l Q = {(m,R). ri_residual_alpha G T l Q m R}"

lemma ri_residual_class_eq:
  fixes G :: "'d::fs ri_nctx" and T :: "'d ri_vctx"
  shows "ri_residual_class G T l Q = ri_residual_class G T m R \<longleftrightarrow> ri_residual_alpha G T l Q m R"
proof (rule iffI)
  assume eq: "ri_residual_class G T l Q = ri_residual_class G T m R"
  have mem: "(m,R) \<in> ri_residual_class G T m R"
    unfolding ri_residual_class_def by (simp add: ri_residual_alpha_refl)
  have mem': "(m,R) \<in> ri_residual_class G T l Q" by (subst eq, rule mem)
  show "ri_residual_alpha G T l Q m R" using mem' unfolding ri_residual_class_def by simp
next
  assume a: "ri_residual_alpha G T l Q m R"
  show "ri_residual_class G T l Q = ri_residual_class G T m R"
  proof (rule set_eqI)
    fix z :: "'d ri_action \<times> 'd ri_proc"
    obtain n :: "'d ri_action" and S :: "'d ri_proc" where z: "z = (n,S)"
      by (cases z) auto
    have eq: "ri_residual_alpha G T l Q n S \<longleftrightarrow> ri_residual_alpha G T m R n S"
    proof (rule iffI)
      assume b: "ri_residual_alpha G T l Q n S"
      show "ri_residual_alpha G T m R n S" by (rule ri_residual_alpha_trans, rule ri_residual_alpha_sym, rule a, rule b)
    next
      assume b: "ri_residual_alpha G T m R n S"
      show "ri_residual_alpha G T l Q n S" by (rule ri_residual_alpha_trans, rule a, rule b)
    qed
    show "(z \<in> ri_residual_class G T l Q) = (z \<in> ri_residual_class G T m R)"
      unfolding z ri_residual_class_def by (simp add: eq)
  qed
qed

definition ri_lts_class where
  "ri_lts_class k G T P C \<longleftrightarrow> (\<exists>l Q. ri_lts k G T P l Q \<and> C = ri_residual_class G T l Q)"

lemma ri_lts_class_rep_iff:
  "ri_lts_class k G T P (ri_residual_class G T l Q) \<longleftrightarrow> ri_lts k G T P l Q"
proof (rule iffI)
  assume st: "ri_lts_class k G T P (ri_residual_class G T l Q)"
  obtain m R where raw: "ri_lts k G T P m R" and eq: "ri_residual_class G T l Q = ri_residual_class G T m R"
    using st unfolding ri_lts_class_def by (elim exE conjE)
  have a: "ri_residual_alpha G T l Q m R" by (rule ri_residual_class_eq[THEN iffD1], rule eq)
  show "ri_lts k G T P l Q" by (rule ri_lts_residual_alpha, rule raw, rule ri_residual_alpha_sym, rule a)
next
  assume raw: "ri_lts k G T P l Q"
  show "ri_lts_class k G T P (ri_residual_class G T l Q)" unfolding ri_lts_class_def
    by (rule exI[where x=l], rule exI[where x=Q], rule conjI, rule raw, rule refl)
qed

lemma ri_residual_demand_card:
  fixes G :: "'d::fs ri_nctx" and T :: "'d ri_vctx"
  assumes a: "ri_residual_alpha G T (RIADemand d) Q (RIADemand e) R"
  shows "card (dom d) = card (dom e)"
proof -
  obtain p where fixed: "ri_base_fixes p G T" and eq: "(RIADemand e :: 'd ri_action) = ri_action_move p (RIADemand d)" and der: "R = p \<bullet> Q"
    using a unfolding ri_residual_alpha_def by (elim exE conjE)
  have de: "e = ri_demand_move p d" using eq by simp
  have inj: "inj_on (\<lambda>x::ri_vvar. p \<bullet> x) (dom d)"
    proof (rule inj_onI)
    fix a b :: ri_vvar
    assume "a \<in> dom d" "b \<in> dom d" and eq: "p \<bullet> a = p \<bullet> b"
    show "a = b" by (rule ri_boundary_perm_eq[THEN iffD1], rule eq)
  qed
  show ?thesis unfolding de ri_demand_move_dom by (rule sym, rule card_image, rule inj)
qed

end
