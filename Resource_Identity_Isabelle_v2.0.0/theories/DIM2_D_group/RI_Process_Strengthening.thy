theory RI_Process_Strengthening
  imports RI_Static_Strengthening
begin

text \<open>Restrict a typing derivation to smaller contexts which retain
  the declarations of all syntactically free atoms. Existing binder
  representatives remain fresh in a subcontext.\<close>
lemma ri_ctx_on_name_vdiff:
  fixes C E :: "'d ri_nctx" and x :: ri_vvar
  assumes "ri_ctx_on C E (S - {atom x})"
  shows "ri_ctx_on C E S"
  using assms unfolding ri_ctx_on_def by auto
lemma ri_ctx_on_var_ndiff:
  fixes C E :: "'d ri_vctx" and a :: ri_name
  assumes "ri_ctx_on C E (S - {atom a})"
  shows "ri_ctx_on C E S"
  using assms unfolding ri_ctx_on_def by auto

lemma ri_proc_wf_local_restrict:
  assumes wf: "ri_proc_wf G T P"
    and eg: "ri_ctx_extends H G" and et: "ri_ctx_extends U T"
    and ng: "ri_ctx_on G H (supp P)" and vt: "ri_ctx_on T U (supp P)"
  shows "ri_proc_wf H U P"
  using wf eg et ng vt
proof (induction arbitrary: H U rule: ri_proc_wf.induct)
  case WFZero
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF WFZero.prems(1) WFZero.hyps(1)])
  have fu: "finite (dom U)" by (rule ri_ctx_extends_finite_small[OF WFZero.prems(2) WFZero.hyps(2)])
  show ?case by (rule ri_proc_wf.WFZero[OF fh fu])
next
  case (WFPar G T P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF WFPar.prems(1) WFPar.hyps(1)])
  have fu: "finite (dom U)" by (rule ri_ctx_extends_finite_small[OF WFPar.prems(2) WFPar.hyps(2)])
  note ng = WFPar.prems(3)[unfolded ri_proc_supp_par]
  note vt = WFPar.prems(4)[unfolded ri_proc_supp_par]
  show ?case by (rule ri_proc_wf.WFPar[OF fh fu],
    rule WFPar.IH(1), rule WFPar.prems(1), rule WFPar.prems(2),
    rule ri_ctx_on_left[OF ng], rule ri_ctx_on_left[OF vt],
    rule WFPar.IH(2), rule WFPar.prems(1), rule WFPar.prems(2),
    rule ri_ctx_on_right[OF ng], rule ri_ctx_on_right[OF vt])
next
  case (WFRep G T P)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF WFRep.prems(1) WFRep.hyps(1)])
  have fu: "finite (dom U)" by (rule ri_ctx_extends_finite_small[OF WFRep.prems(2) WFRep.hyps(2)])
  note ng = WFRep.prems(3)[unfolded ri_proc_supp_rep]
  note vt = WFRep.prems(4)[unfolded ri_proc_supp_rep]
  show ?case by (rule ri_proc_wf.WFRep[OF fh fu],
    rule WFRep.IH, rule WFRep.prems(1), rule WFRep.prems(2), rule ng, rule vt)
next
  case (WFNew G T n K P)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF WFNew.prems(1) WFNew.hyps(1)])
  have fu: "finite (dom U)" by (rule ri_ctx_extends_finite_small[OF WFNew.prems(2) WFNew.hyps(2)])
  note ng = WFNew.prems(3)[unfolded ri_proc_supp_new]
  note vt = WFNew.prems(4)[unfolded ri_proc_supp_new]
  have fr: "n \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF WFNew.prems(1) WFNew.hyps(3)])
  have ext: "ri_ctx_extends (H(n := Some K)) (G(n := Some K))"
    by (rule ri_ctx_extends_update_same[OF WFNew.prems(1)])
  note ng_body = ng
  note vt_body = vt
  have body: "ri_proc_wf (H(n := Some K)) U P"
    by (rule WFNew.IH, rule ext, rule WFNew.prems(2),
        rule ri_ctx_on_update[OF ng_body], rule ri_ctx_on_var_ndiff[OF vt_body])
  show ?case by (rule ri_proc_wf.WFNew[OF fh fu fr body])
next
  case (WFNIn G T a n K P)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF WFNIn.prems(1) WFNIn.hyps(1)])
  have fu: "finite (dom U)" by (rule ri_ctx_extends_finite_small[OF WFNIn.prems(2) WFNIn.hyps(2)])
  note ng = WFNIn.prems(3)[unfolded ri_proc_supp_nin]
  note vt = WFNIn.prems(4)[unfolded ri_proc_supp_nin]
  have eq: "G a = H a" by (rule ri_ctx_on_at[OF ng], simp)
  have decl: "H a = Some RINameKind" by (rule WFNIn.hyps(3)[unfolded eq])
  have fr: "n \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF WFNIn.prems(1) WFNIn.hyps(4)])
  have ext: "ri_ctx_extends (H(n := Some K)) (G(n := Some K))"
    by (rule ri_ctx_extends_update_same[OF WFNIn.prems(1)])
  note ng_body = ri_ctx_on_right[OF ng]
  note vt_body = ri_ctx_on_right[OF vt]
  have body: "ri_proc_wf (H(n := Some K)) U P"
    by (rule WFNIn.IH, rule ext, rule WFNIn.prems(2),
        rule ri_ctx_on_update[OF ng_body], rule ri_ctx_on_var_ndiff[OF vt_body])
  show ?case by (rule ri_proc_wf.WFNIn[OF fh fu decl fr body])
next
  case (WFNOut G T a n K)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF WFNOut.prems(1) WFNOut.hyps(1)])
  have fu: "finite (dom U)" by (rule ri_ctx_extends_finite_small[OF WFNOut.prems(2) WFNOut.hyps(2)])
  note ng = WFNOut.prems(3)[unfolded ri_proc_supp_nout]
  note vt = WFNOut.prems(4)[unfolded ri_proc_supp_nout]
  have a: "G a = H a" by (rule ri_ctx_on_at[OF ng], simp)
  have n: "G n = H n" by (rule ri_ctx_on_at[OF ng], simp)
  show ?case by (rule ri_proc_wf.WFNOut[OF fh fu WFNOut.hyps(3)[unfolded a] WFNOut.hyps(4)[unfolded n]])
next
  case (WFVIn G T e D x P)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF WFVIn.prems(1) WFVIn.hyps(1)])
  have fu: "finite (dom U)" by (rule ri_ctx_extends_finite_small[OF WFVIn.prems(2) WFVIn.hyps(2)])
  note ng = WFVIn.prems(3)[unfolded ri_proc_supp_vin]
  note vt = WFVIn.prems(4)[unfolded ri_proc_supp_vin]
  have dim: "ri_input_dim H e D"
    by (rule ri_input_dim_local[OF WFVIn.hyps(3) ri_ctx_on_left[OF ng]])
  have fr: "x \<notin> dom U" by (rule ri_ctx_extends_absent_small[OF WFVIn.prems(2) WFVIn.hyps(4)])
  have ext: "ri_ctx_extends (U(x := Some D)) (T(x := Some D))"
    by (rule ri_ctx_extends_update_same[OF WFVIn.prems(2)])
  have body: "ri_proc_wf H (U(x := Some D)) P"
    by (rule WFVIn.IH, rule WFVIn.prems(1), rule ext,
        rule ri_ctx_on_name_vdiff[OF ri_ctx_on_right[OF ng]],
        rule ri_ctx_on_update[OF ri_ctx_on_right[OF vt]])
  show ?case by (rule ri_proc_wf.WFVIn[OF fh fu dim fr body])
next
  case (WFVOut G T a D v)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF WFVOut.prems(1) WFVOut.hyps(1)])
  have fu: "finite (dom U)" by (rule ri_ctx_extends_finite_small[OF WFVOut.prems(2) WFVOut.hyps(2)])
  note ng = WFVOut.prems(3)[unfolded ri_proc_supp_vout]
  note vt = WFVOut.prems(4)[unfolded ri_proc_supp_vout]
  have eq: "G a = H a" by (rule ri_ctx_on_at[OF ng], simp)
  have adm: "ri_value_adm U v D" by (rule ri_value_adm_local[OF WFVOut.hyps(4)],
      unfold ri_value_support, rule ri_ctx_on_right[OF vt])
  show ?case by (rule ri_proc_wf.WFVOut[OF fh fu WFVOut.hyps(3)[unfolded eq] adm])
next
  case (WFNGuard G T c P)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF WFNGuard.prems(1) WFNGuard.hyps(1)])
  have fu: "finite (dom U)" by (rule ri_ctx_extends_finite_small[OF WFNGuard.prems(2) WFNGuard.hyps(2)])
  note ng = WFNGuard.prems(3)[unfolded ri_proc_supp_ng]
  note vt = WFNGuard.prems(4)[unfolded ri_proc_supp_ng]
  have cond: "ri_ncond_wf H c"
    by (rule ri_ncond_wf_local[OF WFNGuard.hyps(3)],
      unfold ri_ncond_support, rule ri_ctx_on_left[OF ng])
  have body: "ri_proc_wf H U P"
    by (rule WFNGuard.IH, rule WFNGuard.prems(1), rule WFNGuard.prems(2),
      rule ri_ctx_on_right[OF ng], rule ri_ctx_on_right[OF vt])
  show ?case by (rule ri_proc_wf.WFNGuard[OF fh fu cond body])
next
  case (WFVGuard G T c P)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF WFVGuard.prems(1) WFVGuard.hyps(1)])
  have fu: "finite (dom U)" by (rule ri_ctx_extends_finite_small[OF WFVGuard.prems(2) WFVGuard.hyps(2)])
  note ng = WFVGuard.prems(3)[unfolded ri_proc_supp_vg]
  note vt = WFVGuard.prems(4)[unfolded ri_proc_supp_vg]
  have cond: "ri_vcond_wf U c"
    by (rule ri_vcond_wf_local[OF WFVGuard.hyps(3)],
      unfold ri_vcond_support, rule ri_ctx_on_left[OF vt])
  have body: "ri_proc_wf H U P"
    by (rule WFVGuard.IH, rule WFVGuard.prems(1), rule WFVGuard.prems(2),
      rule ri_ctx_on_right[OF ng], rule ri_ctx_on_right[OF vt])
  show ?case by (rule ri_proc_wf.WFVGuard[OF fh fu cond body])
qed

lemma ri_proc_wf_strengthen:
  assumes wf: "ri_proc_wf G T P"
    and eg: "ri_ctx_extends H G" and et: "ri_ctx_extends U T"
    and ng: "ri_proc_names P \<subseteq> dom H" and vt: "ri_proc_vars P \<subseteq> dom U"
  shows "ri_proc_wf H U P"
proof -
  have sn: "supp P \<inter> range (atom :: ri_name \<Rightarrow> atom) \<subseteq> atom ` dom H"
  proof (rule subsetI)
    fix A assume mem: "A \<in> supp P \<inter> range (atom :: ri_name \<Rightarrow> atom)"
    then obtain a :: ri_name where a: "A = atom a" by auto
    have "a \<in> ri_proc_names P" using mem unfolding a ri_proc_names_def by simp
    then have "a \<in> dom H" by (rule subsetD[OF ng])
    then show "A \<in> atom ` dom H" unfolding a by (rule imageI)
  qed
  have sv: "supp P \<inter> range (atom :: ri_vvar \<Rightarrow> atom) \<subseteq> atom ` dom U"
  proof (rule subsetI)
    fix A assume mem: "A \<in> supp P \<inter> range (atom :: ri_vvar \<Rightarrow> atom)"
    then obtain x :: ri_vvar where x: "A = atom x" by auto
    have "x \<in> ri_proc_vars P" using mem unfolding x ri_proc_vars_def by simp
    then have "x \<in> dom U" by (rule subsetD[OF vt])
    then show "A \<in> atom ` dom U" unfolding x by (rule imageI)
  qed
  show ?thesis by (rule ri_proc_wf_local_restrict[OF wf eg et ri_ctx_on_restrict[OF eg sn] ri_ctx_on_restrict[OF et sv]])
qed

lemma ri_proc_wf_drop_name:
  assumes wf: "ri_proc_wf (G(a := Some K)) T P"
    and fr: "a \<notin> dom G" and unused: "a \<notin> ri_proc_names P"
  shows "ri_proc_wf G T P"
proof -
  have ext: "ri_ctx_extends G (G(a := Some K))" by (rule ri_ctx_fresh_extend[OF fr])
  have et: "ri_ctx_extends T T" by (simp add: ri_ctx_extends_def)
  have n: "ri_proc_names P \<subseteq> insert a (dom G)"
    by (rule ri_proc_wf_names[OF wf, unfolded ri_scope_dom_update])
  have n': "ri_proc_names P \<subseteq> dom G" using n unused by auto
  show ?thesis by (rule ri_proc_wf_strengthen[OF wf ext et n' ri_proc_wf_vars[OF wf]])
qed

lemma ri_proc_wf_drop_var:
  assumes wf: "ri_proc_wf G (T(x := Some D)) P"
    and fr: "x \<notin> dom T" and unused: "x \<notin> ri_proc_vars P"
  shows "ri_proc_wf G T P"
proof -
  have ext: "ri_ctx_extends T (T(x := Some D))" by (rule ri_ctx_fresh_extend[OF fr])
  have eg: "ri_ctx_extends G G" by (simp add: ri_ctx_extends_def)
  have v: "ri_proc_vars P \<subseteq> insert x (dom T)"
    by (rule ri_proc_wf_vars[OF wf, unfolded ri_scope_dom_update])
  have v': "ri_proc_vars P \<subseteq> dom T" using v unused by auto
  show ?thesis by (rule ri_proc_wf_strengthen[OF wf eg ext ri_proc_wf_names[OF wf] v'])
qed

end
