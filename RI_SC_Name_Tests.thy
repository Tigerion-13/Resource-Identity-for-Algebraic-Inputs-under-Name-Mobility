theory RI_SC_Name_Tests
  imports RI_SC_Substitution
begin

text \<open>Extend a future test without requiring its target to already
  contain every kind of the larger source. Missing declarations get
  fresh target names. The old test is retained on its declared domain.\<close>
lemma ri_test_completion_finite:
  fixes G H J :: "'d ri_nctx" and h :: "ri_name \<Rightarrow> ri_name"
  assumes fin: "finite F" and ext: "ri_ctx_extends H G"
    and test: "ri_typed_map H J h"
  shows "\<exists>L k. finite (dom L) \<and> (\<forall>a\<in>dom H. k a = h a) \<and>
    (\<forall>a\<in>dom H \<union> F. \<forall>K. G a = Some K \<longrightarrow> L (k a) = Some K)"
  using fin
proof (induction F rule: finite_induct)
  case empty
  have fj: "finite (dom J)" using test unfolding ri_typed_map_def by simp
  have valid: "\<forall>a\<in>dom H \<union> {}. \<forall>K. G a = Some K \<longrightarrow> J (h a) = Some K"
  proof (intro ballI allI impI)
    fix a K assume m: "a \<in> dom H \<union> {}" and d: "G a = Some K"
    obtain E where e: "H a = Some E" using m by (auto simp: dom_def)
    have "G a = Some E" by (rule ri_ctx_extends_at[OF ext e])
    with d have eq: "E = K" by simp
    show "J (h a) = Some K" by (rule ri_typed_map_kind[OF test e[unfolded eq]])
  qed
  show ?case by (rule exI[where x=J], rule exI[where x=h], rule conjI, rule fj,
    rule conjI, simp, rule valid)
next
  case (insert a F)
  obtain L k where fl: "finite (dom L)" and agree: "\<forall>z\<in>dom H. k z = h z"
    and valid: "\<forall>z\<in>dom H \<union> F. \<forall>K. G z = Some K \<longrightarrow> L (k z) = Some K"
    using insert.IH by (elim exE conjE)
  show ?case
  proof (cases "a \<in> dom H \<union> F \<or> G a = None")
    case True
    have v: "\<forall>z\<in>dom H \<union> insert a F. \<forall>K. G z = Some K \<longrightarrow> L (k z) = Some K"
      using valid True by auto
    show ?thesis by (rule exI[where x=L], rule exI[where x=k], rule conjI[OF fl conjI[OF agree v]])
  next
    case False
    have absent: "a \<notin> dom H \<union> F" using False by simp
    obtain K where kind: "G a = Some K" using False by (cases "G a") auto
    obtain b where b: "b \<notin> dom L" using ri_subst_fresh_decl[OF fl] by (elim exE)
    let ?L = "L(b := Some K)"
    let ?k = "k(a := b)"
    have finL: "finite (dom ?L)" by (rule ri_ctx_update_finite[OF fl])
    have agr: "\<forall>z\<in>dom H. ?k z = h z" using agree absent by auto
    have exL: "ri_ctx_extends L ?L" by (rule ri_ctx_fresh_extend[OF b])
    have v: "\<forall>z\<in>dom H \<union> insert a F. \<forall>E. G z = Some E \<longrightarrow> ?L (?k z) = Some E"
    proof (intro ballI allI impI)
      fix z E assume m: "z \<in> dom H \<union> insert a F" and d: "G z = Some E"
      show "?L (?k z) = Some E"
      proof (cases "z = a")
        case True
        with d kind show ?thesis by simp
      next
        case False
        have z: "z \<in> dom H \<union> F" using m False by auto
        have old: "L (k z) = Some E" using valid z d by auto
        have kept: "?L (k z) = Some E" by (rule ri_ctx_extends_at[OF exL old])
        show ?thesis using kept False by simp
      qed
    qed
    show ?thesis by (rule exI[where x="?L"], rule exI[where x="?k"],
      rule conjI[OF finL conjI[OF agr v]])
  qed
qed

lemma ri_test_completion:
  assumes fg: "finite (dom G)" and ext: "ri_ctx_extends H G" and test: "ri_typed_map H J h"
  obtains L k where "ri_typed_map G L k" "\<forall>a\<in>dom H. k a = h a"
proof -
  obtain L k where fin: "finite (dom L)" and ag: "\<forall>a\<in>dom H. k a = h a"
    and valid: "\<forall>a\<in>dom H \<union> dom G. \<forall>K. G a = Some K \<longrightarrow> L (k a) = Some K"
    using ri_test_completion_finite[OF fg ext test] by (elim exE conjE)
  have at: "\<forall>a K. G a = Some K \<longrightarrow> L (k a) = Some K"
    using valid by (auto simp: dom_def)
  have typed: "ri_typed_map G L k" unfolding ri_typed_map_def
    by (rule conjI[OF fg conjI[OF fin at]])
  show thesis by (rule that[OF typed ag])
qed

lemma ri_ctx_restrict_decl:
  assumes ext: "ri_ctx_extends H G" and mem: "a \<in> dom H" and d: "G a = Some K"
  shows "H a = Some K"
proof -
  obtain L where l: "H a = Some L" using mem by (auto simp: dom_def)
  have "G a = Some L" by (rule ri_ctx_extends_at[OF ext l])
  with d have "L = K" by simp
  with l show ?thesis by simp
qed

lemma ri_ctx_restrict_on_names:
  fixes G H :: "'d ri_nctx"
  assumes ext: "ri_ctx_extends H G" and sub: "(atom -` S) \<subseteq> dom H"
  shows "ri_ctx_on G H S"
proof (unfold ri_ctx_on_def, intro allI impI)
  fix a :: ri_name assume m: "atom a \<in> S"
  have "a \<in> atom -` S" using m by simp
  then have "a \<in> dom H" by (rule subsetD[OF sub])
  then obtain K where d: "H a = Some K" by (auto simp: dom_def)
  have "G a = Some K" by (rule ri_ctx_extends_at[OF ext d])
  then show "G a = H a" unfolding d .
qed

lemma ri_ncond_restrict:
  assumes ext: "ri_ctx_extends H G" and sub: "ri_ncond_names c \<subseteq> dom H"
    and wf: "ri_ncond_wf G c"
  shows "ri_ncond_wf H c"
proof -
  have s: "(atom -` supp c) \<subseteq> dom H" using sub unfolding ri_ncond_support by auto
  show ?thesis by (rule ri_ncond_wf_local[OF wf ri_ctx_restrict_on_names[OF ext s]])
qed

lemma ri_nsat_agree:
  assumes ag: "\<And>a. a \<in> ri_ncond_names c \<Longrightarrow> g a = h a"
  shows "ri_nsat g c = ri_nsat h c"
proof -
  have eq: "ri_ncond_rename g c = ri_ncond_rename h c" by (rule ri_ncond_rename_agree, rule ag, assumption)
  have l: "ri_nsat id (ri_ncond_rename g c) = ri_nsat g c" by (simp only: ri_nsat_rename id_comp)
  have r: "ri_nsat id (ri_ncond_rename h c) = ri_nsat h c" by (simp only: ri_nsat_rename id_comp)
  have mid: "ri_nsat id (ri_ncond_rename g c) = ri_nsat id (ri_ncond_rename h c)" by (simp only: eq)
  show ?thesis by (rule trans[OF l[symmetric] trans[OF mid r]])
qed

lemma ri_ncond_eq_restrict:
  assumes fg: "finite (dom G)" and ext: "ri_ctx_extends H G"
    and eq: "ri_ncond_eq G c d" and sub: "ri_ncond_names c \<subseteq> dom H"
  shows "ri_ncond_eq H c d"
proof -
  from eq have c: "ri_ncond_wf G c" and d: "ri_ncond_wf G d"
    and names: "ri_ncond_names c = ri_ncond_names d"
    and univ: "\<forall>J h. ri_typed_map G J h \<longrightarrow> ri_nsat h c = ri_nsat h d"
    unfolding ri_ncond_eq_def by auto
  have subd: "ri_ncond_names d \<subseteq> dom H" by (rule sub[unfolded names])
  have c': "ri_ncond_wf H c" by (rule ri_ncond_restrict[OF ext sub c])
  have d': "ri_ncond_wf H d" by (rule ri_ncond_restrict[OF ext subd d])
  have future: "\<forall>J h. ri_typed_map H J h \<longrightarrow> ri_nsat h c = ri_nsat h d"
  proof (intro allI impI)
    fix J h assume test: "ri_typed_map H J h"
    obtain L k where typed: "ri_typed_map G L k" and ag: "\<forall>a\<in>dom H. k a = h a"
      by (rule ri_test_completion[OF fg ext test])
    have at: "ri_typed_map G L k \<longrightarrow> ri_nsat k c = ri_nsat k d"
      by (rule spec[OF spec[OF univ]])
    have same: "ri_nsat k c = ri_nsat k d" by (rule mp[OF at typed])
    have l: "ri_nsat k c = ri_nsat h c"
      by (rule ri_nsat_agree, rule bspec[OF ag], rule subsetD[OF sub], assumption)
    have r: "ri_nsat k d = ri_nsat h d"
      by (rule ri_nsat_agree, rule bspec[OF ag], rule subsetD[OF subd], assumption)
    show "ri_nsat h c = ri_nsat h d" by (rule trans[OF l[symmetric] trans[OF same r]])
  qed
  show ?thesis unfolding ri_ncond_eq_def by (rule conjI[OF c' conjI[OF d' conjI[OF names future]]])
qed

end
