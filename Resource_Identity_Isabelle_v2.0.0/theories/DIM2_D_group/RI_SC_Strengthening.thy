theory RI_SC_Strengthening
  imports RI_SC_Substitution
begin

section \<open>SC Name Tests\<close>

(* Source theory: RI_SC_Name_Tests (v1.1.0). Original body follows. *)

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


section \<open>SC Strengthening\<close>

(* Source theory: RI_SC_Strengthening (v1.1.0). Original body follows. *)

lemma ri_proc_wf_restrict_names:
  assumes wf: "ri_proc_wf G T P" and ext: "ri_ctx_extends H G"
    and sub: "ri_proc_names P \<subseteq> dom H"
  shows "ri_proc_wf H T P"
proof -
  have refl: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show ?thesis by (rule ri_proc_wf_strengthen[OF wf ext refl sub ri_proc_wf_vars[OF wf]])
qed

lemma ri_sc_restrict_name_endpoints:
  assumes sc: "ri_sc G T P Q" and ext: "ri_ctx_extends H G"
    and sub: "ri_proc_names P \<subseteq> dom H"
  shows "ri_proc_wf H T P \<and> ri_proc_wf H T Q"
proof -
  have p: "ri_proc_wf H T P" by (rule ri_proc_wf_restrict_names[OF ri_sc_source[OF sc] ext sub])
  have subq: "ri_proc_names Q \<subseteq> dom H" using sub by (simp only: ri_sc_names[OF sc])
  have q: "ri_proc_wf H T Q" by (rule ri_proc_wf_restrict_names[OF ri_sc_target[OF sc] ext subq])
  show ?thesis by (rule conjI[OF p q])
qed

text \<open>Name support is preserved at every SC edge, including transitivity.
  Thus shrinking the name context can follow the original derivation.
  Extensional name guards use completed future tests, not a retraction
  into a context that might lack a kind.\<close>
lemma ri_sc_strengthen_names:
  assumes sc: "ri_sc G T P Q" and ext: "ri_ctx_extends H G"
    and sub: "ri_proc_names P \<subseteq> dom H"
  shows "ri_sc H T P Q"
  using sc ext sub
proof (induction arbitrary: H rule: ri_sc.induct)
  case SCRef
  show ?case by (rule ri_sc.SCRef, rule ri_proc_wf_restrict_names[OF SCRef.hyps SCRef.prems])
next
  case (SCSym G T P Q)
  have sub': "ri_proc_names P \<subseteq> dom H" using SCSym.prems(2) by (simp only: ri_sc_names[OF SCSym.hyps])
  show ?case by (rule ri_sc.SCSym[OF SCSym.IH[OF SCSym.prems(1) sub']])
next
  case (SCTrans G T P Q R)
  have subq: "ri_proc_names Q \<subseteq> dom H" using SCTrans.prems(2) by (simp only: ri_sc_names[OF SCTrans.hyps(1)])
  show ?case by (rule ri_sc.SCTrans[OF SCTrans.IH(1)[OF SCTrans.prems] SCTrans.IH(2)[OF SCTrans.prems(1) subq]])
next
  case (SCParUnit G T P)
  have orig: "ri_sc G T (RIPPar P RIPZero) (P)"
    by (rule ri_sc.SCParUnit[OF SCParUnit.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCParUnit.prems]
  show ?case by (rule ri_sc.SCParUnit[OF wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCParComm G T P Q)
  have orig: "ri_sc G T (RIPPar P Q) (RIPPar Q P)"
    by (rule ri_sc.SCParComm[OF SCParComm.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCParComm.prems]
  show ?case by (rule ri_sc.SCParComm[OF wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCParAssoc G T P Q R)
  have orig: "ri_sc G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))"
    by (rule ri_sc.SCParAssoc[OF SCParAssoc.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCParAssoc.prems]
  show ?case by (rule ri_sc.SCParAssoc[OF wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCNewUnit n G T K)
  have orig: "ri_sc G T (RIPNew n K RIPZero) (RIPZero)"
    by (rule ri_sc.SCNewUnit[OF SCNewUnit.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCNewUnit.prems]
  have fr: "n \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF SCNewUnit.prems(1) SCNewUnit.hyps(1)])
  show ?case by (rule ri_sc.SCNewUnit[OF fr wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCNewComm a G b T K L P)
  have orig: "ri_sc G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))"
    by (rule ri_sc.SCNewComm[OF SCNewComm.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCNewComm.prems]
  have fra: "a \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF SCNewComm.prems(1) SCNewComm.hyps(1)])
  have frb: "b \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF SCNewComm.prems(1) SCNewComm.hyps(2)])
  show ?case by (rule ri_sc.SCNewComm[OF fra frb SCNewComm.hyps(3) wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCExtr a G P T K Q)
  have orig: "ri_sc G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))"
    by (rule ri_sc.SCExtr[OF SCExtr.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCExtr.prems]
  have fr: "a \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF SCExtr.prems(1) SCExtr.hyps(1)])
  show ?case by (rule ri_sc.SCExtr[OF fr SCExtr.hyps(2) wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCAlgOut G a D T v w)
  have orig: "ri_sc G T (RIPVOut a v) (RIPVOut a w)"
    by (rule ri_sc.SCAlgOut[OF SCAlgOut.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCAlgOut.prems]
  have mem: "a \<in> dom H" using SCAlgOut.prems(2) unfolding ri_names_vout by simp
  have decl: "H a = Some (RIValueKind D)" by (rule ri_ctx_restrict_decl[OF SCAlgOut.prems(1) mem SCAlgOut.hyps(1)])
  show ?case by (rule ri_sc.SCAlgOut[OF decl SCAlgOut.hyps(2) wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCAlgNGuard G c d T P)
  have orig: "ri_sc G T (RIPNGuard c P) (RIPNGuard d P)"
    by (rule ri_sc.SCAlgNGuard[OF SCAlgNGuard.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCAlgNGuard.prems]
  have fg: "finite (dom G)" by (rule ri_sc_finite[OF orig, THEN conjunct1])
  have subc: "ri_ncond_names c \<subseteq> dom H" using SCAlgNGuard.prems(2) unfolding ri_names_ng by auto
  have eq: "ri_ncond_eq H c d" by (rule ri_ncond_eq_restrict[OF fg SCAlgNGuard.prems(1) SCAlgNGuard.hyps(1) subc])
  show ?case by (rule ri_sc.SCAlgNGuard[OF eq wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCAlgVGuard T c d G P)
  have orig: "ri_sc G T (RIPVGuard c P) (RIPVGuard d P)"
    by (rule ri_sc.SCAlgVGuard[OF SCAlgVGuard.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCAlgVGuard.prems]
  show ?case by (rule ri_sc.SCAlgVGuard[OF SCAlgVGuard.hyps(1) wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCPar G T P P' Q Q')
  have p: "ri_proc_names P \<subseteq> dom H" using SCPar.prems(2) unfolding ri_names_par by auto
  have q: "ri_proc_names Q \<subseteq> dom H" using SCPar.prems(2) unfolding ri_names_par by auto
  show ?case by (rule ri_sc.SCPar[OF SCPar.IH(1)[OF SCPar.prems(1) p] SCPar.IH(2)[OF SCPar.prems(1) q]])
next
  case (SCRep G T P Q)
  show ?case by (rule ri_sc.SCRep, rule SCRep.IH[OF SCRep.prems(1)], rule SCRep.prems(2)[unfolded ri_names_rep])
next
  case (SCNew G T a K P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF SCNew.prems(1) SCNew.hyps(1)])
  have fr: "a \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF SCNew.prems(1) SCNew.hyps(3)])
  have ext: "ri_ctx_extends (H(a := Some K)) (G(a := Some K))" by (rule ri_ctx_extends_update_same[OF SCNew.prems(1)])
  have sub: "ri_proc_names P \<subseteq> dom (H(a := Some K))"
    using SCNew.prems(2) unfolding ri_names_new ri_scope_dom_update by auto
  have body: "ri_sc (H(a := Some K)) T P Q" by (rule SCNew.IH[OF ext sub])
  show ?case by (rule ri_sc.SCNew[OF fh SCNew.hyps(2) fr body])
next
  case (SCNIn G T a n K P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF SCNIn.prems(1) SCNIn.hyps(1)])
  have fr: "n \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF SCNIn.prems(1) SCNIn.hyps(4)])
  have mem: "a \<in> dom H" using SCNIn.prems(2) unfolding ri_names_nin by auto
  have decl: "H a = Some RINameKind" by (rule ri_ctx_restrict_decl[OF SCNIn.prems(1) mem SCNIn.hyps(3)])
  have ext: "ri_ctx_extends (H(n := Some K)) (G(n := Some K))" by (rule ri_ctx_extends_update_same[OF SCNIn.prems(1)])
  have sub: "ri_proc_names P \<subseteq> dom (H(n := Some K))"
    using SCNIn.prems(2) unfolding ri_names_nin ri_scope_dom_update by auto
  have body: "ri_sc (H(n := Some K)) T P Q" by (rule SCNIn.IH[OF ext sub])
  show ?case by (rule ri_sc.SCNIn[OF fh SCNIn.hyps(2) decl fr body])
next
  case (SCVIn G T e D x P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF SCVIn.prems(1) SCVIn.hyps(1)])
  have se: "(atom -` supp e) \<subseteq> dom H" using SCVIn.prems(2) unfolding ri_names_vin by auto
  have sp: "ri_proc_names P \<subseteq> dom H" using SCVIn.prems(2) unfolding ri_names_vin by auto
  have dim: "ri_input_dim H e D" by (rule ri_input_dim_local[OF SCVIn.hyps(3) ri_ctx_restrict_on_names[OF SCVIn.prems(1) se]])
  have body: "ri_sc H (T(x := Some D)) P Q" by (rule SCVIn.IH[OF SCVIn.prems(1) sp])
  show ?case by (rule ri_sc.SCVIn[OF fh SCVIn.hyps(2) dim SCVIn.hyps(4) body])
next
  case (SCNGuard G T c P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF SCNGuard.prems(1) SCNGuard.hyps(1)])
  have sc: "ri_ncond_names c \<subseteq> dom H" using SCNGuard.prems(2) unfolding ri_names_ng by auto
  have sp: "ri_proc_names P \<subseteq> dom H" using SCNGuard.prems(2) unfolding ri_names_ng by auto
  have cond: "ri_ncond_wf H c" by (rule ri_ncond_restrict[OF SCNGuard.prems(1) sc SCNGuard.hyps(3)])
  have body: "ri_sc H T P Q" by (rule SCNGuard.IH[OF SCNGuard.prems(1) sp])
  show ?case by (rule ri_sc.SCNGuard[OF fh SCNGuard.hyps(2) cond body])
next
  case (SCVGuard G T c P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF SCVGuard.prems(1) SCVGuard.hyps(1)])
  have body: "ri_sc H T P Q" by (rule SCVGuard.IH[OF SCVGuard.prems(1) SCVGuard.prems(2)[unfolded ri_names_vg]])
  show ?case by (rule ri_sc.SCVGuard[OF fh SCVGuard.hyps(2,3) body])
qed

text \<open>Value variables may appear in intermediate SC terms even when
  absent at both endpoints. Erase them with a dimension-polymorphic
  literal. The actual substitution of either small endpoint is identity
  by context independence; the whole original SC derivation is transported.\<close>
definition ri_erase_values :: "'d ri_vctx \<Rightarrow> ri_vvar \<Rightarrow> ri_value_expression" where
  "ri_erase_values U x = (if x \<in> dom U then RI_X x else RI_C 0)"

lemma ri_erase_values_typed:
  assumes ft: "finite (dom T)" and ext: "ri_ctx_extends U T"
  shows "ri_typed_vsubst T U (ri_erase_values U)"
proof -
  have fu: "finite (dom U)" by (rule ri_ctx_extends_finite_small[OF ext ft])
  have at: "\<forall>x D. T x = Some D \<longrightarrow> ri_value_adm U (ri_erase_values U x) D"
  proof (intro allI impI)
    fix x D assume d: "T x = Some D"
    show "ri_value_adm U (ri_erase_values U x) D"
    proof (cases "x \<in> dom U")
      case True
      have decl: "U x = Some D" by (rule ri_ctx_restrict_decl[OF ext True d])
      have adm: "ri_value_adm U (RI_X x) D"
        by (rule ri_value_adm.Var, rule decl)
      show ?thesis using adm True by (simp add: ri_erase_values_def)
    next
      case False
      have adm: "ri_value_adm U (RI_C 0) D" by (rule ri_value_adm.Lit)
      show ?thesis using adm False by (simp add: ri_erase_values_def)
    qed
  qed
  show ?thesis unfolding ri_typed_vsubst_def by (rule conjI[OF ft conjI[OF fu at]])
qed

lemma ri_erase_values_fixed:
  assumes wf: "ri_proc_wf G U P" and ft: "finite (dom T)" and ext: "ri_ctx_extends U T"
  shows "ri_proc_subst G T G U id (ri_erase_values U) P P"
proof -
  have fg: "finite (dom G)" by (rule ri_proc_wf_finite[OF wf, THEN conjunct1])
  have pair: "ri_subst_pair G T G U id (ri_erase_values U)"
    unfolding ri_subst_pair_def by (rule conjI[OF ri_typed_map_id[OF fg] ri_erase_values_typed[OF ft ext]])
  have eg: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have eu: "ri_ctx_extends U U" unfolding ri_ctx_extends_def by simp
  have ag: "ri_maps_agree G U id RI_X id (ri_erase_values U)"
    unfolding ri_maps_agree_def ri_erase_values_def by simp
  show ?thesis by (rule ri_proc_subst_context_extension[OF ri_proc_subst_identity[OF wf] pair eg ext eg eu ag])
qed

lemma ri_sc_strengthen_values:
  assumes sc: "ri_sc G T P Q" and ext: "ri_ctx_extends U T"
    and p: "ri_proc_wf G U P" and q: "ri_proc_wf G U Q"
  shows "ri_sc G U P Q"
proof -
  have ft: "finite (dom T)" by (rule ri_sc_finite[OF sc, THEN conjunct2])
  show ?thesis by (rule ri_sc_subst[OF sc ri_erase_values_fixed[OF p ft ext] ri_erase_values_fixed[OF q ft ext]])
qed

lemma ri_sc_strengthen:
  assumes sc: "ri_sc G T P Q" and eg: "ri_ctx_extends H G" and et: "ri_ctx_extends U T"
    and p: "ri_proc_wf H U P" and q: "ri_proc_wf H U Q"
  shows "ri_sc H U P Q"
proof -
  have n: "ri_proc_names P \<subseteq> dom H" by (rule ri_proc_wf_names[OF p])
  have sc': "ri_sc H T P Q" by (rule ri_sc_strengthen_names[OF sc eg n])
  show ?thesis by (rule ri_sc_strengthen_values[OF sc' et p q])
qed

lemma ri_sc_context_iff:
  assumes eg: "ri_ctx_extends H G" and et: "ri_ctx_extends U T"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
    and p: "ri_proc_wf H U P" and q: "ri_proc_wf H U Q"
  shows "ri_sc G T P Q \<longleftrightarrow> ri_sc H U P Q"
proof (rule iffI)
  assume sc: "ri_sc G T P Q"
  show "ri_sc H U P Q" by (rule ri_sc_strengthen[OF sc eg et p q])
next
  assume sc: "ri_sc H U P Q"
  show "ri_sc G T P Q" by (rule ri_sc_weaken[OF sc fg ft eg et])
qed

end
