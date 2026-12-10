theory RI_Reduction_Exposure
  imports RI_Reduction
begin

section \<open>Provider Order\<close>

(* Source theory: RI_Provider_Order (v1.1.0). Original body follows. *)

text \<open>Typed parallel monoid consequences used to permute resource
  indices, without identifying repeated outputs. No reduction is used in
  the proof of these structural equivalences.\<close>

lemma ri_sc_par_comm_wf:
  assumes p: "ri_proc_wf G T P" and q: "ri_proc_wf G T Q"
  shows "ri_sc G T (RIPPar P Q) (RIPPar Q P)"
proof -
  note fin = ri_proc_wf_finite[OF p]
  show ?thesis
    by (rule ri_sc.SCParComm,
        rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] p q],
        rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] q p])
qed

lemma ri_sc_par_assoc_wf:
  assumes p: "ri_proc_wf G T P" and q: "ri_proc_wf G T Q" and r: "ri_proc_wf G T R"
  shows "ri_sc G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))"
proof -
  note fin = ri_proc_wf_finite[OF p]
  note par = ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2]]
  show ?thesis
    by (rule ri_sc.SCParAssoc,
        rule par[OF par[OF p q] r],
        rule par[OF p par[OF q r]])
qed

lemma ri_sc_par_swap_heads:
  assumes p: "ri_proc_wf G T P" and q: "ri_proc_wf G T Q" and r: "ri_proc_wf G T R"
  shows "ri_sc G T (RIPPar P (RIPPar Q R)) (RIPPar Q (RIPPar P R))"
proof -
  have l: "ri_sc G T (RIPPar P (RIPPar Q R)) (RIPPar (RIPPar P Q) R)"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf[OF p q r])
  have m: "ri_sc G T (RIPPar (RIPPar P Q) R) (RIPPar (RIPPar Q P) R)"
    by (rule ri_sc_par_left, rule ri_sc_par_comm_wf[OF p q], rule r)
  have n: "ri_sc G T (RIPPar (RIPPar Q P) R) (RIPPar Q (RIPPar P R))"
    by (rule ri_sc_par_assoc_wf[OF q p r])
  show ?thesis by (rule ri_sc.SCTrans[OF l ri_sc.SCTrans[OF m n]])
qed

lemma ri_provider_pull:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_payload_resources G T k e u"
    and sub: "set (xs @ r # ys) \<subseteq> ri_resources k e"
  shows "ri_sc G T (ri_provider_list e u (xs @ r # ys))
    (RIPPar (RIPVOut (ri_rho e r) (u r)) (ri_provider_list e u (xs @ ys)))"
  using sub
proof (induction xs)
  case Nil
  have sub0: "set (r # ys) \<subseteq> ri_resources k e" using Nil.prems by simp
  have wf: "ri_proc_wf G T (ri_provider_list e u (r # ys))"
    by (rule ri_provider_list_wf[OF fg ft pay sub0])
  show ?case using ri_sc.SCRef[OF wf] by (simp only: append_Nil ri_provider_list.simps)
next
  case (Cons a xs)
  have ar: "a \<in> ri_resources k e" using Cons.prems by simp
  have rr: "r \<in> ri_resources k e" using Cons.prems by simp
  have tail: "set (xs @ r # ys) \<subseteq> ri_resources k e" using Cons.prems by simp
  have rest: "set (xs @ ys) \<subseteq> ri_resources k e" using Cons.prems by auto
  let ?A = "RIPVOut (ri_rho e a) (u a)"
  let ?R = "RIPVOut (ri_rho e r) (u r)"
  let ?S = "ri_provider_list e u (xs @ ys)"
  have a: "ri_proc_wf G T ?A" by (rule ri_provider_output_wf[OF fg ft pay ar])
  have r: "ri_proc_wf G T ?R" by (rule ri_provider_output_wf[OF fg ft pay rr])
  have s: "ri_proc_wf G T ?S" by (rule ri_provider_list_wf[OF fg ft pay rest])
  have inner: "ri_sc G T (ri_provider_list e u (xs @ r # ys)) (RIPPar ?R ?S)"
    by (rule Cons.IH[OF tail])
  have l: "ri_sc G T (RIPPar ?A (ri_provider_list e u (xs @ r # ys))) (RIPPar ?A (RIPPar ?R ?S))"
    by (rule ri_sc_par_right[OF a inner])
  have m: "ri_sc G T (RIPPar ?A (RIPPar ?R ?S)) (RIPPar ?R (RIPPar ?A ?S))"
    by (rule ri_sc_par_swap_heads[OF a r s])
  have out: "ri_sc G T (RIPPar ?A (ri_provider_list e u (xs @ r # ys))) (RIPPar ?R (RIPPar ?A ?S))"
    by (rule ri_sc.SCTrans[OF l m])
  show ?case using out by (simp only: append_Cons ri_provider_list.simps)
qed

text \<open>Induct on the first list, retaining arbitrary second list.
  Distinctness is essential for removing exactly one selected index.\<close>
lemma ri_provider_list_order:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_payload_resources G T k e u"
    and d: "distinct rs" and d': "distinct ss"
    and eq: "set rs = set ss" and sub: "set rs \<subseteq> ri_resources k e"
  shows "ri_sc G T (ri_provider_list e u rs) (ri_provider_list e u ss)"
  using d d' eq sub
proof (induction rs arbitrary: ss)
  case Nil
  have eq0: "ss = []" using Nil.prems(3) by simp
  have z: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero[OF fg ft])
  show ?case unfolding eq0 ri_provider_list.simps by (rule ri_sc.SCRef[OF z])
next
  case (Cons r rs)
  have mem0: "r \<in> set (r # rs)" by simp
  have mem: "r \<in> set ss" by (rule mem0[unfolded Cons.prems(3)])
  obtain xs ys where shape: "ss = xs @ r # ys" using split_list[OF mem] by (elim exE)
  have nr: "r \<notin> set rs" and dr: "distinct rs" using Cons.prems(1) by simp_all
  have ds: "distinct (xs @ ys)" and ns: "r \<notin> set (xs @ ys)"
    using Cons.prems(2) unfolding shape by (auto simp: distinct_append)
  have sets: "set rs = set (xs @ ys)"
    using Cons.prems(3) nr ns unfolding shape by auto
  have subr: "set rs \<subseteq> ri_resources k e" using Cons.prems(4) by simp
  have rr: "r \<in> ri_resources k e" using Cons.prems(4) by simp
  have subs0: "set ss \<subseteq> ri_resources k e"
    by (rule Cons.prems(4)[unfolded Cons.prems(3)])
  have subs: "set (xs @ r # ys) \<subseteq> ri_resources k e"
    by (rule subs0[unfolded shape])
  have rec: "ri_sc G T (ri_provider_list e u rs) (ri_provider_list e u (xs @ ys))"
    by (rule Cons.IH[OF dr ds sets subr])
  let ?R = "RIPVOut (ri_rho e r) (u r)"
  have r: "ri_proc_wf G T ?R" by (rule ri_provider_output_wf[OF fg ft pay rr])
  have l: "ri_sc G T (RIPPar ?R (ri_provider_list e u rs)) (RIPPar ?R (ri_provider_list e u (xs @ ys)))"
    by (rule ri_sc_par_right[OF r rec])
  have pull: "ri_sc G T (ri_provider_list e u (xs @ r # ys)) (RIPPar ?R (ri_provider_list e u (xs @ ys)))"
    by (rule ri_provider_pull[OF fg ft pay subs])
  have out: "ri_sc G T (RIPPar ?R (ri_provider_list e u rs)) (ri_provider_list e u (xs @ r # ys))"
    by (rule ri_sc.SCTrans[OF l ri_sc.SCSym[OF pull]])
  show ?case unfolding shape ri_provider_list.simps by (rule out)
qed

lemma ri_provider_enum_order:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_payload_resources G T k e u"
    and l: "ri_provider_enum k e rs" and r: "ri_provider_enum k e ss"
  shows "ri_sc G T (ri_provider_list e u rs) (ri_provider_list e u ss)"
proof -
  have d: "distinct rs" and s: "set rs = ri_resources k e" using l unfolding ri_provider_enum_def by auto
  have d': "distinct ss" and s': "set ss = ri_resources k e" using r unfolding ri_provider_enum_def by auto
  have eq: "set rs = set ss" by (rule trans[OF s s'[symmetric]])
  have sub: "set rs \<subseteq> ri_resources k e" unfolding s by (rule subset_refl)
  show ?thesis by (rule ri_provider_list_order[OF fg ft pay d d' eq sub])
qed

text \<open>The same actual V-Sync continuation is valid for every
  enumeration, not merely an existentially chosen continuation.\<close>
lemma ri_vsync_reorder:
  assumes en: "ri_provider_enum k e rs" and en': "ri_provider_enum k e ss"
    and pay: "ri_payload_resources G T k e u"
    and dim: "ri_input_dim G e D" and fresh: "x \<notin> dom T"
    and sub: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q"
  shows "ri_sc G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P))
                   (RIPPar (ri_provider_list e u ss) (RIPVIn e x P))"
    and "ri_red k G T (RIPPar (ri_provider_list e u ss) (RIPVIn e x P)) Q"
proof -
  have wf: "ri_proc_wf G T Q" by (rule ri_proc_subst_target[OF sub])
  note fin = ri_proc_wf_finite[OF wf]
  have inp: "ri_proc_wf G T (RIPVIn e x P)"
    by (rule ri_proc_wf.WFVIn[OF fin[THEN conjunct1] fin[THEN conjunct2] dim fresh ri_proc_subst_source[OF sub]])
  have sc: "ri_sc G T (ri_provider_list e u rs) (ri_provider_list e u ss)"
    by (rule ri_provider_enum_order[OF fin[THEN conjunct1] fin[THEN conjunct2] pay en en'])
  show "ri_sc G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P))
                   (RIPPar (ri_provider_list e u ss) (RIPVIn e x P))"
    by (rule ri_sc_par_left[OF sc inp])
  show "ri_red k G T (RIPPar (ri_provider_list e u ss) (RIPVIn e x P)) Q"
    by (rule ri_red.Prim, rule ri_prim.VSync[OF en' pay dim fresh sub])
qed


section \<open>Active Context\<close>

(* Source theory: RI_Active_Context (v1.1.0). Original body follows. *)

text \<open>FV157 Act and Appendix A.21: an explicit one-hole presentation.
  Frames are listed outside-to-inside. They are raw presentations, not
  alpha-quotiented contexts; plugging produces the existing alpha-class
  process. A restriction frame intentionally binds occurrences of its
  coordinate in the plugged term. There is no weakening at the hole.\<close>
datatype ('p, 'k) ri_act_frame =
    RIAParL 'p
  | RIAParR 'p
  | RIANew ri_name 'k

fun ri_act_plug :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc" where
  "ri_act_plug [] P = P"
| "ri_act_plug (RIAParL R # A) P = RIPPar (ri_act_plug A P) R"
| "ri_act_plug (RIAParR R # A) P = RIPPar R (ri_act_plug A P)"
| "ri_act_plug (RIANew n K # A) P = RIPNew n K (ri_act_plug A P)"

inductive ri_act_wf :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ('d ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> bool" where
  AHole: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_act_wf G T [] G T"
| ALeft: "ri_act_wf G T A H U \<Longrightarrow> ri_proc_wf G T R \<Longrightarrow> ri_act_wf G T (RIAParL R # A) H U"
| ARight: "ri_proc_wf G T R \<Longrightarrow> ri_act_wf G T A H U \<Longrightarrow> ri_act_wf G T (RIAParR R # A) H U"
| ANew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    ri_act_wf (G(n := Some K)) T A H U \<Longrightarrow> ri_act_wf G T (RIANew n K # A) H U"

lemma ri_act_outer_finite:
  assumes c: "ri_act_wf G T A H U"
  shows "finite (dom G) \<and> finite (dom T)"
  using c
  by (induction rule: ri_act_wf.induct) auto

lemma ri_act_hole_finite:
  assumes c: "ri_act_wf G T A H U"
  shows "finite (dom H) \<and> finite (dom U)"
  using c
  by (induction rule: ri_act_wf.induct) auto

lemma ri_act_hole_exact:
  assumes c: "ri_act_wf G T [] H U"
  shows "G = H \<and> T = U"
  using c by (cases rule: ri_act_wf.cases) auto

lemma ri_act_same_values:
  assumes c: "ri_act_wf G T A H U"
  shows "T = U"
  using c by (induction rule: ri_act_wf.induct) auto

lemma ri_act_name_extension:
  assumes c: "ri_act_wf G T A H U"
  shows "ri_ctx_extends G H"
  using c
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_ctx_extends_def by simp
next
  case ALeft
  show ?case by (rule ALeft.IH)
next
  case ARight
  show ?case by (rule ARight.IH)
next
  case (ANew G T n K A H U)
  have ext: "ri_ctx_extends G (G(n := Some K))"
    by (rule ri_ctx_fresh_extend, rule ANew.hyps(3))
  show ?case unfolding ri_ctx_extends_def
  proof (intro allI impI)
    fix x L
    assume d: "G x = Some L"
    have mid: "(G(n := Some K)) x = Some L"
      by (rule ri_ctx_extends_at, rule ext, rule d)
    show "H x = Some L"
      by (rule ri_ctx_extends_at, rule ANew.IH, rule mid)
  qed
qed

lemma ri_act_plug_wf:
  assumes c: "ri_act_wf G T A H U" and wf: "ri_proc_wf H U P"
  shows "ri_proc_wf G T (ri_act_plug A P)"
  using c wf
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule AHole.prems)
next
  case ALeft
  note fin = ri_proc_wf_finite[OF ALeft.hyps(2)]
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_wf.WFPar, rule fin[THEN conjunct1], rule fin[THEN conjunct2],
        rule ALeft.IH[OF ALeft.prems], rule ALeft.hyps(2))
next
  case ARight
  note fin = ri_proc_wf_finite[OF ARight.hyps(1)]
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_wf.WFPar, rule fin[THEN conjunct1], rule fin[THEN conjunct2],
        rule ARight.hyps(1), rule ARight.IH[OF ARight.prems])
next
  case ANew
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_wf.WFNew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule ANew.IH[OF ANew.prems])
qed

lemma ri_act_plug_sc:
  assumes c: "ri_act_wf G T A H U" and sc: "ri_sc H U P Q"
  shows "ri_sc G T (ri_act_plug A P) (ri_act_plug A Q)"
  using c sc
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule AHole.prems)
next
  case ALeft
  show ?case unfolding ri_act_plug.simps by (rule ri_sc_par_left, rule ALeft.IH[OF ALeft.prems], rule ALeft.hyps(2))
next
  case ARight
  show ?case unfolding ri_act_plug.simps by (rule ri_sc_par_right, rule ARight.hyps(1), rule ARight.IH[OF ARight.prems])
next
  case ANew
  show ?case unfolding ri_act_plug.simps by (rule ri_sc.SCNew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule ANew.IH[OF ANew.prems])
qed

lemma ri_act_plug_red:
  assumes c: "ri_act_wf G T A H U" and r: "ri_red k H U P Q"
  shows "ri_red k G T (ri_act_plug A P) (ri_act_plug A Q)"
  using c r
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule AHole.prems)
next
  case ALeft
  show ?case unfolding ri_act_plug.simps by (rule ri_red.ActLeft, rule ALeft.IH[OF ALeft.prems], rule ALeft.hyps(2))
next
  case ARight
  show ?case unfolding ri_act_plug.simps by (rule ri_red.ActRight, rule ARight.hyps(1), rule ARight.IH[OF ARight.prems])
next
  case ANew
  show ?case unfolding ri_act_plug.simps by (rule ri_red.ActNew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule ANew.IH[OF ANew.prems])
qed

lemma ri_act_plug_star:
  assumes c: "ri_act_wf G T A H U" and r: "ri_red_star k H U P Q"
  shows "ri_red_star k G T (ri_act_plug A P) (ri_act_plug A Q)"
  using r
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step Y Z)
  have edge: "ri_red k G T (ri_act_plug A Y) (ri_act_plug A Z)"
    by (rule ri_act_plug_red[OF c step.hyps(2)])
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, rule step.IH, rule edge)
qed


section \<open>Exact Reduction\<close>

(* Source theory: RI_Exact_Reduction (v1.1.0). Original body follows. *)

text \<open>The paper-level Prim/Act/Red-Cong presentation, independent
  of the elementary ActLeft/ActRight/ActNew closure. Same primitive
  relation, no additional reduction axioms.\<close>
inductive ri_red_exact :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  ExactPrim: "ri_prim k G T P Q \<Longrightarrow> ri_red_exact k G T P Q"
| ExactAct: "ri_act_wf G T A H U \<Longrightarrow> ri_red_exact k H U P Q \<Longrightarrow>
    ri_red_exact k G T (ri_act_plug A P) (ri_act_plug A Q)"
| ExactCong: "ri_sc G T P P' \<Longrightarrow> ri_red_exact k G T P' Q' \<Longrightarrow> ri_sc G T Q' Q \<Longrightarrow> ri_red_exact k G T P Q"

lemma ri_exact_to_red:
  assumes r: "ri_red_exact k G T P Q"
  shows "ri_red k G T P Q"
  using r
proof (induction rule: ri_red_exact.induct)
  case ExactPrim
  show ?case by (rule ri_red.Prim, rule ExactPrim.hyps)
next
  case ExactAct
  show ?case by (rule ri_act_plug_red, rule ExactAct.hyps(1), rule ExactAct.IH)
next
  case ExactCong
  show ?case by (rule ri_red.RedCong, rule ExactCong.hyps(1), rule ExactCong.IH, rule ExactCong.hyps(3))
qed

lemma ri_exact_finite:
  assumes r: "ri_red_exact k G T P Q"
  shows "finite (dom G) \<and> finite (dom T)"
  by (rule ri_proc_wf_finite, rule ri_red_source, rule ri_exact_to_red, rule r)

lemma ri_exact_left:
  assumes r: "ri_red_exact k G T P Q" and wf: "ri_proc_wf G T R"
  shows "ri_red_exact k G T (RIPPar P R) (RIPPar Q R)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have c0: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole[OF fin[THEN conjunct1] fin[THEN conjunct2]])
  have c: "ri_act_wf G T [RIAParL R] G T" by (rule ri_act_wf.ALeft[OF c0 wf])
  have h: "ri_red_exact k G T (ri_act_plug [RIAParL R] P) (ri_act_plug [RIAParL R] Q)"
    by (rule ri_red_exact.ExactAct[OF c r])
  show ?thesis using h by (simp only: ri_act_plug.simps)
qed

lemma ri_exact_right:
  assumes wf: "ri_proc_wf G T R" and r: "ri_red_exact k G T P Q"
  shows "ri_red_exact k G T (RIPPar R P) (RIPPar R Q)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have c0: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole[OF fin[THEN conjunct1] fin[THEN conjunct2]])
  have c: "ri_act_wf G T [RIAParR R] G T" by (rule ri_act_wf.ARight[OF wf c0])
  have h: "ri_red_exact k G T (ri_act_plug [RIAParR R] P) (ri_act_plug [RIAParR R] Q)"
    by (rule ri_red_exact.ExactAct[OF c r])
  show ?thesis using h by (simp only: ri_act_plug.simps)
qed

lemma ri_exact_new:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and r: "ri_red_exact k (G(n := Some K)) T P Q"
  shows "ri_red_exact k G T (RIPNew n K P) (RIPNew n K Q)"
proof -
  note fin = ri_exact_finite[OF r]
  have c0: "ri_act_wf (G(n := Some K)) T [] (G(n := Some K)) T"
    by (rule ri_act_wf.AHole[OF fin[THEN conjunct1] fin[THEN conjunct2]])
  have c: "ri_act_wf G T [RIANew n K] (G(n := Some K)) T"
    by (rule ri_act_wf.ANew[OF fg ft fr c0])
  have h: "ri_red_exact k G T (ri_act_plug [RIANew n K] P) (ri_act_plug [RIANew n K] Q)"
    by (rule ri_red_exact.ExactAct[OF c r])
  show ?thesis using h by (simp only: ri_act_plug.simps)
qed

lemma ri_red_to_exact:
  assumes r: "ri_red k G T P Q"
  shows "ri_red_exact k G T P Q"
  using r
proof (induction rule: ri_red.induct)
  case Prim
  show ?case by (rule ri_red_exact.ExactPrim, rule Prim.hyps)
next
  case ActLeft
  show ?case by (rule ri_exact_left, rule ActLeft.IH, rule ActLeft.hyps(2))
next
  case ActRight
  show ?case by (rule ri_exact_right, rule ActRight.hyps(1), rule ActRight.IH)
next
  case ActNew
  show ?case by (rule ri_exact_new, rule ActNew.hyps(1), rule ActNew.hyps(2), rule ActNew.hyps(3), rule ActNew.IH)
next
  case RedCong
  show ?case by (rule ri_red_exact.ExactCong, rule RedCong.hyps(1), rule RedCong.IH, rule RedCong.hyps(3))
qed

lemma ri_red_exact_iff:
  "ri_red_exact k G T P Q \<longleftrightarrow> ri_red k G T P Q"
  by (rule iffI, rule ri_exact_to_red, assumption, rule ri_red_to_exact, assumption)


section \<open>Reduction Exposure\<close>

(* Source theory: RI_Reduction_Exposure (v1.1.0). Original body follows. *)

lemma ri_act_plug_append:
  "ri_act_plug (A @ B) P = ri_act_plug A (ri_act_plug B P)"
proof (induction A)
  case Nil
  show ?case by simp
next
  case (Cons f A)
  show ?case by (cases f) (simp_all only: append_Cons ri_act_plug.simps Cons.IH)
qed

lemma ri_act_append:
  assumes outer: "ri_act_wf G T A H U" and inner: "ri_act_wf H U B J W"
  shows "ri_act_wf G T (A @ B) J W"
  using outer inner
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding append_Nil by (rule AHole.prems)
next
  case ALeft
  show ?case unfolding append_Cons by (rule ri_act_wf.ALeft, rule ALeft.IH[OF ALeft.prems], rule ALeft.hyps(2))
next
  case ARight
  show ?case unfolding append_Cons by (rule ri_act_wf.ARight, rule ARight.hyps(1), rule ARight.IH[OF ARight.prems])
next
  case ANew
  show ?case unfolding append_Cons by (rule ri_act_wf.ANew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule ANew.IH[OF ANew.prems])
qed

text \<open>One primitive, with its actual local environments and one
  active path. The two structural-congruence witnesses are directed.
  This is an existential factorization, not a unique derivation record.\<close>
definition ri_red_exposure where
  "ri_red_exposure k G T P Q \<longleftrightarrow>
    (\<exists>A H U L R. ri_act_wf G T A H U \<and>
      ri_prim k H U L R \<and>
      ri_sc G T P (ri_act_plug A L) \<and>
      ri_sc G T (ri_act_plug A R) Q)"

lemma ri_red_exposureI:
  assumes c: "ri_act_wf G T A H U" and p: "ri_prim k H U L R"
    and l: "ri_sc G T P (ri_act_plug A L)" and r: "ri_sc G T (ri_act_plug A R) Q"
  shows "ri_red_exposure k G T P Q"
  unfolding ri_red_exposure_def
  by (rule exI[where x=A], rule exI[where x=H], rule exI[where x=U],
      rule exI[where x=L], rule exI[where x=R], rule conjI, rule c,
      rule conjI, rule p, rule conjI, rule l, rule r)

lemma ri_red_exposureE:
  assumes w: "ri_red_exposure k G T P Q"
  obtains A H U L R where "ri_act_wf G T A H U" "ri_prim k H U L R"
    "ri_sc G T P (ri_act_plug A L)" "ri_sc G T (ri_act_plug A R) Q"
  using w unfolding ri_red_exposure_def
  by (elim exE conjE) (rule that; assumption)

lemma ri_exposure_prim:
  assumes p: "ri_prim k G T P Q"
  shows "ri_red_exposure k G T P Q"
proof -
  note wf = ri_prim_typed[OF p]
  note fin = ri_proc_wf_finite[OF wf[THEN conjunct1]]
  have c: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole[OF fin[THEN conjunct1] fin[THEN conjunct2]])
  have l: "ri_sc G T P (ri_act_plug [] P)" unfolding ri_act_plug.simps by (rule ri_sc.SCRef[OF wf[THEN conjunct1]])
  have r: "ri_sc G T (ri_act_plug [] Q) Q" unfolding ri_act_plug.simps by (rule ri_sc.SCRef[OF wf[THEN conjunct2]])
  show ?thesis by (rule ri_red_exposureI[OF c p l r])
qed

lemma ri_exposure_act:
  assumes c: "ri_act_wf G T A H U" and w: "ri_red_exposure k H U P Q"
  shows "ri_red_exposure k G T (ri_act_plug A P) (ri_act_plug A Q)"
proof -
  obtain B J W L R where b: "ri_act_wf H U B J W" and p: "ri_prim k J W L R"
    and l: "ri_sc H U P (ri_act_plug B L)" and r: "ri_sc H U (ri_act_plug B R) Q"
    by (rule ri_red_exposureE[OF w])
  have ab: "ri_act_wf G T (A @ B) J W" by (rule ri_act_append[OF c b])
  have l': "ri_sc G T (ri_act_plug A P) (ri_act_plug (A @ B) L)"
    unfolding ri_act_plug_append by (rule ri_act_plug_sc[OF c l])
  have r': "ri_sc G T (ri_act_plug (A @ B) R) (ri_act_plug A Q)"
    unfolding ri_act_plug_append by (rule ri_act_plug_sc[OF c r])
  show ?thesis by (rule ri_red_exposureI[OF ab p l' r'])
qed

lemma ri_exposure_cong:
  assumes l: "ri_sc G T P P'" and w: "ri_red_exposure k G T P' Q'" and r: "ri_sc G T Q' Q"
  shows "ri_red_exposure k G T P Q"
proof -
  obtain A H U L R where c: "ri_act_wf G T A H U" and p: "ri_prim k H U L R"
    and l': "ri_sc G T P' (ri_act_plug A L)" and r': "ri_sc G T (ri_act_plug A R) Q'"
    by (rule ri_red_exposureE[OF w])
  show ?thesis by (rule ri_red_exposureI[OF c p ri_sc.SCTrans[OF l l'] ri_sc.SCTrans[OF r' r]])
qed

lemma ri_exact_exposure:
  assumes r: "ri_red_exact k G T P Q"
  shows "ri_red_exposure k G T P Q"
  using r
proof (induction rule: ri_red_exact.induct)
  case ExactPrim
  show ?case by (rule ri_exposure_prim, rule ExactPrim.hyps)
next
  case ExactAct
  show ?case by (rule ri_exposure_act, rule ExactAct.hyps(1), rule ExactAct.IH)
next
  case ExactCong
  show ?case by (rule ri_exposure_cong, rule ExactCong.hyps(1), rule ExactCong.IH, rule ExactCong.hyps(3))
qed

lemma ri_exposure_red:
  assumes w: "ri_red_exposure k G T P Q"
  shows "ri_red k G T P Q"
proof -
  obtain A H U L R where c: "ri_act_wf G T A H U" and p: "ri_prim k H U L R"
    and l: "ri_sc G T P (ri_act_plug A L)" and r: "ri_sc G T (ri_act_plug A R) Q"
    by (rule ri_red_exposureE[OF w])
  have edge: "ri_red k H U L R" by (rule ri_red.Prim[OF p])
  have lift: "ri_red k G T (ri_act_plug A L) (ri_act_plug A R)"
    by (rule ri_act_plug_red[OF c edge])
  show ?thesis by (rule ri_red.RedCong[OF l lift r])
qed

lemma ri_red_exposure_iff:
  "ri_red k G T P Q \<longleftrightarrow> ri_red_exposure k G T P Q"
proof (rule iffI)
  assume r: "ri_red k G T P Q"
  show "ri_red_exposure k G T P Q" by (rule ri_exact_exposure, rule ri_red_to_exact, rule r)
next
  assume w: "ri_red_exposure k G T P Q"
  show "ri_red k G T P Q" by (rule ri_exposure_red, rule w)
qed

lemma ri_red_single_primitive:
  assumes r: "ri_red k G T P Q"
  obtains A H U L R where "ri_act_wf G T A H U" "ri_prim k H U L R"
    "ri_sc G T P (ri_act_plug A L)" "ri_sc G T (ri_act_plug A R) Q"
proof -
  have w: "ri_red_exposure k G T P Q" by (rule ri_red_exposure_iff[THEN iffD1], rule r)
  obtain A H U L R where c: "ri_act_wf G T A H U" and p: "ri_prim k H U L R"
    and l: "ri_sc G T P (ri_act_plug A L)" and s: "ri_sc G T (ri_act_plug A R) Q"
    by (rule ri_red_exposureE[OF w])
  show thesis by (rule that, rule c, rule p, rule l, rule s)
qed

end
