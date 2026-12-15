theory RI_Root_Soundness_Bridge
  imports RI_Root_NWSS
begin

text \<open>Exact remaining constructor contracts of Appendix C. These are
premises of this bridge, not axioms and not yet verified constructors.
Parallel and restriction are already discharged, at their actual hole worlds.\<close>
lemma ri_root_nwss_ctx_if_constructors:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "\<And>J V A B. ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow> ri_root_nwss k J V (RIPRep A) (RIPRep B)"
    and nin_at: "\<And>J V a n K A B. (J :: 'd ri_nctx) a = Some RINameKind \<Longrightarrow> n \<notin> dom J \<Longrightarrow>
      ri_root_nwss k (J(n := Some K)) V A B \<Longrightarrow> ri_root_nwss k J V (RIPNIn a n K A) (RIPNIn a n K B)"
    and vin_at: "\<And>J V e x D A B. ri_input_dim (J :: 'd ri_nctx) e D \<Longrightarrow> x \<notin> dom V \<Longrightarrow>
      ri_root_nwss k J (V(x := Some D)) A B \<Longrightarrow> ri_root_nwss k J V (RIPVIn e x A) (RIPVIn e x B)"
    and ng_at: "\<And>J V c A B. ri_ncond_wf (J :: 'd ri_nctx) c \<Longrightarrow> ri_root_nwss k J V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPNGuard c A) (RIPNGuard c B)"
    and vg_at: "\<And>J V c A B. ri_vcond_wf V c \<Longrightarrow> ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPVGuard c A) (RIPVGuard c B)"
    and ctx: "ri_ctx_wf G T C H U" and rel: "ri_root_nwss k H U P Q"
  shows "ri_root_nwss k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
  using ctx rel
proof (induction rule: ri_ctx_wf.induct)
  case CHole
  show ?case unfolding ri_ctx_plug.simps by (fact CHole.prems)
next
  case CLeft
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_root_nwss_par_left, rule CLeft.IH, fact CLeft.prems, fact CLeft.hyps(4))
next
  case CRight
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_root_nwss_par_right, rule CRight.IH, fact CRight.prems, fact CRight.hyps(3))
next
  case CRep
  show ?case unfolding ri_ctx_plug.simps by (rule rep_at, rule CRep.IH, fact CRep.prems)
next
  case CNew
  show ?case unfolding ri_ctx_plug.simps
    by (rule ri_root_nwss_new, fact CNew.hyps(3), rule CNew.IH, fact CNew.prems)
next
  case CNIn
  show ?case unfolding ri_ctx_plug.simps
    by (rule nin_at, fact CNIn.hyps(3), fact CNIn.hyps(4), rule CNIn.IH, fact CNIn.prems)
next
  case CVIn
  show ?case unfolding ri_ctx_plug.simps
    by (rule vin_at, fact CVIn.hyps(3), fact CVIn.hyps(4), rule CVIn.IH, fact CVIn.prems)
next
  case CNG
  show ?case unfolding ri_ctx_plug.simps
    by (rule ng_at, fact CNG.hyps(3), rule CNG.IH, fact CNG.prems)
next
  case CVG
  show ?case unfolding ri_ctx_plug.simps
    by (rule vg_at, fact CVG.hyps(3), rule CVG.IH, fact CVG.prems)
qed

text \<open>Exact logical bridge to the original EWBC definition. No change
of the context grammar to active contexts, and no silent change from EWBC
 to fixed-world WBC.\<close>
theorem ri_root_family_if_context:
  fixes k :: ri_discipline
  assumes ctx_at: "\<And>G T H U C P Q. ri_root_nwss k (H :: 'd::{fs,ab_group_add} ri_nctx) U P Q \<Longrightarrow> ri_ctx_wf G T C H U \<Longrightarrow>
    ri_root_nwss k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
  shows "ri_weak_family k True (ri_root_nwss k :: 'd::{fs,ab_group_add} ri_relation_family)"
proof (rule ri_weak_familyI[where R="ri_root_nwss k :: 'd ri_relation_family" and k=k and ext_flag=True])
  fix G T P Q assume r: "ri_root_nwss k G T P Q"
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
    by (rule conjI, rule ri_root_nwss_typed(1), fact r, rule ri_root_nwss_typed(2), fact r)
next
  fix G T P Q assume r: "ri_root_nwss k G T P Q"
  show "ri_root_nwss k G T Q P" by (rule ri_root_nwss_sym, fact r)
next
  fix G T P Q P' assume r: "ri_root_nwss k G T P Q" and red: "ri_red k G T P P'"
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_root_nwss k G T P' Q'"
    by (rule ri_root_nwss_red, fact r, fact red)
next
  fix G T P Q a assume r: "ri_root_nwss k G T P Q" and hit: "ri_barb G T P a"
  show "ri_weak_barb k G T Q a" by (rule ri_root_nwss_barb, fact r, fact hit)
next
  show "\<And>G T H U C P Q. ri_root_nwss k (H :: 'd ri_nctx) U P Q \<Longrightarrow>
    ri_ctx_wf G T C H U \<Longrightarrow>
    ri_root_nwss k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
    by (fact ctx_at)
next
  fix G T H P Q assume flag: "True" and r: "ri_root_nwss k G T P Q" and fin: "finite (dom H)" and incl: "ri_ctx_extends G H"
  show "ri_root_nwss k H T P Q" by (rule ri_root_nwss_ext, fact r, fact fin, fact incl)
qed

theorem ri_root_soundness_if_constructors:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "\<And>J V A B. ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow> ri_root_nwss k J V (RIPRep A) (RIPRep B)"
    and nin_at: "\<And>J V a n K A B. (J :: 'd ri_nctx) a = Some RINameKind \<Longrightarrow> n \<notin> dom J \<Longrightarrow>
      ri_root_nwss k (J(n := Some K)) V A B \<Longrightarrow> ri_root_nwss k J V (RIPNIn a n K A) (RIPNIn a n K B)"
    and vin_at: "\<And>J V e x D A B. ri_input_dim (J :: 'd ri_nctx) e D \<Longrightarrow> x \<notin> dom V \<Longrightarrow>
      ri_root_nwss k J (V(x := Some D)) A B \<Longrightarrow> ri_root_nwss k J V (RIPVIn e x A) (RIPVIn e x B)"
    and ng_at: "\<And>J V c A B. ri_ncond_wf (J :: 'd ri_nctx) c \<Longrightarrow> ri_root_nwss k J V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPNGuard c A) (RIPNGuard c B)"
    and vg_at: "\<And>J V c A B. ri_vcond_wf V c \<Longrightarrow> ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPVGuard c A) (RIPVGuard c B)"
    and rel: "ri_root_nwss k G T P Q"
  shows "ri_ewbc k G T P Q"
proof -
  have ctx_all:
    "\<And>J V L U C A B. ri_root_nwss k (L :: 'd ri_nctx) U A B \<Longrightarrow>
      ri_ctx_wf J V C L U \<Longrightarrow>
      ri_root_nwss k J V (ri_ctx_plug C A) (ri_ctx_plug C B)"
  proof -
    fix J L :: "'d ri_nctx" and V U :: "'d ri_vctx"
      and C :: "('d ri_proc, 'd ri_kind) ri_ctx_frame list"
      and A B :: "'d ri_proc"
    assume r: "ri_root_nwss k L U A B" and c: "ri_ctx_wf J V C L U"
    show "ri_root_nwss k J V (ri_ctx_plug C A) (ri_ctx_plug C B)"
      by (rule ri_root_nwss_ctx_if_constructors[
            where G=J and T=V and H=L and U=U and C=C and P=A and Q=B and k=k],
          fact rep_at, fact nin_at, fact vin_at, fact ng_at, fact vg_at,
          fact c, fact r)
  qed
  have fam: "ri_weak_family k True (ri_root_nwss k :: 'd ri_relation_family)"
    by (rule ri_root_family_if_context[where k=k], fact ctx_all)
  show ?thesis by (rule ri_weak_equivI, fact fam, fact rel)
qed

end
