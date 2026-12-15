theory RI_Marked_Replacement_Closure
  imports RI_Marked_SC_Transport
    RI_Marked_Primitive_Transport
begin

section \<open>Marked Primitive Matching\<close>

(* Source theory: RI_Marked_Primitive_Matching (v1.1.0). Original body follows. *)

text \<open>Invert the actual marked primitive source. The provider spine
is rigid, even with repeated equal output terms. A received continuation
can contain further replacements. The intermediate comparison is SC,
not an extra reduction.\<close>

lemma ri_marked_provider_rigid:
  assumes m: "ri_marked k G T (ri_provider_list e u rs) X"
  shows "X = ri_provider_list e u rs"
  using m
proof (induction rs arbitrary: X)
  case Nil
  have m: "ri_marked k G T RIPZero X" by (fact Nil.prems[unfolded ri_provider_list.simps])
  show ?case unfolding ri_provider_list.simps by (rule ri_marked_zero_inv, rule m)
next
  case (Cons r rs)
  have m: "ri_marked k G T (RIPPar (RIPVOut (ri_rho e r) (u r)) (ri_provider_list e u rs)) X"
    by (fact Cons.prems[unfolded ri_provider_list.simps])
  obtain L R where eq: "X = RIPPar L R"
    and l: "ri_marked k G T (RIPVOut (ri_rho e r) (u r)) L"
    and r: "ri_marked k G T (ri_provider_list e u rs) R"
    by (rule ri_marked_par_inv, rule m)
  have ll: "L = RIPVOut (ri_rho e r) (u r)" by (rule ri_marked_vout_inv, rule l)
  have rr: "R = ri_provider_list e u rs" by (rule Cons.IH, rule r)
  show ?case unfolding eq ll rr ri_provider_list.simps by (rule refl)
qed

lemma ri_marked_prim_ncom:
  assumes ch: "G a = Some RINameKind" and dec: "G b = Some K" and fr: "n \<notin> dom G"
    and recv: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P R"
    and m: "ri_marked k G T (RIPPar (RIPNOut a b) (RIPNIn a n K P)) X"
  shows "\<exists>B M. ri_prim k G T X B \<and> ri_sc G T R M \<and> ri_marked k G T M B"
proof -
  obtain L I where eq: "X = RIPPar L I" and l: "ri_marked k G T (RIPNOut a b) L"
    and i: "ri_marked k G T (RIPNIn a n K P) I"
    by (rule ri_marked_par_inv, rule m)
  have ll: "L = RIPNOut a b" by (rule ri_marked_nout_inv, rule l)
  obtain Y where ii: "I = RIPNIn a n K Y" and py: "ri_marked k (G(n := Some K)) T P Y"
    by (rule ri_marked_nin_at, rule i, rule fr)
  have ex: "\<exists>B. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Y B \<and>
      ri_prim k G T (RIPPar (RIPNOut a b) (RIPNIn a n K Y)) B \<and> ri_marked k G T R B"
    by (rule ri_marked_ncom_match[where P=P and Q=Y and a=a and b=b and n=n and K=K], rule py, rule ch, rule dec, rule fr, rule recv)
  from ex obtain B where p: "ri_prim k G T (RIPPar (RIPNOut a b) (RIPNIn a n K Y)) B"
    and rel: "ri_marked k G T R B" by (elim exE conjE)
  have p': "ri_prim k G T X B" unfolding eq ll ii by (rule p)
  have sc: "ri_sc G T R R" by (rule ri_sc.SCRef, rule ri_marked_source, rule rel)
  show ?thesis by (rule exI[where x=B], rule exI[where x=R], rule conjI, rule p', rule conjI, rule sc, rule rel)
qed

lemma ri_marked_prim_spawn:
  assumes m: "ri_marked k G T (RIPRep P) X"
  shows "\<exists>B M. ri_prim k G T X B \<and> ri_sc G T (RIPPar P (RIPRep P)) M \<and> ri_marked k G T M B"
proof -
  obtain Y where eq: "X = RIPRep Y" and py: "ri_marked k G T P Y"
    by (rule ri_marked_rep_inv, rule m)
  have p: "ri_prim k G T X (RIPPar Y (RIPRep Y))" unfolding eq
    by (rule ri_marked_spawn_match(2), rule py)
  have rel: "ri_marked k G T (RIPPar P (RIPRep P)) (RIPPar Y (RIPRep Y))"
    by (rule ri_marked_spawn_match(3), rule py)
  have sc: "ri_sc G T (RIPPar P (RIPRep P)) (RIPPar P (RIPRep P))"
    by (rule ri_sc.SCRef, rule ri_marked_source, rule rel)
  show ?thesis by (rule exI[where x="RIPPar Y (RIPRep Y)"], rule exI[where x="RIPPar P (RIPRep P)"], rule conjI, rule p, rule conjI, rule sc, rule rel)
qed

lemma ri_marked_prim_ng_true:
  assumes c: "ri_ncond_wf G c" and v: "ri_nverdict G c = RITrue"
    and m: "ri_marked k G T (RIPNGuard c P) X"
  shows "\<exists>B M. ri_prim k G T X B \<and> ri_sc G T P M \<and> ri_marked k G T M B"
proof -
  obtain Y where eq: "X = RIPNGuard c Y" and py: "ri_marked k G T P Y"
    by (rule ri_marked_ng_inv, rule m)
  have p: "ri_prim k G T X Y" unfolding eq
    by (rule ri_marked_ng_true_match(2), rule py, rule c, rule v)
  have rel: "ri_marked k G T P Y"
    by (fact py)
  have sc: "ri_sc G T P P" by (rule ri_sc.SCRef, rule ri_marked_source, rule rel)
  show ?thesis by (rule exI[where x="Y"], rule exI[where x="P"], rule conjI, rule p, rule conjI, rule sc, rule rel)
qed

lemma ri_marked_prim_ng_false:
  assumes c: "ri_ncond_wf G c" and v: "ri_nverdict G c = RIFalse"
    and m: "ri_marked k G T (RIPNGuard c P) X"
  shows "\<exists>B M. ri_prim k G T X B \<and> ri_sc G T RIPZero M \<and> ri_marked k G T M B"
proof -
  obtain Y where eq: "X = RIPNGuard c Y" and py: "ri_marked k G T P Y"
    by (rule ri_marked_ng_inv, rule m)
  have p: "ri_prim k G T X RIPZero" unfolding eq
    by (rule ri_marked_ng_false_match(2), rule py, rule c, rule v)
  have rel: "ri_marked k G T RIPZero RIPZero"
    by (rule ri_marked.MBase, rule ri_prim_typed[THEN conjunct2], rule p)
  have sc: "ri_sc G T RIPZero RIPZero" by (rule ri_sc.SCRef, rule ri_marked_source, rule rel)
  show ?thesis by (rule exI[where x="RIPZero"], rule exI[where x="RIPZero"], rule conjI, rule p, rule conjI, rule sc, rule rel)
qed

lemma ri_marked_prim_vg_true:
  assumes c: "ri_vcond_wf T c" and v: "ri_vverdict T c = RITrue"
    and m: "ri_marked k G T (RIPVGuard c P) X"
  shows "\<exists>B M. ri_prim k G T X B \<and> ri_sc G T P M \<and> ri_marked k G T M B"
proof -
  obtain Y where eq: "X = RIPVGuard c Y" and py: "ri_marked k G T P Y"
    by (rule ri_marked_vg_inv, rule m)
  have p: "ri_prim k G T X Y" unfolding eq
    by (rule ri_marked_vg_true_match(2), rule py, rule c, rule v)
  have rel: "ri_marked k G T P Y"
    by (fact py)
  have sc: "ri_sc G T P P" by (rule ri_sc.SCRef, rule ri_marked_source, rule rel)
  show ?thesis by (rule exI[where x="Y"], rule exI[where x="P"], rule conjI, rule p, rule conjI, rule sc, rule rel)
qed

lemma ri_marked_prim_vg_false:
  assumes c: "ri_vcond_wf T c" and v: "ri_vverdict T c = RIFalse"
    and m: "ri_marked k G T (RIPVGuard c P) X"
  shows "\<exists>B M. ri_prim k G T X B \<and> ri_sc G T RIPZero M \<and> ri_marked k G T M B"
proof -
  obtain Y where eq: "X = RIPVGuard c Y" and py: "ri_marked k G T P Y"
    by (rule ri_marked_vg_inv, rule m)
  have p: "ri_prim k G T X RIPZero" unfolding eq
    by (rule ri_marked_vg_false_match(2), rule py, rule c, rule v)
  have rel: "ri_marked k G T RIPZero RIPZero"
    by (rule ri_marked.MBase, rule ri_prim_typed[THEN conjunct2], rule p)
  have sc: "ri_sc G T RIPZero RIPZero" by (rule ri_sc.SCRef, rule ri_marked_source, rule rel)
  show ?thesis by (rule exI[where x="RIPZero"], rule exI[where x="RIPZero"], rule conjI, rule p, rule conjI, rule sc, rule rel)
qed

lemma ri_marked_prim_vsync:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx"
  assumes en: "ri_provider_enum k e rs" and pay: "ri_payload_resources G T k e u"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
    and recv: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P R"
    and m: "ri_marked k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) X"
  shows "\<exists>B M. ri_prim k G T X B \<and> ri_sc G T R M \<and> ri_marked k G T M B"
proof -
  obtain L I where eq: "X = RIPPar L I" and l: "ri_marked k G T (ri_provider_list e u rs) L"
    and i: "ri_marked k G T (RIPVIn e x P) I"
    by (rule ri_marked_par_inv, rule m)
  have ll: "L = ri_provider_list e u rs" by (rule ri_marked_provider_rigid, rule l)
  obtain f Y where ii: "I = RIPVIn f x Y" and df: "ri_input_dim G f D"
    and iso: "ri_input_iso k e k f" and py: "ri_marked k G (T(x := Some D)) P Y"
    by (rule ri_marked_vin_at[where D=D], rule i, rule fr, rule dim)
  note tr = ri_marked_vsync_match[where G=G and T=T and e=e and f=f and k=k and x=x and D=D and P=P and Q=Y and A=R and rs=rs and u=u]
  from tr[OF py iso dim df en pay fr recv] obtain B M where
    p: "ri_prim k G T (RIPPar (ri_provider_list e u rs) (RIPVIn f x Y)) B"
    and sc: "ri_sc G T R M" and rel: "ri_marked k G T M B" by (elim exE conjE)
  have p': "ri_prim k G T X B" unfolding eq ll ii by (rule p)
  show ?thesis by (rule exI[where x=B], rule exI[where x=M], rule conjI, rule p', rule conjI, rule sc, rule rel)
qed

lemma ri_marked_prim_match:
  assumes p: "ri_prim k G T L R" and m: "ri_marked k G T L X"
  shows "\<exists>B M. ri_prim k G T X B \<and> ri_sc G T R M \<and> ri_marked k G T M B"
  using p m
proof (induction rule: ri_prim.induct)
  case NCom
  show ?case by (rule ri_marked_prim_ncom, rule NCom.hyps(1), rule NCom.hyps(2), rule NCom.hyps(3), rule NCom.hyps(4), rule NCom.prems)
next
  case Spawn
  show ?case by (rule ri_marked_prim_spawn, rule Spawn.prems)
next
  case NGTrue
  show ?case by (rule ri_marked_prim_ng_true, rule NGTrue.hyps(1), rule NGTrue.hyps(3), rule NGTrue.prems)
next
  case NGFalse
  show ?case by (rule ri_marked_prim_ng_false, rule NGFalse.hyps(1), rule NGFalse.hyps(3), rule NGFalse.prems)
next
  case VGTrue
  show ?case by (rule ri_marked_prim_vg_true, rule VGTrue.hyps(1), rule VGTrue.hyps(3), rule VGTrue.prems)
next
  case VGFalse
  show ?case by (rule ri_marked_prim_vg_false, rule VGFalse.hyps(1), rule VGFalse.hyps(3), rule VGFalse.prems)
next
  case VSync
  show ?case by (rule ri_marked_prim_vsync, rule VSync.hyps(1), rule VSync.hyps(2), rule VSync.hyps(3), rule VSync.hyps(4), rule VSync.hyps(5), rule VSync.prems)
qed


section \<open>Marked Act Alignment\<close>

(* Source theory: RI_Marked_Act_Alignment (v1.1.0). Original body follows. *)

text \<open>Two active presentations with the same hole environment and
corresponding spectators. Their restriction coordinates are shared. A
pair of holes may be replaced simultaneously by any marked pair at that
world. This record is an alpha-class witness, not a physical ID map.\<close>

inductive ri_paired_act :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ('d ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow>
  ('d ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> bool"
  for k where
  PAHole: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_paired_act k G T [] [] G T"
| PALeft: "ri_paired_act k G T C C' H U \<Longrightarrow> ri_marked k G T R S \<Longrightarrow>
    ri_paired_act k G T (RIAParL R # C) (RIAParL S # C') H U"
| PARight: "ri_marked k G T R S \<Longrightarrow> ri_paired_act k G T C C' H U \<Longrightarrow>
    ri_paired_act k G T (RIAParR R # C) (RIAParR S # C') H U"
| PANew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow>
    ri_paired_act k (G(a := Some K)) T C C' H U \<Longrightarrow>
    ri_paired_act k G T (RIANew a K # C) (RIANew a K # C') H U"

lemma ri_paired_act_typed:
  assumes c: "ri_paired_act k G T C C' H U"
  shows "ri_act_wf G T C H U \<and> ri_act_wf G T C' H U"
  using c
proof (induction rule: ri_paired_act.induct)
  case PAHole
  show ?case by (rule conjI, rule ri_act_wf.AHole, rule PAHole.hyps(1), rule PAHole.hyps(2),
      rule ri_act_wf.AHole, rule PAHole.hyps(1), rule PAHole.hyps(2))
next
  case PALeft
  show ?case by (rule conjI, rule ri_act_wf.ALeft, rule PALeft.IH[THEN conjunct1], rule ri_marked_source, rule PALeft.hyps(2),
      rule ri_act_wf.ALeft, rule PALeft.IH[THEN conjunct2], rule ri_marked_target, rule PALeft.hyps(2))
next
  case PARight
  show ?case by (rule conjI, rule ri_act_wf.ARight, rule ri_marked_source, rule PARight.hyps(1), rule PARight.IH[THEN conjunct1],
      rule ri_act_wf.ARight, rule ri_marked_target, rule PARight.hyps(1), rule PARight.IH[THEN conjunct2])
next
  case PANew
  show ?case by (rule conjI, rule ri_act_wf.ANew, rule PANew.hyps(1), rule PANew.hyps(2), rule PANew.hyps(3), rule PANew.IH[THEN conjunct1],
      rule ri_act_wf.ANew, rule PANew.hyps(1), rule PANew.hyps(2), rule PANew.hyps(3), rule PANew.IH[THEN conjunct2])
qed

lemma ri_paired_act_plug:
  assumes c: "ri_paired_act k G T C C' H U" and m: "ri_marked k H U P Q"
  shows "ri_marked k G T (ri_act_plug C P) (ri_act_plug C' Q)"
  using c m
proof (induction rule: ri_paired_act.induct)
  case PAHole
  show ?case unfolding ri_act_plug.simps by (rule PAHole.prems)
next
  case PALeft
  show ?case unfolding ri_act_plug.simps
    by (rule ri_marked.MPar, rule PALeft.IH, rule PALeft.prems, rule PALeft.hyps(2))
next
  case PARight
  show ?case unfolding ri_act_plug.simps
    by (rule ri_marked.MPar, rule PARight.hyps(1), rule PARight.IH, rule PARight.prems)
next
  case PANew
  show ?case unfolding ri_act_plug.simps
    by (rule ri_marked.MNew, rule PANew.hyps(1), rule PANew.hyps(2), rule PANew.hyps(3), rule PANew.IH, rule PANew.prems)
qed

lemma ri_marked_act_align:
  assumes c: "ri_act_wf G T C H U" and m: "ri_marked k G T (ri_act_plug C P) X"
  shows "\<exists>C' Y. ri_paired_act k G T C C' H U \<and> X = ri_act_plug C' Y \<and> ri_marked k H U P Y"
  using c m
proof (induction arbitrary: X rule: ri_act_wf.induct)
  case (AHole G0 T0)
  have p: "ri_marked k G0 T0 P X"
    by (fact AHole.prems[unfolded ri_act_plug.simps])
  have c: "ri_paired_act k G0 T0 [] [] G0 T0"
    by (rule ri_paired_act.PAHole, rule AHole.hyps(1), rule AHole.hyps(2))
  have eq: "X = ri_act_plug [] X" unfolding ri_act_plug.simps by (rule refl)
  show ?case
    by (rule exI[where x="[]"], rule exI[where x=X], rule conjI, rule c,
        rule conjI, rule eq, rule p)
next
  case (ALeft G T C H U R)
  have m: "ri_marked k G T (RIPPar (ri_act_plug C P) R) X" by (fact ALeft.prems[unfolded ri_act_plug.simps])
  obtain L S where eq: "X = RIPPar L S" and l: "ri_marked k G T (ri_act_plug C P) L" and r: "ri_marked k G T R S"
    by (rule ri_marked_par_inv, rule m)
  have ex: "\<exists>C' Y. ri_paired_act k G T C C' H U \<and> L = ri_act_plug C' Y \<and> ri_marked k H U P Y"
    by (rule ALeft.IH, rule l)
  from ex obtain C' Y where c: "ri_paired_act k G T C C' H U"
    and e: "L = ri_act_plug C' Y" and y: "ri_marked k H U P Y" by (elim exE conjE)
  have d: "ri_paired_act k G T (RIAParL R # C) (RIAParL S # C') H U"
    by (rule ri_paired_act.PALeft, rule c, rule r)
  have xx: "X = ri_act_plug (RIAParL S # C') Y" unfolding eq e ri_act_plug.simps by (rule refl)
  show ?case by (rule exI[where x="RIAParL S # C'"], rule exI[where x=Y], rule conjI, rule d, rule conjI, rule xx, rule y)
next
  case (ARight G T R C H U)
  have m: "ri_marked k G T (RIPPar R (ri_act_plug C P)) X" by (fact ARight.prems[unfolded ri_act_plug.simps])
  obtain S L where eq: "X = RIPPar S L" and r: "ri_marked k G T R S" and l: "ri_marked k G T (ri_act_plug C P) L"
    by (rule ri_marked_par_inv, rule m)
  have ex: "\<exists>C' Y. ri_paired_act k G T C C' H U \<and> L = ri_act_plug C' Y \<and> ri_marked k H U P Y"
    by (rule ARight.IH, rule l)
  from ex obtain C' Y where c: "ri_paired_act k G T C C' H U"
    and e: "L = ri_act_plug C' Y" and y: "ri_marked k H U P Y" by (elim exE conjE)
  have d: "ri_paired_act k G T (RIAParR R # C) (RIAParR S # C') H U"
    by (rule ri_paired_act.PARight, rule r, rule c)
  have xx: "X = ri_act_plug (RIAParR S # C') Y" unfolding eq e ri_act_plug.simps by (rule refl)
  show ?case by (rule exI[where x="RIAParR S # C'"], rule exI[where x=Y], rule conjI, rule d, rule conjI, rule xx, rule y)
next
  case (ANew G T a K C H U)
  have m: "ri_marked k G T (RIPNew a K (ri_act_plug C P)) X" by (fact ANew.prems[unfolded ri_act_plug.simps])
  obtain L where eq: "X = RIPNew a K L" and l: "ri_marked k (G(a := Some K)) T (ri_act_plug C P) L"
    by (rule ri_marked_new_at, rule m, rule ANew.hyps(3))
  have ex: "\<exists>C' Y. ri_paired_act k (G(a := Some K)) T C C' H U \<and> L = ri_act_plug C' Y \<and> ri_marked k H U P Y"
    by (rule ANew.IH, rule l)
  from ex obtain C' Y where c: "ri_paired_act k (G(a := Some K)) T C C' H U"
    and e: "L = ri_act_plug C' Y" and y: "ri_marked k H U P Y" by (elim exE conjE)
  have d: "ri_paired_act k G T (RIANew a K # C) (RIANew a K # C') H U"
    by (rule ri_paired_act.PANew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule c)
  have xx: "X = ri_act_plug (RIANew a K # C') Y" unfolding eq e ri_act_plug.simps by (rule refl)
  show ?case by (rule exI[where x="RIANew a K # C'"], rule exI[where x=Y], rule conjI, rule d, rule conjI, rule xx, rule y)
qed


section \<open>Marked Reduction Matching\<close>

(* Source theory: RI_Marked_Reduction_Matching (v1.1.0). Original body follows. *)

text \<open>SC-saturated paired replacement, a proof relation on original
processes. All reductions below are original reductions, not SC steps.
The exposure theorem supplies the actual primitive and typed hole of a
single reduction. We do not assert a bijection of derivation IDs.\<close>

definition ri_marked_sat where
  "ri_marked_sat k G T P Q \<longleftrightarrow>
    (\<exists>X Y. ri_sc G T P X \<and> ri_marked k G T X Y \<and> ri_sc G T Y Q)"

lemma ri_marked_satI:
  assumes l: "ri_sc G T P X" and m: "ri_marked k G T X Y" and r: "ri_sc G T Y Q"
  shows "ri_marked_sat k G T P Q"
  unfolding ri_marked_sat_def
  by (rule exI[where x=X], rule exI[where x=Y], rule conjI, rule l, rule conjI, rule m, rule r)

lemma ri_marked_satE:
  assumes m: "ri_marked_sat k G T P Q"
  obtains X Y where "ri_sc G T P X" "ri_marked k G T X Y" "ri_sc G T Y Q"
  using m unfolding ri_marked_sat_def by (elim exE conjE) (rule that; assumption)

lemma ri_marked_sat_base:
  assumes m: "ri_marked k G T P Q"
  shows "ri_marked_sat k G T P Q"
  by (rule ri_marked_satI[where X=P and Y=Q], rule ri_sc.SCRef, rule ri_marked_source, rule m, rule m,
      rule ri_sc.SCRef, rule ri_marked_target, rule m)

lemma ri_marked_sat_typed:
  assumes m: "ri_marked_sat k G T P Q"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
proof -
  from m obtain X Y where l: "ri_sc G T P X" and h: "ri_marked k G T X Y" and r: "ri_sc G T Y Q"
    by (rule ri_marked_satE)
  show ?thesis by (rule conjI, rule ri_sc_source, rule l, rule ri_sc_target, rule r)
qed

lemma ri_marked_sat_sym:
  assumes m: "ri_marked_sat k G T P Q"
  shows "ri_marked_sat k G T Q P"
proof -
  from m obtain X Y where l: "ri_sc G T P X" and h: "ri_marked k G T X Y" and r: "ri_sc G T Y Q"
    by (rule ri_marked_satE)
  show ?thesis by (rule ri_marked_satI[where X=Y and Y=X], rule ri_sc.SCSym, rule r, rule ri_marked_sym, rule h, rule ri_sc.SCSym, rule l)
qed

lemma ri_marked_sat_ctx:
  assumes m: "ri_marked_sat k H U P Q" and c: "ri_ctx_wf G T C H U"
  shows "ri_marked_sat k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
proof -
  from m obtain X Y where l: "ri_sc H U P X" and h: "ri_marked k H U X Y" and r: "ri_sc H U Y Q"
    by (rule ri_marked_satE)
  show ?thesis
    by (rule ri_marked_satI[where X="ri_ctx_plug C X" and Y="ri_ctx_plug C Y"],
        rule ri_ctx_plug_sc, rule c, rule l, rule ri_marked_ctx, rule c, rule h,
        rule ri_ctx_plug_sc, rule c, rule r)
qed

lemma ri_marked_sat_weaken:
  assumes m: "ri_marked_sat k G T P Q" and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
  shows "ri_marked_sat k H T P Q"
proof -
  from m obtain X Y where l: "ri_sc G T P X" and h: "ri_marked k G T X Y" and r: "ri_sc G T Y Q"
    by (rule ri_marked_satE)
  have ft: "finite (dom T)" by (rule ri_sc_finite[THEN conjunct2], rule l)
  have et: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show ?thesis
    by (rule ri_marked_satI[where X=X and Y=Y], rule ri_sc_weaken, rule l, rule fh, rule ft, rule ext, rule et,
        rule ri_marked_weaken, rule h, rule fh, rule ft, rule ext, rule et,
        rule ri_sc_weaken, rule r, rule fh, rule ft, rule ext, rule et)
qed

lemma ri_marked_sat_names:
  assumes m: "ri_marked_sat k G T P Q"
  shows "ri_proc_names P = ri_proc_names Q"
proof -
  from m obtain X Y where l: "ri_sc G T P X" and h: "ri_marked k G T X Y" and r: "ri_sc G T Y Q"
    by (rule ri_marked_satE)
  show ?thesis
    by (rule trans, rule ri_sc_names, rule l, rule trans, rule ri_marked_names, rule h, rule ri_sc_names, rule r)
qed

text \<open>Expose the comparison at a specified source SC endpoint, not
at an independently selected canonical presentation.\<close>
lemma ri_marked_sat_expose:
  assumes m: "ri_marked_sat k G T P Q" and pre: "ri_sc G T P L"
  obtains W where "ri_sc G T Q W" "ri_marked k G T L W"
proof -
  from m obtain X Y where l: "ri_sc G T P X" and h: "ri_marked k G T X Y" and r: "ri_sc G T Y Q"
    by (rule ri_marked_satE)
  have xl: "ri_sc G T X L" by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule l, rule pre)
  obtain W where yw: "ri_sc G T Y W" and lw: "ri_marked k G T L W"
    by (rule ri_marked_sc_square[where P=X and Q=L and A=Y], rule xl, rule h)
  have qw: "ri_sc G T Q W" by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule r, rule yw)
  show thesis by (rule that, rule qw, rule lw)
qed

text \<open>Full one-step matching. In particular all pre/post SC and
all surrounding active frames of the actual source exposure are used.
The paired spectators are retained across the primitive step.\<close>
lemma ri_marked_sat_red_match:
  assumes m: "ri_marked_sat k G T P Q" and red: "ri_red k G T P P'"
  shows "\<exists>Q'. ri_red k G T Q Q' \<and> ri_marked_sat k G T P' Q'"
proof -
  from red obtain C H U L R where c: "ri_act_wf G T C H U" and p: "ri_prim k H U L R"
    and pre: "ri_sc G T P (ri_act_plug C L)" and post: "ri_sc G T (ri_act_plug C R) P'"
    by (rule ri_red_single_primitive)
  obtain W where qw: "ri_sc G T Q W" and lw: "ri_marked k G T (ri_act_plug C L) W"
    by (rule ri_marked_sat_expose[where P=P and Q=Q and L="ri_act_plug C L"], rule m, rule pre)
  have al: "\<exists>C' Y. ri_paired_act k G T C C' H U \<and> W = ri_act_plug C' Y \<and> ri_marked k H U L Y"
    by (rule ri_marked_act_align, rule c, rule lw)
  from al obtain C' Y where pc: "ri_paired_act k G T C C' H U" and eq: "W = ri_act_plug C' Y"
    and ly: "ri_marked k H U L Y" by (elim exE conjE)
  have ex: "\<exists>B M. ri_prim k H U Y B \<and> ri_sc H U R M \<and> ri_marked k H U M B"
    by (rule ri_marked_prim_match, rule p, rule ly)
  from ex obtain B M where pb: "ri_prim k H U Y B" and rm: "ri_sc H U R M"
    and mb: "ri_marked k H U M B" by (elim exE conjE)
  have c': "ri_act_wf G T C' H U" by (rule ri_paired_act_typed[THEN conjunct2], rule pc)
  have qpre: "ri_sc G T Q (ri_act_plug C' Y)" by (fact qw[unfolded eq])
  have step: "ri_red k G T (ri_act_plug C' Y) (ri_act_plug C' B)"
    by (rule ri_act_plug_red, rule c', rule ri_red.Prim, rule pb)
  have rr: "ri_sc G T (ri_act_plug C' B) (ri_act_plug C' B)" by (rule ri_sc.SCRef, rule ri_red_subject, rule step)
  have qred: "ri_red k G T Q (ri_act_plug C' B)" by (rule ri_red.RedCong, rule qpre, rule step, rule rr)
  have pm: "ri_sc G T P' (ri_act_plug C M)"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule post, rule ri_act_plug_sc, rule c, rule rm)
  have rel: "ri_marked k G T (ri_act_plug C M) (ri_act_plug C' B)" by (rule ri_paired_act_plug, rule pc, rule mb)
  have result: "ri_marked_sat k G T P' (ri_act_plug C' B)"
    by (rule ri_marked_satI[where X="ri_act_plug C M" and Y="ri_act_plug C' B"], rule pm, rule rel, rule rr)
  show ?thesis by (rule exI[where x="ri_act_plug C' B"], rule conjI, rule qred, rule result)
qed

lemma ri_marked_red_match:
  assumes m: "ri_marked k G T P Q" and red: "ri_red k G T P P'"
  shows "\<exists>Q'. ri_red k G T Q Q' \<and> ri_marked_sat k G T P' Q'"
  by (rule ri_marked_sat_red_match, rule ri_marked_sat_base, rule m, rule red)


section \<open>Marked Replacement Family\<close>

(* Source theory: RI_Marked_Replacement_Family (v1.1.0). Original body follows. *)

lemma ri_marked_output_rigid:
  assumes m: "ri_marked k G T L R" and o: "ri_output_on a L"
  shows "R = L"
proof -
  have forms: "(\<exists>b. L = RIPNOut a b) \<or> (\<exists>v. L = RIPVOut a v)"
    by (fact o[unfolded ri_output_on_def])
  from forms show ?thesis
  proof (rule disjE)
    assume ex: "\<exists>b. L = RIPNOut a b"
    from ex obtain b where l: "L = RIPNOut a b" by (elim exE)
    have eq: "R = RIPNOut a b" by (rule ri_marked_nout_inv, rule m[unfolded l])
    show "R = L" unfolding l by (fact eq)
  next
    assume ex: "\<exists>v. L = RIPVOut a v"
    from ex obtain v where l: "L = RIPVOut a v" by (elim exE)
    have eq: "R = RIPVOut a v" by (rule ri_marked_vout_inv, rule m[unfolded l])
    show "R = L" unfolding l by (fact eq)
  qed
qed

lemma ri_marked_sat_barb:
  assumes m: "ri_marked_sat k G T P Q" and b: "ri_barb G T P a"
  shows "ri_barb G T Q a"
proof -
  from b obtain C H U L where pub: "a \<in> dom G" and c: "ri_act_wf G T C H U"
    and wf: "ri_proc_wf H U L" and o: "ri_output_on a L"
    and pre: "ri_sc G T P (ri_act_plug C L)" and free: "a \<in> ri_proc_names (ri_act_plug C L)"
    by (rule ri_barbE)
  obtain W where qw: "ri_sc G T Q W" and lw: "ri_marked k G T (ri_act_plug C L) W"
    by (rule ri_marked_sat_expose[where P=P and Q=Q and L="ri_act_plug C L"], rule m, rule pre)
  have ex: "\<exists>C' Y. ri_paired_act k G T C C' H U \<and> W = ri_act_plug C' Y \<and> ri_marked k H U L Y"
    by (rule ri_marked_act_align, rule c, rule lw)
  from ex obtain C' Y where pc: "ri_paired_act k G T C C' H U" and eq: "W = ri_act_plug C' Y"
    and ly: "ri_marked k H U L Y" by (elim exE conjE)
  have yl: "Y = L" by (rule ri_marked_output_rigid, rule ly, rule o)
  have c': "ri_act_wf G T C' H U" by (rule ri_paired_act_typed[THEN conjunct2], rule pc)
  have qpre0: "ri_sc G T Q (ri_act_plug C' Y)" by (fact qw[unfolded eq])
  have qpre: "ri_sc G T Q (ri_act_plug C' L)" by (fact qpre0[unfolded yl])
  have ns: "ri_proc_names (ri_act_plug C L) = ri_proc_names W" by (rule ri_marked_names, rule lw)
  have fw: "a \<in> ri_proc_names W" by (fact free[unfolded ns])
  have fy: "a \<in> ri_proc_names (ri_act_plug C' Y)" by (fact fw[unfolded eq])
  have fl: "a \<in> ri_proc_names (ri_act_plug C' L)" by (fact fy[unfolded yl])
  show ?thesis by (rule ri_barbI[where A=C' and H=H and U=U and L=L], rule pub, rule c', rule wf, rule o, rule qpre, rule fl)
qed

text \<open>The relation already has the strong step and immediate barb
clauses; the following converts it into the existing weak-family API.
No appeal to the future LTS or to Theorem 3 is made.\<close>
lemma ri_marked_sat_weak_family:
  "ri_weak_family k ext_flag (ri_marked_sat k)"
proof (rule ri_weak_familyI)
  fix G T P Q assume m: "ri_marked_sat k G T P Q"
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q" by (rule ri_marked_sat_typed, rule m)
next
  fix G T P Q assume m: "ri_marked_sat k G T P Q"
  show "ri_marked_sat k G T Q P" by (rule ri_marked_sat_sym, rule m)
next
  fix G T P Q P' assume m: "ri_marked_sat k G T P Q" and red: "ri_red k G T P P'"
  have ex: "\<exists>Q'. ri_red k G T Q Q' \<and> ri_marked_sat k G T P' Q'"
    by (rule ri_marked_sat_red_match, rule m, rule red)
  from ex obtain Q' where q: "ri_red k G T Q Q'" and rel: "ri_marked_sat k G T P' Q'" by (elim exE conjE)
  have path: "ri_red_star k G T Q Q'" by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, rule q)
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_marked_sat k G T P' Q'"
    by (rule exI[where x=Q'], rule conjI, rule path, rule rel)
next
  fix G T P Q a assume m: "ri_marked_sat k G T P Q" and b: "ri_barb G T P a"
  show "ri_weak_barb k G T Q a" by (rule ri_barb_weak, rule ri_marked_sat_barb, rule m, rule b)
next
  fix G T H U C P Q assume m: "ri_marked_sat k H U P Q" and c: "ri_ctx_wf G T C H U"
  show "ri_marked_sat k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
    by (rule ri_marked_sat_ctx, rule m, rule c)
next
  fix G T H P Q assume flag: ext_flag and m: "ri_marked_sat k G T P Q" and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
  show "ri_marked_sat k H T P Q" by (rule ri_marked_sat_weaken, rule m, rule fh, rule ext)
qed

lemma ri_marked_sat_ewbc:
  assumes m: "ri_marked_sat k G T P Q"
  shows "ri_ewbc k G T P Q"
  by (rule ri_weak_equivI[where R="ri_marked_sat k"], rule ri_marked_sat_weak_family, rule m)

lemma ri_marked_ewbc:
  assumes m: "ri_marked k G T P Q"
  shows "ri_ewbc k G T P Q"
  by (rule ri_marked_sat_ewbc, rule ri_marked_sat_base, rule m)

lemma ri_uniform_input_ewbc:
  assumes de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
    and iso: "ri_input_iso k e k f" and ext: "ri_ctx_extends G H"
    and fh: "finite (dom H)" and ft: "finite (dom T)" and fr: "x \<notin> dom T"
    and wf: "ri_proc_wf H (T(x := Some D)) P"
  shows "ri_ewbc k H T (RIPVIn e x P) (RIPVIn f x P)"
proof -
  have de': "ri_input_dim H e D" by (rule ri_input_dim_weaken, rule de, rule ext)
  have df': "ri_input_dim H f D" by (rule ri_input_dim_weaken, rule df, rule ext)
  have m: "ri_marked k H T (RIPVIn e x P) (RIPVIn f x P)"
    by (rule ri_marked.MVIn, rule fh, rule ft, rule de', rule df', rule fr, rule iso, rule ri_marked.MBase, rule wf)
  show ?thesis by (rule ri_marked_ewbc, rule m)
qed

end
