theory RI_Boundary_Record_Decomposition
  imports RI_Boundary_Routed_VSync
begin

section \<open>Boundary Primitive Record\<close>

(* Source theory: RI_Boundary_Primitive_Record (v1.1.0). Original body follows. *)

text \<open>Proof-relevant refinement of every original primitive rule.
The V-Sync constructor retains the actual enumeration, assignment,
input representative, dimension and receive endpoint. No search for a
replacement primitive is part of the normalization below.\<close>
datatype ('p,'k,'dim) ri_prim_certificate =
    RIBPNCom ri_name ri_name ri_name 'k 'p 'p
  | RIBPSpawn 'p
  | RIBPNGTrue ri_ncond 'p
  | RIBPNGFalse ri_ncond 'p
  | RIBPVGTrue ri_vcond 'p
  | RIBPVGFalse ri_vcond 'p
  | RIBPVSync ri_input 'dim ri_vvar 'p 'p "ri_role set list"
      "ri_role set \<Rightarrow> ri_value_expression"

type_synonym 'd ri_prim_record = "('d ri_proc, 'd ri_kind, 'd ri_dim) ri_prim_certificate"

inductive ri_prim_cert :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_prim_record \<Rightarrow> bool" where
  NCom: "G a = Some RINameKind \<Longrightarrow> G m = Some K \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<Longrightarrow>
    ri_prim_cert k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q (RIBPNCom a m n K P Q)"
| Spawn: "ri_proc_wf G T P \<Longrightarrow> ri_prim_cert k G T (RIPRep P) (RIPPar P (RIPRep P)) (RIBPSpawn P)"
| NGTrue: "ri_ncond_wf G c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_nverdict G c = RITrue \<Longrightarrow>
    ri_prim_cert k G T (RIPNGuard c P) P (RIBPNGTrue c P)"
| NGFalse: "ri_ncond_wf G c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_nverdict G c = RIFalse \<Longrightarrow>
    ri_prim_cert k G T (RIPNGuard c P) RIPZero (RIBPNGFalse c P)"
| VGTrue: "ri_vcond_wf T c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_vverdict T c = RITrue \<Longrightarrow>
    ri_prim_cert k G T (RIPVGuard c P) P (RIBPVGTrue c P)"
| VGFalse: "ri_vcond_wf T c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_vverdict T c = RIFalse \<Longrightarrow>
    ri_prim_cert k G T (RIPVGuard c P) RIPZero (RIBPVGFalse c P)"
| VSync: "ri_provider_enum k e rs \<Longrightarrow> ri_payload_resources G T k e u \<Longrightarrow>
    ri_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow>
    ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<Longrightarrow>
    ri_prim_cert k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q (RIBPVSync e D x P Q rs u)"

lemma ri_prim_cert_forget:
  assumes h: "ri_prim_cert k G T P Q p"
  shows "ri_prim k G T P Q"
  using h
proof (induction rule: ri_prim_cert.induct)
  case NCom
  show ?case by (rule ri_prim.NCom, rule NCom.hyps(1), rule NCom.hyps(2), rule NCom.hyps(3), rule NCom.hyps(4))
next
  case Spawn
  show ?case by (rule ri_prim.Spawn, rule Spawn.hyps)
next
  case NGTrue
  show ?case by (rule ri_prim.NGTrue, rule NGTrue.hyps(1), rule NGTrue.hyps(2), rule NGTrue.hyps(3))
next
  case NGFalse
  show ?case by (rule ri_prim.NGFalse, rule NGFalse.hyps(1), rule NGFalse.hyps(2), rule NGFalse.hyps(3))
next
  case VGTrue
  show ?case by (rule ri_prim.VGTrue, rule VGTrue.hyps(1), rule VGTrue.hyps(2), rule VGTrue.hyps(3))
next
  case VGFalse
  show ?case by (rule ri_prim.VGFalse, rule VGFalse.hyps(1), rule VGFalse.hyps(2), rule VGFalse.hyps(3))
next
  case VSync
  show ?case by (rule ri_prim.VSync, rule VSync.hyps(1), rule VSync.hyps(2), rule VSync.hyps(3), rule VSync.hyps(4), rule VSync.hyps(5))
qed

lemma ri_prim_cert_exists:
  assumes h: "ri_prim k G T P Q"
  shows "\<exists>p. ri_prim_cert k G T P Q p"
  using h
proof (induction rule: ri_prim.induct)
  case NCom
  show ?case by (rule exI, rule ri_prim_cert.NCom, rule NCom.hyps(1), rule NCom.hyps(2), rule NCom.hyps(3), rule NCom.hyps(4))
next
  case Spawn
  show ?case by (rule exI, rule ri_prim_cert.Spawn, rule Spawn.hyps)
next
  case NGTrue
  show ?case by (rule exI, rule ri_prim_cert.NGTrue, rule NGTrue.hyps(1), rule NGTrue.hyps(2), rule NGTrue.hyps(3))
next
  case NGFalse
  show ?case by (rule exI, rule ri_prim_cert.NGFalse, rule NGFalse.hyps(1), rule NGFalse.hyps(2), rule NGFalse.hyps(3))
next
  case VGTrue
  show ?case by (rule exI, rule ri_prim_cert.VGTrue, rule VGTrue.hyps(1), rule VGTrue.hyps(2), rule VGTrue.hyps(3))
next
  case VGFalse
  show ?case by (rule exI, rule ri_prim_cert.VGFalse, rule VGFalse.hyps(1), rule VGFalse.hyps(2), rule VGFalse.hyps(3))
next
  case VSync
  show ?case by (rule exI, rule ri_prim_cert.VSync, rule VSync.hyps(1), rule VSync.hyps(2), rule VSync.hyps(3), rule VSync.hyps(4), rule VSync.hyps(5))
qed

text \<open>The certificate constructor, rather than inversion on an
alpha-class process, identifies the actual V-Sync data.\<close>
lemma ri_prim_cert_vsync_data:
  assumes h: "ri_prim_cert k H U L R (RIBPVSync e D x P Q rs v)"
  shows "L = RIPPar (ri_provider_list e v rs) (RIPVIn e x P) \<and> R = Q \<and>
    ri_provider_enum k e rs \<and> ri_payload_resources H U k e v \<and>
    ri_input_dim H e D \<and> x \<notin> dom U \<and>
    ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P Q"
  using h by (cases rule: ri_prim_cert.cases) auto


section \<open>Boundary Context Routes\<close>

(* Source theory: RI_Boundary_Context_Routes (v1.1.0). Original body follows. *)

text \<open>Lift the given route, not an arbitrary route between the
plugged endpoints. Each side component uses its actual identity route.\<close>
fun ri_context_route :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow> ri_boundary_route \<Rightarrow> ri_boundary_route" where
  "ri_context_route [] M = M"
| "ri_context_route (RIAParL R # C) M =
    ri_route_prefix [RIBLeft] [RIBLeft] (ri_context_route C M) \<union>
    ri_route_prefix [RIBRight] [RIBRight] (ri_route_id (ri_output_positions R))"
| "ri_context_route (RIAParR R # C) M =
    ri_route_prefix [RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions R)) \<union>
    ri_route_prefix [RIBRight] [RIBRight] (ri_context_route C M)"
| "ri_context_route (RIANew n K # C) M =
    ri_route_prefix [RIBBody] [RIBBody] (ri_context_route C M)"

lemma ri_act_plug_route:
  assumes ctx: "ri_act_wf G T C H U" and h: "ri_sc_route H U P Q c M"
  shows "\<exists>d. ri_sc_route G T (ri_act_plug C P) (ri_act_plug C Q) d (ri_context_route C M)"
  using ctx h
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps ri_context_route.simps
    by (rule exI, rule AHole.prems)
next
  case (ALeft G T C H U R)
  obtain d where d: "ri_sc_route G T (ri_act_plug C P) (ri_act_plug C Q) d (ri_context_route C M)"
    using ALeft.IH[OF ALeft.prems] by (elim exE)
  show ?case unfolding ri_act_plug.simps ri_context_route.simps
    by (rule exI, rule ri_sc_route.SCPar, rule d, rule ri_sc_route.SCRef, rule ALeft.hyps(2))
next
  case (ARight G T R C H U)
  obtain d where d: "ri_sc_route G T (ri_act_plug C P) (ri_act_plug C Q) d (ri_context_route C M)"
    using ARight.IH[OF ARight.prems] by (elim exE)
  show ?case unfolding ri_act_plug.simps ri_context_route.simps
    by (rule exI, rule ri_sc_route.SCPar, rule ri_sc_route.SCRef, rule ARight.hyps(1), rule d)
next
  case (ANew G T n K C H U)
  obtain d where d: "ri_sc_route (G(n := Some K)) T (ri_act_plug C P) (ri_act_plug C Q) d (ri_context_route C M)"
    using ANew.IH[OF ANew.prems] by (elim exE)
  show ?case unfolding ri_act_plug.simps ri_context_route.simps
    by (rule exI, rule ri_sc_route.SCNew, rule ANew.hyps(1), rule ANew.hyps(2), rule ANew.hyps(3), rule d)
qed


section \<open>Boundary Reduction Record\<close>

(* Source theory: RI_Boundary_Reduction_Record (v1.1.0). Original body follows. *)

text \<open>Explicit records for the original exact-hole reduction rules.
A congruence node stores both actual SC certificates AND their routes;
Act stores the raw exact-hole path. The primitive package stores the
actual local contexts, source, target and selected primitive data.\<close>
datatype ('l,'a,'c) ri_reduction_certificate =
    RIBRPrim 'l
  | RIBRAct "'a list" "('l,'a,'c) ri_reduction_certificate"
  | RIBRCong 'c ri_boundary_route "('l,'a,'c) ri_reduction_certificate" 'c ri_boundary_route

type_synonym 'd ri_leaf_record = "'d ri_nctx \<times> 'd ri_vctx \<times> 'd ri_proc \<times> 'd ri_proc \<times> 'd ri_prim_record"
type_synonym 'd ri_red_record = "('d ri_leaf_record, ('d ri_proc, 'd ri_kind) ri_act_frame, 'd ri_sc_record) ri_reduction_certificate"

inductive ri_red_cert :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_red_record \<Rightarrow> bool" where
  RecPrim: "ri_prim_cert k G T P Q p \<Longrightarrow> ri_red_cert k G T P Q (RIBRPrim (G,T,P,Q,p))"
| RecAct: "ri_act_wf G T C H U \<Longrightarrow> ri_red_cert k H U P Q r \<Longrightarrow>
    ri_red_cert k G T (ri_act_plug C P) (ri_act_plug C Q) (RIBRAct C r)"
| RecCong: "ri_sc_route G T P P' c M \<Longrightarrow> ri_red_cert k G T P' Q' r \<Longrightarrow>
    ri_sc_route G T Q' Q d N \<Longrightarrow> ri_red_cert k G T P Q (RIBRCong c M r d N)"

lemma ri_red_cert_forget_exact:
  assumes h: "ri_red_cert k G T P Q r"
  shows "ri_red_exact k G T P Q"
  using h
proof (induction rule: ri_red_cert.induct)
  case RecPrim
  show ?case by (rule ri_red_exact.ExactPrim, rule ri_prim_cert_forget, rule RecPrim.hyps)
next
  case RecAct
  show ?case by (rule ri_red_exact.ExactAct, rule RecAct.hyps(1), rule RecAct.IH)
next
  case RecCong
  show ?case by (rule ri_red_exact.ExactCong, rule ri_sc_route_forget, rule RecCong.hyps(1),
      rule RecCong.IH, rule ri_sc_route_forget, rule RecCong.hyps(3))
qed

lemma ri_red_cert_forget:
  "ri_red_cert k G T P Q r \<Longrightarrow> ri_red k G T P Q"
  by (rule ri_exact_to_red, rule ri_red_cert_forget_exact, assumption)

lemma ri_red_cert_exists_exact:
  assumes h: "ri_red_exact k G T P Q"
  shows "\<exists>r. ri_red_cert k G T P Q r"
  using h
proof (induction rule: ri_red_exact.induct)
  case ExactPrim
  from ri_prim_cert_exists[OF ExactPrim.hyps] show ?case
    by (elim exE) (rule exI, rule ri_red_cert.RecPrim, assumption)
next
  case ExactAct
  from ExactAct.IH show ?case
    by (elim exE) (rule exI, rule ri_red_cert.RecAct, rule ExactAct.hyps(1), assumption)
next
  case ExactCong
  from ri_sc_route_exists[OF ExactCong.hyps(1)] ExactCong.IH ri_sc_route_exists[OF ExactCong.hyps(3)]
  show ?case by (elim exE) (rule exI, rule ri_red_cert.RecCong, assumption, assumption, assumption)
qed

lemma ri_red_cert_iff:
  "ri_red k G T P Q \<longleftrightarrow> (\<exists>r. ri_red_cert k G T P Q r)"
proof (rule iffI)
  assume h: "ri_red k G T P Q"
  show "\<exists>r. ri_red_cert k G T P Q r"
    by (rule ri_red_cert_exists_exact, rule ri_red_to_exact, rule h)
next
  assume h: "\<exists>r. ri_red_cert k G T P Q r"
  from h obtain r where r: "ri_red_cert k G T P Q r" by (elim exE)
  show "ri_red k G T P Q" by (rule ri_red_cert_forget, rule r)
qed

fun ri_red_leaf :: "('l,'a,'c) ri_reduction_certificate \<Rightarrow> 'l" where
  "ri_red_leaf (RIBRPrim l) = l"
| "ri_red_leaf (RIBRAct C r) = ri_red_leaf r"
| "ri_red_leaf (RIBRCong c M r d N) = ri_red_leaf r"

fun ri_red_path :: "('l,'a,'c) ri_reduction_certificate \<Rightarrow> 'a list" where
  "ri_red_path (RIBRPrim l) = []"
| "ri_red_path (RIBRAct C r) = C @ ri_red_path r"
| "ri_red_path (RIBRCong c M r d N) = ri_red_path r"

fun ri_red_pre_route :: "'d::fs ri_red_record \<Rightarrow> ri_boundary_route" where
  "ri_red_pre_route (RIBRPrim (G,T,P,Q,p)) = ri_route_id (ri_output_positions P)"
| "ri_red_pre_route (RIBRAct C r) = ri_context_route C (ri_red_pre_route r)"
| "ri_red_pre_route (RIBRCong c M r d N) = ri_route_comp M (ri_red_pre_route r)"

fun ri_red_post_route :: "'d::fs ri_red_record \<Rightarrow> ri_boundary_route" where
  "ri_red_post_route (RIBRPrim (G,T,P,Q,p)) = ri_route_id (ri_output_positions Q)"
| "ri_red_post_route (RIBRAct C r) = ri_context_route C (ri_red_post_route r)"
| "ri_red_post_route (RIBRCong c M r d N) = ri_route_comp (ri_red_post_route r) N"


section \<open>Boundary Reduction Normalization\<close>

(* Source theory: RI_Boundary_Reduction_Normalization (v1.1.0). Original body follows. *)

text \<open>Normalization of a FIXED reduction record. The only existential
objects introduced here are SC certificates for the normalized routes.
The primitive package, context and both routes are constrained to the
actual recursive projections of the given record.\<close>
definition ri_red_routed_exposure where
  "ri_red_routed_exposure k G T P Q r \<longleftrightarrow>
    (\<exists>H U L R p c d. ri_red_leaf r = (H,U,L,R,p) \<and>
      ri_act_wf G T (ri_red_path r) H U \<and> ri_prim_cert k H U L R p \<and>
      ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r) \<and>
      ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r))"

lemma ri_red_routed_exposureI:
  assumes leaf: "ri_red_leaf r = (H,U,L,R,p)"
    and ctx: "ri_act_wf G T (ri_red_path r) H U"
    and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)"
  shows "ri_red_routed_exposure k G T P Q r"
  unfolding ri_red_routed_exposure_def
  by (rule exI[where x=H], rule exI[where x=U], rule exI[where x=L], rule exI[where x=R],
      rule exI[where x=p], rule exI[where x=c], rule exI[where x=d],
      rule conjI, rule leaf, rule conjI, rule ctx, rule conjI, rule prim, rule conjI, rule pre, rule post)

lemma ri_red_routed_exposure_prim:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes p: "ri_prim_cert k G T P Q p"
  shows "ri_red_routed_exposure k G T P Q (RIBRPrim (G,T,P,Q,p))"
proof -
  let ?r = "(RIBRPrim (G,T,P,Q,p) :: 'd ri_red_record)"
  note wf = ri_prim_typed[OF ri_prim_cert_forget[OF p]]
  note fin = ri_proc_wf_finite[OF wf[THEN conjunct1]]
  have ctx: "ri_act_wf G T [] G T"
    by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have pre: "ri_sc_route G T P P (RIBCRef G T P) (ri_route_id (ri_output_positions P))"
    by (rule ri_sc_route.SCRef, rule wf[THEN conjunct1])
  have post: "ri_sc_route G T Q Q (RIBCRef G T Q) (ri_route_id (ri_output_positions Q))"
    by (rule ri_sc_route.SCRef, rule wf[THEN conjunct2])
  show ?thesis
  proof (rule ri_red_routed_exposureI[where H=G and U=T and L=P and R=Q and p=p and c="RIBCRef G T P" and d="RIBCRef G T Q"])
    show "ri_red_leaf ?r = (G,T,P,Q,p)" by (rule ri_red_leaf.simps(1))
    show "ri_act_wf G T (ri_red_path ?r) G T"
      unfolding ri_red_path.simps by (rule ctx)
    show "ri_prim_cert k G T P Q p" by (rule p)
    show "ri_sc_route G T P (ri_act_plug (ri_red_path ?r) P)
      (RIBCRef G T P) (ri_red_pre_route ?r)"
      unfolding ri_red_path.simps ri_act_plug.simps ri_red_pre_route.simps by (rule pre)
    show "ri_sc_route G T (ri_act_plug (ri_red_path ?r) Q) Q
      (RIBCRef G T Q) (ri_red_post_route ?r)"
      unfolding ri_red_path.simps ri_act_plug.simps ri_red_post_route.simps by (rule post)
  qed
qed

lemma ri_red_routed_exposure_act:
  assumes ctx: "ri_act_wf G T C H U" and h: "ri_red_routed_exposure k H U P Q r"
  shows "ri_red_routed_exposure k G T (ri_act_plug C P) (ri_act_plug C Q) (RIBRAct C r)"
proof -
  from h obtain J W L R p c d where leaf: "ri_red_leaf r = (J,W,L,R,p)"
    and inner: "ri_act_wf H U (ri_red_path r) J W" and prim: "ri_prim_cert k J W L R p"
    and pre: "ri_sc_route H U P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)"
    and post: "ri_sc_route H U (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)"
    unfolding ri_red_routed_exposure_def by (elim exE conjE)
  have path: "ri_act_wf G T (C @ ri_red_path r) J W"
    by (rule ri_act_append, rule ctx, rule inner)
  obtain c' where l: "ri_sc_route G T (ri_act_plug C P) (ri_act_plug C (ri_act_plug (ri_red_path r) L)) c'
    (ri_context_route C (ri_red_pre_route r))"
    using ri_act_plug_route[OF ctx pre] by (elim exE)
  obtain d' where s: "ri_sc_route G T (ri_act_plug C (ri_act_plug (ri_red_path r) R)) (ri_act_plug C Q) d'
    (ri_context_route C (ri_red_post_route r))"
    using ri_act_plug_route[OF ctx post] by (elim exE)
  show ?thesis
  proof (rule ri_red_routed_exposureI[where H=J and U=W and L=L and R=R and p=p and c=c' and d=d'])
    show "ri_red_leaf (RIBRAct C r) = (J,W,L,R,p)" unfolding ri_red_leaf.simps by (rule leaf)
    show "ri_act_wf G T (ri_red_path (RIBRAct C r)) J W" unfolding ri_red_path.simps by (rule path)
    show "ri_prim_cert k J W L R p" by (rule prim)
    show "ri_sc_route G T (ri_act_plug C P) (ri_act_plug (ri_red_path (RIBRAct C r)) L) c' (ri_red_pre_route (RIBRAct C r))"
      unfolding ri_red_path.simps ri_act_plug_append ri_red_pre_route.simps by (rule l)
    show "ri_sc_route G T (ri_act_plug (ri_red_path (RIBRAct C r)) R) (ri_act_plug C Q) d' (ri_red_post_route (RIBRAct C r))"
      unfolding ri_red_path.simps ri_act_plug_append ri_red_post_route.simps by (rule s)
  qed
qed

lemma ri_red_routed_exposure_cong:
  assumes l: "ri_sc_route G T P P' c M" and h: "ri_red_routed_exposure k G T P' Q' r"
    and s: "ri_sc_route G T Q' Q d N"
  shows "ri_red_routed_exposure k G T P Q (RIBRCong c M r d N)"
proof -
  from h obtain H U L R p c' d' where leaf: "ri_red_leaf r = (H,U,L,R,p)"
    and ctx: "ri_act_wf G T (ri_red_path r) H U" and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P' (ri_act_plug (ri_red_path r) L) c' (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q' d' (ri_red_post_route r)"
    unfolding ri_red_routed_exposure_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_red_routed_exposureI[where H=H and U=U and L=L and R=R and p=p and c="RIBCTrans c c'" and d="RIBCTrans d' d"])
    show "ri_red_leaf (RIBRCong c M r d N) = (H,U,L,R,p)" unfolding ri_red_leaf.simps by (rule leaf)
    show "ri_act_wf G T (ri_red_path (RIBRCong c M r d N)) H U" unfolding ri_red_path.simps by (rule ctx)
    show "ri_prim_cert k H U L R p" by (rule prim)
    show "ri_sc_route G T P (ri_act_plug (ri_red_path (RIBRCong c M r d N)) L) (RIBCTrans c c')
        (ri_red_pre_route (RIBRCong c M r d N))"
      unfolding ri_red_path.simps ri_red_pre_route.simps by (rule ri_sc_route.SCTrans, rule l, rule pre)
    show "ri_sc_route G T (ri_act_plug (ri_red_path (RIBRCong c M r d N)) R) Q (RIBCTrans d' d)
        (ri_red_post_route (RIBRCong c M r d N))"
      unfolding ri_red_path.simps ri_red_post_route.simps by (rule ri_sc_route.SCTrans, rule post, rule s)
  qed
qed

theorem ri_red_cert_normalize:
  assumes h: "ri_red_cert k G T P Q r"
  shows "ri_red_routed_exposure k G T P Q r"
  using h
proof (induction rule: ri_red_cert.induct)
  case RecPrim
  show ?case by (rule ri_red_routed_exposure_prim, rule RecPrim.hyps)
next
  case RecAct
  show ?case by (rule ri_red_routed_exposure_act, rule RecAct.hyps(1), rule RecAct.IH)
next
  case RecCong
  show ?case by (rule ri_red_routed_exposure_cong, rule RecCong.hyps(1), rule RecCong.IH, rule RecCong.hyps(3))
qed

lemma ri_red_cert_normalize_fixed_leaf:
  assumes h: "ri_red_cert k G T P Q r" and leaf_eq: "ri_red_leaf r = (H,U,L,R,p)"
  shows "\<exists>c d. ri_act_wf G T (ri_red_path r) H U \<and> ri_prim_cert k H U L R p \<and>
      ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r) \<and>
      ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)"
proof -
  from ri_red_cert_normalize[OF h] obtain H' U' L' R' p' c d where leaf: "ri_red_leaf r = (H',U',L',R',p')"
    and ctx: "ri_act_wf G T (ri_red_path r) H' U'" and prim: "ri_prim_cert k H' U' L' R' p'"
    and pre: "ri_sc_route G T P (ri_act_plug (ri_red_path r) L') c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R') Q d (ri_red_post_route r)"
    unfolding ri_red_routed_exposure_def by (elim exE conjE)
  have eq: "(H',U',L',R',p') = (H,U,L,R,p)" by (rule trans[OF leaf[symmetric] leaf_eq])
  have hs: "H' = H" and us: "U' = U" and ls: "L' = L" and rs: "R' = R" and ps: "p' = p"
    using eq by simp_all
  show ?thesis
    by (rule exI[where x=c], rule exI[where x=d], rule conjI, fact ctx[unfolded hs us],
        rule conjI, fact prim[unfolded hs us ls rs ps], rule conjI, fact pre[unfolded ls], fact post[unfolded rs])
qed


section \<open>Boundary Binder Refresh\<close>

(* Source theory: RI_Boundary_Binder_Refresh (v1.1.0). Original body follows. *)

text \<open>Refresh only the local V-In representative. The original value
expression and receive endpoint are fixed by the swap because both
coordinates are outside the outer value context. Thus the route's source
and the actual primitive target do not change, even though a new binder
presentation is used for constructing the demand.\<close>
lemma ri_boundary_receive_refresh:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and x y :: ri_vvar
  assumes recv: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) P R"
    and fr: "x \<notin> dom T" and fresh_y: "y \<notin> dom T" and adm: "ri_value_adm T w D"
  shows "RIPVIn e x P = RIPVIn e y ((atom x \<rightleftharpoons> atom y) \<bullet> P)"
    and "ri_proc_subst G (T(y := Some D)) G T id (RI_X(y := w)) ((atom x \<rightleftharpoons> atom y) \<bullet> P) R"
proof -
  let ?p = "(atom x \<rightleftharpoons> atom y)"
  have wf_src: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_proc_subst_source, rule recv)
  have wf_dst: "ri_proc_wf G T R" by (rule ri_proc_subst_target, rule recv)
  show "RIPVIn e x P = RIPVIn e y (?p \<bullet> P)"
    by (rule ri_vin_typed_alpha, rule wf_src, fact fresh_y)
  note fin = ri_proc_wf_finite[OF wf_dst]
  note outer = ri_value_swap_outer[OF fin[THEN conjunct1] fin[THEN conjunct2] fr fresh_y]
  have py: "?p \<bullet> x = y" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have vars: "ri_expr_vars w \<subseteq> dom T" by (rule ri_value_vars_declared, rule adm)
  have wx: "atom x \<sharp> w" unfolding ri_value_fresh using vars fr by auto
  have wy: "atom y \<sharp> w" unfolding ri_value_fresh using vars fresh_y by auto
  have w_fixed: "?p \<bullet> w = w" by (rule swap_fresh_fresh, rule wx, rule wy)
  have R_fixed: "?p \<bullet> R = R" by (rule ri_value_swap_proc_fixed, rule wf_dst, fact fr, fact fresh_y)
  have moved: "ri_proc_subst (?p \<bullet> G) ((?p \<bullet> T)(?p \<bullet> x := Some D))
    (?p \<bullet> G) (?p \<bullet> T) id (RI_X(?p \<bullet> x := ?p \<bullet> w)) (?p \<bullet> P) (?p \<bullet> R)"
    by (rule ri_value_receive_perm, rule recv)
  show "ri_proc_subst G (T(y := Some D)) G T id (RI_X(y := w)) (?p \<bullet> P) R"
    by (fact moved[unfolded outer py w_fixed R_fixed])
qed

lemma ri_boundary_fresh_for_demand:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and ok: "ri_demand_ok G T delta"
  shows "\<exists>y. y \<notin> dom U \<and> dom delta \<inter> insert y (dom U) = {}"
proof -
  have fu: "finite (dom U)" by (rule ri_act_hole_finite[OF ctx, THEN conjunct2])
  have fd: "finite (dom delta)" by (fact ok[unfolded ri_demand_ok_def, THEN conjunct1])
  have vals: "T = U" by (rule ri_act_same_values, rule ctx)
  have dis: "dom delta \<inter> dom U = {}"
    by (fact ok[unfolded ri_demand_ok_def vals, THEN conjunct2, THEN conjunct1])
  have fin: "finite (dom U \<union> dom delta)" using fu fd by simp
  have atoms: "finite (atom ` (dom U \<union> dom delta))" by (rule finite_imageI, rule fin)
  obtain y :: ri_vvar where ay: "atom y \<notin> atom ` (dom U \<union> dom delta)"
    by (rule obtain_at_base[OF atoms])
  have yu: "y \<notin> dom U" and yd: "y \<notin> dom delta" using ay by auto
  have fresh: "dom delta \<inter> insert y (dom U) = {}"
  proof (rule equals0I)
    fix z assume z: "z \<in> dom delta \<inter> insert y (dom U)"
    have left: "z \<in> dom delta" by (rule IntD1, rule z)
    have right: "z \<in> insert y (dom U)" by (rule IntD2, rule z)
    from right show False
    proof (rule insertE)
      assume eq: "z = y"
      have mem_y: "y \<in> dom delta" by (fact left[unfolded eq])
      show False using yd mem_y by contradiction
    next
      assume mem_u: "z \<in> dom U"
      have mem: "z \<in> dom delta \<inter> dom U" by (rule IntI, rule left, rule mem_u)
      have empty: "z \<in> {}" by (fact mem[unfolded dis])
      show False by (rule emptyE, rule empty)
    qed
  qed
  show ?thesis by (rule exI[where x=y], rule conjI, fact yu, rule fresh)
qed

text \<open>The freshness premise of RI5b5 is now discharged on the same
routed source and actual receive target. The proof does not replace the
record, provider enumeration, assignment or route.\<close>
theorem ri_boundary_routed_vsync_fresh_free:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ctx: "ri_act_wf G T C H U"
    and ok: "ri_demand_ok G T delta" and pay: "ri_demand_assignment G T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta" and ne: "dom delta \<noteq> {}"
    and en: "ri_provider_enum k e rs" and vp: "ri_payload_resources H U k e v"
    and dim: "ri_input_dim H e D" and x: "x \<notin> dom U"
    and recv: "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P R"
    and route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
      (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) c M"
    and cover: "\<And>i. i < length zs \<Longrightarrow>
      ri_route_at M (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}"
    and post: "ri_sc G T (ri_act_plug C R) V"
  shows "\<exists>A W. ri_lts k G T S (RIADemand delta) A \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A W \<and>
    ri_sc G T W V"
proof -
  obtain y where y: "y \<notin> dom U" and fresh: "dom delta \<inter> insert y (dom U) = {}"
    using ri_boundary_fresh_for_demand[OF ctx ok] by (elim exE conjE)
  let ?P = "(atom x \<rightleftharpoons> atom y) \<bullet> P"
  have adm: "ri_value_adm U (ri_aggregate k e v) D" by (rule ri_aggregate_adm, rule dim, rule vp)
  have alpha: "RIPVIn e x P = RIPVIn e y ?P"
    by (rule ri_boundary_receive_refresh(1)[where G=H and T=U and D=D and w="ri_aggregate k e v" and R=R],
      rule recv, fact x, fact y, rule adm)
  have new_recv: "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k e v)) ?P R"
    by (rule ri_boundary_receive_refresh(2), rule recv, fact x, fact y, rule adm)
  have new_route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
      (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e y ?P))) c M"
    by (fact route[unfolded alpha])
  show ?thesis
  proof (rule ri_boundary_routed_vsync[where H=H and U=U and C=C and zs=zs and rs=rs and e=e and v=v
        and D=D and x=y and P="?P" and R=R and c=c and M=M])
    show "ri_act_wf G T C H U" by (rule ctx)
    show "ri_demand_ok G T delta" by (rule ok)
    show "ri_demand_assignment G T delta nu" by (rule pay)
    show "distinct zs" by (rule dz)
    show "set zs = dom delta" by (rule sz)
    show "dom delta \<noteq> {}" by (fact ne)
    show "ri_provider_enum k e rs" by (rule en)
    show "ri_payload_resources H U k e v" by (rule vp)
    show "ri_input_dim H e D" by (rule dim)
    show "y \<notin> dom U" by (fact y)
    show "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k e v)) ?P R" by (rule new_recv)
    show "dom delta \<inter> insert y (dom U) = {}" by (rule fresh)
    show "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
      (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e y ?P))) c M" by (rule new_route)
    fix i assume i: "i < length zs"
    show "ri_route_at M (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}" by (rule cover, rule i)
  next
    show "ri_sc G T (ri_act_plug C R) V" by (rule post)
  qed
qed


section \<open>Boundary Record Decomposition\<close>

(* Source theory: RI_Boundary_Record_Decomposition (v1.1.0). Original body follows. *)

text \<open>Consumption refers to the fixed primitive's actual provider
slots and to the computed pre-route of the fixed reduction record.
This definition does not assert that every reduction of a source with
providers consumes them. The V-Sync leaf condition is separate.\<close>
definition ri_record_consumes where
  "ri_record_consumes r zs rs \<longleftrightarrow>
    (\<forall>i<length zs. ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)
       \<in> ri_vsync_slot (ri_red_path r) ` {j. j < length rs})"

lemma ri_record_consumesD:
  assumes h: "ri_record_consumes r zs rs" and i: "i < length zs"
  shows "ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)
       \<in> ri_vsync_slot (ri_red_path r) ` {j. j < length rs}"
proof -
  have point: "i < length zs \<longrightarrow> ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)
       \<in> ri_vsync_slot (ri_red_path r) ` {j. j < length rs}"
    by (rule spec[where x=i], fact h[unfolded ri_record_consumes_def])
  show ?thesis by (rule mp, rule point, rule i)
qed

text \<open>The coverage condition may equivalently be supplied as
membership pairs of the actual normalized route. It is not necessary
to reason about the Hilbert-choice presentation of the route function.\<close>
lemma ri_record_consumes_pairs:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S) X c (ri_red_pre_route r)"
    and pair: "\<And>i. i < length zs \<Longrightarrow> \<exists>j<length rs.
       (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r"
  shows "ri_record_consumes r zs rs"
  unfolding ri_record_consumes_def
proof (intro allI impI)
  fix i assume i: "i < length zs"
  have exists_slot: "\<exists>j<length rs. (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r"
    by (rule pair, rule i)
  from exists_slot obtain j where j: "j < length rs"
    and p: "(ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r"
    by (elim exE conjE)
  have src: "ri_boundary_slot i \<in> ri_output_positions (RIPPar (ri_demand_providers delta nu zs) S :: 'd ri_proc)"
    by (rule ri_external_slot_member, rule i)
  note bij = ri_sc_route_bij[OF route]
  have at: "(ri_boundary_slot i, ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)) \<in> ri_red_pre_route r"
    by (rule ri_route_at_pair, rule bij, rule src)
  have fun_route: "ri_route_functional (ri_red_pre_route r)" by (rule ri_route_bij_parts(3)[OF bij])
  have eq: "ri_route_at (ri_red_pre_route r) (ri_boundary_slot i) = ri_vsync_slot (ri_red_path r) j"
    by (rule ri_route_functional_at, rule fun_route, rule at, rule p)
  have mem: "j \<in> {j. j < length rs}" using j by (simp only: mem_Collect_eq)
  show "ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)
       \<in> ri_vsync_slot (ri_red_path r) ` {j. j < length rs}"
    unfolding eq by (rule imageI, rule mem)
qed

lemma ri_record_consumes_pairD:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S) X c (ri_red_pre_route r)"
    and cover: "ri_record_consumes r zs rs" and i: "i < length zs"
  shows "\<exists>j<length rs. (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r"
proof -
  have im: "ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)
      \<in> ri_vsync_slot (ri_red_path r) ` {j. j < length rs}"
    by (rule ri_record_consumesD, rule cover, rule i)
  from im obtain j where j: "j \<in> {j. j < length rs}"
    and eq: "ri_route_at (ri_red_pre_route r) (ri_boundary_slot i) = ri_vsync_slot (ri_red_path r) j"
    by (elim imageE)
  have src: "ri_boundary_slot i \<in> ri_output_positions (RIPPar (ri_demand_providers delta nu zs) S :: 'd ri_proc)"
    by (rule ri_external_slot_member, rule i)
  have at: "(ri_boundary_slot i, ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)) \<in> ri_red_pre_route r"
    by (rule ri_route_at_pair, rule ri_sc_route_bij, rule route, rule src)
  have bound: "j < length rs" by (fact j[unfolded mem_Collect_eq])
  show ?thesis by (rule exI[where x=j], rule conjI, rule bound, fact at[unfolded eq])
qed

text \<open>Boundary decomposition on the actual fixed record. No flattened
SC route, active context, or external/internal matching is an additional
existential input. Local input freshness is discharged by alpha
refresh of the presentation without changing the recorded route or endpoint.\<close>
theorem ri_boundary_record_vsync:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar (ri_demand_providers delta nu zs) S) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x P W rs v)"
    and ok: "ri_demand_ok G T delta" and pay: "ri_demand_assignment G T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta" and ne: "dom delta \<noteq> {}"
    and cover: "ri_record_consumes r zs rs"
  shows "\<exists>A Z. ri_lts k G T S (RIADemand delta) A \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A Z \<and>
    ri_sc G T Z V"
proof -
  let ?C = "ri_red_path r"
  let ?M = "ri_red_pre_route r"
  have normalized: "\<exists>c d. ri_act_wf G T ?C H U \<and> ri_prim_cert k H U L R (RIBPVSync e D x P W rs v) \<and>
      ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S) (ri_act_plug ?C L) c ?M \<and>
      ri_sc_route G T (ri_act_plug ?C R) V d (ri_red_post_route r)"
    by (rule ri_red_cert_normalize_fixed_leaf, rule red, rule leaf)
  from normalized obtain c d where ctx: "ri_act_wf G T ?C H U"
    and prim: "ri_prim_cert k H U L R (RIBPVSync e D x P W rs v)"
    and pre: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S) (ri_act_plug ?C L) c ?M"
    and post: "ri_sc_route G T (ri_act_plug ?C R) V d (ri_red_post_route r)"
    by (elim exE conjE)
  note data = ri_prim_cert_vsync_data[OF prim]
  note src_eq = data[THEN conjunct1]
  note dst_eq = data[THEN conjunct2, THEN conjunct1]
  note tail_data = data[THEN conjunct2, THEN conjunct2]
  note en = tail_data[THEN conjunct1]
  note vp = tail_data[THEN conjunct2, THEN conjunct1]
  note dim = tail_data[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note fr = tail_data[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note recv = tail_data[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have pre': "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
       (ri_act_plug ?C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) c ?M"
    by (fact pre[unfolded src_eq])
  have post': "ri_sc G T (ri_act_plug ?C W) V"
    by (rule ri_sc_route_forget, fact post[unfolded dst_eq])
  show ?thesis
  proof (rule ri_boundary_routed_vsync_fresh_free[where C="?C" and H=H and U=U and zs=zs and rs=rs and e=e and v=v
        and D=D and x=x and P=P and R=W and c=c and M="?M"])
    show "ri_act_wf G T ?C H U" by (rule ctx)
    show "ri_demand_ok G T delta" by (rule ok)
    show "ri_demand_assignment G T delta nu" by (rule pay)
    show "distinct zs" by (rule dz)
    show "set zs = dom delta" by (rule sz)
    show "dom delta \<noteq> {}" by (fact ne)
    show "ri_provider_enum k e rs" by (rule en)
    show "ri_payload_resources H U k e v" by (rule vp)
    show "ri_input_dim H e D" by (rule dim)
    show "x \<notin> dom U" by (fact fr)
    show "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P W" by (rule recv)
    show "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
        (ri_act_plug ?C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) c ?M" by (rule pre')
    fix i assume i: "i < length zs"
    show "ri_route_at ?M (ri_boundary_slot i) \<in> ri_vsync_slot ?C ` {j. j < length rs}"
      by (rule ri_record_consumesD, rule cover, rule i)
  next
    show "ri_sc G T (ri_act_plug ?C W) V" by (rule post')
  qed
qed

end
