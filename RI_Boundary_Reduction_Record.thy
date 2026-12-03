theory RI_Boundary_Reduction_Record
  imports RI_Boundary_Context_Routes
begin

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

inductive ri_red_cert :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_red_record \<Rightarrow> bool" where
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

end
