theory RI_Boundary_Primitive_Record
  imports RI_Boundary_Routed_VSync
begin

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

inductive ri_prim_cert :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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

end
