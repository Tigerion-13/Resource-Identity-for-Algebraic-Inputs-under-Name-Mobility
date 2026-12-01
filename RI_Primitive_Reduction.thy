theory RI_Primitive_Reduction
  imports RI_Provider_Realization
begin

text \<open>FV157 Sec. Reduction: primitive steps on alpha classes. Fresh
  source binder representatives and actual capture-avoiding graph
  witnesses implement the printed substitution notation. V-Sync consumes
  exactly one provider for every resource class in the enumeration.
  No guard transition is supplied at RIUnknown. No typing of the result
  is an extra premise.\<close>
inductive ri_prim :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  NCom: "G a = Some RINameKind \<Longrightarrow> G m = Some K \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q \<Longrightarrow>
    ri_prim k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q"
| Spawn: "ri_proc_wf G T P \<Longrightarrow> ri_prim k G T (RIPRep P) (RIPPar P (RIPRep P))"
| NGTrue: "ri_ncond_wf G c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_nverdict G c = RITrue \<Longrightarrow>
    ri_prim k G T (RIPNGuard c P) P"
| NGFalse: "ri_ncond_wf G c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_nverdict G c = RIFalse \<Longrightarrow>
    ri_prim k G T (RIPNGuard c P) RIPZero"
| VGTrue: "ri_vcond_wf T c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_vverdict T c = RITrue \<Longrightarrow>
    ri_prim k G T (RIPVGuard c P) P"
| VGFalse: "ri_vcond_wf T c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_vverdict T c = RIFalse \<Longrightarrow>
    ri_prim k G T (RIPVGuard c P) RIPZero"
| VSync: "ri_provider_enum k e rs \<Longrightarrow> ri_payload_resources G T k e u \<Longrightarrow>
    ri_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow>
    ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q \<Longrightarrow>
    ri_prim k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q"

lemma ri_ncom_typed:
  assumes ch: "G a = Some RINameKind" and dec: "G m = Some K" and fr: "n \<notin> dom G"
    and r: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q"
  shows "ri_proc_wf G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) \<and> ri_proc_wf G T Q"
proof -
  have src: "ri_proc_wf (G(n := Some K)) T P" by (rule ri_proc_subst_source[OF r])
  have dst: "ri_proc_wf G T Q" by (rule ri_proc_subst_target[OF r])
  note fin = ri_proc_wf_finite[OF dst]
  have out: "ri_proc_wf G T (RIPNOut a m)" by (rule ri_proc_wf.WFNOut[OF fin[THEN conjunct1] fin[THEN conjunct2] ch dec])
  have inp: "ri_proc_wf G T (RIPNIn a n K P)" by (rule ri_proc_wf.WFNIn[OF fin[THEN conjunct1] fin[THEN conjunct2] ch fr src])
  have both: "ri_proc_wf G T (RIPPar (RIPNOut a m) (RIPNIn a n K P))"
    by (rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] out inp])
  show ?thesis by (rule conjI[OF both dst])
qed

lemma ri_spawn_typed:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_proc_wf G T (RIPRep P) \<and> ri_proc_wf G T (RIPPar P (RIPRep P))"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have rep: "ri_proc_wf G T (RIPRep P)"
    by (rule ri_proc_wf.WFRep[OF fin[THEN conjunct1] fin[THEN conjunct2] wf])
  show ?thesis by (rule conjI, rule rep, rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] wf rep])
qed

lemma ri_vsync_typed:
  assumes en: "ri_provider_enum k e rs" and pay: "ri_payload_resources G T k e u"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
    and r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q"
  shows "ri_proc_wf G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) \<and> ri_proc_wf G T Q"
proof -
  have src: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_proc_subst_source[OF r])
  have dst: "ri_proc_wf G T Q" by (rule ri_proc_subst_target[OF r])
  note fin = ri_proc_wf_finite[OF dst]
  have prov: "ri_proc_wf G T (ri_provider_list e u rs)" by (rule ri_provider_wf[OF fin[THEN conjunct1] fin[THEN conjunct2] pay en])
  have inp: "ri_proc_wf G T (RIPVIn e x P)" by (rule ri_proc_wf.WFVIn[OF fin[THEN conjunct1] fin[THEN conjunct2] dim fr src])
  have both: "ri_proc_wf G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P))"
    by (rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] prov inp])
  show ?thesis by (rule conjI[OF both dst])
qed

lemma ri_prim_typed:
  assumes step: "ri_prim k G T P Q"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
  using step
proof (induction rule: ri_prim.induct)
  case NCom
  show ?case by (rule ri_ncom_typed[OF NCom.hyps])
next
  case Spawn
  show ?case by (rule ri_spawn_typed[OF Spawn.hyps])
next
  case NGTrue
  note fin = ri_proc_wf_finite[OF NGTrue.hyps(2)]
  show ?case by (rule conjI, rule ri_proc_wf.WFNGuard[OF fin[THEN conjunct1] fin[THEN conjunct2] NGTrue.hyps(1,2)], rule NGTrue.hyps(2))
next
  case NGFalse
  note fin = ri_proc_wf_finite[OF NGFalse.hyps(2)]
  show ?case by (rule conjI, rule ri_proc_wf.WFNGuard[OF fin[THEN conjunct1] fin[THEN conjunct2] NGFalse.hyps(1,2)], rule ri_proc_wf.WFZero[OF fin[THEN conjunct1] fin[THEN conjunct2]])
next
  case VGTrue
  note fin = ri_proc_wf_finite[OF VGTrue.hyps(2)]
  show ?case by (rule conjI, rule ri_proc_wf.WFVGuard[OF fin[THEN conjunct1] fin[THEN conjunct2] VGTrue.hyps(1,2)], rule VGTrue.hyps(2))
next
  case VGFalse
  note fin = ri_proc_wf_finite[OF VGFalse.hyps(2)]
  show ?case by (rule conjI, rule ri_proc_wf.WFVGuard[OF fin[THEN conjunct1] fin[THEN conjunct2] VGFalse.hyps(1,2)], rule ri_proc_wf.WFZero[OF fin[THEN conjunct1] fin[THEN conjunct2]])
next
  case VSync
  show ?case by (rule ri_vsync_typed[OF VSync.hyps])
qed

lemma ri_prim_ncom_exists:
  assumes fg: "finite (dom G)" and ch: "G a = Some RINameKind" and dec: "G m = Some K"
    and fr: "n \<notin> dom G" and wf: "ri_proc_wf (G(n := Some K)) T P"
  shows "\<exists>Q. ri_prim k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q"
proof -
  obtain Q where r: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q"
    using ri_proc_name_receive[OF wf fg fr dec] by (elim exE conjE)
  have step: "ri_prim k G T (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q" by (rule ri_prim.NCom[OF ch dec fr r])
  show ?thesis by (rule exI[where x=Q], rule step)
qed

lemma ri_prim_vsync_exists:
  assumes ft: "finite (dom T)" and en: "ri_provider_enum k e rs" and pay: "ri_payload_resources G T k e u"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T" and wf: "ri_proc_wf G (T(x := Some D)) P"
  shows "\<exists>Q. ri_prim k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q"
proof -
  have adm: "ri_value_adm T (ri_aggregate k e u) D" by (rule ri_aggregate_adm[OF dim pay])
  obtain Q where r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q"
    using ri_proc_value_receive[OF wf ft fr adm] by (elim exE conjE)
  have step: "ri_prim k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q" by (rule ri_prim.VSync[OF en pay dim fr r])
  show ?thesis by (rule exI[where x=Q], rule step)
qed

end
