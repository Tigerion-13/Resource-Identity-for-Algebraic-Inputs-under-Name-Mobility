theory RI_Marked_Primitive_Transport
  imports RI_Marked_Substitution
begin

text \<open>Local primitive certificates for paired replacement trees. These
lemmas assume the displayed participant forms and the actual source
receive graph where relevant. They do not invert an arbitrary marked
source, nor do they transport marks through pre-SC.\<close>

lemma ri_marked_spawn_match:
  assumes m: "ri_marked k G T P Q"
  shows "ri_prim k G T (RIPRep P) (RIPPar P (RIPRep P))"
    and "ri_prim k G T (RIPRep Q) (RIPPar Q (RIPRep Q))"
    and "ri_marked k G T (RIPPar P (RIPRep P)) (RIPPar Q (RIPRep Q))"
proof -
  show "ri_prim k G T (RIPRep P) (RIPPar P (RIPRep P))"
    by (rule ri_prim.Spawn, rule ri_marked_source, rule m)
  show "ri_prim k G T (RIPRep Q) (RIPPar Q (RIPRep Q))"
    by (rule ri_prim.Spawn, rule ri_marked_target, rule m)
  show "ri_marked k G T (RIPPar P (RIPRep P)) (RIPPar Q (RIPRep Q))"
    by (rule ri_marked.MPar, rule m, rule ri_marked.MRep, rule m)
qed

lemma ri_marked_ncom_match:
  assumes m: "ri_marked k (G(n := Some K)) T P Q"
    and ch: "G a = Some RINameKind" and dec: "G b = Some K" and fr: "n \<notin> dom G"
    and recv: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
  shows "\<exists>B. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B \<and>
      ri_prim k G T (RIPPar (RIPNOut a b) (RIPNIn a n K Q)) B \<and> ri_marked k G T A B"
proof -
  have pair: "ri_subst_pair (G(n := Some K)) T G T (id(n := b)) RI_X"
    by (rule ri_proc_subst_pair, rule recv)
  have wf: "ri_proc_wf (G(n := Some K)) T Q" by (rule ri_marked_target, rule m)
  have ex: "\<exists>B. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B"
    by (rule ri_proc_subst_total, rule wf, rule pair)
  from ex obtain B where r: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B"
    by (elim exE)
  have p: "ri_prim k G T (RIPPar (RIPNOut a b) (RIPNIn a n K Q)) B"
    by (rule ri_prim.NCom, rule ch, rule dec, rule fr, rule r)
  have rel: "ri_marked k G T A B"
    by (rule ri_marked_name_receive[where G=G and T=T and n=n and K=K and a=b and P=P and Q=Q], rule m, rule recv, rule r)
  show ?thesis by (rule exI[where x=B], rule conjI, rule r, rule conjI, rule p, rule rel)
qed

lemma ri_marked_ng_true_match:
  assumes m: "ri_marked k G T P Q" and c: "ri_ncond_wf G c" and v: "ri_nverdict G c = RITrue"
  shows "ri_prim k G T (RIPNGuard c P) P" and "ri_prim k G T (RIPNGuard c Q) Q"
    and "ri_marked k G T P Q"
proof -
  show "ri_prim k G T (RIPNGuard c P) P"
    by (rule ri_prim.NGTrue, rule c, rule ri_marked_source, rule m, rule v)
  show "ri_prim k G T (RIPNGuard c Q) Q"
    by (rule ri_prim.NGTrue, rule c, rule ri_marked_target, rule m, rule v)
  show "ri_marked k G T P Q" by (fact m)
qed

lemma ri_marked_vg_true_match:
  assumes m: "ri_marked k G T P Q" and c: "ri_vcond_wf T c" and v: "ri_vverdict T c = RITrue"
  shows "ri_prim k G T (RIPVGuard c P) P" and "ri_prim k G T (RIPVGuard c Q) Q"
    and "ri_marked k G T P Q"
proof -
  show "ri_prim k G T (RIPVGuard c P) P"
    by (rule ri_prim.VGTrue, rule c, rule ri_marked_source, rule m, rule v)
  show "ri_prim k G T (RIPVGuard c Q) Q"
    by (rule ri_prim.VGTrue, rule c, rule ri_marked_target, rule m, rule v)
  show "ri_marked k G T P Q" by (fact m)
qed

lemma ri_marked_ng_false_match:
  assumes m: "ri_marked k G T P Q" and c: "ri_ncond_wf G c" and v: "ri_nverdict G c = RIFalse"
  shows "ri_prim k G T (RIPNGuard c P) RIPZero" and "ri_prim k G T (RIPNGuard c Q) RIPZero"
    and "ri_marked k G T RIPZero RIPZero"
proof -
  show "ri_prim k G T (RIPNGuard c P) RIPZero"
    by (rule ri_prim.NGFalse, rule c, rule ri_marked_source, rule m, rule v)
  show "ri_prim k G T (RIPNGuard c Q) RIPZero"
    by (rule ri_prim.NGFalse, rule c, rule ri_marked_target, rule m, rule v)
  have wf: "ri_proc_wf G T P" by (rule ri_marked_source, rule m)
  note fin = ri_proc_wf_finite[OF wf]
  show "ri_marked k G T RIPZero RIPZero"
    by (rule ri_marked.MBase, rule ri_proc_wf.WFZero, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
qed

lemma ri_marked_vg_false_match:
  assumes m: "ri_marked k G T P Q" and c: "ri_vcond_wf T c" and v: "ri_vverdict T c = RIFalse"
  shows "ri_prim k G T (RIPVGuard c P) RIPZero" and "ri_prim k G T (RIPVGuard c Q) RIPZero"
    and "ri_marked k G T RIPZero RIPZero"
proof -
  show "ri_prim k G T (RIPVGuard c P) RIPZero"
    by (rule ri_prim.VGFalse, rule c, rule ri_marked_source, rule m, rule v)
  show "ri_prim k G T (RIPVGuard c Q) RIPZero"
    by (rule ri_prim.VGFalse, rule c, rule ri_marked_target, rule m, rule v)
  have wf: "ri_proc_wf G T P" by (rule ri_marked_source, rule m)
  note fin = ri_proc_wf_finite[OF wf]
  show "ri_marked k G T RIPZero RIPZero"
    by (rule ri_marked.MBase, rule ri_proc_wf.WFZero, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
qed

text \<open>Allow related, not necessarily identical, receive continuations.
Use the same provider list. First change the received value on the
original continuation (original SC), then transport the paired
continuations through the very same target receive map (marked edge).
The intermediate is not a new reduction.\<close>
lemma ri_marked_vsync_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx"
  assumes m: "ri_marked k G (T(x := Some D)) P Q"
    and iso: "ri_input_iso k e k f"
    and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
    and en: "ri_provider_enum k e rs" and pay: "ri_payload_resources G T k e u"
    and fr: "x \<notin> dom T"
    and recv: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P A"
  shows "\<exists>w h B M.
    bij_betw h (ri_resources k e) (ri_resources k f) \<and>
    ri_provider_enum k f (map h rs) \<and> ri_payload_resources G T k f w \<and>
    ri_provider_list f w (map h rs) = (ri_provider_list e u rs :: 'd ri_proc) \<and>
    ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k f w) \<and>
    ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k f w)) P M \<and>
    ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k f w)) Q B \<and>
    ri_prim k G T (RIPPar (ri_provider_list e u rs) (RIPVIn f x Q)) B \<and>
    ri_sc G T A M \<and> ri_marked k G T M B"
proof -
  from iso obtain h where bij: "bij_betw h (ri_resources k e) (ri_resources k f)"
    and inc: "\<forall>r\<in>ri_resources k e. ri_rho f (h r) = ri_rho e r"
    and poly: "ri_poly_eq (ri_reindex h (ri_res_expr k e)) (ri_res_expr k f)"
    unfolding ri_pres_iso_def by (elim exE conjE)
  note tr = ri_fixed_vsync_derivative_cong[where G=G and T=T and h=h and k=k and e=e and f=f
      and D=D and rs=rs and u=u and x=x and P=P and Q=A]
  from tr[OF bij inc poly de df en pay fr recv] obtain w M where
    en': "ri_provider_enum k f (map h rs)" and pay': "ri_payload_resources G T k f w"
    and same: "ri_provider_list f w (map h rs) = (ri_provider_list e u rs :: 'd ri_proc)"
    and eq: "ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k f w)"
    and r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k f w)) P M"
    and sc: "ri_sc G T A M" by (elim exE conjE)
  have pair: "ri_subst_pair G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k f w))"
    by (rule ri_proc_subst_pair, rule r)
  have wf: "ri_proc_wf G (T(x := Some D)) Q" by (rule ri_marked_target, rule m)
  have ex: "\<exists>B. ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k f w)) Q B"
    by (rule ri_proc_subst_total, rule wf, rule pair)
  from ex obtain B where rr: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k f w)) Q B"
    by (elim exE)
  have p: "ri_prim k G T (RIPPar (ri_provider_list f w (map h rs)) (RIPVIn f x Q)) B"
    by (rule ri_prim.VSync, rule en', rule pay', rule df, rule fr, rule rr)
  have p': "ri_prim k G T (RIPPar (ri_provider_list e u rs) (RIPVIn f x Q)) B"
    by (fact p[unfolded same])
  have rel: "ri_marked k G T M B"
    by (rule ri_marked_value_receive[where G=G and T=T and x=x and D=D and v="ri_aggregate k f w" and P=P and Q=Q], rule m, rule r, rule rr)
  show ?thesis
    by (rule exI[where x=w], rule exI[where x=h], rule exI[where x=B], rule exI[where x=M],
        rule conjI, rule bij, rule conjI, rule en', rule conjI, rule pay', rule conjI, rule same,
        rule conjI, rule eq, rule conjI, rule r, rule conjI, rule rr, rule conjI, rule p', rule conjI, rule sc, rule rel)
qed

lemma ri_marked_act_plug:
  assumes c: "ri_act_wf G T A H U" and m: "ri_marked k H U P Q"
  shows "ri_marked k G T (ri_act_plug A P) (ri_act_plug A Q)"
proof -
  have ctx: "ri_ctx_wf G T (ri_act_as_ctx A) H U"
    by (rule ri_act_as_ctx_wf, rule c)
  have rel: "ri_marked k G T (ri_ctx_plug (ri_act_as_ctx A) P) (ri_ctx_plug (ri_act_as_ctx A) Q)"
    by (rule ri_marked_ctx[where C="ri_act_as_ctx A" and H=H and U=U], rule ctx, rule m)
  show ?thesis by (fact rel[unfolded ri_act_as_ctx_plug])
qed

end
