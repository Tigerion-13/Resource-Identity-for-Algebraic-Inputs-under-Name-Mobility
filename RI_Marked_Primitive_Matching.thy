theory RI_Marked_Primitive_Matching
  imports RI_Marked_SC_Transport RI_Marked_Primitive_Transport
begin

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
  fixes G :: "'d::fs ri_nctx" and T :: "'d ri_vctx"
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

end
