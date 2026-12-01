theory RI_Marked_Substitution
  imports RI_Marked_Replacement
begin

text \<open>Transport a paired replacement derivation through two actual
substitution graphs. In binder cases both graphs are aligned at the same
fresh target binder, regardless of their original choices. At MVIn the
source incidence may fuse under the common, possibly noninjective map.
Use RI4b1's quotient descent rather than preserve stale resource classes.\<close>
lemma ri_marked_subst:
  assumes m: "ri_marked k G T P Q"
    and l: "ri_proc_subst G T H U g s P A"
    and r: "ri_proc_subst G T H U g s Q B"
  shows "ri_marked k H U A B"
  using m l r
proof (induction arbitrary: H U g s A B rule: ri_marked.induct)
  case MBase
  have eq: "A = B" by (rule ri_proc_subst_unique, rule MBase.prems(1), rule MBase.prems(2))
  show ?case unfolding eq by (rule ri_marked.MBase, rule ri_proc_subst_target, rule MBase.prems(2))
next
  case (MPar G T P P' Q Q')
  obtain X Y where sa: "A = RIPPar X Y" and x: "ri_proc_subst G T H U g s P X" and y: "ri_proc_subst G T H U g s Q Y"
    using MPar.prems(1) by (elim ri_subst_par_inv)
  obtain X' Y' where sb: "B = RIPPar X' Y'" and x': "ri_proc_subst G T H U g s P' X'" and y': "ri_proc_subst G T H U g s Q' Y'"
    using MPar.prems(2) by (elim ri_subst_par_inv)
  show ?case unfolding sa sb by (rule ri_marked.MPar, rule MPar.IH(1), rule x, rule x', rule MPar.IH(2), rule y, rule y')
next
  case (MRep G T P Q)
  obtain X where sa: "A = RIPRep X" and x: "ri_proc_subst G T H U g s P X" using MRep.prems(1) by (elim ri_subst_rep_inv)
  obtain Y where sb: "B = RIPRep Y" and y: "ri_proc_subst G T H U g s Q Y" using MRep.prems(2) by (elim ri_subst_rep_inv)
  show ?case unfolding sa sb by (rule ri_marked.MRep, rule MRep.IH, rule x, rule y)
next
  case (MNew G T a K P Q)
  note pair = ri_proc_subst_pair[OF MNew.prems(1)]
  note fin = ri_subst_pair_finite[OF pair]
  obtain b where b: "b \<notin> dom H" using ri_subst_fresh_decl[OF fin(3)] by (elim exE)
  obtain X where sa: "A = RIPNew b K X" and x: "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P X"
    by (rule ri_subst_new_at[where G=G and T=T and H=H and U=U and g=g and s=s and R=A and P=P and a=a and b=b and K=K, OF MNew.prems(1) MNew.hyps(3) b])
  obtain Y where sb: "B = RIPNew b K Y" and y: "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s Q Y"
    by (rule ri_subst_new_at[where G=G and T=T and H=H and U=U and g=g and s=s and R=B and P=Q and a=a and b=b and K=K, OF MNew.prems(2) MNew.hyps(3) b])
  show ?case unfolding sa sb by (rule ri_marked.MNew, rule fin(3), rule fin(4), rule b, rule MNew.IH, rule x, rule y)
next
  case (MNIn G T a n K P Q)
  note pair = ri_proc_subst_pair[OF MNIn.prems(1)]
  note fin = ri_subst_pair_finite[OF pair]
  obtain m where m: "m \<notin> dom H" using ri_subst_fresh_decl[OF fin(3)] by (elim exE)
  obtain X where sa: "A = RIPNIn (g a) m K X" and x: "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P X"
    by (rule ri_subst_nin_at[where G=G and T=T and H=H and U=U and g=g and s=s and R=A and P=P and a=a and n=n and m=m and K=K, OF MNIn.prems(1) MNIn.hyps(4) m])
  obtain Y where sb: "B = RIPNIn (g a) m K Y" and y: "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s Q Y"
    by (rule ri_subst_nin_at[where G=G and T=T and H=H and U=U and g=g and s=s and R=B and P=Q and a=a and n=n and m=m and K=K, OF MNIn.prems(2) MNIn.hyps(4) m])
  have decl: "H (g a) = Some RINameKind" by (rule ri_typed_map_kind, rule ri_subst_pair_name, rule pair, rule MNIn.hyps(3))
  show ?case unfolding sa sb by (rule ri_marked.MNIn, rule fin(3), rule fin(4), rule decl, rule m, rule MNIn.IH, rule x, rule y)
next
  case (MVIn G T e D f x P Q)
  note pair = ri_proc_subst_pair[OF MVIn.prems(1)]
  note fin = ri_subst_pair_finite[OF pair]
  obtain y :: ri_vvar where y: "y \<notin> dom U" using ri_subst_fresh_decl[OF fin(4)] by (elim exE)
  obtain X where sa: "A = RIPVIn (ri_rename g e) y X"
    and rx: "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P X"
    by (rule ri_subst_vin_at[where G=G and T=T and H=H and U=U and g=g and s=s and R=A and e=e and D=D and x=x and y=y and P=P,
          OF MVIn.prems(1) MVIn.hyps(3,5) y])
  obtain Y where sb: "B = RIPVIn (ri_rename g f) y Y"
    and ry: "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) Q Y"
    by (rule ri_subst_vin_at[where G=G and T=T and H=H and U=U and g=g and s=s and R=B and e=f and D=D and x=x and y=y and P=Q,
          OF MVIn.prems(2) MVIn.hyps(4,5) y])
  have de: "ri_input_dim H (ri_rename g e) D"
    by (rule ri_input_dim_rename, rule MVIn.hyps(3), rule ri_subst_pair_name, rule pair)
  have df: "ri_input_dim H (ri_rename g f) D"
    by (rule ri_input_dim_rename, rule MVIn.hyps(4), rule ri_subst_pair_name, rule pair)
  have iso: "ri_input_iso k (ri_rename g e) k (ri_rename g f)"
    by (rule ri_input_iso_mobility, rule MVIn.hyps(6))
  have rel: "ri_marked k H (U(y := Some D)) X Y"
    by (rule MVIn.IH, rule rx, rule ry)
  show ?case unfolding sa sb
    by (rule ri_marked.MVIn, rule fin(3), rule fin(4), rule de, rule df, rule y, rule iso, rule rel)
next
  case (MNG G T c P Q)
  obtain X where sa: "A = RIPNGuard (ri_ncond_rename g c) X" and x: "ri_proc_subst G T H U g s P X"
    using MNG.prems(1) by (elim ri_subst_ng_inv)
  obtain Y where sb: "B = RIPNGuard (ri_ncond_rename g c) Y" and y: "ri_proc_subst G T H U g s Q Y"
    using MNG.prems(2) by (elim ri_subst_ng_inv)
  note pair = ri_proc_subst_pair[OF MNG.prems(1)]
  note fin = ri_subst_pair_finite[OF pair]
  have cond: "ri_ncond_wf H (ri_ncond_rename g c)"
    by (rule ri_ncond_wf_rename, rule MNG.hyps(3), rule ri_subst_pair_name, rule pair)
  show ?case unfolding sa sb by (rule ri_marked.MNG, rule fin(3), rule fin(4), rule cond, rule MNG.IH, rule x, rule y)
next
  case (MVG G T c P Q)
  obtain X where sa: "A = RIPVGuard (ri_vcond_subst s c) X" and x: "ri_proc_subst G T H U g s P X"
    using MVG.prems(1) by (elim ri_subst_vg_inv)
  obtain Y where sb: "B = RIPVGuard (ri_vcond_subst s c) Y" and y: "ri_proc_subst G T H U g s Q Y"
    using MVG.prems(2) by (elim ri_subst_vg_inv)
  note pair = ri_proc_subst_pair[OF MVG.prems(1)]
  note fin = ri_subst_pair_finite[OF pair]
  have cond: "ri_vcond_wf U (ri_vcond_subst s c)"
    by (rule ri_vcond_wf_subst, rule MVG.hyps(3), rule ri_subst_pair_value, rule pair)
  show ?case unfolding sa sb by (rule ri_marked.MVG, rule fin(3), rule fin(4), rule cond, rule MVG.IH, rule x, rule y)
qed

lemma ri_marked_psubst:
  assumes m: "ri_marked k G T P Q" and pair: "ri_subst_pair G T H U g s"
  shows "ri_marked k H U (ri_psubst G T H U g s P) (ri_psubst G T H U g s Q)"
proof -
  have l: "ri_proc_subst G T H U g s P (ri_psubst G T H U g s P)"
    by (rule ri_psubst_graph, rule ri_marked_source, rule m, rule pair)
  have r: "ri_proc_subst G T H U g s Q (ri_psubst G T H U g s Q)"
    by (rule ri_psubst_graph, rule ri_marked_target, rule m, rule pair)
  show ?thesis by (rule ri_marked_subst[where G=G and T=T and H=H and U=U and g=g and s=s and P=P and Q=Q], rule m, rule l, rule r)
qed

lemma ri_marked_weaken:
  assumes m: "ri_marked k G T P Q" and fh: "finite (dom H)" and fu: "finite (dom U)"
    and ng: "ri_ctx_extends G H" and vt: "ri_ctx_extends T U"
  shows "ri_marked k H U P Q"
proof -
  have l: "ri_proc_subst G T H U id RI_X P P"
    by (rule ri_proc_subst_extension_id, rule ri_marked_source, rule m, rule fh, rule fu, rule ng, rule vt)
  have r: "ri_proc_subst G T H U id RI_X Q Q"
    by (rule ri_proc_subst_extension_id, rule ri_marked_target, rule m, rule fh, rule fu, rule ng, rule vt)
  show ?thesis by (rule ri_marked_subst[where G=G and T=T and H=H and U=U and g=id and s=RI_X and P=P and Q=Q], rule m, rule l, rule r)
qed

lemma ri_marked_name_receive:
  assumes m: "ri_marked k (G(n := Some K)) T P Q"
    and l: "ri_proc_subst (G(n := Some K)) T G T (id(n := a)) RI_X P A"
    and r: "ri_proc_subst (G(n := Some K)) T G T (id(n := a)) RI_X Q B"
  shows "ri_marked k G T A B"
  by (rule ri_marked_subst[where G="G(n := Some K)" and T=T and H=G and U=T and g="id(n := a)" and s=RI_X and P=P and Q=Q], rule m, rule l, rule r)

lemma ri_marked_value_receive:
  assumes m: "ri_marked k G (T(x := Some D)) P Q"
    and l: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
    and r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) Q B"
  shows "ri_marked k G T A B"
  by (rule ri_marked_subst[where G=G and T="T(x := Some D)" and H=G and U=T and g=id and s="RI_X(x := v)" and P=P and Q=Q], rule m, rule l, rule r)


lemma ri_marked_perm:
  assumes m: "ri_marked k G T P Q"
  shows "ri_marked k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
proof -
  let ?g = "\<lambda>a::ri_name. p \<bullet> a"
  let ?s = "\<lambda>x::ri_vvar. (RI_X (p \<bullet> x) :: ri_value_expression)"
  have wf: "ri_proc_wf G T P" by (rule ri_marked_source, rule m)
  have wf': "ri_proc_wf G T Q" by (rule ri_marked_target, rule m)
  note fin = ri_proc_wf_finite[OF wf]
  have pair: "ri_subst_pair G T (p \<bullet> G) (p \<bullet> T) ?g ?s"
    unfolding ri_subst_pair_def
    by (rule conjI, rule ri_typed_map_perm, rule fin[THEN conjunct1], rule ri_typed_vsubst_perm, rule fin[THEN conjunct2])
  have ag: "ri_maps_agree G T ?g ?s ?g ?s" unfolding ri_maps_agree_def by simp
  have ex: "\<exists>A. ri_proc_subst G T (p \<bullet> G) (p \<bullet> T) ?g ?s P A"
    by (rule ri_proc_subst_total, rule wf, rule pair)
  have ex': "\<exists>B. ri_proc_subst G T (p \<bullet> G) (p \<bullet> T) ?g ?s Q B"
    by (rule ri_proc_subst_total, rule wf', rule pair)
  from ex obtain A where l: "ri_proc_subst G T (p \<bullet> G) (p \<bullet> T) ?g ?s P A" by (elim exE)
  from ex' obtain B where r: "ri_proc_subst G T (p \<bullet> G) (p \<bullet> T) ?g ?s Q B" by (elim exE)
  have ea: "A = p \<bullet> P" by (rule ri_proc_subst_perm_result[where p=p and G=G and T=T and H="p \<bullet> G" and U="p \<bullet> T" and g="?g" and s="?s" and P=P and Q=A], rule l, rule ag)
  have eb: "B = p \<bullet> Q" by (rule ri_proc_subst_perm_result[where p=p and G=G and T=T and H="p \<bullet> G" and U="p \<bullet> T" and g="?g" and s="?s" and P=Q and Q=B], rule r, rule ag)
  have rel: "ri_marked k (p \<bullet> G) (p \<bullet> T) A B"
    by (rule ri_marked_subst[where G=G and T=T and H="p \<bullet> G" and U="p \<bullet> T" and g="?g" and s="?s" and P=P and Q=Q], rule m, rule l, rule r)
  show ?thesis by (fact rel[unfolded ea eb])
qed

end
