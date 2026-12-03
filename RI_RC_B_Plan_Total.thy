theory RI_RC_B_Plan_Total
  imports RI_Pack_Restoring_Plan RI_Pack_Fresh_Public_Inputs
begin

text \<open>Abstract a declared coordinate into a fresh input binder.  The
  inverse is the original (possibly noninjective) receive graph; no inverse
  of an arbitrary name substitution is postulated.\<close>
lemma ri_rc_b_abstract_name:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T A" and decl: "G a = Some K"
    and bf: "b \<notin> dom G"
  obtains B where
    "ri_proc_subst (G(b := Some K)) T G T (id(b := a)) RI_X B A"
    "ri_proc_names B - {b} \<subseteq> ri_proc_names A - {a}"
proof -
  let ?J = "G(b := Some K)"
  let ?p = "(atom a \<rightleftharpoons> atom b)"
  note fin = ri_proc_wf_finite[OF wf]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact fg)
  have af: "a \<in> dom G" by (rule domI, fact decl)
  have ab: "a \<noteq> b" using af bf by blast
  have typed: "ri_typed_map G ?J (id(a := b))"
    unfolding ri_typed_map_def
  proof (intro conjI)
    show "finite (dom G)" by (fact fg)
    show "finite (dom ?J)" by (fact fj)
    show "\<forall>x L. G x = Some L \<longrightarrow> ?J ((id(a := b)) x) = Some L"
      using decl bf ab by auto
  qed
  have pair: "ri_subst_pair G T ?J T (id(a := b)) RI_X"
    unfolding ri_subst_pair_def by (rule conjI, fact typed, rule ri_typed_vsubst_id, fact ft)
  from ri_proc_subst_total_typed[OF wf pair] obtain B where
    graph: "ri_proc_subst G T ?J T (id(a := b)) RI_X A B"
    and bw: "ri_proc_wf ?J T B" by (elim exE conjE)
  have pa: "?p \<bullet> a = b" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have pb: "?p \<bullet> b = a" by (rule swap_at_base_simps(2), rule sort_of_atom_eq)
  have agree: "ri_maps_agree G T (id(a := b)) RI_X (\<lambda>x. ?p \<bullet> x) (\<lambda>x. RI_X (?p \<bullet> x))"
  unfolding ri_maps_agree_def
  proof (rule conjI)
    show "\<forall>x\<in>dom G. (id(a := b)) x = ?p \<bullet> x"
    proof (rule ballI)
      fix x assume mem: "x \<in> dom G"
      show "(id(a := b)) x = ?p \<bullet> x"
      proof (cases "x = a")
        case True show ?thesis unfolding True fun_upd_same pa by (rule refl)
      next
        case False
        have ne: "atom a \<noteq> atom x" "atom b \<noteq> atom x" using False mem bf by auto+
        have fixed: "?p \<bullet> x = x" by (rule ri_swap_fix_atom, fact ne(1), fact ne(2))
        show ?thesis using False by (simp only: fun_upd_apply if_False id_apply fixed)
      qed
    qed
  next
    show "\<forall>x\<in>dom T. RI_X x = RI_X (?p \<bullet> x)"
    proof (rule ballI)
      fix x :: ri_vvar assume "x \<in> dom T"
      have px: "?p \<bullet> x = x" by (rule ri_name_only_var, rule ri_name_only_swap)
      show "RI_X x = RI_X (?p \<bullet> x)" unfolding px by (rule refl)
    qed
  qed
  have eq: "B = ?p \<bullet> A" by (rule ri_proc_subst_perm_result, fact graph, fact agree)
  from ri_proc_name_receive[where G=G and T=T and a=b and b=a and K=K and P=B, OF bw fg bf decl] obtain C where
    recv_graph: "ri_proc_subst ?J T G T (id(b := a)) RI_X B C" by (elim exE conjE)
  have comp: "ri_proc_subst G T G T ((id(b := a)) \<circ> (id(a := b))) (ri_vmap_comp RI_X RI_X) A C"
    by (rule ri_proc_subst_comp[OF graph recv_graph])
  have ag: "ri_maps_agree G T ((id(b := a)) \<circ> (id(a := b))) (ri_vmap_comp RI_X RI_X) id RI_X"
    unfolding ri_maps_agree_def
  proof (rule conjI)
    show "\<forall>x\<in>dom G. ((id(b := a)) \<circ> (id(a := b))) x = id x"
    proof (rule ballI)
      fix x assume mem: "x \<in> dom G"
      have xb: "x \<noteq> b" using mem bf by blast
      show "((id(b := a)) \<circ> (id(a := b))) x = id x"
        using xb ab by (cases "x = a") (simp_all add: comp_def fun_upd_apply)
    qed
  next
    show "\<forall>x\<in>dom T. ri_vmap_comp RI_X RI_X x = RI_X x"
      by (simp add: ri_vmap_comp_left_id)
  qed
  have ident: "ri_proc_subst G T G T id RI_X A C" by (rule ri_proc_subst_agree, fact comp, fact ag)
  have ca: "C = A" by (rule ri_proc_subst_id_result, fact ident)
  have back_at: "ri_proc_subst ?J T G T (id(b := a)) RI_X B A" by (fact recv_graph[unfolded ca])
  have names: "ri_proc_names B - {b} \<subseteq> ri_proc_names A - {a}"
  proof (rule subsetI)
    fix x assume mem: "x \<in> ri_proc_names B - {b}"
    have xb: "x \<noteq> b" using mem by simp
    have nx0: "x \<in> ri_proc_names B" using mem by (rule DiffD1)
    have nx: "x \<in> ri_proc_names (?p \<bullet> A)" by (fact nx0[unfolded eq])
    have bfree: "b \<notin> ri_proc_names A" using ri_proc_wf_names[OF wf] bf by blast
    have moved_b: "?p \<bullet> b \<notin> ri_proc_names (?p \<bullet> A)"
      by (rule ri_sc_name_fresh_perm[OF bfree])
    have ax: "a \<notin> ri_proc_names (?p \<bullet> A)"
      by (fact moved_b[unfolded pb])
    have xa: "x \<noteq> a" using nx ax by blast
    have ne: "atom a \<noteq> atom x" "atom b \<noteq> atom x" using xa xb by auto+
    have fixed: "?p \<bullet> x = x" by (rule ri_swap_fix_atom, fact ne(1), fact ne(2))
    have old: "x \<in> ri_proc_names A"
    proof (rule ccontr)
      assume absent: "x \<notin> ri_proc_names A"
      have moved_x: "?p \<bullet> x \<notin> ri_proc_names (?p \<bullet> A)"
        by (rule ri_sc_name_fresh_perm[OF absent])
      have new: "x \<notin> ri_proc_names (?p \<bullet> A)"
        by (fact moved_x[unfolded fixed])
      from nx new show False by contradiction
    qed
    show "x \<in> ri_proc_names A - {a}" using old xa by simp
  qed
  show thesis by (rule that, fact back_at, fact names)
qed

lemma ri_rc_b_prepend_reader:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T A" and gm: "G (c h) = Some K"
    and tm: "G (t h) = Some RINameKind"
  obtains Z where "ri_pack_acquire_plan G T c t [h] Z A"
    "ri_proc_wf G T Z"
    "ri_proc_names Z \<subseteq> (ri_proc_names A - {c h}) \<union> {t h}"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  from ri_subst_fresh_decl[OF fg] obtain b where bf: "b \<notin> dom G" by (elim exE)
  from ri_rc_b_abstract_name[OF wf gm bf] obtain B where
    graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X B A"
    and names: "ri_proc_names B - {b} \<subseteq> ri_proc_names A - {c h}" .
  let ?Z = "RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) B)"
  let ?J = "G(b := Some K)"
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact fg)
  have tb: "t h \<noteq> b" using tm bf by auto
  have tj: "?J (t h) = Some RINameKind" using tm tb by simp
  have bj: "?J b = Some K" by simp
  have out: "ri_proc_wf ?J T (RIPNOut (t h) b)" by (rule ri_proc_wf.WFNOut, fact fj, fact ft, fact tj, fact bj)
  have bw: "ri_proc_wf ?J T B" by (rule ri_proc_subst_source, fact graph)
  have zw: "ri_proc_wf G T ?Z" by (rule ri_proc_wf.WFNIn, fact fg, fact ft, fact tm, fact bf, rule ri_colour_par_wf, fact out, fact bw)
  have plan: "ri_pack_acquire_plan G T c t [h] ?Z A"
    by (rule ri_pack_acquire_plan.Take, fact gm, fact bf, fact graph, rule ri_pack_acquire_plan.Done, fact wf)
  have zn: "ri_proc_names ?Z \<subseteq> (ri_proc_names A - {c h}) \<union> {t h}"
    unfolding ri_names_nin ri_names_par ri_names_nout using names by blast
  show thesis by (rule that, fact plan, fact zw, fact zn)
qed

text \<open>Build the observer backwards from the exact requested continuation.
  Every acquisition has a concrete typed receive graph. Its free chart
  coordinates are eliminated, not made public.\<close>
theorem ri_rc_b_acquisition_plan_total:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T A"
    and rows: "\<forall>h\<in>set rs. G (t h) = Some RINameKind \<and> G (c h) \<noteq> None"
    and dis: "c ` set rs \<inter> t ` set rs = {}"
  shows "\<exists>Z. ri_pack_acquire_plan G T c t rs Z A \<and> ri_proc_wf G T Z \<and>
    ri_proc_names Z \<subseteq> (ri_proc_names A - c ` set rs) \<union> t ` set rs"
  using rows dis
proof (induction rs)
  case Nil
  show ?case using wf by (auto intro: ri_pack_acquire_plan.Done)
next
  case (Cons h rs)
  have tail_rows: "\<forall>j\<in>set rs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None" using Cons.prems(1) by simp
  have tail_dis: "c ` set rs \<inter> t ` set rs = {}" using Cons.prems(2) by auto
  from Cons.IH[OF tail_rows tail_dis] obtain B where tail: "ri_pack_acquire_plan G T c t rs B A"
    and bw: "ri_proc_wf G T B" and bn: "ri_proc_names B \<subseteq> (ri_proc_names A - c ` set rs) \<union> t ` set rs" by (elim exE conjE)
  have tm: "G (t h) = Some RINameKind" using Cons.prems(1) by simp
  obtain K where gm: "G (c h) = Some K" using Cons.prems(1) by (cases "G (c h)") auto
  from ri_rc_b_prepend_reader[where G=G and T=T and A=B and c=c and t=t and h=h and K=K, OF bw gm tm] obtain Z where one: "ri_pack_acquire_plan G T c t [h] Z B"
    and zw: "ri_proc_wf G T Z" and zn: "ri_proc_names Z \<subseteq> (ri_proc_names B - {c h}) \<union> {t h}" .
  from ri_pack_plan_cons[where G=G and T=T and c=c and t=t and r=h and rs="[]" and Z=Z and A=B, OF one] obtain L b Body C where row: "G (c h) = Some L" and bf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some L)) T G T (id(b := c h)) RI_X Body C"
    and empty_plan: "ri_pack_acquire_plan G T c t [] C B"
    and ze: "Z = RIPNIn (t h) b L (RIPPar (RIPNOut (t h) b) Body)" .
  have cb: "C = B" by (rule ri_pack_plan_empty, fact empty_plan)
  have full: "ri_pack_acquire_plan G T c t (h # rs) Z A" unfolding ze
    by (rule ri_pack_acquire_plan.Take, fact row, fact bf, fact graph[unfolded cb], fact tail)
  have bound: "ri_proc_names Z \<subseteq> (ri_proc_names A - c ` set (h # rs)) \<union> t ` set (h # rs)"
    using bn zn by auto
  show ?case by (rule exI[where x=Z], rule conjI, fact full, rule conjI, fact zw, fact bound)
qed

text \<open>Concrete public typability before acquisition.  In particular the
  observer can be inserted into an EWBC context before the private chart
  coordinates have been received.\<close>
theorem ri_rc_b_public_plan_total:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and aw: "ri_proc_wf (ri_pack_open_env (ri_pack_env G H t) H c hs) T A"
  shows "\<exists>Z. ri_pack_acquire_plan (ri_pack_open_env (ri_pack_env G H t) H c hs) T c t hs Z A \<and>
     ri_proc_wf (ri_pack_env G H t) T Z \<and>
     ri_proc_names Z \<inter> c ` set hs = {}"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  note lay = ri_pack_open_layout[OF cp tok dist sets]
  have tr: "t ` set hs \<subseteq> dom ?J" unfolding ri_pack_env_dom sets by blast
  have dis: "c ` set hs \<inter> t ` set hs = {}" using lay(4) tr by blast
  from ri_rc_b_acquisition_plan_total[OF aw lay(8) dis] obtain Z where
    plan: "ri_pack_acquire_plan ?L T c t hs Z A" and zw: "ri_proc_wf ?L T Z"
    and bound: "ri_proc_names Z \<subseteq> (ri_proc_names A - c ` set hs) \<union> t ` set hs" by (elim exE conjE)
  have zn: "ri_proc_names Z \<inter> c ` set hs = {}" using bound dis by blast
  have ext: "ri_ctx_extends ?J ?L" unfolding ri_ctx_extends_def
  proof (intro allI impI)
    fix a K assume row: "?J a = Some K"
    have mem: "a \<in> dom ?J" by (rule domI, fact row)
    have outside: "a \<notin> c ` set hs" using mem lay(4) by blast
    show "?L a = Some K" by (rule trans, rule ri_pack_open_outside, fact outside, fact row)
  qed
  have sub: "ri_proc_names Z \<subseteq> dom ?J"
  proof (rule subsetI)
    fix a assume mem: "a \<in> ri_proc_names Z"
    have outside: "a \<notin> c ` set hs" using mem zn by blast
    have at: "a \<in> dom ?L" by (rule subsetD[OF ri_proc_wf_names[OF zw] mem])
    have eq: "?L a = ?J a" by (rule ri_pack_open_outside, fact outside)
    from at obtain L where lookup: "?L a = Some L" unfolding dom_def by blast
    have lookup_public: "?J a = Some L" by (fact lookup[unfolded eq])
    show "a \<in> dom ?J" by (rule domI, fact lookup_public)
  qed
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have pub: "ri_proc_wf ?J T Z" by (rule ri_proc_wf_strengthen, fact zw, fact ext, fact tex, fact sub, rule ri_proc_wf_vars, fact zw)
  show ?thesis by (rule exI[where x=Z], rule conjI, fact plan, rule conjI, fact pub, fact zn)
qed

end
