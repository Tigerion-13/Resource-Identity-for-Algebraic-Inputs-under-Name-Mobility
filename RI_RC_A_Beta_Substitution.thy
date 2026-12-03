theory RI_RC_A_Beta_Substitution
  imports RI_RC_A_Beta_Candidate
begin

text \<open>The beta square is a square of actual typed substitutions, not
of reductions. Both new binders are chosen outside the target domain.\<close>

lemma ri_rc_a_map_avoids:
  assumes p: "ri_subst_pair G T F W g s" and a: "a \<in> dom G" and z: "z \<notin> dom F"
  shows "g a \<noteq> z"
proof -
  from a obtain K where at: "G a = Some K" by (auto simp: dom_def)
  have "F (g a) = Some K" by (rule ri_typed_map_kind[OF ri_subst_pair_name[OF p] at])
  with z show ?thesis by (auto simp: dom_def)
qed

lemma ri_rc_a_name_square:
  fixes G :: "'d::fs ri_nctx"
  assumes p: "ri_subst_pair G T F W g s"
    and nf: "n \<notin> dom G" and mf: "m \<notin> dom F" and b: "G b = Some K"
    and r: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
    and q: "ri_proc_subst G T F W g s A B"
    and h: "ri_proc_subst (G(n := Some K)) T (F(m := Some K)) W (g(n := m)) s P Q"
  shows "ri_proc_subst (F(m := Some K)) W F W (id(m := g b)) RI_X Q B"
proof -
  have gb: "F (g b) = Some K" by (rule ri_typed_map_kind[OF ri_subst_pair_name[OF p] b])
  from ri_proc_name_receive[OF ri_proc_subst_target[OF h] ri_subst_pair_finite(3)[OF p] mf gb]
  obtain C where c: "ri_proc_subst (F(m := Some K)) W F W (id(m := g b)) RI_X Q C" by (elim exE conjE)
  note lhs = ri_proc_subst_comp[OF r q]
  note rhs = ri_proc_subst_comp[OF h c]
  have ag: "ri_maps_agree (G(n := Some K)) T
    (g \<circ> id(n := b)) (ri_vmap_comp s RI_X)
    (id(m := g b) \<circ> g(n := m)) (ri_vmap_comp RI_X s)"
  proof (unfold ri_maps_agree_def, intro conjI ballI)
    fix a assume a: "a \<in> dom (G(n := Some K))"
    show "(g \<circ> id(n := b)) a = (id(m := g b) \<circ> g(n := m)) a"
    proof (cases "a = n")
      case True then show ?thesis by simp
    next
      case False
      have aa: "a \<in> dom G" using a False unfolding ri_scope_dom_update by simp
      have avoid: "g a \<noteq> m" by (rule ri_rc_a_map_avoids[OF p aa mf])
      show ?thesis using False avoid by simp
    qed
  next
    fix x assume "x \<in> dom T"
    show "ri_vmap_comp s RI_X x = ri_vmap_comp RI_X s x"
      by (simp only: ri_vmap_comp_left_id ri_vmap_comp_right_id)
  qed
  have eq: "B = C" by (rule ri_proc_subst_unique_agree[OF lhs rhs ag])
  show ?thesis by (fact c[unfolded eq[symmetric]])
qed

lemma ri_rc_a_value_square:
  fixes G :: "'d::fs ri_nctx"
  assumes p: "ri_subst_pair G T F W g s"
    and xf: "x \<notin> dom T" and yf: "y \<notin> dom W" and v: "ri_value_adm T v D"
    and r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
    and q: "ri_proc_subst G T F W g s A B"
    and h: "ri_proc_subst G (T(x := Some D)) F (W(y := Some D)) g (s(x := RI_X y)) P Q"
  shows "ri_proc_subst F (W(y := Some D)) F W id (RI_X(y := ri_subst_expr s id v)) Q B"
proof -
  let ?v = "ri_subst_expr s id v"
  let ?t = "RI_X(y := ?v)"
  have adm: "ri_value_adm W ?v D" by (rule ri_value_adm_subst[OF v ri_subst_pair_value[OF p]])
  from ri_proc_value_receive[OF ri_proc_subst_target[OF h] ri_subst_pair_finite(4)[OF p] yf adm]
  obtain C where c: "ri_proc_subst F (W(y := Some D)) F W id ?t Q C" by (elim exE conjE)
  note lhs = ri_proc_subst_comp[OF r q]
  note rhs = ri_proc_subst_comp[OF h c]
  have ag: "ri_maps_agree G (T(x := Some D)) (g \<circ> id) (ri_vmap_comp s (RI_X(x := v)))
    (id \<circ> g) (ri_vmap_comp ?t (s(x := RI_X y)))"
  proof (unfold ri_maps_agree_def, intro conjI ballI)
    fix a assume "a \<in> dom G"
    show "(g \<circ> id) a = (id \<circ> g) a" by simp
  next
    fix z assume z: "z \<in> dom (T(x := Some D))"
    show "ri_vmap_comp s (RI_X(x := v)) z = ri_vmap_comp ?t (s(x := RI_X y)) z"
    proof (cases "z = x")
      case True then show ?thesis by (simp add: ri_vmap_comp_def)
    next
      case False
      have zt: "z \<in> dom T" using z False unfolding ri_scope_dom_update by simp
      from zt obtain E where at: "T z = Some E" by (auto simp: dom_def)
      have sz: "ri_value_adm W (s z) E" by (rule ri_typed_vsubst_at[OF ri_subst_pair_value[OF p] at])
      have sub: "ri_expr_vars (s z) \<subseteq> dom W" by (rule ri_value_vars_declared[OF sz])
      have eq: "ri_subst_expr ?t id (s z) = ri_subst_expr RI_X id (s z)"
      proof (rule ri_subst_expr_agree)
        fix j assume j: "j \<in> ri_expr_vars (s z)"
        have "j \<noteq> y" using subsetD[OF sub j] yf by auto
        then show "?t j = RI_X j" by simp
      qed
      show ?thesis using False by (simp add: ri_vmap_comp_def eq)
    qed
  qed
  have eq: "B = C" by (rule ri_proc_subst_unique_agree[OF lhs rhs ag])
  show ?thesis by (fact c[unfolded eq[symmetric]])
qed

lemma ri_rc_a_name_witness_subst:
  fixes G :: "'d::fs ri_nctx"
  assumes wit: "ri_rc_a_name_witness G T U A"
    and su: "ri_proc_subst G T F W g s U V"
    and sa: "ri_proc_subst G T F W g s A B"
  shows "ri_rc_a_name_witness F W V B"
proof -
  from wit obtain d b n K P where u: "U = ri_rc_a_nbeta d b n K P"
    and nf: "n \<notin> dom G" and df: "d \<notin> dom G" and dn: "d \<noteq> n" and b: "G b = Some K"
    and r: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
    unfolding ri_rc_a_name_witness_def by (elim exE conjE)
  note p = ri_proc_subst_pair[OF sa]
  from ri_subst_two_fresh_names[OF ri_subst_pair_finite(3)[OF p]]
  obtain e m where ef: "e \<notin> dom F" and mf: "m \<notin> dom F" and em: "e \<noteq> m" .
  let ?G = "G(d := Some RINameKind)"
  let ?F = "F(e := Some RINameKind)"
  let ?g = "g(d := e)"
  have gb: "F (g b) = Some K" by (rule ri_typed_map_kind[OF ri_subst_pair_name[OF p] b])
  have lift: "ri_subst_pair (G(n := Some K)) T (F(m := Some K)) W (g(n := m)) s"
    by (rule ri_subst_pair_name_lift[OF p nf mf])
  from ri_proc_subst_total[OF ri_proc_subst_source[OF r] lift]
  obtain Q where h: "ri_proc_subst (G(n := Some K)) T (F(m := Some K)) W (g(n := m)) s P Q" by (elim exE)
  have receive: "ri_proc_subst (F(m := Some K)) W F W (id(m := g b)) RI_X Q B"
    by (rule ri_rc_a_name_square[OF p nf mf b r sa h])
  have pn: "ri_subst_pair ?G T ?F W ?g s" by (rule ri_subst_pair_name_lift[OF p df ef])
  have ng: "n \<notin> dom ?G" using nf dn by simp
  have mf': "m \<notin> dom ?F" using mf em by auto
  have pl: "ri_subst_pair (?G(n := Some K)) T (?F(m := Some K)) W (?g(n := m)) s"
    by (rule ri_subst_pair_name_lift[OF pn ng mf'])
  have sg: "ri_ctx_extends (G(n := Some K)) (?G(n := Some K))"
    by (rule ri_ctx_extends_update_same, rule ri_ctx_fresh_extend, fact df)
  have sf: "ri_ctx_extends (F(m := Some K)) (?F(m := Some K))"
    by (rule ri_ctx_extends_update_same, rule ri_ctx_fresh_extend, fact ef)
  have ag: "ri_maps_agree (G(n := Some K)) T (g(n := m)) s (?g(n := m)) s"
    using df dn unfolding ri_maps_agree_def ri_scope_dom_update by auto
  have body: "ri_proc_subst (?G(n := Some K)) T (?F(m := Some K)) W (?g(n := m)) s P Q"
    by (rule ri_proc_subst_context_extension, fact h, fact pl, fact sg,
        simp add: ri_ctx_extends_def, fact sf, simp add: ri_ctx_extends_def, fact ag)
  have bd: "b \<noteq> d" using b df by (auto simp: dom_def)
  have out: "ri_proc_subst ?G T ?F W ?g s (RIPNOut d b) (RIPNOut e (g b))"
  proof -
    have rr: "ri_proc_subst ?G T ?F W ?g s (RIPNOut d b) (RIPNOut (?g d) (?g b))"
      by (rule ri_proc_subst.PSNOut, fact pn, simp, simp add: bd b)
    show ?thesis using rr by (simp only: fun_upd_same fun_upd_apply bd if_False)
  qed
  have inp: "ri_proc_subst ?G T ?F W ?g s (RIPNIn d n K P) (RIPNIn e m K Q)"
  proof -
    have rr: "ri_proc_subst ?G T ?F W ?g s (RIPNIn d n K P) (RIPNIn (?g d) m K Q)"
      by (rule ri_proc_subst.PSNIn, fact pn, simp, fact ng, fact mf', fact body)
    show ?thesis using rr by (simp only: fun_upd_same)
  qed
  have gadget: "ri_proc_subst G T F W g s U (ri_rc_a_nbeta e (g b) m K Q)"
    unfolding u ri_rc_a_nbeta_def
    by (rule ri_proc_subst.PSNew, fact p, fact df, fact ef, rule ri_proc_subst.PSPar, fact pn, fact out, fact inp)
  have eq: "V = ri_rc_a_nbeta e (g b) m K Q" by (rule ri_proc_subst_unique[OF su gadget])
  show ?thesis unfolding ri_rc_a_name_witness_def eq
    using mf ef em gb receive by blast
qed

lemma ri_rc_a_value_witness_subst:
  fixes G :: "'d::fs ri_nctx"
  assumes wit: "ri_rc_a_value_witness G T U A"
    and su: "ri_proc_subst G T F W g s U V"
    and sa: "ri_proc_subst G T F W g s A B"
  shows "ri_rc_a_value_witness F W V B"
proof -
  from wit obtain d D v x P where u: "U = ri_rc_a_vbeta d D v x P"
    and xf: "x \<notin> dom T" and df: "d \<notin> dom G" and adm: "ri_value_adm T v D"
    and r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
    unfolding ri_rc_a_value_witness_def by (elim exE conjE)
  note p = ri_proc_subst_pair[OF sa]
  from ri_subst_fresh_decl[OF ri_subst_pair_finite(3)[OF p]] obtain e where ef: "e \<notin> dom F" by (elim exE)
  from ri_subst_fresh_decl[OF ri_subst_pair_finite(4)[OF p]] obtain y where yf: "y \<notin> dom W" by (elim exE)
  let ?G = "G(d := Some (RIValueKind D))"
  let ?F = "F(e := Some (RIValueKind D))"
  let ?g = "g(d := e)"
  let ?v = "ri_subst_expr s id v"
  have av: "ri_value_adm W ?v D" by (rule ri_value_adm_subst[OF adm ri_subst_pair_value[OF p]])
  have lift: "ri_subst_pair G (T(x := Some D)) F (W(y := Some D)) g (s(x := RI_X y))"
    by (rule ri_subst_pair_value_lift[OF p xf yf])
  from ri_proc_subst_total[OF ri_proc_subst_source[OF r] lift]
  obtain Q where h: "ri_proc_subst G (T(x := Some D)) F (W(y := Some D)) g (s(x := RI_X y)) P Q" by (elim exE)
  have receive: "ri_proc_subst F (W(y := Some D)) F W id (RI_X(y := ?v)) Q B"
    by (rule ri_rc_a_value_square[OF p xf yf adm r sa h])
  have pn: "ri_subst_pair ?G T ?F W ?g s" by (rule ri_subst_pair_name_lift[OF p df ef])
  have pl: "ri_subst_pair ?G (T(x := Some D)) ?F (W(y := Some D)) ?g (s(x := RI_X y))"
    by (rule ri_subst_pair_value_lift[OF pn xf yf])
  have ag: "ri_maps_agree G (T(x := Some D)) g (s(x := RI_X y)) ?g (s(x := RI_X y))"
    using df unfolding ri_maps_agree_def by auto
  have body: "ri_proc_subst ?G (T(x := Some D)) ?F (W(y := Some D)) ?g (s(x := RI_X y)) P Q"
    by (rule ri_proc_subst_context_extension[OF h pl], rule ri_ctx_fresh_extend, fact df,
        simp add: ri_ctx_extends_def, rule ri_ctx_fresh_extend, fact ef, simp add: ri_ctx_extends_def, fact ag)
  have out: "ri_proc_subst ?G T ?F W ?g s (RIPVOut d v) (RIPVOut e ?v)"
  proof -
    have rr: "ri_proc_subst ?G T ?F W ?g s (RIPVOut d v) (RIPVOut (?g d) ?v)"
      by (rule ri_proc_subst.PSVOut, fact pn, simp, fact adm)
    show ?thesis using rr by (simp only: fun_upd_same)
  qed
  have inp: "ri_proc_subst ?G T ?F W ?g s (RIPVIn (RILeaf d) x P) (RIPVIn (RILeaf e) y Q)"
  proof -
    have rr: "ri_proc_subst ?G T ?F W ?g s (RIPVIn (RILeaf d) x P) (RIPVIn (ri_rename ?g (RILeaf d)) y Q)"
      by (rule ri_proc_subst.PSVIn, fact pn, rule ri_input_dim.Leaf, simp, fact xf, fact yf, fact body)
    show ?thesis using rr by (simp only: ri_rename_Leaf fun_upd_same)
  qed
  have gadget: "ri_proc_subst G T F W g s U (ri_rc_a_vbeta e D ?v y Q)"
    unfolding u ri_rc_a_vbeta_def
    by (rule ri_proc_subst.PSNew, fact p, fact df, fact ef, rule ri_proc_subst.PSPar, fact pn, fact out, fact inp)
  have eq: "V = ri_rc_a_vbeta e D ?v y Q" by (rule ri_proc_subst_unique[OF su gadget])
  show ?thesis unfolding ri_rc_a_value_witness_def eq using yf ef av receive by blast
qed

lemma ri_rc_a_witness_subst:
  fixes G :: "'d::fs ri_nctx"
  assumes w: "ri_rc_a_name_witness G T U A \<or> ri_rc_a_value_witness G T U A"
    and u: "ri_proc_subst G T F W g s U V" and a: "ri_proc_subst G T F W g s A B"
  shows "ri_rc_a_name_witness F W V B \<or> ri_rc_a_value_witness F W V B"
proof (rule disjE[OF w])
  assume n: "ri_rc_a_name_witness G T U A"
  show ?thesis by (rule disjI1, rule ri_rc_a_name_witness_subst[OF n u a])
next
  assume v: "ri_rc_a_value_witness G T U A"
  show ?thesis by (rule disjI2, rule ri_rc_a_value_witness_subst[OF v u a])
qed

end
