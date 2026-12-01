theory RI_RI2c2_Examples
  imports RI_Guard_Transport RI_RI2c1_Examples
begin

text \<open>Regression tests use the general lifting and transport lemmas.
  In particular an old noninjective map remains noninjective after a fresh
  binder is introduced.\<close>
lemma ri_alias_lift_example:
  fixes G H :: "'d ri_nctx" and a b x y :: ri_name
  assumes m: "ri_typed_map G H g" and a: "a \<in> dom G" and b: "b \<in> dom G"
    and ne: "a \<noteq> b" and alias_eq: "g a = g b"
    and x: "x \<notin> dom G" and y: "y \<notin> dom H"
  shows "ri_typed_map (G(x := Some K)) (H(y := Some K)) (g(x := y)) \<and>
    (g(x := y)) a = (g(x := y)) b \<and> a \<noteq> b \<and> (g(x := y)) x = y"
proof -
  have typed: "ri_typed_map (G(x := Some K)) (H(y := Some K)) (g(x := y))"
    by (rule ri_typed_map_binder[OF m x y])
  have ax: "a \<noteq> x" using a x by auto
  have bx: "b \<noteq> x" using b x by auto
  have al: "(g(x := y)) a = (g(x := y)) b" using alias_eq by (simp only: fun_upd_apply ax bx if_False)
  have xx: "(g(x := y)) x = y" by simp
  show ?thesis by (rule conjI[OF typed conjI[OF al conjI[OF ne xx]]])
qed

lemma ri_context_singleton_support:
  fixes a :: ri_name and K :: "'d ri_kind"
  shows "supp ((Map.empty :: 'd ri_nctx)(a := Some K)) = {atom a}"
proof -
  let ?G = "(Map.empty :: 'd ri_nctx)(a := Some K)"
  have fin: "finite (dom ?G)" by simp
  have h: "supp ?G = atom ` dom ?G" by (rule ri_ctx_support_exact[OF fin])
  show ?thesis using h by simp
qed

lemma ri_unknown_perm_example:
  fixes T :: "'d ri_vctx" and x :: ri_vvar and D :: "'d ri_dim"
  assumes fin: "finite (dom T)" and decl: "T x = Some D"
  shows "ri_vverdict (p \<bullet> T) (ri_veq_atom (RI_X (p \<bullet> x)) (RI_C 0)) = RIUnknown"
proof -
  let ?c = "ri_veq_atom (RI_X x) (RI_C 0)"
  have old: "ri_vverdict T ?c = RIUnknown"
  proof -
    have h: "ri_vcond_wf T ?c \<and> ri_vverdict T ?c = RIUnknown"
      by (rule ri_open_value_unknown, rule fin, rule decl)
    show ?thesis by (rule conjunct2[OF h])
  qed
  have moved: "ri_vverdict (p \<bullet> T) (p \<bullet> ?c) = ri_vverdict T ?c"
    by (rule ri_vverdict_perm[OF fin])
  have atom_move: "p \<bullet> ?c = ri_veq_atom (RI_X (p \<bullet> x)) (RI_C 0)"
    by (simp add: permute_prod.simps permute_pure)
  show ?thesis by (rule trans[OF moved[unfolded atom_move] old])
qed

end
