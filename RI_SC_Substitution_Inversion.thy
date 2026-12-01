theory RI_SC_Substitution_Inversion
  imports RI_SC_Transport
begin

text \<open>Aligned elimination at prescribed fresh representatives. No
injectivity or finite support of the total substitution maps is needed.\<close>
lemma ri_subst_new_at:
  assumes r: "ri_proc_subst G T H U g s (RIPNew a K P) R"
    and a: "a \<notin> dom G" and b: "b \<notin> dom H"
  obtains A where "R = RIPNew b K A"
    "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P A"
proof -
  obtain a' b' K' X Y where same: "RIPNew a K P = RIPNew a' K' X"
    and shape: "R = RIPNew b' K' Y" and src: "a' \<notin> dom G" and dst: "b' \<notin> dom H"
    and body: "ri_proc_subst (G(a' := Some K')) T (H(b' := Some K')) U (g(a' := b')) s X Y"
    using r by (elim ri_subst_new_raw)
  note aligned_body = ri_subst_new_align(1)[OF ri_proc_subst_pair[OF r] a src b dst same body]
  note aligned_shape = ri_subst_new_align(2)[OF ri_proc_subst_pair[OF r] a src b dst same body]
  show thesis by (rule that, rule trans[OF shape aligned_shape], rule aligned_body)
qed

lemma ri_subst_nin_at:
  assumes r: "ri_proc_subst G T H U g s (RIPNIn a n K P) R"
    and n: "n \<notin> dom G" and m: "m \<notin> dom H"
  obtains A where "R = RIPNIn (g a) m K A"
    "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P A"
proof -
  obtain a' n' m' K' X Y where same: "RIPNIn a n K P = RIPNIn a' n' K' X"
    and shape: "R = RIPNIn (g a') m' K' Y" and src: "n' \<notin> dom G" and dst: "m' \<notin> dom H"
    and body: "ri_proc_subst (G(n' := Some K')) T (H(m' := Some K')) U (g(n' := m')) s X Y"
    using r by (elim ri_subst_nin_raw)
  note aligned_body = ri_subst_nin_align(1)[OF ri_proc_subst_pair[OF r] n src m dst same body]
  note aligned_shape = ri_subst_nin_align(2)[OF ri_proc_subst_pair[OF r] n src m dst same body]
  show thesis by (rule that, rule trans[OF shape aligned_shape], rule aligned_body)
qed

lemma ri_subst_vin_at:
  assumes r: "ri_proc_subst G T H U g s (RIPVIn e x P) R"
    and dim: "ri_input_dim G e D" and x: "x \<notin> dom T" and y: "y \<notin> dom U"
  obtains A where "R = RIPVIn (ri_rename g e) y A"
    "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P A"
proof -
  obtain e' x' y' D' X Y where same: "RIPVIn e x P = RIPVIn e' x' X"
    and shape: "R = RIPVIn (ri_rename g e') y' Y" and dim': "ri_input_dim G e' D'"
    and src: "x' \<notin> dom T" and dst: "y' \<notin> dom U"
    and body: "ri_proc_subst G (T(x' := Some D')) H (U(y' := Some D')) g (s(x' := RI_X y')) X Y"
    using r by (elim ri_subst_vin_raw)
  note aligned_body = ri_subst_vin_align(1)[OF ri_proc_subst_pair[OF r] x src y dst dim dim' same body]
  note aligned_shape = ri_subst_vin_align(2)[OF ri_proc_subst_pair[OF r] x src y dst dim dim' same body]
  show thesis by (rule that, rule trans[OF shape aligned_shape], rule aligned_body)
qed

lemma ri_subst_target_fresh_name:
  assumes r: "ri_proc_subst G T H U g s P Q" and b: "b \<notin> dom H"
  shows "b \<notin> ri_proc_names Q"
  using ri_proc_wf_names[OF ri_proc_subst_target[OF r]] b by auto

lemma ri_subst_two_fresh_names:
  fixes H :: "'d ri_nctx"
  assumes fin: "finite (dom H)"
  obtains b c where "b \<notin> dom H" "c \<notin> dom H" "b \<noteq> c"
proof -
  obtain b where b: "b \<notin> dom H" using ri_subst_fresh_decl[OF fin] by (elim exE)
  have f: "finite (dom (H(b := Some RINameKind)))" by (rule ri_ctx_update_finite[OF fin])
  obtain c where c: "c \<notin> dom (H(b := Some RINameKind))"
    using ri_subst_fresh_decl[OF f] by (elim exE)
  have c': "c \<notin> dom H" and ne: "b \<noteq> c" using c unfolding ri_scope_dom_update by auto
  show thesis by (rule that[OF b c' ne])
qed

lemma ri_sc_update_comm:
  assumes "a \<noteq> b"
  shows "(f(a := x))(b := y) = (f(b := y))(a := x)"
proof (rule ext)
  fix z
  show "((f(a := x))(b := y)) z = ((f(b := y))(a := x)) z"
  proof (cases "z = a")
    case True
    with assms show ?thesis by (simp add: fun_upd_apply)
  next
    case False
    then show ?thesis by (simp add: fun_upd_apply)
  qed
qed

end
