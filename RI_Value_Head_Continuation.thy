theory RI_Value_Head_Continuation
  imports RI_Name_Prefix_Compatibility
begin

text \<open>Comparison of actual algebraic input abstractions. The input
expression is retained exactly, not merely its polynomial or dimension.
The witness is original SC of the continuations at a common value binder.\<close>
definition ri_vin_head_eq :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_vin_head_eq G T L M \<longleftrightarrow>
    (\<exists>e x D P Q. L = RIPVIn e x P \<and> M = RIPVIn e x Q \<and>
      ri_input_dim G e D \<and> x \<notin> dom T \<and> ri_sc G (T(x := Some D)) P Q)"

lemma ri_vin_head_eqI:
  assumes dim: "ri_input_dim G e D" and xf: "x \<notin> dom T" and sc: "ri_sc G (T(x := Some D)) P Q"
  shows "ri_vin_head_eq G T (RIPVIn e x P) (RIPVIn e x Q)"
  unfolding ri_vin_head_eq_def
  by (rule exI[where x=e], rule exI[where x=x], rule exI[where x=D], rule exI[where x=P], rule exI[where x=Q],
      rule conjI, rule refl, rule conjI, rule refl, rule conjI, fact dim, rule conjI, fact xf, fact sc)

lemma ri_vin_head_eq_sc:
  assumes h: "ri_vin_head_eq G T L M"
  shows "ri_sc G T L M"
proof -
  from h obtain e x D P Q where eq: "L = RIPVIn e x P" "M = RIPVIn e x Q"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T" and sc: "ri_sc G (T(x := Some D)) P Q"
    unfolding ri_vin_head_eq_def by (elim exE conjE)
  note fin = ri_sc_finite[OF sc]
  have ft: "finite (dom T)" using fin[THEN conjunct2] unfolding ri_scope_dom_update by simp
  show ?thesis unfolding eq by (rule ri_sc.SCVIn, fact fin[THEN conjunct1], fact ft, fact dim, fact xf, fact sc)
qed

lemma ri_vin_head_eq_sym:
  assumes h: "ri_vin_head_eq G T L M"
  shows "ri_vin_head_eq G T M L"
proof -
  from h obtain e x D P Q where eq: "L = RIPVIn e x P" "M = RIPVIn e x Q"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T" and sc: "ri_sc G (T(x := Some D)) P Q"
    unfolding ri_vin_head_eq_def by (elim exE conjE)
  show ?thesis unfolding eq by (rule ri_vin_head_eqI, fact dim, fact xf, rule ri_sc.SCSym, fact sc)
qed

lemma ri_vin_head_eq_align:
  fixes G :: "'d::fs ri_nctx"
  assumes h: "ri_vin_head_eq G T (RIPVIn e x P) L" and xf: "x \<notin> dom T"
    and dim: "ri_input_dim G e D"
  shows "\<exists>Q. L = RIPVIn e x Q \<and> ri_sc G (T(x := Some D)) P Q"
proof -
  from h obtain f y F A B where first: "RIPVIn e x P = RIPVIn f y A"
    and second: "L = RIPVIn f y B" and df: "ri_input_dim G f F"
    and yf: "y \<notin> dom T" and sc: "ri_sc G (T(y := Some F)) A B"
    unfolding ri_vin_head_eq_def by (elim exE conjE)
  have fe: "f = e" using first by (simp add: ri_proc.eq_iff)
  have fd: "F = D" by (rule ri_input_dim_unique, fact df[unfolded fe], fact dim)
  note fin = ri_sc_finite[OF sc]
  have ft: "finite (dom T)" using fin[THEN conjunct2] unfolding ri_scope_dom_update by simp
  let ?p = "(atom y \<rightleftharpoons> atom x)"
  have al: "RIPVIn f y A = RIPVIn f x (?p \<bullet> A)"
    by (rule ri_vin_typed_alpha, rule ri_sc_source, fact sc, fact xf)
  have ar: "RIPVIn f y B = RIPVIn f x (?p \<bullet> B)"
    by (rule ri_vin_typed_alpha, rule ri_sc_target, fact sc, fact xf)
  have same: "RIPVIn e x P = RIPVIn f x (?p \<bullet> A)" by (rule trans, fact first, fact al)
  have body: "?p \<bullet> A = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
  note fixed = ri_value_swap_outer[OF fin[THEN conjunct1] ft yf xf]
  have py: "?p \<bullet> y = x" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env: "?p \<bullet> (T(y := Some F)) = T(x := Some F)"
    by (simp only: ri_ctx_update_perm fixed(2) py)
  have moved: "ri_sc (?p \<bullet> G) (?p \<bullet> (T(y := Some F))) (?p \<bullet> A) (?p \<bullet> B)"
    by (rule ri_sc_perm_forward, fact sc)
  have moved_at: "ri_sc G (T(x := Some F)) (?p \<bullet> A) (?p \<bullet> B)"
    by (fact moved[unfolded fixed(1) env])
  have out: "ri_sc G (T(x := Some D)) P (?p \<bullet> B)" using moved_at by (simp only: fd body)
  have eq0: "L = RIPVIn f x (?p \<bullet> B)" by (rule trans, fact second, fact ar)
  have eq: "L = RIPVIn e x (?p \<bullet> B)" using eq0 by (simp only: fe)
  show ?thesis by (rule exI[where x="?p \<bullet> B"], rule conjI, fact eq, fact out)
qed

lemma ri_vin_head_eq_trans:
  assumes l: "ri_vin_head_eq G T L M" and r: "ri_vin_head_eq G T M N"
  shows "ri_vin_head_eq G T L N"
proof -
  from l obtain e x D P Q where eq: "L = RIPVIn e x P" "M = RIPVIn e x Q"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T" and sc: "ri_sc G (T(x := Some D)) P Q"
    unfolding ri_vin_head_eq_def by (elim exE conjE)
  have ex: "\<exists>A. N = RIPVIn e x A \<and> ri_sc G (T(x := Some D)) Q A"
    by (rule ri_vin_head_eq_align, fact r[unfolded eq(2)], fact xf, fact dim)
  from ex obtain A where eq_at: "N = RIPVIn e x A" and qa: "ri_sc G (T(x := Some D)) Q A" by (elim exE conjE)
  show ?thesis unfolding eq(1) eq_at by (rule ri_vin_head_eqI, fact dim, fact xf, rule ri_sc.SCTrans, fact sc, fact qa)
qed

lemma ri_vin_head_eq_body:
  assumes h: "ri_vin_head_eq G T (RIPVIn e x P) (RIPVIn e x Q)"
    and xf: "x \<notin> dom T" and dim: "ri_input_dim G e D"
  shows "ri_sc G (T(x := Some D)) P Q"
proof -
  from ri_vin_head_eq_align[OF h xf dim] obtain A where eq: "RIPVIn e x Q = RIPVIn e x A"
    and sc: "ri_sc G (T(x := Some D)) P A" by (elim exE conjE)
  have same: "A = Q" using eq by (simp add: ri_proc.eq_iff Abs1_eq)
  show ?thesis by (fact sc[unfolded same])
qed

lemma ri_vin_head_eq_local:
  fixes G :: "'d::fs ri_nctx"
  assumes ext: "ri_ctx_extends B G" and xf: "x \<notin> dom T"
    and dim: "ri_input_dim G e D" and sc: "ri_sc G (T(x := Some D)) P Q"
    and wf: "ri_proc_wf B T (RIPVIn e x P)"
  shows "ri_vin_head_eq B T (RIPVIn e x P) (RIPVIn e x Q)"
proof -
  have names: "ri_proc_names (RIPVIn e x P) \<subseteq> dom B" by (rule ri_proc_wf_names, fact wf)
  have en: "ri_input_names e \<subseteq> dom B" and pn: "ri_proc_names P \<subseteq> dom B"
    using names unfolding ri_names_vin ri_input_names_support by blast+
  have small_dim: "ri_input_dim B e D" by (rule ri_marked_input_dim_restrict, fact dim, fact ext, fact en)
  have small_sc: "ri_sc B (T(x := Some D)) P Q" by (rule ri_sc_strengthen_names, fact sc, fact ext, fact pn)
  show ?thesis by (rule ri_vin_head_eqI, fact small_dim, fact xf, fact small_sc)
qed

end
