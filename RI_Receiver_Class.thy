theory RI_Receiver_Class
  imports RI_Bad_Input_Spine
begin

text \<open>The canonical continuation is indexed by its value binder.
  The accepted set contains complete alpha classes of input prefixes,
  with their actual continuation related by original SC at a fixed base.
  No assumption about the shape of a pre-SC derivation is made.\<close>
definition ri_receiver_cont :: "ri_vvar \<Rightarrow> int \<Rightarrow> ri_name \<Rightarrow> 'd::fs ri_proc" where
  "ri_receiver_cont x c s = RIPVGuard (ri_veq_atom (RI_X x) (RI_C (of_int c))) (RIPVOut s (RI_C 0))"

definition ri_receiver_set :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_input \<Rightarrow> 'd ri_dim \<Rightarrow> int \<Rightarrow> ri_name \<Rightarrow> 'd ri_proc set" where
  "ri_receiver_set G T e D c s = {L. \<exists>x P. x \<notin> dom T \<and> L = RIPVIn e x P \<and>
    ri_sc G (T(x := Some D)) P (ri_receiver_cont x c s)}"

lemma ri_receiver_setI:
  assumes fr: "x \<notin> dom T"
    and sc: "ri_sc G (T(x := Some D)) P (ri_receiver_cont x c s)"
  shows "RIPVIn e x P \<in> ri_receiver_set G T e D c s"
  unfolding ri_receiver_set_def mem_Collect_eq
  by (rule exI[where x=x], rule exI[where x=P], rule conjI, rule fr,
      rule conjI, rule refl, rule sc)

lemma ri_receiver_cont_wf:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and suc: "G s = Some (RIValueKind E)"
  shows "ri_proc_wf G (T(x := Some D)) (ri_receiver_cont x c s)"
proof -
  let ?U = "T(x := Some D)"
  have fu: "finite (dom ?U)" by (rule ri_ctx_update_finite[OF ft])
  have vx: "ri_value_adm ?U (RI_X x) D" by (rule ri_value_adm.Var, simp)
  have g: "ri_vcond_wf ?U (ri_veq_atom (RI_X x) (RI_C (of_int c)))"
    by (rule ri_test_eq_guard_wf[OF vx])
  have out: "ri_proc_wf G ?U (RIPVOut s (RI_C 0))"
    by (rule ri_proc_wf.WFVOut[where D=E], rule fg, rule fu, rule suc, rule ri_value_adm.Lit)
  show ?thesis unfolding ri_receiver_cont_def
    by (rule ri_proc_wf.WFVGuard[OF fg fu g out])
qed

lemma ri_receiver_set_wf:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D"
    and member: "L \<in> ri_receiver_set G T e D c s"
  shows "ri_proc_wf G T L"
proof -
  from member[unfolded ri_receiver_set_def mem_Collect_eq] obtain x P where
    fr: "x \<notin> dom T" and eq: "L = RIPVIn e x P"
    and sc: "ri_sc G (T(x := Some D)) P (ri_receiver_cont x c s)"
    by (elim exE conjE)
  show ?thesis unfolding eq
    by (rule ri_proc_wf.WFVIn[OF fg ft dim fr ri_sc_source[OF sc]])
qed

lemma ri_receiver_set_name_swap:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and a: "a \<notin> dom G" and b: "b \<notin> dom G"
    and mem: "L \<in> ri_receiver_set G T e D c s"
  shows "(atom a \<rightleftharpoons> atom b) \<bullet> L = L"
  by (rule ri_name_swap_proc_fixed, rule ri_receiver_set_wf[OF fg ft dim mem], rule a, rule b)

lemma ri_receiver_cont_value_swap:
  fixes x y :: ri_vvar and s :: ri_name
  shows "(atom y \<rightleftharpoons> atom x) \<bullet> (ri_receiver_cont y c s :: 'd::fs ri_proc) =
    ri_receiver_cont x c s"
proof -
  let ?p = "(atom y \<rightleftharpoons> atom x)"
  have py: "?p \<bullet> y = x" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have ps: "?p \<bullet> s = s" by (rule ri_swap_fix_atom) auto
  have guard: "?p \<bullet> ri_veq_atom (RI_X y) (RI_C (of_int c)) = ri_veq_atom (RI_X x) (RI_C (of_int c))"
    unfolding ri_vcond_subst_perm[symmetric]
    by (simp only: ri_vcond_subst_def ri_guard_map.simps ri_vatom_subst.simps ri_subst_expr.simps id_apply py)
  show ?thesis unfolding ri_receiver_cont_def ri_proc.perm_simps
    by (simp only: guard ps ri_expr_perm)
qed

text \<open>Read the whole alpha class at an arbitrary actual fresh value
  binder. The original witness binder is refreshed by the existing typed
  alpha lemma and the actual SC derivation is transported.\<close>
lemma ri_receiver_set_at:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and fr: "x \<notin> dom T" and m: "RIPVIn f x P \<in> ri_receiver_set G T e D c s"
  shows "f = e" and "ri_sc G (T(x := Some D)) P (ri_receiver_cont x c s)"
proof -
  from m[unfolded ri_receiver_set_def mem_Collect_eq] obtain y Q where
    fresh: "y \<notin> dom T" and eq: "RIPVIn f x P = RIPVIn e y Q"
    and sc: "ri_sc G (T(y := Some D)) Q (ri_receiver_cont y c s)"
    by (elim exE conjE)
  have fe: "f = e" using eq by (simp add: ri_proc.eq_iff)
  show "f = e" by (fact fe)
  let ?p = "(atom y \<rightleftharpoons> atom x)"
  have alpha: "RIPVIn e y Q = RIPVIn e x (?p \<bullet> Q)"
    by (rule ri_vin_typed_alpha[OF ri_sc_source[OF sc] fr])
  have same: "RIPVIn f x P = RIPVIn e x (?p \<bullet> Q)" by (rule trans[OF eq alpha])
  have body: "?p \<bullet> Q = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
  note fixed = ri_value_swap_outer[OF fg ft fresh fr]
  have py: "?p \<bullet> y = x" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env: "?p \<bullet> (T(y := Some D)) = T(x := Some D)"
    by (simp only: ri_ctx_update_perm fixed py)
  have moved: "ri_sc (?p \<bullet> G) (?p \<bullet> (T(y := Some D)))
     (?p \<bullet> Q) (?p \<bullet> ri_receiver_cont y c s)"
    by (rule ri_sc_perm_forward[OF sc])
  show "ri_sc G (T(x := Some D)) P (ri_receiver_cont x c s)"
    by (fact moved[unfolded fixed(1) env body ri_receiver_cont_value_swap])
qed

text \<open>SCVIn may occur inside an arbitrary extension H of the fixed
  name base. The source continuation is already typed at the base, so
  original SC strengthening removes the additional declarations from
  the body SC, including its possible nontrivial intermediate detours.\<close>
lemma ri_receiver_set_step:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and ext: "ri_ctx_extends G H"
    and d: "ri_input_dim H f F" and fresh: "x \<notin> dom T"
    and step: "ri_sc H (T(x := Some F)) P Q"
    and mem: "RIPVIn f x P \<in> ri_receiver_set G T e D c s"
  shows "RIPVIn f x Q \<in> ri_receiver_set G T e D c s"
proof -
  note exact = ri_receiver_set_at[OF fg ft fresh mem]
  have same: "f = e" by (fact exact(1))
  have old: "ri_input_dim H e D" by (rule ri_input_dim_weaken[OF dim ext])
  have de: "F = D" by (rule ri_input_dim_unique[OF d[unfolded same] old])
  have sub: "ri_proc_names P \<subseteq> dom G"
    by (rule ri_proc_wf_names[OF ri_sc_source[OF exact(2)]])
  have base: "ri_sc G (T(x := Some D)) P Q"
    by (rule ri_sc_strengthen_names[OF step[unfolded de] ext sub])
  have out: "ri_sc G (T(x := Some D)) Q (ri_receiver_cont x c s)"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule base, rule exact(2))
  show ?thesis unfolding same by (rule ri_receiver_setI[OF fresh out])
qed

lemma ri_receiver_set_step_iff:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and ext: "ri_ctx_extends G H"
    and d: "ri_input_dim H f F" and fresh: "x \<notin> dom T"
    and step: "ri_sc H (T(x := Some F)) P Q"
  shows "RIPVIn f x P \<in> ri_receiver_set G T e D c s \<longleftrightarrow>
    RIPVIn f x Q \<in> ri_receiver_set G T e D c s"
proof (rule iffI)
  assume m: "RIPVIn f x P \<in> ri_receiver_set G T e D c s"
  show "RIPVIn f x Q \<in> ri_receiver_set G T e D c s"
    by (rule ri_receiver_set_step[OF fg ft dim ext d fresh step m])
next
  assume m: "RIPVIn f x Q \<in> ri_receiver_set G T e D c s"
  show "RIPVIn f x P \<in> ri_receiver_set G T e D c s"
    by (rule ri_receiver_set_step[OF fg ft dim ext d fresh ri_sc.SCSym[OF step] m])
qed

end
