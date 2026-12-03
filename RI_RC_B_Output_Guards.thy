theory RI_RC_B_Output_Guards
  imports RI_RC_B_Input_Fields RI_Test_Success_Guard RI_Control_Head_Reduction
begin

text \<open>The successful value test is universal over typed closings.
  It is not a test of the current or zero valuation.\<close>
lemma ri_rc_b_value_guard_exact:
  fixes T :: "'d::fs ri_vctx"
  assumes fin: "finite (dom T)" and v: "ri_value_adm T v D"
    and w: "ri_value_adm T w D"
  shows "ri_vverdict T (ri_veq_atom w v) = RITrue \<longleftrightarrow> ri_value_eq T D w v"
  unfolding ri_vverdict_true_iff ri_vsat_atoms(1)
  by (rule ri_value_eq_closings_iff[OF fin w v, symmetric])

lemma ri_rc_b_name_guard_exact:
  "ri_nverdict G (ri_name_eq_atom m b) = RITrue \<longleftrightarrow> m = b"
  by (simp add: ri_nverdict_def ri_nsat_def)

text \<open>Only names of the tested kind may appear in the disequality
  test. A name of another kind cannot be the payload of this typed
  reception. The empty conjunction is represented by a reflexive atom.\<close>
fun ri_rc_b_fresh_test :: "ri_name \<Rightarrow> ri_name list \<Rightarrow> ri_ncond" where
  "ri_rc_b_fresh_test b [] = ri_name_eq_atom b b"
| "ri_rc_b_fresh_test b (a # as) = RIGAnd (RIGNot (ri_name_eq_atom b a)) (ri_rc_b_fresh_test b as)"

lemma ri_rc_b_fresh_test_sat:
  "ri_nsat f (ri_rc_b_fresh_test b as) \<longleftrightarrow> f b \<notin> f ` set as"
  by (induction as) (auto simp: ri_nsat_def)

lemma ri_rc_b_fresh_test_wf:
  assumes bm: "G b = Some K" and rows: "\<forall>a\<in>set as. G a = Some K"
  shows "ri_ncond_wf G (ri_rc_b_fresh_test b as)"
  using bm rows by (induction as) auto

lemma ri_rc_b_fresh_test_rename:
  "ri_ncond_rename f (ri_rc_b_fresh_test b as) = ri_rc_b_fresh_test (f b) (map f as)"
  by (induction as) (simp_all add: ri_ncond_rename_def)

lemma ri_rc_b_fresh_test_receive:
  assumes fresh: "b \<notin> set as"
  shows "ri_ncond_rename (id(b := m)) (ri_rc_b_fresh_test b as) = ri_rc_b_fresh_test m as"
proof -
  have mapped: "map (id(b := m)) as = as"
    using fresh by (induction as) auto
  show ?thesis unfolding ri_rc_b_fresh_test_rename fun_upd_same mapped by (rule refl)
qed

lemma ri_rc_b_fresh_test_verdict:
  "ri_nverdict G (ri_rc_b_fresh_test m as) = RITrue \<longleftrightarrow> m \<notin> set as"
  by (simp add: ri_nverdict_def ri_rc_b_fresh_test_sat)

lemma ri_rc_b_typed_fresh_test:
  fixes G J :: "'d::fs ri_nctx"
  assumes ext: "ri_ctx_extends G J" and gm: "J m = Some K"
    and enum: "set as = {a. G a = Some K}"
  shows "ri_nverdict J (ri_rc_b_fresh_test m as) = RITrue \<longleftrightarrow> m \<notin> dom G"
proof -
  have mem: "m \<in> set as \<longleftrightarrow> m \<in> dom G"
  proof (rule iffI)
    assume at: "m \<in> set as"
    have "G m = Some K" using at unfolding enum by simp
    then show "m \<in> dom G" by (rule domI)
  next
    assume at: "m \<in> dom G"
    from at obtain L where old: "G m = Some L" by (auto simp: dom_def)
    have big: "J m = Some L" by (rule ri_ctx_extends_at, fact ext, fact old)
    have eq: "L = K" using big gm by simp
    show "m \<in> set as" unfolding enum using old eq by simp
  qed
  show ?thesis unfolding ri_rc_b_fresh_test_verdict mem by (rule refl)
qed

lemma ri_rc_b_typed_fresh_test_enum:
  fixes G :: "'d::fs ri_nctx"
  assumes fin: "finite (dom G)"
  shows "\<exists>as. distinct as \<and> set as = {a. G a = Some K}"
proof -
  have sub: "{a. G a = Some K} \<subseteq> dom G" by auto
  have f: "finite {a. G a = Some K}" by (rule finite_subset[OF sub fin])
  from ri_all_finite_list[OF f] show ?thesis by blast
qed

text \<open>Actual guard reductions cannot be certified as success merely
  from an evaluation of a single valuation. A false branch reaches zero;
  an unknown value guard has no isolated reduction.\<close>
lemma ri_rc_b_value_guard_reduction:
  assumes edge: "ri_red k G T (RIPVGuard (ri_veq_atom w v) A) B"
    and fin: "finite (dom T)" and w: "ri_value_adm T w D" and v: "ri_value_adm T v D"
  shows "(ri_value_eq T D w v \<and> ri_sc G T A B) \<or>
    (ri_vverdict T (ri_veq_atom w v) = RIFalse \<and> ri_sc G T RIPZero B)"
  using ri_control_vg_red[OF edge] ri_rc_b_value_guard_exact[OF fin v w] by blast

lemma ri_rc_b_name_guard_reduction:
  assumes edge: "ri_red k G T (RIPNGuard (ri_name_eq_atom m b) A) B"
  shows "(m = b \<and> ri_sc G T A B) \<or> (m \<noteq> b \<and> ri_sc G T RIPZero B)"
proof (cases "m = b")
  case True
  have verdict: "ri_nverdict G (ri_name_eq_atom m b) = RITrue"
    using True by (simp add: ri_nverdict_def ri_nsat_def)
  have residual: "ri_sc G T A B"
    using ri_control_ng_red[OF edge] verdict by simp
  show ?thesis by (rule disjI1, rule conjI, fact True, fact residual)
next
  case False
  have verdict: "ri_nverdict G (ri_name_eq_atom m b) = RIFalse"
    using False by (simp add: ri_nverdict_def ri_nsat_def)
  have residual: "ri_sc G T RIPZero B"
    using ri_control_ng_red[OF edge] verdict by simp
  show ?thesis by (rule disjI2, rule conjI, fact False, fact residual)
qed

end
