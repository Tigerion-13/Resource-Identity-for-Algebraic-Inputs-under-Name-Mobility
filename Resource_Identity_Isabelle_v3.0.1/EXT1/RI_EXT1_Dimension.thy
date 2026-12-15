theory RI_EXT1_Dimension
  imports "DIM2_D_group.RI_Process_Actions" "DIM2_D_group.RI_Discharge_Beta_Reduction"
begin

text \<open>Communication preserves assigned grades, not a unique grade of a raw
literal. No new syntax, reduction rule, or dimension algebra is introduced.\<close>

lemmas ri_ext_input_dimension = ri_input_dim_rename
lemmas ri_ext_aggregate_dimension = ri_aggregate_adm

lemma ri_ext_resource_grade:
  assumes tm: "ri_typed_map G H g" and r: "r \<in> ri_resources k e"
    and d: "G (ri_rho e r) = Some (RIValueKind D)"
  shows "H (ri_rho (ri_rename g e) (ri_move k g e r)) = Some (RIValueKind D)"
  unfolding ri_move_incidence[OF r] by (rule ri_typed_map_kind[OF tm d])

lemma ri_ext_same_fibre_grade:
  assumes tm: "ri_typed_map G H g" and r: "r \<in> ri_resources k e"
    and s: "s \<in> ri_resources k e" and eq: "ri_move k g e r = ri_move k g e s"
    and dr: "G (ri_rho e r) = Some (RIValueKind D)"
    and ds: "G (ri_rho e s) = Some (RIValueKind E)"
  shows "D = E"
  using ri_ext_resource_grade[OF tm r dr] ri_ext_resource_grade[OF tm s ds] eq by simp

lemma ri_ext_pull_payload:
  assumes tm: "ri_typed_map G H g" and dim: "ri_input_dim G e D"
    and pay: "ri_payload_resources H T k (ri_rename g e) u"
  shows "ri_payload_resources G T k e (u \<circ> ri_move k g e)"
proof (unfold ri_payload_resources_def, intro ballI)
  fix r assume r: "r \<in> ri_resources k e"
  obtain E where d: "G (ri_rho e r) = Some (RIValueKind E)"
    using ri_canonical_resource_kind[OF dim r] by blast
  have mr: "ri_move k g e r \<in> ri_resources k (ri_rename g e)"
    using r ri_move_onto[of k g e] by blast
  have hd: "H (ri_rho (ri_rename g e) (ri_move k g e r)) = Some (RIValueKind E)"
    by (rule ri_ext_resource_grade[OF tm r d])
  have adm: "ri_value_adm T (u (ri_move k g e r)) E"
    using pay mr hd unfolding ri_payload_resources_def by auto
  show "\<exists>E. G (ri_rho e r) = Some (RIValueKind E) \<and>
    ri_value_adm T ((u \<circ> ri_move k g e) r) E" using d adm by auto
qed

lemma ri_ext_aggregate_mobility_dimension:
  assumes tm: "ri_typed_map G H g" and dim: "ri_input_dim G e D"
    and pay: "ri_payload_resources H T k (ri_rename g e) u"
  shows "ri_value_adm T (ri_aggregate k (ri_rename g e) u) D \<and>
    ri_value_adm T (ri_aggregate k e (u \<circ> ri_move k g e)) D"
  using ri_aggregate_adm[OF ri_input_dim_rename[OF dim tm] pay]
    ri_aggregate_adm[OF dim ri_ext_pull_payload[OF tm dim pay]] by blast

lemma ri_ext_var_grade:
  assumes "ri_value_adm T (RI_X x) D"
  shows "T x = Some D"
  using assms by (cases rule: ri_value_adm.cases) auto

text \<open>The forwarding contract uses a fixed fresh representative of the
input binder. The continuation is checked in the actual extended value
context, so no assertion of unique typing of literals is needed.\<close>
lemma ri_ext_forwarding_dimension:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes a: "G a = Some (RIValueKind D)" and b: "G b = Some (RIValueKind E)"
    and inp: "ri_input_dim G (RILeaf a) F"
    and out: "ri_proc_wf G (T(x := Some F)) (RIPVOut b (RI_X x))"
  shows "D = E"
proof -
  have da: "ri_input_dim G (RILeaf a) D"
    by (rule ri_input_dim.Leaf, fact a)
  have F: "D = F" by (rule ri_input_dim_unique, fact da, fact inp)
  obtain E' where dec: "G b = Some (RIValueKind E')"
    and adm: "ri_value_adm (T(x := Some F)) (RI_X x) E'"
    using out by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
  have "F = E'" using ri_ext_var_grade[OF adm] by simp
  with F dec b show ?thesis by simp
qed

lemma ri_ext_forwarding_chain:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dec: "\<And>i. i \<le> n \<Longrightarrow> G (a i) = Some (RIValueKind (D i))"
    and hop: "\<And>i. i < n \<Longrightarrow> ri_input_dim G (RILeaf (a i)) (D i)"
    and out: "\<And>i. i < n \<Longrightarrow> ri_proc_wf G ((T i)(x i := Some (D i))) (RIPVOut (a (Suc i)) (RI_X (x i)))"
  shows "D 0 = D n"
proof -
  have step: "D i = D (Suc i)" if "i < n" for i
  proof -
    have a: "G (a i) = Some (RIValueKind (D i))" by (rule dec) (use that in simp)
    have b: "G (a (Suc i)) = Some (RIValueKind (D (Suc i)))" by (rule dec) (use that in simp)
    show ?thesis
      by (rule ri_ext_forwarding_dimension[where G=G and a="a i" and b="a (Suc i)" and T="T i" and x="x i" and F="D i"],
          fact a, fact b, rule hop[OF that], rule out[OF that])
  qed
  have "D 0 = D i" if "i \<le> n" for i
    using that by (induction i) (auto intro: step)
  then show ?thesis by simp
qed


lemma ri_ext_forwarding_reduction:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes a: "G a = Some (RIValueKind D)" and b: "G b = Some (RIValueKind D)"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "x \<notin> dom T"
    and adm: "ri_value_adm T v D"
  shows "ri_red k G T (RIPPar (RIPVOut a v) (RIPVIn (RILeaf a) x (RIPVOut b (RI_X x)))) (RIPVOut b v)"
proof -
  let ?e = "RILeaf a"
  let ?u = "\<lambda>(_::ri_role set). v"
  let ?rs = "[{[]}] :: ri_role set list"
  have en: "ri_provider_enum k ?e ?rs" unfolding ri_provider_enum_def ri_rc_a_leaf_resources by simp
  have rho: "ri_rho ?e {[]} = a" by (rule ri_rc_a_leaf_rho[where k=k], simp add: ri_rc_a_leaf_resources)
  have pay: "ri_payload_resources G T k ?e ?u"
    unfolding ri_payload_resources_def ri_rc_a_leaf_resources using a adm rho by auto
  have dim: "ri_input_dim G ?e D" by (rule ri_input_dim.Leaf, fact a)
  have pair: "ri_subst_pair G (T(x := Some D)) G T id (RI_X(x := v))"
    unfolding ri_subst_pair_def
    by (rule conjI, rule ri_typed_map_id, fact fg, rule ri_value_receive_map, fact ft, fact fr, fact adm)
  have av: "ri_value_adm (T(x := Some D)) (RI_X x) D" by (rule ri_value_adm.Var) simp
  have raw: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v))
      (RIPVOut b (RI_X x)) (RIPVOut (id b) (ri_subst_expr (RI_X(x := v)) id (RI_X x)))"
    by (rule ri_proc_subst.PSVOut, fact pair, fact b, fact av)
  have sub: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) (RIPVOut b (RI_X x)) (RIPVOut b v)"
    using raw by (simp only: id_apply ri_subst_expr.simps fun_upd_same)
  have g: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k ?e ?u)) (RIPVOut b (RI_X x)) (RIPVOut b v)"
    unfolding ri_rc_a_leaf_aggregate by (rule sub)
  have r: "ri_red k G T (RIPPar (ri_provider_list ?e ?u ?rs) (RIPVIn ?e x (RIPVOut b (RI_X x)))) (RIPVOut b v)"
    by (rule ri_red.Prim, rule ri_prim.VSync, fact en, fact pay, fact dim, fact fr, fact g)
  have ow: "ri_proc_wf G T (RIPVOut a v)" by (rule ri_proc_wf.WFVOut, fact fg, fact ft, fact a, fact adm)
  have iw: "ri_proc_wf G T (RIPVIn ?e x (RIPVOut b (RI_X x)))"
    by (rule ri_proc_wf.WFVIn, fact fg, fact ft, fact dim, fact fr, rule ri_proc_subst_source, fact g)
  have pre: "ri_sc G T (RIPPar (RIPVOut a v) (RIPVIn ?e x (RIPVOut b (RI_X x))))
      (RIPPar (ri_provider_list ?e ?u ?rs) (RIPVIn ?e x (RIPVOut b (RI_X x))))"
    unfolding ri_provider_list.simps rho
    by (rule ri_sc_par_left, rule ri_sc.SCSym, rule ri_sc_par_unit, fact ow, fact iw)
  show ?thesis by (rule ri_red.RedCong, fact pre, fact r, rule ri_sc.SCRef, rule ri_red_subject, fact r)
qed

end
