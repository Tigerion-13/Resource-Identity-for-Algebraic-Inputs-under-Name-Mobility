theory RI_Regression_One_Shot_Adequacy
  imports RI_One_Shot_Adequacy
    RI_Regression_Receiver_Suffix_Reflection
    RI_Regression_Integer_Test_Payload
    DIM2_Grade_Instances
begin

text \<open>A canonical receiver can be read at a different fresh binder,
  and the same accepted alpha class still yields the body SC.\<close>
lemma ri_receiver_class_refresh_example:
  fixes G :: "int dim2_pure ri_nctx" and T :: "int dim2_pure ri_vctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and s: "G s = Some (RIValueKind E)"
    and x: "x \<notin> dom T" and y: "y \<notin> dom T"
  shows "RIPVIn e y (ri_receiver_cont y c s) \<in> ri_receiver_set G T e D c s"
proof -
  let ?P = "ri_receiver_cont x c s :: int dim2_pure ri_proc"
  let ?Q = "ri_receiver_cont y c s :: int dim2_pure ri_proc"
  have wf: "ri_proc_wf G (T(x := Some D)) ?P" by (rule ri_receiver_cont_wf[OF fg ft s])
  have mem: "RIPVIn e x ?P \<in> ri_receiver_set G T e D c s"
    by (rule ri_receiver_setI[OF x ri_sc.SCRef[OF wf]])
  have eq: "RIPVIn e x ?P = RIPVIn e y ((atom x \<rightleftharpoons> atom y) \<bullet> ?P)"
    by (rule ri_vin_typed_alpha[OF wf y])
  have eq': "RIPVIn e x ?P = RIPVIn e y ?Q"
    by (fact eq[unfolded ri_receiver_cont_value_swap])
  show ?thesis by (fact mem[unfolded eq'])
qed

text \<open>The resource-count test is now an actual operational
  distinction, not merely a statement about algebraic models. The
  negative direction excludes every successful original trace.\<close>
lemma ri_cancellation_operational_separation:
  fixes G :: "int dim2_pure ri_nctx" and T :: "int dim2_pure ri_vctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and a: "G a = Some (RIValueKind D)" and s: "G s = Some (RIValueKind E)"
    and fr: "x \<notin> dom T" and fresh: "a \<noteq> s"
  defines "e \<equiv> RIAdd (RILeaf a) (RINeg (RILeaf a))"
  defines "os \<equiv> [{[False], [True]}]"
  shows "ri_weak_barb Sharing G T (ri_one_shot (ri_rho e) (\<lambda>_. 0) os e x 0 s) s"
    and "\<not> ri_weak_barb Occurrence G T (ri_one_shot (ri_rho e) (\<lambda>_. 0) os e x 0 s) s"
proof -
  let ?S = "ri_resources Sharing e"
  let ?z = "\<lambda>_::ri_role set. 0::int"
  let ?P = "ri_one_shot (ri_rho e) ?z os e x 0 s :: int dim2_pure ri_proc"
  have d: "ri_input_dim G (RILeaf a) D" by (rule ri_input_dim.Leaf, rule a)
  have nd: "ri_input_dim G (RINeg (RILeaf a)) D" by (rule ri_input_dim.Neg, rule d)
  have dim: "ri_input_dim G e D" unfolding e_def by (rule ri_input_dim.Add, rule d, rule nd)
  have names: "ri_input_names e = {a}" unfolding e_def by (simp add: ri_public_input_names_simps)
  have fi: "s \<notin> ri_input_names e" using fresh unfolding names by simp
  have rho: "ri_rho e ` ?S = {a}" by (rule trans, rule ri_rho_image, rule names)
  have fp: "s \<notin> ri_rho e ` ?S" using fresh unfolding rho by simp
  have en: "distinct os" unfolding os_def by simp
  have se: "set os = ?S" unfolding os_def e_def ri_cancelling_shape_resources(2) by simp
  have dec: "\<forall>j\<in>?S. \<exists>F. G (ri_rho e j) = Some (RIValueKind F)"
  proof (rule ballI)
    fix j assume j: "j \<in> ?S"
    have im: "ri_rho e j \<in> ri_rho e ` ?S" by (rule imageI[OF j])
    have eq: "ri_rho e j = a" using im unfolding rho by simp
    show "\<exists>F. G (ri_rho e j) = Some (RIValueKind F)"
      by (rule exI[where x=D], simp only: eq, rule a)
  qed
  have adequate: "ri_weak_barb k G T ?P s \<longleftrightarrow> ri_input_models k e ?S (ri_rho e) ?z 0" for k
    by (rule ri_one_shot_adequacy, rule fg, rule ft, rule dim, rule fr, rule s, rule fi,
        rule fp, rule dec, rule en, rule se)
  have sh: "ri_input_models Sharing e ?S (ri_rho e) ?z 0"
    unfolding e_def by (rule ri_cancel_one_provider_test(1); simp)
  show "ri_weak_barb Sharing G T ?P s" by (rule adequate[of Sharing, THEN iffD2], rule sh)
  show "\<not> ri_weak_barb Occurrence G T ?P s"
  proof (rule notI)
    assume h: "ri_weak_barb Occurrence G T ?P s"
    have sat: "ri_input_models Occurrence e ?S (ri_rho e) ?z 0"
      by (rule adequate[of Occurrence, THEN iffD1], rule h)
    have no: "\<not> ri_input_models Occurrence e ?S (ri_rho e) ?z 0"
      unfolding e_def by (rule ri_cancel_one_provider_test(2); simp)
    show False by (rule notE[OF no sat])
  qed
qed

end
