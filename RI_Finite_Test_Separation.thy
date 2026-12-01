theory RI_Finite_Test_Separation
  imports RI_Presentation_Tests
begin

text \<open>Theorem 1, algebraic test semantics.  The proof below does not
  assume operational adequacy of the test processes.  Same-type resource
  carriers suffice for the concrete input-generated presentations; soundness
  of isomorphism for tests is polymorphic in the provider identifier type.\<close>

lemma ri_pres_models_card:
  assumes fo: "finite Os" and sat: "ri_pres_models R rho p Os subj z c"
  shows "card R \<le> card Os"
proof -
  from sat obtain i where inj: "inj_on i R" and img: "i ` R \<subseteq> Os"
    unfolding ri_pres_models_def by (elim exE conjE)
  show ?thesis by (rule ri_injection_card_bound[OF fo inj img])
qed

lemma ri_pres_models_equal_card:
  assumes fo: "finite Os" and card: "card R = card Os"
    and sat: "ri_pres_models R rho p Os subj z c"
  obtains i where "bij_betw i R Os" "\<forall>r\<in>R. subj (i r) = rho r"
    "ri_eval (z \<circ> i) p = c"
proof -
  from sat obtain i where inj: "inj_on i R" and img: "i ` R \<subseteq> Os"
    and inc: "\<forall>r\<in>R. subj (i r) = rho r" and ev: "ri_eval (z \<circ> i) p = c"
    unfolding ri_pres_models_def by (elim exE conjE)
  have b: "bij_betw i R Os" by (rule ri_equal_card_injection_bij[OF fo inj img card])
  show thesis by (rule that[where i=i], rule b, rule inc, rule ev)
qed

lemma ri_pres_test_self_valid:
  assumes f: "finite R" and n: "R \<noteq> {}" and base: "rho ` R \<subseteq> A"
  shows "ri_test_valid A R rho"
  unfolding ri_test_valid_def by (rule conjI[OF f conjI[OF n base]])

lemma ri_pres_card_agreement:
  fixes R S :: "'r set" and p q :: "('r,int) ri_expr"
  assumes fr: "finite R" and fs: "finite S"
    and nr: "R \<noteq> {}" and ns: "S \<noteq> {}"
    and ar: "rho ` R \<subseteq> A" and sb: "sig ` S \<subseteq> A"
    and tests: "\<And>(Os :: 'r set) subj z c. ri_test_valid A Os subj \<Longrightarrow>
      ri_pres_models R rho p Os subj z c \<longleftrightarrow> ri_pres_models S sig q Os subj z c"
  shows "card R = card S"
proof -
  let ?u = "\<lambda>_ :: 'r. 0 :: int"
  have vr: "ri_test_valid A R rho" by (rule ri_pres_test_self_valid[OF fr nr ar])
  have vs: "ri_test_valid A S sig" by (rule ri_pres_test_self_valid[OF fs ns sb])
  have mr: "ri_pres_models R rho p R rho ?u (ri_eval ?u p)" by (rule ri_pres_models_self)
  have ms: "ri_pres_models S sig q S sig ?u (ri_eval ?u q)" by (rule ri_pres_models_self)
  have rs: "ri_pres_models R rho p S sig ?u (ri_eval ?u q) \<longleftrightarrow> ri_pres_models S sig q S sig ?u (ri_eval ?u q)"
    by (rule tests, fact vs)
  have sr: "ri_pres_models R rho p R rho ?u (ri_eval ?u p) \<longleftrightarrow> ri_pres_models S sig q R rho ?u (ri_eval ?u p)"
    by (rule tests, fact vr)
  have r: "ri_pres_models R rho p S sig ?u (ri_eval ?u q)"
    by (rule iffD2[OF rs ms])
  have s: "ri_pres_models S sig q R rho ?u (ri_eval ?u p)"
    by (rule iffD1[OF sr mr])
  have le: "card R \<le> card S" by (rule ri_pres_models_card[OF fs r])
  have ge: "card S \<le> card R" by (rule ri_pres_models_card[OF fr s])
  show ?thesis by (rule antisym[OF le ge])
qed

definition ri_pres_candidates where
  "ri_pres_candidates R rho S sig =
    {h \<in> ri_finite_maps R S. bij_betw h R S \<and> (\<forall>r\<in>R. sig (h r) = rho r)}"

lemma ri_pres_candidates_finite:
  assumes fr: "finite R" and fs: "finite S"
  shows "finite (ri_pres_candidates R rho S sig)"
proof -
  have sub: "ri_pres_candidates R rho S sig \<subseteq> ri_finite_maps R S"
    unfolding ri_pres_candidates_def by auto
  have fin: "finite (ri_finite_maps R S)" by (rule ri_finite_maps_finite[OF fr fs])
  show ?thesis by (rule finite_subset[OF sub fin])
qed

lemma ri_pres_candidate_reindex:
  assumes b: "bij_betw h R S" and inc: "\<forall>r\<in>R. sig (h r) = rho r"
    and pv: "ri_expr_vars p \<subseteq> R"
  shows "ri_reindex h p \<in> (\<lambda>g. ri_reindex g p) ` ri_pres_candidates R rho S sig"
proof -
  let ?g = "\<lambda>r. if r \<in> R then h r else undefined"
  have img: "h ` R = S" using b unfolding bij_betw_def by (rule conjunct2)
  have sub: "h ` R \<subseteq> S" by (simp only: img subset_refl)
  have mem: "?g \<in> ri_finite_maps R S" by (rule ri_finite_maps_normalize, rule sub)
  have gb: "bij_betw ?g R S" by (rule ri_bij_normalize, rule b)
  have ginc: "\<forall>r\<in>R. sig (?g r) = rho r"
  proof (rule ballI)
    fix r assume r: "r \<in> R"
    have point: "sig (h r) = rho r" by (rule bspec[OF inc r])
    show "sig (?g r) = rho r" using r point by simp
  qed
  have cand: "?g \<in> ri_pres_candidates R rho S sig"
    unfolding ri_pres_candidates_def
    by (rule CollectI, rule conjI, rule mem, rule conjI, rule gb, rule ginc)
  have eq: "ri_reindex ?g p = ri_reindex h p"
  proof (rule ri_reindex_cong)
    fix r assume r: "r \<in> ri_expr_vars p"
    have memr: "r \<in> R" by (rule subsetD[OF pv r])
    show "?g r = h r" using memr by simp
  qed
  have "ri_reindex ?g p \<in> (\<lambda>g. ri_reindex g p) ` ri_pres_candidates R rho S sig"
    by (rule imageI, rule cand)
  then show ?thesis by (simp only: eq)
qed

lemma ri_pres_noniso_equal_card_test:
  fixes p :: "('r,int) ri_expr" and q :: "('s,int) ri_expr"
  assumes fr: "finite R" and fs: "finite S" and card: "card R = card S"
    and pv: "ri_expr_vars p \<subseteq> R" and no: "\<not> ri_pres_iso R rho p S sig q"
  shows "\<exists>u :: 's \<Rightarrow> int.
    ri_pres_models S sig q S sig u (ri_eval u q) \<and>
    \<not> ri_pres_models R rho p S sig u (ri_eval u q)"
proof -
  let ?C = "ri_pres_candidates R rho S sig"
  let ?Q = "(\<lambda>h. ri_reindex h p) ` ?C"
  have fc: "finite ?C" by (rule ri_pres_candidates_finite[OF fr fs])
  have fq: "finite ?Q" by (rule finite_imageI[OF fc])
  have neq: "\<not> ri_poly_eq q t" if t: "t \<in> ?Q" for t
  proof
    assume eq: "ri_poly_eq q t"
    from t obtain h where h: "h \<in> ?C" and t': "t = ri_reindex h p"
      by (elim imageE) simp
    have parts: "h \<in> ri_finite_maps R S \<and> bij_betw h R S \<and> (\<forall>r\<in>R. sig (h r) = rho r)"
      using h unfolding ri_pres_candidates_def by (rule CollectD)
    note b = parts[THEN conjunct2, THEN conjunct1]
    note inc = parts[THEN conjunct2, THEN conjunct2]
    have pe: "ri_poly_eq (ri_reindex h p) q"
      by (rule ri_poly_eq_sym, fact eq[unfolded t'])
    have iso: "ri_pres_iso R rho p S sig q" by (rule ri_pres_isoI[where h=h], rule b, rule inc, rule pe)
    show False by (rule notE[OF no iso])
  qed
  have grid: "\<exists>u :: 's \<Rightarrow> int. \<forall>t\<in>?Q. ri_eval u q \<noteq> ri_eval u t"
  proof -
    have g: "\<exists>u :: 's \<Rightarrow> int. \<forall>t\<in>?Q.
       ri_eval (\<lambda>a. of_int (u a)) q \<noteq> ri_eval (\<lambda>a. of_int (u a)) t"
      by (rule ri_grid_separate_family[where p=q and Q="?Q"], rule fq, rule neq)
    show ?thesis using g by simp
  qed
  from grid obtain u :: "'s \<Rightarrow> int" where sep: "\<forall>t\<in>?Q. ri_eval u q \<noteq> ri_eval u t"
    by (rule exE) assumption
  have self: "ri_pres_models S sig q S sig u (ri_eval u q)"
    by (rule ri_pres_models_self)
  have fail: "\<not> ri_pres_models R rho p S sig u (ri_eval u q)"
  proof
    assume sat: "ri_pres_models R rho p S sig u (ri_eval u q)"
    obtain h where b: "bij_betw h R S" and inc: "\<forall>r\<in>R. sig (h r) = rho r"
      and ev: "ri_eval (u \<circ> h) p = ri_eval u q"
      by (rule ri_pres_models_equal_card[OF fs card sat])
    have mem: "ri_reindex h p \<in> ?Q" by (rule ri_pres_candidate_reindex[OF b inc pv])
    have neq': "ri_eval u q \<noteq> ri_eval u (ri_reindex h p)" by (rule bspec[OF sep mem])
    have eq: "ri_eval u q = ri_eval u (ri_reindex h p)"
      by (simp only: ri_eval_reindex ev)
    show False by (rule notE[OF neq' eq])
  qed
  show ?thesis by (rule exI[where x=u], rule conjI[OF self fail])
qed

lemma ri_pres_finite_separation:
  fixes R S :: "'r set" and p q :: "('r,int) ri_expr"
  assumes fr: "finite R" and fs: "finite S"
    and nr: "R \<noteq> {}" and ns: "S \<noteq> {}"
    and ar: "rho ` R \<subseteq> A" and sb: "sig ` S \<subseteq> A"
    and pv: "ri_expr_vars p \<subseteq> R"
  shows "ri_pres_iso R rho p S sig q \<longleftrightarrow>
    (\<forall>(Os :: 'r set) subj z c. ri_test_valid A Os subj \<longrightarrow>
      (ri_pres_models R rho p Os subj z c \<longleftrightarrow> ri_pres_models S sig q Os subj z c))"
proof
  assume iso: "ri_pres_iso R rho p S sig q"
  show "\<forall>(Os :: 'r set) subj z c. ri_test_valid A Os subj \<longrightarrow>
      (ri_pres_models R rho p Os subj z c \<longleftrightarrow> ri_pres_models S sig q Os subj z c)"
  proof (intro allI impI)
    fix Os :: "'r set" and subj z c
    assume "ri_test_valid A Os subj"
    show "ri_pres_models R rho p Os subj z c \<longleftrightarrow> ri_pres_models S sig q Os subj z c"
      by (rule ri_pres_iso_models_iff[OF iso pv])
  qed
next
  assume tests: "\<forall>(Os :: 'r set) subj z c. ri_test_valid A Os subj \<longrightarrow>
      (ri_pres_models R rho p Os subj z c \<longleftrightarrow> ri_pres_models S sig q Os subj z c)"
  have card: "card R = card S"
  proof (rule ri_pres_card_agreement[where p=p and q=q and rho=rho and sig=sig and A=A])
    show "finite R" by (fact fr)
    show "finite S" by (fact fs)
    show "R \<noteq> {}" by (fact nr)
    show "S \<noteq> {}" by (fact ns)
    show "rho ` R \<subseteq> A" by (fact ar)
    show "sig ` S \<subseteq> A" by (fact sb)
  next
    fix Os :: "'r set" and subj z c
    assume valid: "ri_test_valid A Os subj"
    note point = tests[THEN spec[where x=Os], THEN spec[where x=subj],
      THEN spec[where x=z], THEN spec[where x=c]]
    show "ri_pres_models R rho p Os subj z c \<longleftrightarrow> ri_pres_models S sig q Os subj z c"
      by (rule mp[OF point valid])
  qed
  show "ri_pres_iso R rho p S sig q"
  proof (rule ccontr)
    assume no: "\<not> ri_pres_iso R rho p S sig q"
    from ri_pres_noniso_equal_card_test[OF fr fs card pv no]
    obtain u where self: "ri_pres_models S sig q S sig u (ri_eval u q)"
      and fail: "\<not> ri_pres_models R rho p S sig u (ri_eval u q)"
      by (elim exE conjE)
    have valid: "ri_test_valid A S sig" by (rule ri_pres_test_self_valid[OF fs ns sb])
    note point = tests[THEN spec[where x=S], THEN spec[where x=sig],
      THEN spec[where x=u], THEN spec[where x="ri_eval u q"]]
    have agree: "ri_pres_models R rho p S sig u (ri_eval u q) \<longleftrightarrow>
      ri_pres_models S sig q S sig u (ri_eval u q)" by (rule mp[OF point valid])
    have yes: "ri_pres_models R rho p S sig u (ri_eval u q)" by (rule iffD2[OF agree self])
    show False by (rule notE[OF fail yes])
  qed
qed

lemma ri_input_finite_separation:
  assumes e: "ri_input_names e \<subseteq> A" and f: "ri_input_names f \<subseteq> A"
  shows "ri_input_iso k e j f \<longleftrightarrow>
    (\<forall>(Os :: ri_role set set) subj z c. ri_test_valid A Os subj \<longrightarrow>
      (ri_input_models k e Os subj z c \<longleftrightarrow> ri_input_models j f Os subj z c))"
proof (rule ri_pres_finite_separation)
  show "finite (ri_resources k e)" by (rule ri_resources_finite)
  show "finite (ri_resources j f)" by (rule ri_resources_finite)
  show "ri_resources k e \<noteq> {}" by (rule ri_resources_nonempty)
  show "ri_resources j f \<noteq> {}" by (rule ri_resources_nonempty)
  show "ri_rho e ` ri_resources k e \<subseteq> A" unfolding ri_rho_image by (fact e)
  show "ri_rho f ` ri_resources j f \<subseteq> A" unfolding ri_rho_image by (fact f)
  show "ri_expr_vars (ri_res_expr k e) \<subseteq> ri_resources k e" by (simp only: ri_res_vars subset_refl)
qed

end
