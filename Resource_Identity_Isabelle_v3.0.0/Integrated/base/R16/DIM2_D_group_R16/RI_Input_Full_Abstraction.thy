theory RI_Input_Full_Abstraction
  imports RI_Uniform_Input_Equivalence
    RI_One_Shot_Adequacy
begin

text \<open>Typed interface base: every provider subject must have a value
kind. In particular, a name-kind declaration is not a provider subject.\<close>

definition ri_value_base where
  "ri_value_base G = {a. \<exists>E. G a = Some (RIValueKind E)}"

lemma ri_value_base_dom:
  "ri_value_base G \<subseteq> dom G"
  unfolding ri_value_base_def dom_def by auto

lemma ri_input_names_value_base:
  assumes d: "ri_input_dim G e D"
  shows "ri_input_names e \<subseteq> ri_value_base G"
proof (rule subsetI)
  fix a assume a: "a \<in> ri_input_names e"
  from a obtain r where r: "r \<in> ri_roles e" and ar: "a = ri_incidence e r"
    unfolding ri_input_names_def by (elim imageE) simp
  have decl: "\<exists>E. G (ri_incidence e r) = Some (RIValueKind E)"
    by (rule ri_input_role_kind, rule d, rule r)
  show "a \<in> ri_value_base G" unfolding ar ri_value_base_def
    by (rule CollectI, rule decl)
qed

text \<open>The exact same finite test is applied to both prefixes. Its success
name is chosen outside the original finite environment, not merely outside
one expression. A typed one-hole parallel context adds all providers.\<close>
lemma ri_uniform_wbc_test_agreement:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and z :: "'idx \<Rightarrow> int"
  assumes fg: "finite (dom G)" and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
    and u: "ri_input_wbc k G e f D" and valid: "ri_test_valid (ri_value_base G) Os subj"
  shows "ri_input_models k e Os subj z c \<longleftrightarrow> ri_input_models k f Os subj z c"
proof -
  have fo: "finite Os" by (rule valid[unfolded ri_test_valid_def, THEN conjunct1])
  have sub: "subj ` Os \<subseteq> ri_value_base G"
    by (rule valid[unfolded ri_test_valid_def, THEN conjunct2, THEN conjunct2])
  have names: "subj ` Os \<subseteq> dom G" by (rule subset_trans, rule sub, rule ri_value_base_dom)
  obtain s :: ri_name where s: "s \<notin> dom G" using ri_subst_fresh_decl[OF fg] by (elim exE)
  let ?H = "G(s := Some (RIValueKind ri_dim_one))"
  let ?T = "Map.empty :: 'd ri_vctx"
  fix x :: ri_vvar
  let ?P = "ri_receiver_cont x c s :: 'd ri_proc"
  have ext: "ri_ctx_extends G ?H" by (rule ri_ctx_fresh_extend, rule s)
  have fh: "finite (dom ?H)" by (rule ri_ctx_update_finite, rule fg)
  have ft: "finite (dom ?T)" by simp
  have fr: "x \<notin> dom ?T" by simp
  have suc: "?H s = Some (RIValueKind ri_dim_one)" by (rule fun_upd_same)
  have de': "ri_input_dim ?H e D" by (rule ri_input_dim_weaken, rule de, rule ext)
  have df': "ri_input_dim ?H f D" by (rule ri_input_dim_weaken, rule df, rule ext)
  have fresh_e: "s \<notin> ri_input_names e"
  proof (rule notI)
    assume mem: "s \<in> ri_input_names e"
    have dom: "s \<in> dom G" by (rule subsetD, rule ri_input_names_typed, rule de, rule mem)
    show False by (rule notE, rule s, rule dom)
  qed
  have fresh_f: "s \<notin> ri_input_names f"
  proof (rule notI)
    assume mem: "s \<in> ri_input_names f"
    have dom: "s \<in> dom G" by (rule subsetD, rule ri_input_names_typed, rule df, rule mem)
    show False by (rule notE, rule s, rule dom)
  qed
  have fresh: "s \<notin> subj ` Os"
  proof (rule notI)
    assume mem: "s \<in> subj ` Os"
    have dom: "s \<in> dom G" by (rule subsetD, rule names, rule mem)
    show False by (rule notE, rule s, rule dom)
  qed
  have dec: "\<forall>j\<in>Os. \<exists>F. ?H (subj j) = Some (RIValueKind F)"
  proof (rule ballI)
    fix j assume j: "j \<in> Os"
    have mem: "subj j \<in> subj ` Os" by (rule imageI, rule j)
    have base: "subj j \<in> ri_value_base G" by (rule subsetD, rule sub, rule mem)
    have old: "\<exists>F. G (subj j) = Some (RIValueKind F)" using base unfolding ri_value_base_def by (rule CollectD)
    from old obtain F where d: "G (subj j) = Some (RIValueKind F)" by (elim exE)
    have new_decl: "?H (subj j) = Some (RIValueKind F)" by (rule ri_ctx_extends_at, rule ext, rule d)
    show "\<exists>F. ?H (subj j) = Some (RIValueKind F)" by (rule exI[where x=F], rule new_decl)
  qed
  obtain os where ds: "distinct os" and os: "set os = Os" using ri_finite_enum[OF fo] by (elim exE conjE)
  have wf: "ri_proc_wf ?H (?T(x := Some D)) ?P" by (rule ri_receiver_cont_wf, rule fh, rule ft, rule suc)
  have r: "ri_wbc k ?H ?T (RIPVIn e x ?P) (RIPVIn f x ?P)"
    by (rule ri_input_uniformD[where R="ri_wbc k" and G=G and D=D], rule u, rule ext, rule fh, rule ft, rule fr, rule wf)
  let ?F = "\<lambda>j. RIPVOut (subj j) (RI_C (of_int (z j))) :: 'd ri_proc"
  let ?M = "ri_test_list ?F os"
  have typed: "\<forall>j\<in>Os. ri_proc_wf ?H ?T (?F j)"
    by (rule ri_test_integer_outputs_wf[where z=z and subj=subj], rule fh, rule ft, rule dec)
  have setsub: "set os \<subseteq> Os" unfolding os by (rule subset_refl)
  have mw: "ri_proc_wf ?H ?T ?M" by (rule ri_test_list_wf[where B=Os], rule fh, rule ft, rule typed, rule setsub)
  have hole: "ri_ctx_wf ?H ?T [] ?H ?T" by (rule ri_ctx_wf.CHole, rule fh, rule ft)
  have ctx: "ri_ctx_wf ?H ?T [RICRight ?M] ?H ?T" by (rule ri_ctx_wf.CRight, rule fh, rule ft, rule mw, rule hole)
  have plug: "ri_wbc k ?H ?T (ri_ctx_plug [RICRight ?M] (RIPVIn e x ?P)) (ri_ctx_plug [RICRight ?M] (RIPVIn f x ?P))"
    by (rule ri_weak_equiv_ctx, rule r, rule ctx)
  have tests: "ri_wbc k ?H ?T (ri_one_shot subj z os e x c s) (ri_one_shot subj z os f x c s)"
    unfolding ri_one_shot_def ri_receiver_cont_def
    by (fact plug[unfolded ri_ctx_plug.simps ri_receiver_cont_def])
  have obs: "ri_weak_barb k ?H ?T (ri_one_shot subj z os e x c s) s \<longleftrightarrow>
    ri_weak_barb k ?H ?T (ri_one_shot subj z os f x c s) s"
    by (rule ri_weak_equiv_weak_barb_iff, rule tests)
  have ae: "ri_weak_barb k ?H ?T (ri_one_shot subj z os e x c s) s \<longleftrightarrow> ri_input_models k e Os subj z c"
    by (rule ri_one_shot_adequacy[where D=D and E=ri_dim_one], rule fh, rule ft, rule de', rule fr, rule suc, rule fresh_e, rule fresh, rule dec, rule ds, rule os)
  have af: "ri_weak_barb k ?H ?T (ri_one_shot subj z os f x c s) s \<longleftrightarrow> ri_input_models k f Os subj z c"
    by (rule ri_one_shot_adequacy[where D=D and E=ri_dim_one], rule fh, rule ft, rule df', rule fr, rule suc, rule fresh_f, rule fresh, rule dec, rule ds, rule os)
  show ?thesis
  proof (rule iffI)
    assume me: "ri_input_models k e Os subj z c"
    have se: "ri_weak_barb k ?H ?T (ri_one_shot subj z os e x c s) s" by (rule iffD2, rule ae, rule me)
    have sf: "ri_weak_barb k ?H ?T (ri_one_shot subj z os f x c s) s" by (rule iffD1, rule obs, rule se)
    show "ri_input_models k f Os subj z c" by (rule iffD1, rule af, rule sf)
  next
    assume mf: "ri_input_models k f Os subj z c"
    have sf: "ri_weak_barb k ?H ?T (ri_one_shot subj z os f x c s) s" by (rule iffD2, rule af, rule mf)
    have se: "ri_weak_barb k ?H ?T (ri_one_shot subj z os e x c s) s" by (rule iffD2, rule obs, rule sf)
    show "ri_input_models k e Os subj z c" by (rule iffD1, rule ae, rule se)
  qed
qed

lemma ri_input_uniform_wbc_iso:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
    and u: "ri_input_wbc k G e f D"
  shows "ri_input_iso k e k f"
proof -
  let ?A = "ri_value_base G"
  have ea: "ri_input_names e \<subseteq> ?A" by (rule ri_input_names_value_base, rule de)
  have fa: "ri_input_names f \<subseteq> ?A" by (rule ri_input_names_value_base, rule df)
  have sep: "ri_input_iso k e k f \<longleftrightarrow>
    (\<forall>(Os :: ri_role set set) subj z c. ri_test_valid ?A Os subj \<longrightarrow>
      (ri_input_models k e Os subj z c \<longleftrightarrow> ri_input_models k f Os subj z c))"
    by (rule ri_input_finite_separation, rule ea, rule fa)
  show ?thesis
  proof (rule iffD2, rule sep, intro allI impI)
    fix Os :: "ri_role set set" and subj :: "ri_role set \<Rightarrow> ri_name" and z :: "ri_role set \<Rightarrow> int" and c :: int
    assume valid: "ri_test_valid ?A Os subj"
    show "ri_input_models k e Os subj z c \<longleftrightarrow> ri_input_models k f Os subj z c"
      by (rule ri_uniform_wbc_test_agreement[where G=G and D=D], rule fg, rule de, rule df, rule u, rule valid)
  qed
qed

text \<open>FV157 Theorem 2: the three pairwise equivalences in the
published statement, with no additional assumptions about mobility or
canonical derivations. The finite-world condition is explicit.\<close>
theorem ri_finite_input_full_abstraction:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
  shows "ri_input_ewbc k G e f D \<longleftrightarrow> ri_input_iso k e k f"
    and "ri_input_iso k e k f \<longleftrightarrow> ri_input_sbc k G e f D"
    and "ri_input_sbc k G e f D \<longleftrightarrow> ri_input_wbc k G e f D"
proof -
  show "ri_input_ewbc k G e f D \<longleftrightarrow> ri_input_iso k e k f"
  proof (rule iffI)
    assume u: "ri_input_ewbc k G e f D"
    have w: "ri_input_wbc k G e f D" by (rule ri_input_uniform_ewbc_wbc, rule u)
    show "ri_input_iso k e k f" by (rule ri_input_uniform_wbc_iso[where G=G and D=D], rule fg, rule de, rule df, rule w)
  next
    assume iso: "ri_input_iso k e k f"
    show "ri_input_ewbc k G e f D" by (rule ri_input_iso_uniform_ewbc, rule de, rule df, rule iso)
  qed
  show "ri_input_iso k e k f \<longleftrightarrow> ri_input_sbc k G e f D"
  proof (rule iffI)
    assume iso: "ri_input_iso k e k f"
    show "ri_input_sbc k G e f D" by (rule ri_input_iso_uniform_sbc, rule de, rule df, rule iso)
  next
    assume u: "ri_input_sbc k G e f D"
    have w: "ri_input_wbc k G e f D" by (rule ri_input_uniform_sbc_wbc, rule u)
    show "ri_input_iso k e k f" by (rule ri_input_uniform_wbc_iso[where G=G and D=D], rule fg, rule de, rule df, rule w)
  qed
  show "ri_input_sbc k G e f D \<longleftrightarrow> ri_input_wbc k G e f D"
  proof (rule iffI)
    assume u: "ri_input_sbc k G e f D"
    show "ri_input_wbc k G e f D" by (rule ri_input_uniform_sbc_wbc, rule u)
  next
    assume w: "ri_input_wbc k G e f D"
    have iso: "ri_input_iso k e k f" by (rule ri_input_uniform_wbc_iso[where G=G and D=D], rule fg, rule de, rule df, rule w)
    show "ri_input_sbc k G e f D" by (rule ri_input_iso_uniform_sbc, rule de, rule df, rule iso)
  qed
qed

end
