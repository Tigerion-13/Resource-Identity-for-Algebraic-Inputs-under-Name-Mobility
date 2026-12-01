theory RI_Uniform_Input_Equivalence
  imports RI_Strong_Congruence
begin

text \<open>FV157 Input-EWBC, and the same future-world quantification
for SBC and WBC. Common typing of e and f in G is a premise of the
input judgement/theorems, rather than part of the comparison predicate.\<close>

definition ri_input_uniform :: "'d::fs ri_relation_family \<Rightarrow> 'd ri_nctx \<Rightarrow> ri_input \<Rightarrow> ri_input \<Rightarrow> 'd ri_dim \<Rightarrow> bool" where
  "ri_input_uniform R G e f D \<longleftrightarrow>
    (\<forall>H T x P. ri_ctx_extends G H \<longrightarrow> finite (dom H) \<longrightarrow> finite (dom T) \<longrightarrow>
      x \<notin> dom T \<longrightarrow> ri_proc_wf H (T(x := Some D)) P \<longrightarrow>
      R H T (RIPVIn e x P) (RIPVIn f x P))"

abbreviation ri_input_ewbc where "ri_input_ewbc k \<equiv> ri_input_uniform (ri_ewbc k)"
abbreviation ri_input_wbc where "ri_input_wbc k \<equiv> ri_input_uniform (ri_wbc k)"
abbreviation ri_input_sbc where "ri_input_sbc k \<equiv> ri_input_uniform (ri_sbc k)"

lemma ri_input_uniformI:
  assumes step: "\<And>H T x P. ri_ctx_extends G H \<Longrightarrow> finite (dom H) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    x \<notin> dom T \<Longrightarrow> ri_proc_wf H (T(x := Some D)) P \<Longrightarrow> R H T (RIPVIn e x P) (RIPVIn f x P)"
  shows "ri_input_uniform R G e f D"
  unfolding ri_input_uniform_def
proof (intro allI impI)
  fix H T x P
  assume ext: "ri_ctx_extends G H" and fh: "finite (dom H)" and ft: "finite (dom T)"
    and fr: "x \<notin> dom T" and wf: "ri_proc_wf H (T(x := Some D)) P"
  show "R H T (RIPVIn e x P) (RIPVIn f x P)" by (rule step, rule ext, rule fh, rule ft, rule fr, rule wf)
qed

lemma ri_input_uniformD:
  assumes u: "ri_input_uniform R G e f D" and ext: "ri_ctx_extends G H" and fh: "finite (dom H)"
    and ft: "finite (dom T)" and fr: "x \<notin> dom T" and wf: "ri_proc_wf H (T(x := Some D)) P"
  shows "R H T (RIPVIn e x P) (RIPVIn f x P)"
proof -
  note point = u[unfolded ri_input_uniform_def, THEN spec[where x=H], THEN spec[where x=T], THEN spec[where x=x], THEN spec[where x=P]]
  note result = point[THEN mp, OF ext, THEN mp, OF fh, THEN mp, OF ft, THEN mp, OF fr, THEN mp, OF wf]
  show ?thesis by (fact result)
qed

lemma ri_input_iso_uniform_ewbc:
  assumes de: "ri_input_dim G e D" and df: "ri_input_dim G f D" and iso: "ri_input_iso k e k f"
  shows "ri_input_ewbc k G e f D"
proof (rule ri_input_uniformI)
  fix H T x P
  assume ext: "ri_ctx_extends G H" and fh: "finite (dom H)" and ft: "finite (dom T)"
    and fr: "x \<notin> dom T" and wf: "ri_proc_wf H (T(x := Some D)) P"
  show "ri_ewbc k H T (RIPVIn e x P) (RIPVIn f x P)"
    by (rule ri_uniform_input_ewbc[where G=G and D=D], rule de, rule df, rule iso, rule ext, rule fh, rule ft, rule fr, rule wf)
qed

lemma ri_input_iso_uniform_sbc:
  assumes de: "ri_input_dim G e D" and df: "ri_input_dim G f D" and iso: "ri_input_iso k e k f"
  shows "ri_input_sbc k G e f D"
proof (rule ri_input_uniformI)
  fix H T x P
  assume ext: "ri_ctx_extends G H" and fh: "finite (dom H)" and ft: "finite (dom T)"
    and fr: "x \<notin> dom T" and wf: "ri_proc_wf H (T(x := Some D)) P"
  have de': "ri_input_dim H e D" by (rule ri_input_dim_weaken, rule de, rule ext)
  have df': "ri_input_dim H f D" by (rule ri_input_dim_weaken, rule df, rule ext)
  have m: "ri_marked k H T (RIPVIn e x P) (RIPVIn f x P)"
    by (rule ri_marked.MVIn, rule fh, rule ft, rule de', rule df', rule fr, rule iso, rule ri_marked.MBase, rule wf)
  show "ri_sbc k H T (RIPVIn e x P) (RIPVIn f x P)" by (rule ri_marked_sbc, rule m)
qed

lemma ri_input_uniform_ewbc_wbc:
  assumes u: "ri_input_ewbc k G e f D"
  shows "ri_input_wbc k G e f D"
proof (rule ri_input_uniformI)
  fix H T x P
  assume ext: "ri_ctx_extends G H" and fh: "finite (dom H)" and ft: "finite (dom T)"
    and fr: "x \<notin> dom T" and wf: "ri_proc_wf H (T(x := Some D)) P"
  have r: "ri_ewbc k H T (RIPVIn e x P) (RIPVIn f x P)"
    by (rule ri_input_uniformD[where R="ri_ewbc k" and G=G and D=D], rule u, rule ext, rule fh, rule ft, rule fr, rule wf)
  show "ri_wbc k H T (RIPVIn e x P) (RIPVIn f x P)" by (rule ri_ewbc_wbc, rule r)
qed

lemma ri_input_uniform_sbc_wbc:
  assumes u: "ri_input_sbc k G e f D"
  shows "ri_input_wbc k G e f D"
proof (rule ri_input_uniformI)
  fix H T x P
  assume ext: "ri_ctx_extends G H" and fh: "finite (dom H)" and ft: "finite (dom T)"
    and fr: "x \<notin> dom T" and wf: "ri_proc_wf H (T(x := Some D)) P"
  have r: "ri_sbc k H T (RIPVIn e x P) (RIPVIn f x P)"
    by (rule ri_input_uniformD[where R="ri_sbc k" and G=G and D=D], rule u, rule ext, rule fh, rule ft, rule fr, rule wf)
  show "ri_wbc k H T (RIPVIn e x P) (RIPVIn f x P)" by (rule ri_sbc_wbc, rule r)
qed

end
