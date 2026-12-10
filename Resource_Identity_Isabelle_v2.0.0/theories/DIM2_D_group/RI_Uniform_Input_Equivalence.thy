theory RI_Uniform_Input_Equivalence
  imports RI_Marked_Replacement_Closure
begin

section \<open>Strong Congruence\<close>

(* Source theory: RI_Strong_Congruence (v1.1.0). Original body follows. *)

text \<open>FV157 SBC: the same typed family and exact context clauses as
WBC, but a single original reduction and an immediate barb. No Ext-Mon
clause is imposed on SBC. The existential union is over whole families.\<close>

definition ri_strong_family :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_relation_family \<Rightarrow> bool" where
  "ri_strong_family k R \<longleftrightarrow>
    (\<forall>G T P Q. R G T P Q \<longrightarrow> ri_proc_wf G T P \<and> ri_proc_wf G T Q) \<and>
    (\<forall>G T P Q. R G T P Q \<longrightarrow> R G T Q P) \<and>
    (\<forall>G T P Q P'. R G T P Q \<longrightarrow> ri_red k G T P P' \<longrightarrow>
       (\<exists>Q'. ri_red k G T Q Q' \<and> R G T P' Q')) \<and>
    (\<forall>G T P Q a. R G T P Q \<longrightarrow> ri_barb G T P a \<longrightarrow> ri_barb G T Q a) \<and>
    (\<forall>G T H U C P Q. R H U P Q \<longrightarrow> ri_ctx_wf G T C H U \<longrightarrow>
       R G T (ri_ctx_plug C P) (ri_ctx_plug C Q))"

lemma ri_strong_familyI:
  assumes ty: "\<And>G T P Q. R G T P Q \<Longrightarrow> ri_proc_wf G T P \<and> ri_proc_wf G T Q"
    and sy: "\<And>G T P Q. R G T P Q \<Longrightarrow> R G T Q P"
    and re: "\<And>G T P Q P'. R G T P Q \<Longrightarrow> ri_red k G T P P' \<Longrightarrow> \<exists>Q'. ri_red k G T Q Q' \<and> R G T P' Q'"
    and ba: "\<And>G T P Q a. R G T P Q \<Longrightarrow> ri_barb G T P a \<Longrightarrow> ri_barb G T Q a"
    and co: "\<And>G T H U C P Q. R H U P Q \<Longrightarrow> ri_ctx_wf G T C H U \<Longrightarrow> R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
  shows "ri_strong_family k R"
  unfolding ri_strong_family_def
proof (intro conjI allI impI)
  fix G T P Q assume r: "R G T P Q"
  show "ri_proc_wf G T P" by (rule ty[OF r, THEN conjunct1])
next
  fix G T P Q assume r: "R G T P Q"
  show "ri_proc_wf G T Q" by (rule ty[OF r, THEN conjunct2])
next
  fix G T P Q assume r: "R G T P Q"
  show "R G T Q P" by (rule sy, rule r)
next
  fix G T P Q P' assume r: "R G T P Q" and red: "ri_red k G T P P'"
  show "\<exists>Q'. ri_red k G T Q Q' \<and> R G T P' Q'" by (rule re, rule r, rule red)
next
  fix G T P Q a assume r: "R G T P Q" and b: "ri_barb G T P a"
  show "ri_barb G T Q a" by (rule ba, rule r, rule b)
next
  fix G T H U C P Q assume r: "R H U P Q" and c: "ri_ctx_wf G T C H U"
  show "R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)" by (rule co, rule r, rule c)
qed

lemma ri_strong_family_typed:
  assumes fam: "ri_strong_family k R"
    and rel: "R G T P Q"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
proof -
  note clause = fam[unfolded ri_strong_family_def, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF rel]
  show ?thesis by (fact result)
qed

lemma ri_strong_family_sym:
  assumes fam: "ri_strong_family k R"
    and rel: "R G T P Q"
  shows "R G T Q P"
proof -
  note clause = fam[unfolded ri_strong_family_def, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF rel]
  show ?thesis by (fact result)
qed

lemma ri_strong_family_red:
  assumes fam: "ri_strong_family k R"
    and rel: "R G T P Q"
    and red: "ri_red k G T P P'"
  shows "\<exists>Q'. ri_red k G T Q Q' \<and> R G T P' Q'"
proof -
  note clause = fam[unfolded ri_strong_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q], THEN spec[where x=P']]
  note result = point[THEN mp, OF rel, THEN mp, OF red]
  show ?thesis by (fact result)
qed

lemma ri_strong_family_barb:
  assumes fam: "ri_strong_family k R"
    and rel: "R G T P Q"
    and b: "ri_barb G T P a"
  shows "ri_barb G T Q a"
proof -
  note clause = fam[unfolded ri_strong_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q], THEN spec[where x=a]]
  note result = point[THEN mp, OF rel, THEN mp, OF b]
  show ?thesis by (fact result)
qed

lemma ri_strong_family_ctx:
  assumes fam: "ri_strong_family k R"
    and rel: "R H U P Q"
    and c: "ri_ctx_wf G T C H U"
  shows "R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
proof -
  note clause = fam[unfolded ri_strong_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=H], THEN spec[where x=U], THEN spec[where x=C], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF rel, THEN mp, OF c]
  show ?thesis by (fact result)
qed

lemma ri_strong_family_weak:
  assumes fam: "ri_strong_family k R"
  shows "ri_weak_family k False R"
proof (rule ri_weak_familyI)
  fix G T P Q assume r: "R G T P Q"
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q" by (rule ri_strong_family_typed, rule fam, rule r)
next
  fix G T P Q assume r: "R G T P Q"
  show "R G T Q P" by (rule ri_strong_family_sym, rule fam, rule r)
next
  fix G T P Q P' assume r: "R G T P Q" and red: "ri_red k G T P P'"
  have ex: "\<exists>Q'. ri_red k G T Q Q' \<and> R G T P' Q'" by (rule ri_strong_family_red, rule fam, rule r, rule red)
  from ex obtain Q' where step: "ri_red k G T Q Q'" and rel: "R G T P' Q'" by (elim exE conjE)
  have path: "ri_red_star k G T Q Q'" by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, rule step)
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q'" by (rule exI[where x=Q'], rule conjI, rule path, rule rel)
next
  fix G T P Q a assume r: "R G T P Q" and b: "ri_barb G T P a"
  show "ri_weak_barb k G T Q a" by (rule ri_barb_weak, rule ri_strong_family_barb, rule fam, rule r, rule b)
next
  fix G T H U C P Q assume r: "R H U P Q" and c: "ri_ctx_wf G T C H U"
  show "R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)" by (rule ri_strong_family_ctx, rule fam, rule r, rule c)
next
  fix G T H P Q assume impossible: False and r: "R G T P Q" and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
  show "R H T P Q" by (rule FalseE, rule impossible)
qed

definition ri_sbc :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_relation_family" where
  "ri_sbc k G T P Q \<longleftrightarrow> (\<exists>R. ri_strong_family k R \<and> R G T P Q)"

lemma ri_sbcI:
  assumes fam: "ri_strong_family k R" and rel: "R G T P Q"
  shows "ri_sbc k G T P Q"
  unfolding ri_sbc_def by (rule exI[where x=R], rule conjI, rule fam, rule rel)

lemma ri_sbcE:
  assumes r: "ri_sbc k G T P Q"
  obtains R where "ri_strong_family k R" "R G T P Q"
  using r unfolding ri_sbc_def by (elim exE conjE) (rule that; assumption)

lemma ri_sbc_family:
  "ri_strong_family k (ri_sbc k)"
proof (rule ri_strong_familyI)
  fix G T P Q assume r: "ri_sbc k G T P Q"
  from r obtain R where f: "ri_strong_family k R" and e: "R G T P Q" by (rule ri_sbcE)
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q" by (rule ri_strong_family_typed, rule f, rule e)
next
  fix G T P Q assume r: "ri_sbc k G T P Q"
  from r obtain R where f: "ri_strong_family k R" and e: "R G T P Q" by (rule ri_sbcE)
  have rev: "R G T Q P" by (rule ri_strong_family_sym, rule f, rule e)
  show "ri_sbc k G T Q P" by (rule ri_sbcI[where R=R], rule f, rule rev)
next
  fix G T P Q P' assume r: "ri_sbc k G T P Q" and red: "ri_red k G T P P'"
  from r obtain R where f: "ri_strong_family k R" and e: "R G T P Q" by (rule ri_sbcE)
  have ex: "\<exists>Q'. ri_red k G T Q Q' \<and> R G T P' Q'" by (rule ri_strong_family_red, rule f, rule e, rule red)
  from ex obtain Q' where st: "ri_red k G T Q Q'" and rel: "R G T P' Q'" by (elim exE conjE)
  have sb: "ri_sbc k G T P' Q'" by (rule ri_sbcI[where R=R], rule f, rule rel)
  show "\<exists>Q'. ri_red k G T Q Q' \<and> ri_sbc k G T P' Q'" by (rule exI[where x=Q'], rule conjI, rule st, rule sb)
next
  fix G T P Q a assume r: "ri_sbc k G T P Q" and b: "ri_barb G T P a"
  from r obtain R where f: "ri_strong_family k R" and e: "R G T P Q" by (rule ri_sbcE)
  show "ri_barb G T Q a" by (rule ri_strong_family_barb, rule f, rule e, rule b)
next
  fix G T H U C P Q assume r: "ri_sbc k H U P Q" and c: "ri_ctx_wf G T C H U"
  from r obtain R where f: "ri_strong_family k R" and e: "R H U P Q" by (rule ri_sbcE)
  have rel: "R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)" by (rule ri_strong_family_ctx, rule f, rule e, rule c)
  show "ri_sbc k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)" by (rule ri_sbcI[where R=R], rule f, rule rel)
qed

lemma ri_sbc_wbc:
  assumes r: "ri_sbc k G T P Q"
  shows "ri_wbc k G T P Q"
proof -
  from r obtain R where f: "ri_strong_family k R" and e: "R G T P Q" by (rule ri_sbcE)
  have w: "ri_weak_family k False R" by (rule ri_strong_family_weak, rule f)
  show ?thesis by (rule ri_weak_equivI[where R=R], rule w, rule e)
qed

lemma ri_marked_sat_strong_family:
  "ri_strong_family k (ri_marked_sat k)"
proof (rule ri_strong_familyI)
  fix G T P Q assume m: "ri_marked_sat k G T P Q"
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q" by (rule ri_marked_sat_typed, rule m)
next
  fix G T P Q assume m: "ri_marked_sat k G T P Q"
  show "ri_marked_sat k G T Q P" by (rule ri_marked_sat_sym, rule m)
next
  fix G T P Q P' assume m: "ri_marked_sat k G T P Q" and red: "ri_red k G T P P'"
  show "\<exists>Q'. ri_red k G T Q Q' \<and> ri_marked_sat k G T P' Q'" by (rule ri_marked_sat_red_match, rule m, rule red)
next
  fix G T P Q a assume m: "ri_marked_sat k G T P Q" and b: "ri_barb G T P a"
  show "ri_barb G T Q a" by (rule ri_marked_sat_barb, rule m, rule b)
next
  fix G T H U C P Q assume m: "ri_marked_sat k H U P Q" and c: "ri_ctx_wf G T C H U"
  show "ri_marked_sat k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)" by (rule ri_marked_sat_ctx, rule m, rule c)
qed

lemma ri_marked_sbc:
  assumes m: "ri_marked k G T P Q"
  shows "ri_sbc k G T P Q"
  by (rule ri_sbcI[where R="ri_marked_sat k"], rule ri_marked_sat_strong_family, rule ri_marked_sat_base, rule m)


section \<open>Uniform Input Equivalence\<close>

(* Source theory: RI_Uniform_Input_Equivalence (v1.1.0). Original body follows. *)

text \<open>FV157 Input-EWBC, and the same future-world quantification
for SBC and WBC. Common typing of e and f in G is a premise of the
input judgement/theorems, rather than part of the comparison predicate.\<close>

definition ri_input_uniform :: "'d::{fs,ab_group_add} ri_relation_family \<Rightarrow> 'd ri_nctx \<Rightarrow> ri_input \<Rightarrow> ri_input \<Rightarrow> 'd ri_dim \<Rightarrow> bool" where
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
