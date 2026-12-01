theory RI_Weak_Congruence
  imports RI_Barbs
begin

text \<open>FV157 WBC, WBC-Ctx and Ext-Mon. The Boolean parameter ext_flag
  selects public-name extension stability; it never extends the value
  environment in Ext-Mon. All family members are typed.\<close>
type_synonym 'd ri_relation_family = "'d ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool"

definition ri_weak_family :: "ri_discipline \<Rightarrow> bool \<Rightarrow> 'd::fs ri_relation_family \<Rightarrow> bool" where
  "ri_weak_family k ext_flag R \<longleftrightarrow>
    (\<forall>G T P Q. R G T P Q \<longrightarrow> ri_proc_wf G T P \<and> ri_proc_wf G T Q) \<and>
    (\<forall>G T P Q. R G T P Q \<longrightarrow> R G T Q P) \<and>
    (\<forall>G T P Q P'. R G T P Q \<longrightarrow> ri_red k G T P P' \<longrightarrow>
        (\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q')) \<and>
    (\<forall>G T P Q a. R G T P Q \<longrightarrow> ri_barb G T P a \<longrightarrow> ri_weak_barb k G T Q a) \<and>
    (\<forall>G T H U C P Q. R H U P Q \<longrightarrow> ri_ctx_wf G T C H U \<longrightarrow>
        R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)) \<and>
    (ext_flag \<longrightarrow> (\<forall>G T H P Q. R G T P Q \<longrightarrow> finite (dom H) \<longrightarrow> ri_ctx_extends G H \<longrightarrow> R H T P Q))"

lemma ri_weak_familyI:
  assumes ty: "\<And>G T P Q. R G T P Q \<Longrightarrow> ri_proc_wf G T P \<and> ri_proc_wf G T Q"
    and sy: "\<And>G T P Q. R G T P Q \<Longrightarrow> R G T Q P"
    and re: "\<And>G T P Q P'. R G T P Q \<Longrightarrow> ri_red k G T P P' \<Longrightarrow> \<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q'"
    and ba: "\<And>G T P Q a. R G T P Q \<Longrightarrow> ri_barb G T P a \<Longrightarrow> ri_weak_barb k G T Q a"
    and co: "\<And>G T H U C P Q. R H U P Q \<Longrightarrow> ri_ctx_wf G T C H U \<Longrightarrow> R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
    and ex: "\<And>G T H P Q. ext_flag \<Longrightarrow> R G T P Q \<Longrightarrow> finite (dom H) \<Longrightarrow> ri_ctx_extends G H \<Longrightarrow> R H T P Q"
  shows "ri_weak_family k ext_flag R"
  unfolding ri_weak_family_def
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
  fix G T P Q P' assume r: "R G T P Q" and e: "ri_red k G T P P'"
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q'" by (rule re, rule r, rule e)
next
  fix G T P Q a assume r: "R G T P Q" and b: "ri_barb G T P a"
  show "ri_weak_barb k G T Q a" by (rule ba, rule r, rule b)
next
  fix G T H U C P Q assume r: "R H U P Q" and c: "ri_ctx_wf G T C H U"
  show "R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)" by (rule co, rule r, rule c)
next
  fix G T H P Q assume flag: ext_flag and r: "R G T P Q" and fh: "finite (dom H)" and e: "ri_ctx_extends G H"
  show "R H T P Q" by (rule ex, rule flag, rule r, rule fh, rule e)
qed

text \<open>Project one clause at a time and specialize its HOL quantifiers
  explicitly. No automatic search over the entire family definition.\<close>
lemma ri_family_typed:
  assumes fam: "ri_weak_family k ext_flag R"
    and rel: "R G T P Q"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
proof -
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF rel]
  show ?thesis by (fact result)
qed

lemma ri_family_sym:
  assumes fam: "ri_weak_family k ext_flag R"
    and rel: "R G T P Q"
  shows "R G T Q P"
proof -
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF rel]
  show ?thesis by (fact result)
qed

lemma ri_family_red:
  assumes fam: "ri_weak_family k ext_flag R"
    and rel: "R G T P Q"
    and red: "ri_red k G T P P'"
  shows "\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q'"
proof -
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q], THEN spec[where x=P']]
  note result = point[THEN mp, OF rel, THEN mp, OF red]
  show ?thesis by (fact result)
qed

lemma ri_family_barb:
  assumes fam: "ri_weak_family k ext_flag R"
    and rel: "R G T P Q"
    and b: "ri_barb G T P a"
  shows "ri_weak_barb k G T Q a"
proof -
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q], THEN spec[where x=a]]
  note result = point[THEN mp, OF rel, THEN mp, OF b]
  show ?thesis by (fact result)
qed

lemma ri_family_ctx:
  assumes fam: "ri_weak_family k ext_flag R"
    and rel: "R H U P Q"
    and c: "ri_ctx_wf G T C H U"
  shows "R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
proof -
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=H], THEN spec[where x=U], THEN spec[where x=C], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF rel, THEN mp, OF c]
  show ?thesis by (fact result)
qed

lemma ri_family_ext:
  assumes fam: "ri_weak_family k ext_flag R"
    and flag: "ext_flag"
    and rel: "R G T P Q"
    and fh: "finite (dom H)"
    and ext: "ri_ctx_extends G H"
  shows "R H T P Q"
proof -
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note enabled = clause[THEN mp, OF flag]
  note point = enabled[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=H], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF rel, THEN mp, OF fh, THEN mp, OF ext]
  show ?thesis by (fact result)
qed

text \<open>Weak matching of a given finite path, without inserting structural
  congruence as a silent transition.\<close>
lemma ri_family_star:
  assumes fam: "ri_weak_family k ext_flag R" and r: "ri_red_star k G T P P'" and rel: "R G T P Q"
  shows "\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q'"
  using r
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x=Q], rule conjI, rule rtranclp.rtrancl_refl, rule rel)
next
  case (step X Y)
  from step.IH obtain Z where path: "ri_red_star k G T Q Z" and mid: "R G T X Z" by (elim exE conjE)
  have exists: "\<exists>W. ri_red_star k G T Z W \<and> R G T Y W"
    by (rule ri_family_red, rule fam, rule mid, rule step.hyps(2))
  from exists obtain W where tail: "ri_red_star k G T Z W" and endrel: "R G T Y W" by (elim exE conjE)
  have allpath: "ri_red_star k G T Q W" by (rule rtranclp_trans, rule path, rule tail)
  show ?case by (rule exI[where x=W], rule conjI, rule allpath, rule endrel)
qed

lemma ri_family_weak_barb:
  assumes fam: "ri_weak_family k ext_flag R" and rel: "R G T P Q" and b: "ri_weak_barb k G T P a"
  shows "ri_weak_barb k G T Q a"
proof -
  from b obtain X where p: "ri_red_star k G T P X" and hit: "ri_barb G T X a" by (rule ri_weak_barbE)
  have ex: "\<exists>Y. ri_red_star k G T Q Y \<and> R G T X Y"
    by (rule ri_family_star, rule fam, rule p, rule rel)
  from ex obtain Y where q: "ri_red_star k G T Q Y" and xy: "R G T X Y" by (elim exE conjE)
  have b': "ri_weak_barb k G T Y a" by (rule ri_family_barb, rule fam, rule xy, rule hit)
  show ?thesis by (rule ri_weak_barb_prepend[OF q b'])
qed

text \<open>The pointwise union over all admissible families is itself a
  family. The witness is a single family over ALL interfaces, not a
  separate relation chosen at each world.\<close>
definition ri_weak_equiv :: "ri_discipline \<Rightarrow> bool \<Rightarrow> 'd::fs ri_relation_family" where
  "ri_weak_equiv k ext_flag G T P Q \<longleftrightarrow> (\<exists>R. ri_weak_family k ext_flag R \<and> R G T P Q)"

abbreviation ri_wbc where "ri_wbc k \<equiv> ri_weak_equiv k False"
abbreviation ri_ewbc where "ri_ewbc k \<equiv> ri_weak_equiv k True"

lemma ri_weak_equivI:
  assumes fam: "ri_weak_family k ext_flag R" and rel: "R G T P Q"
  shows "ri_weak_equiv k ext_flag G T P Q"
  unfolding ri_weak_equiv_def by (rule exI[where x=R], rule conjI, rule fam, rule rel)
lemma ri_weak_equivE:
  assumes r: "ri_weak_equiv k ext_flag G T P Q"
  obtains R where "ri_weak_family k ext_flag R" "R G T P Q"
  using r unfolding ri_weak_equiv_def by (elim exE conjE) (rule that; assumption)

lemma ri_weak_equiv_family:
  "ri_weak_family k ext_flag (ri_weak_equiv k ext_flag)"
proof (rule ri_weak_familyI)
  fix G T P Q assume r: "ri_weak_equiv k ext_flag G T P Q"
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R G T P Q" by (rule ri_weak_equivE)
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q" by (rule ri_family_typed, rule f, rule e)
next
  fix G T P Q assume r: "ri_weak_equiv k ext_flag G T P Q"
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R G T P Q" by (rule ri_weak_equivE)
  show "ri_weak_equiv k ext_flag G T Q P"
    by (rule ri_weak_equivI[where R=R], rule f, rule ri_family_sym, rule f, rule e)
next
  fix G T P Q P' assume r: "ri_weak_equiv k ext_flag G T P Q" and red: "ri_red k G T P P'"
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R G T P Q" by (rule ri_weak_equivE)
  have ex: "\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q'" by (rule ri_family_red, rule f, rule e, rule red)
  from ex obtain Q' where path: "ri_red_star k G T Q Q'" and rel: "R G T P' Q'" by (elim exE conjE)
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_weak_equiv k ext_flag G T P' Q'"
    by (rule exI[where x=Q'], rule conjI, rule path, rule ri_weak_equivI[where R=R], rule f, rule rel)
next
  fix G T P Q a assume r: "ri_weak_equiv k ext_flag G T P Q" and b: "ri_barb G T P a"
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R G T P Q" by (rule ri_weak_equivE)
  show "ri_weak_barb k G T Q a" by (rule ri_family_barb, rule f, rule e, rule b)
next
  fix G T H U C P Q assume r: "ri_weak_equiv k ext_flag H U P Q" and c: "ri_ctx_wf G T C H U"
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R H U P Q" by (rule ri_weak_equivE)
  show "ri_weak_equiv k ext_flag G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
    by (rule ri_weak_equivI[where R=R], rule f, rule ri_family_ctx, rule f, rule e, rule c)
next
  fix G T H P Q assume flag: ext_flag and r: "ri_weak_equiv k ext_flag G T P Q"
    and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
  from r obtain R where f: "ri_weak_family k ext_flag R" and e: "R G T P Q" by (rule ri_weak_equivE)
  show "ri_weak_equiv k ext_flag H T P Q"
    by (rule ri_weak_equivI[where R=R], rule f, rule ri_family_ext, rule f, rule flag, rule e, rule fh, rule ext)
qed

lemma ri_sc_weak_family:
  "ri_weak_family k ext_flag ri_sc"
proof (rule ri_weak_familyI)
  fix G T P Q assume r: "ri_sc G T P Q"
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q" by (rule ri_sc_typed, rule r)
next
  fix G T P Q assume r: "ri_sc G T P Q"
  show "ri_sc G T Q P" by (rule ri_sc.SCSym, rule r)
next
  fix G T P Q P' assume r: "ri_sc G T P Q" and red: "ri_red k G T P P'"
  have wf: "ri_proc_wf G T P'" by (rule ri_red_subject, rule red)
  have ref: "ri_sc G T P' P'" by (rule ri_sc.SCRef, rule wf)
  have edge: "ri_red k G T Q P'" by (rule ri_red.RedCong, rule ri_sc.SCSym, rule r, rule red, rule ref)
  have path: "ri_red_star k G T Q P'" by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, rule edge)
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_sc G T P' Q'"
    by (rule exI[where x=P'], rule conjI, rule path, rule ref)
next
  fix G T P Q a assume r: "ri_sc G T P Q" and b: "ri_barb G T P a"
  show "ri_weak_barb k G T Q a" by (rule ri_barb_weak, rule ri_barb_sc, rule r, rule b)
next
  fix G T H U C P Q assume r: "ri_sc H U P Q" and c: "ri_ctx_wf G T C H U"
  show "ri_sc G T (ri_ctx_plug C P) (ri_ctx_plug C Q)" by (rule ri_ctx_plug_sc, rule c, rule r)
next
  fix G T H P Q assume flag: ext_flag and r: "ri_sc G T P Q" and fh: "finite (dom H)" and e: "ri_ctx_extends G H"
  have ft: "finite (dom T)" by (rule ri_sc_finite[THEN conjunct2], rule r)
  have et: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show "ri_sc H T P Q" by (rule ri_sc_weaken, rule r, rule fh, rule ft, rule e, rule et)
qed

lemma ri_sc_weak_equiv:
  assumes s: "ri_sc G T P Q"
  shows "ri_weak_equiv k ext_flag G T P Q"
  by (rule ri_weak_equivI[where R=ri_sc], rule ri_sc_weak_family, rule s)

lemma ri_weak_equiv_refl:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_weak_equiv k ext_flag G T P P"
  by (rule ri_sc_weak_equiv, rule ri_sc.SCRef, rule wf)

lemma ri_weak_equiv_sym:
  assumes r: "ri_weak_equiv k ext_flag G T P Q"
  shows "ri_weak_equiv k ext_flag G T Q P"
proof -
  note fam = ri_weak_equiv_family[where k=k and ext_flag=ext_flag]
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF r]
  show ?thesis by (fact result)
qed

lemma ri_ewbc_wbc:
  assumes r: "ri_ewbc k G T P Q"
  shows "ri_wbc k G T P Q"
proof -
  from r obtain R where f: "ri_weak_family k True R" and e: "R G T P Q" by (rule ri_weak_equivE)
  note clauses = f[unfolded ri_weak_family_def]
  note ty = clauses[THEN conjunct1]
  note sy = clauses[THEN conjunct2, THEN conjunct1]
  note re = clauses[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note ba = clauses[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note co = clauses[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  have f': "ri_weak_family k False R"
    unfolding ri_weak_family_def
  proof (intro conjI)
    show "\<forall>G T P Q. R G T P Q \<longrightarrow> ri_proc_wf G T P \<and> ri_proc_wf G T Q"
      by (fact ty)
    show "\<forall>G T P Q. R G T P Q \<longrightarrow> R G T Q P"
      by (fact sy)
    show "\<forall>G T P Q P'. R G T P Q \<longrightarrow> ri_red k G T P P' \<longrightarrow>
        (\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T P' Q')"
      by (fact re)
    show "\<forall>G T P Q a. R G T P Q \<longrightarrow> ri_barb G T P a \<longrightarrow> ri_weak_barb k G T Q a"
      by (fact ba)
    show "\<forall>G T H U C P Q. R H U P Q \<longrightarrow> ri_ctx_wf G T C H U \<longrightarrow>
        R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
      by (fact co)
    show "False \<longrightarrow> (\<forall>G T H P Q. R G T P Q \<longrightarrow> finite (dom H) \<longrightarrow>
        ri_ctx_extends G H \<longrightarrow> R H T P Q)"
    proof (rule impI)
      assume impossible: False
      from impossible show "\<forall>G T H P Q. R G T P Q \<longrightarrow> finite (dom H) \<longrightarrow>
          ri_ctx_extends G H \<longrightarrow> R H T P Q"
        by (rule FalseE)
    qed
  qed
  show ?thesis unfolding ri_weak_equiv_def
    by (rule exI[where x=R], rule conjI, rule f', rule e)
qed

end
