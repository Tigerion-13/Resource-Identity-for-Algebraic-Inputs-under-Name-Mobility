theory RI_Weak_Equivalence_Laws
  imports RI_Weak_Congruence
begin

text \<open>Self-composition of a symmetric family is symmetric, and the
  weak-path and reachable-barb transport lemmas close its two matching
  obligations. No transitivity of the greatest relation is assumed.\<close>
definition ri_family_square :: "'d::fs ri_relation_family \<Rightarrow> 'd ri_relation_family" where
  "ri_family_square R G T P Q \<longleftrightarrow> (\<exists>M. R G T P M \<and> R G T M Q)"

lemma ri_family_squareI:
  assumes l: "R G T P M" and r: "R G T M Q"
  shows "ri_family_square R G T P Q"
  unfolding ri_family_square_def by (rule exI[where x=M], rule conjI, rule l, rule r)
lemma ri_family_squareE:
  assumes r: "ri_family_square R G T P Q"
  obtains M where "R G T P M" "R G T M Q"
  using r unfolding ri_family_square_def by (elim exE conjE) (rule that; assumption)

lemma ri_family_square_closed:
  assumes fam: "ri_weak_family k ext_flag R"
  shows "ri_weak_family k ext_flag (ri_family_square R)"
proof (rule ri_weak_familyI)
  fix G T P Q assume r: "ri_family_square R G T P Q"
  from r obtain M where l: "R G T P M" and h: "R G T M Q" by (rule ri_family_squareE)
  have p: "ri_proc_wf G T P \<and> ri_proc_wf G T M" by (rule ri_family_typed, rule fam, rule l)
  have q: "ri_proc_wf G T M \<and> ri_proc_wf G T Q" by (rule ri_family_typed, rule fam, rule h)
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q" by (rule conjI, rule p[THEN conjunct1], rule q[THEN conjunct2])
next
  fix G T P Q assume r: "ri_family_square R G T P Q"
  from r obtain M where l: "R G T P M" and h: "R G T M Q" by (rule ri_family_squareE)
  have l': "R G T Q M" by (rule ri_family_sym, rule fam, rule h)
  have h': "R G T M P" by (rule ri_family_sym, rule fam, rule l)
  show "ri_family_square R G T Q P" by (rule ri_family_squareI, rule l', rule h')
next
  fix G T P Q P' assume r: "ri_family_square R G T P Q" and red: "ri_red k G T P P'"
  from r obtain M where l: "R G T P M" and h: "R G T M Q" by (rule ri_family_squareE)
  have ex1: "\<exists>M'. ri_red_star k G T M M' \<and> R G T P' M'" by (rule ri_family_red, rule fam, rule l, rule red)
  from ex1 obtain M' where pm: "ri_red_star k G T M M'" and lm: "R G T P' M'" by (elim exE conjE)
  have ex2: "\<exists>Q'. ri_red_star k G T Q Q' \<and> R G T M' Q'" by (rule ri_family_star, rule fam, rule pm, rule h)
  from ex2 obtain Q' where pq: "ri_red_star k G T Q Q'" and hm: "R G T M' Q'" by (elim exE conjE)
  have fin: "ri_family_square R G T P' Q'" by (rule ri_family_squareI, rule lm, rule hm)
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_family_square R G T P' Q'"
    by (rule exI[where x=Q'], rule conjI, rule pq, rule fin)
next
  fix G T P Q a assume r: "ri_family_square R G T P Q" and b: "ri_barb G T P a"
  from r obtain M where l: "R G T P M" and h: "R G T M Q" by (rule ri_family_squareE)
  have mid: "ri_weak_barb k G T M a" by (rule ri_family_barb, rule fam, rule l, rule b)
  show "ri_weak_barb k G T Q a" by (rule ri_family_weak_barb, rule fam, rule h, rule mid)
next
  fix G T H U C P Q assume r: "ri_family_square R H U P Q" and c: "ri_ctx_wf G T C H U"
  from r obtain M where l: "R H U P M" and h: "R H U M Q" by (rule ri_family_squareE)
  have l': "R G T (ri_ctx_plug C P) (ri_ctx_plug C M)" by (rule ri_family_ctx, rule fam, rule l, rule c)
  have h': "R G T (ri_ctx_plug C M) (ri_ctx_plug C Q)" by (rule ri_family_ctx, rule fam, rule h, rule c)
  show "ri_family_square R G T (ri_ctx_plug C P) (ri_ctx_plug C Q)" by (rule ri_family_squareI, rule l', rule h')
next
  fix G T H P Q assume flag: ext_flag and r: "ri_family_square R G T P Q"
    and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
  from r obtain M where l: "R G T P M" and h: "R G T M Q" by (rule ri_family_squareE)
  have l': "R H T P M" by (rule ri_family_ext, rule fam, rule flag, rule l, rule fh, rule ext)
  have h': "R H T M Q" by (rule ri_family_ext, rule fam, rule flag, rule h, rule fh, rule ext)
  show "ri_family_square R H T P Q" by (rule ri_family_squareI, rule l', rule h')
qed

lemma ri_weak_equiv_trans:
  assumes l: "ri_weak_equiv k ext_flag G T P M" and r: "ri_weak_equiv k ext_flag G T M Q"
  shows "ri_weak_equiv k ext_flag G T P Q"
proof -
  have sq: "ri_family_square (ri_weak_equiv k ext_flag) G T P Q" by (rule ri_family_squareI, rule l, rule r)
  have fam: "ri_weak_family k ext_flag (ri_family_square (ri_weak_equiv k ext_flag))"
    by (rule ri_family_square_closed, rule ri_weak_equiv_family)
  show ?thesis by (rule ri_weak_equivI, rule fam, rule sq)
qed

text \<open>Use the object-logic clauses of the greatest-family theorem.
  All universal arguments are specialized before implication elimination;
  no existential family witness or higher-order rule application is needed
  for these wrappers.\<close>
lemma ri_ewbc_public_extension:
  assumes r: "ri_ewbc k G T P Q"
    and fh: "finite (dom H)"
    and ext: "ri_ctx_extends G H"
  shows "ri_ewbc k H T P Q"
proof -
  note fam = ri_weak_equiv_family[where k=k and ext_flag=True]
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note enabled = clause[THEN mp, OF TrueI]
  note point = enabled[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=H], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF r, THEN mp, OF fh, THEN mp, OF ext]
  show ?thesis by (fact result)
qed

lemma ri_weak_equiv_ctx:
  assumes r: "ri_weak_equiv k ext_flag H U P Q"
    and c: "ri_ctx_wf G T C H U"
  shows "ri_weak_equiv k ext_flag G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
proof -
  note fam = ri_weak_equiv_family[where k=k and ext_flag=ext_flag]
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=H], THEN spec[where x=U], THEN spec[where x=C], THEN spec[where x=P], THEN spec[where x=Q]]
  note result = point[THEN mp, OF r, THEN mp, OF c]
  show ?thesis by (fact result)
qed

lemma ri_weak_equiv_red_step:
  assumes r: "ri_weak_equiv k ext_flag G T P Q"
    and red: "ri_red k G T P P'"
  shows "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_weak_equiv k ext_flag G T P' Q'"
proof -
  note fam = ri_weak_equiv_family[where k=k and ext_flag=ext_flag]
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q], THEN spec[where x=P']]
  note result = point[THEN mp, OF r, THEN mp, OF red]
  show ?thesis by (fact result)
qed

lemma ri_weak_equiv_barb_step:
  assumes r: "ri_weak_equiv k ext_flag G T P Q"
    and b: "ri_barb G T P a"
  shows "ri_weak_barb k G T Q a"
proof -
  note fam = ri_weak_equiv_family[where k=k and ext_flag=ext_flag]
  note clause = fam[unfolded ri_weak_family_def, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note point = clause[THEN spec[where x=G], THEN spec[where x=T], THEN spec[where x=P], THEN spec[where x=Q], THEN spec[where x=a]]
  note result = point[THEN mp, OF r, THEN mp, OF b]
  show ?thesis by (fact result)
qed

lemma ri_weak_equiv_star:
  assumes r: "ri_weak_equiv k ext_flag G T P Q" and path: "ri_red_star k G T P P'"
  shows "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_weak_equiv k ext_flag G T P' Q'"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x=Q], rule conjI, rule rtranclp.rtrancl_refl, fact r)
next
  case (step X Y)
  from step.IH obtain Z where run: "ri_red_star k G T Q Z"
    and mid: "ri_weak_equiv k ext_flag G T X Z" by (elim exE conjE)
  have ex: "\<exists>W. ri_red_star k G T Z W \<and> ri_weak_equiv k ext_flag G T Y W"
    by (rule ri_weak_equiv_red_step, fact mid, fact step.hyps(2))
  from ex obtain W where tail: "ri_red_star k G T Z W"
    and fin: "ri_weak_equiv k ext_flag G T Y W" by (elim exE conjE)
  have allpath: "ri_red_star k G T Q W" by (rule rtranclp_trans, fact run, fact tail)
  show ?case by (rule exI[where x=W], rule conjI, fact allpath, fact fin)
qed

lemma ri_weak_equiv_weak_barb_forward:
  assumes r: "ri_weak_equiv k ext_flag G T P Q" and b: "ri_weak_barb k G T P a"
  shows "ri_weak_barb k G T Q a"
proof -
  from b obtain X where path: "ri_red_star k G T P X" and hit: "ri_barb G T X a"
    by (rule ri_weak_barbE)
  have ex: "\<exists>Y. ri_red_star k G T Q Y \<and> ri_weak_equiv k ext_flag G T X Y"
    by (rule ri_weak_equiv_star, fact r, fact path)
  from ex obtain Y where run: "ri_red_star k G T Q Y"
    and rel: "ri_weak_equiv k ext_flag G T X Y" by (elim exE conjE)
  have obs: "ri_weak_barb k G T Y a" by (rule ri_weak_equiv_barb_step, fact rel, fact hit)
  show ?thesis by (rule ri_weak_barb_prepend, fact run, fact obs)
qed

lemma ri_weak_equiv_weak_barb_iff:
  assumes r: "ri_weak_equiv k ext_flag G T P Q"
  shows "ri_weak_barb k G T P a \<longleftrightarrow> ri_weak_barb k G T Q a"
proof (rule iffI)
  assume b: "ri_weak_barb k G T P a"
  show "ri_weak_barb k G T Q a" by (rule ri_weak_equiv_weak_barb_forward, fact r, fact b)
next
  assume b: "ri_weak_barb k G T Q a"
  have rev: "ri_weak_equiv k ext_flag G T Q P" by (rule ri_weak_equiv_sym, fact r)
  show "ri_weak_barb k G T P a" by (rule ri_weak_equiv_weak_barb_forward, fact rev, fact b)
qed

end
