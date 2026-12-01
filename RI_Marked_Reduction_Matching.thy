theory RI_Marked_Reduction_Matching
  imports RI_Marked_Act_Alignment RI_Reduction_Exposure RI_Weak_Equivalence_Laws
begin

text \<open>SC-saturated paired replacement, a proof relation on original
processes. All reductions below are original reductions, not SC steps.
The exposure theorem supplies the actual primitive and typed hole of a
single reduction. We do not assert a bijection of derivation IDs.\<close>

definition ri_marked_sat where
  "ri_marked_sat k G T P Q \<longleftrightarrow>
    (\<exists>X Y. ri_sc G T P X \<and> ri_marked k G T X Y \<and> ri_sc G T Y Q)"

lemma ri_marked_satI:
  assumes l: "ri_sc G T P X" and m: "ri_marked k G T X Y" and r: "ri_sc G T Y Q"
  shows "ri_marked_sat k G T P Q"
  unfolding ri_marked_sat_def
  by (rule exI[where x=X], rule exI[where x=Y], rule conjI, rule l, rule conjI, rule m, rule r)

lemma ri_marked_satE:
  assumes m: "ri_marked_sat k G T P Q"
  obtains X Y where "ri_sc G T P X" "ri_marked k G T X Y" "ri_sc G T Y Q"
  using m unfolding ri_marked_sat_def by (elim exE conjE) (rule that; assumption)

lemma ri_marked_sat_base:
  assumes m: "ri_marked k G T P Q"
  shows "ri_marked_sat k G T P Q"
  by (rule ri_marked_satI[where X=P and Y=Q], rule ri_sc.SCRef, rule ri_marked_source, rule m, rule m,
      rule ri_sc.SCRef, rule ri_marked_target, rule m)

lemma ri_marked_sat_typed:
  assumes m: "ri_marked_sat k G T P Q"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
proof -
  from m obtain X Y where l: "ri_sc G T P X" and h: "ri_marked k G T X Y" and r: "ri_sc G T Y Q"
    by (rule ri_marked_satE)
  show ?thesis by (rule conjI, rule ri_sc_source, rule l, rule ri_sc_target, rule r)
qed

lemma ri_marked_sat_sym:
  assumes m: "ri_marked_sat k G T P Q"
  shows "ri_marked_sat k G T Q P"
proof -
  from m obtain X Y where l: "ri_sc G T P X" and h: "ri_marked k G T X Y" and r: "ri_sc G T Y Q"
    by (rule ri_marked_satE)
  show ?thesis by (rule ri_marked_satI[where X=Y and Y=X], rule ri_sc.SCSym, rule r, rule ri_marked_sym, rule h, rule ri_sc.SCSym, rule l)
qed

lemma ri_marked_sat_ctx:
  assumes m: "ri_marked_sat k H U P Q" and c: "ri_ctx_wf G T C H U"
  shows "ri_marked_sat k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
proof -
  from m obtain X Y where l: "ri_sc H U P X" and h: "ri_marked k H U X Y" and r: "ri_sc H U Y Q"
    by (rule ri_marked_satE)
  show ?thesis
    by (rule ri_marked_satI[where X="ri_ctx_plug C X" and Y="ri_ctx_plug C Y"],
        rule ri_ctx_plug_sc, rule c, rule l, rule ri_marked_ctx, rule c, rule h,
        rule ri_ctx_plug_sc, rule c, rule r)
qed

lemma ri_marked_sat_weaken:
  assumes m: "ri_marked_sat k G T P Q" and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
  shows "ri_marked_sat k H T P Q"
proof -
  from m obtain X Y where l: "ri_sc G T P X" and h: "ri_marked k G T X Y" and r: "ri_sc G T Y Q"
    by (rule ri_marked_satE)
  have ft: "finite (dom T)" by (rule ri_sc_finite[THEN conjunct2], rule l)
  have et: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show ?thesis
    by (rule ri_marked_satI[where X=X and Y=Y], rule ri_sc_weaken, rule l, rule fh, rule ft, rule ext, rule et,
        rule ri_marked_weaken, rule h, rule fh, rule ft, rule ext, rule et,
        rule ri_sc_weaken, rule r, rule fh, rule ft, rule ext, rule et)
qed

lemma ri_marked_sat_names:
  assumes m: "ri_marked_sat k G T P Q"
  shows "ri_proc_names P = ri_proc_names Q"
proof -
  from m obtain X Y where l: "ri_sc G T P X" and h: "ri_marked k G T X Y" and r: "ri_sc G T Y Q"
    by (rule ri_marked_satE)
  show ?thesis
    by (rule trans, rule ri_sc_names, rule l, rule trans, rule ri_marked_names, rule h, rule ri_sc_names, rule r)
qed

text \<open>Expose the comparison at a specified source SC endpoint, not
at an independently selected canonical presentation.\<close>
lemma ri_marked_sat_expose:
  assumes m: "ri_marked_sat k G T P Q" and pre: "ri_sc G T P L"
  obtains W where "ri_sc G T Q W" "ri_marked k G T L W"
proof -
  from m obtain X Y where l: "ri_sc G T P X" and h: "ri_marked k G T X Y" and r: "ri_sc G T Y Q"
    by (rule ri_marked_satE)
  have xl: "ri_sc G T X L" by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule l, rule pre)
  obtain W where yw: "ri_sc G T Y W" and lw: "ri_marked k G T L W"
    by (rule ri_marked_sc_square[where P=X and Q=L and A=Y], rule xl, rule h)
  have qw: "ri_sc G T Q W" by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule r, rule yw)
  show thesis by (rule that, rule qw, rule lw)
qed

text \<open>Full one-step matching. In particular all pre/post SC and
all surrounding active frames of the actual source exposure are used.
The paired spectators are retained across the primitive step.\<close>
lemma ri_marked_sat_red_match:
  assumes m: "ri_marked_sat k G T P Q" and red: "ri_red k G T P P'"
  shows "\<exists>Q'. ri_red k G T Q Q' \<and> ri_marked_sat k G T P' Q'"
proof -
  from red obtain C H U L R where c: "ri_act_wf G T C H U" and p: "ri_prim k H U L R"
    and pre: "ri_sc G T P (ri_act_plug C L)" and post: "ri_sc G T (ri_act_plug C R) P'"
    by (rule ri_red_single_primitive)
  obtain W where qw: "ri_sc G T Q W" and lw: "ri_marked k G T (ri_act_plug C L) W"
    by (rule ri_marked_sat_expose[where P=P and Q=Q and L="ri_act_plug C L"], rule m, rule pre)
  have al: "\<exists>C' Y. ri_paired_act k G T C C' H U \<and> W = ri_act_plug C' Y \<and> ri_marked k H U L Y"
    by (rule ri_marked_act_align, rule c, rule lw)
  from al obtain C' Y where pc: "ri_paired_act k G T C C' H U" and eq: "W = ri_act_plug C' Y"
    and ly: "ri_marked k H U L Y" by (elim exE conjE)
  have ex: "\<exists>B M. ri_prim k H U Y B \<and> ri_sc H U R M \<and> ri_marked k H U M B"
    by (rule ri_marked_prim_match, rule p, rule ly)
  from ex obtain B M where pb: "ri_prim k H U Y B" and rm: "ri_sc H U R M"
    and mb: "ri_marked k H U M B" by (elim exE conjE)
  have c': "ri_act_wf G T C' H U" by (rule ri_paired_act_typed[THEN conjunct2], rule pc)
  have qpre: "ri_sc G T Q (ri_act_plug C' Y)" by (fact qw[unfolded eq])
  have step: "ri_red k G T (ri_act_plug C' Y) (ri_act_plug C' B)"
    by (rule ri_act_plug_red, rule c', rule ri_red.Prim, rule pb)
  have rr: "ri_sc G T (ri_act_plug C' B) (ri_act_plug C' B)" by (rule ri_sc.SCRef, rule ri_red_subject, rule step)
  have qred: "ri_red k G T Q (ri_act_plug C' B)" by (rule ri_red.RedCong, rule qpre, rule step, rule rr)
  have pm: "ri_sc G T P' (ri_act_plug C M)"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule post, rule ri_act_plug_sc, rule c, rule rm)
  have rel: "ri_marked k G T (ri_act_plug C M) (ri_act_plug C' B)" by (rule ri_paired_act_plug, rule pc, rule mb)
  have result: "ri_marked_sat k G T P' (ri_act_plug C' B)"
    by (rule ri_marked_satI[where X="ri_act_plug C M" and Y="ri_act_plug C' B"], rule pm, rule rel, rule rr)
  show ?thesis by (rule exI[where x="ri_act_plug C' B"], rule conjI, rule qred, rule result)
qed

lemma ri_marked_red_match:
  assumes m: "ri_marked k G T P Q" and red: "ri_red k G T P P'"
  shows "\<exists>Q'. ri_red k G T Q Q' \<and> ri_marked_sat k G T P' Q'"
  by (rule ri_marked_sat_red_match, rule ri_marked_sat_base, rule m, rule red)

end
