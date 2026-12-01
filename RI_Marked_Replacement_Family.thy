theory RI_Marked_Replacement_Family
  imports RI_Marked_Reduction_Matching
begin

lemma ri_marked_output_rigid:
  assumes m: "ri_marked k G T L R" and o: "ri_output_on a L"
  shows "R = L"
proof -
  have forms: "(\<exists>b. L = RIPNOut a b) \<or> (\<exists>v. L = RIPVOut a v)"
    by (fact o[unfolded ri_output_on_def])
  from forms show ?thesis
  proof (rule disjE)
    assume ex: "\<exists>b. L = RIPNOut a b"
    from ex obtain b where l: "L = RIPNOut a b" by (elim exE)
    have eq: "R = RIPNOut a b" by (rule ri_marked_nout_inv, rule m[unfolded l])
    show "R = L" unfolding l by (fact eq)
  next
    assume ex: "\<exists>v. L = RIPVOut a v"
    from ex obtain v where l: "L = RIPVOut a v" by (elim exE)
    have eq: "R = RIPVOut a v" by (rule ri_marked_vout_inv, rule m[unfolded l])
    show "R = L" unfolding l by (fact eq)
  qed
qed

lemma ri_marked_sat_barb:
  assumes m: "ri_marked_sat k G T P Q" and b: "ri_barb G T P a"
  shows "ri_barb G T Q a"
proof -
  from b obtain C H U L where pub: "a \<in> dom G" and c: "ri_act_wf G T C H U"
    and wf: "ri_proc_wf H U L" and o: "ri_output_on a L"
    and pre: "ri_sc G T P (ri_act_plug C L)" and free: "a \<in> ri_proc_names (ri_act_plug C L)"
    by (rule ri_barbE)
  obtain W where qw: "ri_sc G T Q W" and lw: "ri_marked k G T (ri_act_plug C L) W"
    by (rule ri_marked_sat_expose[where P=P and Q=Q and L="ri_act_plug C L"], rule m, rule pre)
  have ex: "\<exists>C' Y. ri_paired_act k G T C C' H U \<and> W = ri_act_plug C' Y \<and> ri_marked k H U L Y"
    by (rule ri_marked_act_align, rule c, rule lw)
  from ex obtain C' Y where pc: "ri_paired_act k G T C C' H U" and eq: "W = ri_act_plug C' Y"
    and ly: "ri_marked k H U L Y" by (elim exE conjE)
  have yl: "Y = L" by (rule ri_marked_output_rigid, rule ly, rule o)
  have c': "ri_act_wf G T C' H U" by (rule ri_paired_act_typed[THEN conjunct2], rule pc)
  have qpre0: "ri_sc G T Q (ri_act_plug C' Y)" by (fact qw[unfolded eq])
  have qpre: "ri_sc G T Q (ri_act_plug C' L)" by (fact qpre0[unfolded yl])
  have ns: "ri_proc_names (ri_act_plug C L) = ri_proc_names W" by (rule ri_marked_names, rule lw)
  have fw: "a \<in> ri_proc_names W" by (fact free[unfolded ns])
  have fy: "a \<in> ri_proc_names (ri_act_plug C' Y)" by (fact fw[unfolded eq])
  have fl: "a \<in> ri_proc_names (ri_act_plug C' L)" by (fact fy[unfolded yl])
  show ?thesis by (rule ri_barbI[where A=C' and H=H and U=U and L=L], rule pub, rule c', rule wf, rule o, rule qpre, rule fl)
qed

text \<open>The relation already has the strong step and immediate barb
clauses; the following converts it into the existing weak-family API.
No appeal to the future LTS or to Theorem 3 is made.\<close>
lemma ri_marked_sat_weak_family:
  "ri_weak_family k ext_flag (ri_marked_sat k)"
proof (rule ri_weak_familyI)
  fix G T P Q assume m: "ri_marked_sat k G T P Q"
  show "ri_proc_wf G T P \<and> ri_proc_wf G T Q" by (rule ri_marked_sat_typed, rule m)
next
  fix G T P Q assume m: "ri_marked_sat k G T P Q"
  show "ri_marked_sat k G T Q P" by (rule ri_marked_sat_sym, rule m)
next
  fix G T P Q P' assume m: "ri_marked_sat k G T P Q" and red: "ri_red k G T P P'"
  have ex: "\<exists>Q'. ri_red k G T Q Q' \<and> ri_marked_sat k G T P' Q'"
    by (rule ri_marked_sat_red_match, rule m, rule red)
  from ex obtain Q' where q: "ri_red k G T Q Q'" and rel: "ri_marked_sat k G T P' Q'" by (elim exE conjE)
  have path: "ri_red_star k G T Q Q'" by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, rule q)
  show "\<exists>Q'. ri_red_star k G T Q Q' \<and> ri_marked_sat k G T P' Q'"
    by (rule exI[where x=Q'], rule conjI, rule path, rule rel)
next
  fix G T P Q a assume m: "ri_marked_sat k G T P Q" and b: "ri_barb G T P a"
  show "ri_weak_barb k G T Q a" by (rule ri_barb_weak, rule ri_marked_sat_barb, rule m, rule b)
next
  fix G T H U C P Q assume m: "ri_marked_sat k H U P Q" and c: "ri_ctx_wf G T C H U"
  show "ri_marked_sat k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
    by (rule ri_marked_sat_ctx, rule m, rule c)
next
  fix G T H P Q assume flag: ext_flag and m: "ri_marked_sat k G T P Q" and fh: "finite (dom H)" and ext: "ri_ctx_extends G H"
  show "ri_marked_sat k H T P Q" by (rule ri_marked_sat_weaken, rule m, rule fh, rule ext)
qed

lemma ri_marked_sat_ewbc:
  assumes m: "ri_marked_sat k G T P Q"
  shows "ri_ewbc k G T P Q"
  by (rule ri_weak_equivI[where R="ri_marked_sat k"], rule ri_marked_sat_weak_family, rule m)

lemma ri_marked_ewbc:
  assumes m: "ri_marked k G T P Q"
  shows "ri_ewbc k G T P Q"
  by (rule ri_marked_sat_ewbc, rule ri_marked_sat_base, rule m)

lemma ri_uniform_input_ewbc:
  assumes de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
    and iso: "ri_input_iso k e k f" and ext: "ri_ctx_extends G H"
    and fh: "finite (dom H)" and ft: "finite (dom T)" and fr: "x \<notin> dom T"
    and wf: "ri_proc_wf H (T(x := Some D)) P"
  shows "ri_ewbc k H T (RIPVIn e x P) (RIPVIn f x P)"
proof -
  have de': "ri_input_dim H e D" by (rule ri_input_dim_weaken, rule de, rule ext)
  have df': "ri_input_dim H f D" by (rule ri_input_dim_weaken, rule df, rule ext)
  have m: "ri_marked k H T (RIPVIn e x P) (RIPVIn f x P)"
    by (rule ri_marked.MVIn, rule fh, rule ft, rule de', rule df', rule fr, rule iso, rule ri_marked.MBase, rule wf)
  show ?thesis by (rule ri_marked_ewbc, rule m)
qed

end
