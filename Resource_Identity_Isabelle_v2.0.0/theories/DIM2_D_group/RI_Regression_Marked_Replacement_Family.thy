theory RI_Regression_Marked_Replacement_Family
  imports RI_Marked_Replacement_Closure
    RI_Regression_Fixed_Sync_Transport
begin

text \<open>Two independently related subtrees, one of which is replicated.
The displayed source reduction deliberately uses both pre and post SC;
the matching theorem must retain the related spectator as well.\<close>
lemma ri_marked_spawn_redcong_example:
  assumes p: "ri_marked k G T P Q" and s: "ri_marked k G T S V"
  shows "\<exists>Z. ri_red k G T (RIPPar V (RIPRep Q)) Z \<and>
    ri_marked_sat k G T (RIPPar S (RIPPar P (RIPRep P))) Z"
proof -
  have rep: "ri_marked k G T (RIPRep P) (RIPRep Q)" by (rule ri_marked.MRep, rule p)
  have m: "ri_marked k G T (RIPPar S (RIPRep P)) (RIPPar V (RIPRep Q))"
    by (rule ri_marked.MPar, rule s, rule rep)
  have sw: "ri_proc_wf G T S" by (rule ri_marked_source, rule s)
  have rp: "ri_proc_wf G T (RIPRep P)" by (rule ri_marked_source, rule rep)
  note fin = ri_proc_wf_finite[OF sw]
  have a: "ri_proc_wf G T (RIPPar S (RIPRep P))" by (rule ri_marked_source, rule m)
  have b: "ri_proc_wf G T (RIPPar (RIPRep P) S)"
    by (rule ri_proc_wf.WFPar, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule rp, rule sw)
  have pre: "ri_sc G T (RIPPar S (RIPRep P)) (RIPPar (RIPRep P) S)"
    by (rule ri_sc.SCParComm, rule a, rule b)
  have prim: "ri_prim k G T (RIPRep P) (RIPPar P (RIPRep P))"
    by (rule ri_marked_spawn_match(1), rule p)
  have step: "ri_red k G T (RIPPar (RIPRep P) S) (RIPPar (RIPPar P (RIPRep P)) S)"
    by (rule ri_red.ActLeft, rule ri_red.Prim, rule prim, rule sw)
  have mid: "ri_proc_wf G T (RIPPar P (RIPRep P))" by (rule ri_prim_typed[THEN conjunct2], rule prim)
  have dst: "ri_proc_wf G T (RIPPar S (RIPPar P (RIPRep P)))"
    by (rule ri_proc_wf.WFPar, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule sw, rule mid)
  have post: "ri_sc G T (RIPPar (RIPPar P (RIPRep P)) S) (RIPPar S (RIPPar P (RIPRep P)))"
    by (rule ri_sc.SCParComm, rule ri_red_subject, rule step, rule dst)
  have red: "ri_red k G T (RIPPar S (RIPRep P)) (RIPPar S (RIPPar P (RIPRep P)))"
    by (rule ri_red.RedCong, rule pre, rule step, rule post)
  show ?thesis by (rule ri_marked_red_match, rule m, rule red)
qed

lemma ri_double_neg_uniform_ewbc_example:
  assumes dim: "ri_input_dim G e D" and ext: "ri_ctx_extends G H"
    and fh: "finite (dom H)" and ft: "finite (dom T)" and fr: "x \<notin> dom T"
    and wf: "ri_proc_wf H (T(x := Some D)) P"
  shows "ri_ewbc k H T (RIPVIn e x P) (RIPVIn (RINeg (RINeg e)) x P)"
proof -
  have df: "ri_input_dim G (RINeg (RINeg e)) D" by (rule ri_input_dim.Neg, rule ri_input_dim.Neg, rule dim)
  show ?thesis by (rule ri_uniform_input_ewbc[where G=G and D=D], rule dim, rule df,
      rule ri_double_neg_input_iso, rule ext, rule fh, rule ft, rule fr, rule wf)
qed

end
