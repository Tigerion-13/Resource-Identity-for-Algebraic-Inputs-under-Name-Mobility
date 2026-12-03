theory RI_Causal_All_Cuts
imports RI_Causal_All_Cut
begin

inductive ri_all_cuts :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_boundary_path list \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  BCNil: "ri_proc_wf G T P \<Longrightarrow> ri_all_cuts G T P [] P"
| BCCons: "ri_all_cut G T P i Q \<Longrightarrow> ri_all_cuts G T Q ps R \<Longrightarrow>
    ri_all_cuts G T P (i # ps) R"

lemma ri_all_cuts_typed:
  assumes h: "ri_all_cuts G T P ps Q"
  shows "ri_proc_wf G T Q"
  using h
proof (induction rule: ri_all_cuts.induct)
  case BCNil
  show ?case by (rule BCNil.hyps)
next
  case BCCons
  show ?case by (rule BCCons.IH)
qed

lemma ri_all_cuts_source:
  assumes h: "ri_all_cuts G T P ps Q"
  shows "ri_proc_wf G T P"
  using h
proof (induction rule: ri_all_cuts.induct)
  case BCNil
  show ?case by (rule BCNil.hyps)
next
  case BCCons
  show ?case by (rule ri_all_cut_source[OF BCCons.hyps(1)])
qed

lemma ri_all_cuts_positions:
  assumes h: "ri_all_cuts G T P ps Q"
  shows "ri_all_positions Q = ri_all_positions P - set ps"
  using h
proof (induction rule: ri_all_cuts.induct)
  case BCNil
  show ?case by simp
next
  case (BCCons G T P i Q ps R)
  note cut = ri_all_cut_positions[OF BCCons.hyps(1)]
  show ?case unfolding BCCons.IH cut by auto
qed

lemma ri_all_cuts_support:
  assumes h: "ri_all_cuts G T P ps Q"
  shows "supp Q \<subseteq> supp P"
  using h
proof (induction rule: ri_all_cuts.induct)
  case BCNil
  show ?case by (rule subset_refl)
next
  case BCCons
  show ?case by (rule subset_trans, rule BCCons.IH, rule ri_all_cut_support[OF BCCons.hyps(1)])
qed

lemma ri_all_cuts_total:
  assumes wf: "ri_proc_wf G T P" and dis: "distinct ps" and sub: "set ps \<subseteq> ri_all_positions P"
  shows "\<exists>Q. ri_all_cuts G T P ps Q"
  using wf dis sub
proof (induction ps arbitrary: P)
  case Nil
  show ?case by (rule exI[where x=P], rule ri_all_cuts.BCNil, rule Nil.prems(1))
next
  case (Cons i ps)
  have pos: "i \<in> ri_all_positions P" using Cons.prems(3) by auto
  obtain Q where cut: "ri_all_cut G T P i Q" using ri_all_cut_exists[OF Cons.prems(1) pos] by (elim exE)
  have wf: "ri_proc_wf G T Q" by (rule ri_all_cut_typed[OF cut])
  have di_tail: "distinct ps" using Cons.prems(2) by simp
  have no: "i \<notin> set ps" using Cons.prems(2) by simp
  have sub: "set ps \<subseteq> ri_all_positions P" using Cons.prems(3) by auto
  have sub': "set ps \<subseteq> ri_all_positions Q" unfolding ri_all_cut_positions[OF cut] using sub no by auto
  obtain R where tail: "ri_all_cuts G T Q ps R" using Cons.IH[OF wf di_tail sub'] by (elim exE)
  show ?case by (rule exI[where x=R], rule ri_all_cuts.BCCons[OF cut tail])
qed

lemma ri_all_cuts_nil_inv:
  assumes h: "ri_all_cuts G T P [] Q"
  shows "P = Q"
  using h by (cases rule: ri_all_cuts.cases) simp_all

lemma ri_all_cuts_cons_inv:
  assumes h: "ri_all_cuts G T P (i # ps) R"
  shows "\<exists>Q. ri_all_cut G T P i Q \<and> ri_all_cuts G T Q ps R"
  using h by (cases rule: ri_all_cuts.cases) auto

lemma ri_all_cuts_unique:
  assumes h: "ri_all_cuts G T P ps Q" and k: "ri_all_cuts H U P ps R"
  shows "Q = R"
  using h k
proof (induction arbitrary: R rule: ri_all_cuts.induct)
  case BCNil
  show ?case by (rule ri_all_cuts_nil_inv[OF BCNil.prems])
next
  case (BCCons G T P i Q ps S)
  obtain B where c: "ri_all_cut H U P i B" and r: "ri_all_cuts H U B ps R"
    using ri_all_cuts_cons_inv[OF BCCons.prems] by (elim exE conjE)
  have same: "B = Q" by (rule ri_all_cut_unique[OF c BCCons.hyps(1)])
  have r': "ri_all_cuts H U Q ps R" by (fact r[unfolded same])
  show ?case by (rule BCCons.IH[OF r'])
qed

lemma ri_all_cuts_exists_unique:
  assumes wf: "ri_proc_wf G T P" and di: "distinct ps" and sub: "set ps \<subseteq> ri_all_positions P"
  shows "\<exists>!Q. ri_all_cuts G T P ps Q"
proof -
  obtain Q where q: "ri_all_cuts G T P ps Q" using ri_all_cuts_total[OF wf di sub] by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Q])
    show "ri_all_cuts G T P ps Q" by (rule q)
    fix R assume r: "ri_all_cuts G T P ps R"
    show "R = Q" by (rule ri_all_cuts_unique[OF r q])
  qed
qed


end
