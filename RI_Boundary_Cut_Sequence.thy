theory RI_Boundary_Cut_Sequence
  imports RI_Boundary_Cut_Alignment
begin

text \<open>Consume a fixed list of distinct physical addresses by zero
  replacement, without any intermediate SC or replication. Each step
  is a typed cut and the next address is still the original address.
  The ordered result is unique on the alpha quotient. Permutation of
  the list and transport of cuts through SC are separate obligations.\<close>

inductive ri_boundary_cuts :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_boundary_path list \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  BCNil: "ri_proc_wf G T P \<Longrightarrow> ri_boundary_cuts G T P [] P"
| BCCons: "ri_boundary_cut G T P i Q \<Longrightarrow> ri_boundary_cuts G T Q ps R \<Longrightarrow>
    ri_boundary_cuts G T P (i # ps) R"

lemma ri_boundary_cuts_typed:
  assumes h: "ri_boundary_cuts G T P ps Q"
  shows "ri_proc_wf G T Q"
  using h
proof (induction rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by (rule BCNil.hyps)
next
  case BCCons
  show ?case by (rule BCCons.IH)
qed

lemma ri_boundary_cuts_source:
  assumes h: "ri_boundary_cuts G T P ps Q"
  shows "ri_proc_wf G T P"
  using h
proof (induction rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by (rule BCNil.hyps)
next
  case BCCons
  show ?case by (rule ri_boundary_cut_source[OF BCCons.hyps(1)])
qed

lemma ri_boundary_cuts_positions:
  assumes h: "ri_boundary_cuts G T P ps Q"
  shows "ri_output_positions Q = ri_output_positions P - set ps"
  using h
proof (induction rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by simp
next
  case (BCCons G T P i Q ps R)
  note cut = ri_boundary_cut_positions[OF BCCons.hyps(1)]
  show ?case unfolding BCCons.IH cut by auto
qed

lemma ri_boundary_cuts_support:
  assumes h: "ri_boundary_cuts G T P ps Q"
  shows "supp Q \<subseteq> supp P"
  using h
proof (induction rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by (rule subset_refl)
next
  case BCCons
  show ?case by (rule subset_trans, rule BCCons.IH, rule ri_boundary_cut_support[OF BCCons.hyps(1)])
qed

lemma ri_boundary_cuts_total:
  assumes wf: "ri_proc_wf G T P" and dis: "distinct ps" and sub: "set ps \<subseteq> ri_output_positions P"
  shows "\<exists>Q. ri_boundary_cuts G T P ps Q"
  using wf dis sub
proof (induction ps arbitrary: P)
  case Nil
  show ?case by (rule exI[where x=P], rule ri_boundary_cuts.BCNil, rule Nil.prems(1))
next
  case (Cons i ps)
  have pos: "i \<in> ri_output_positions P" using Cons.prems(3) by auto
  obtain Q where cut: "ri_boundary_cut G T P i Q" using ri_boundary_cut_exists[OF Cons.prems(1) pos] by (elim exE)
  have wf: "ri_proc_wf G T Q" by (rule ri_boundary_cut_typed[OF cut])
  have di_tail: "distinct ps" using Cons.prems(2) by simp
  have no: "i \<notin> set ps" using Cons.prems(2) by simp
  have sub: "set ps \<subseteq> ri_output_positions P" using Cons.prems(3) by auto
  have sub': "set ps \<subseteq> ri_output_positions Q" unfolding ri_boundary_cut_positions[OF cut] using sub no by auto
  obtain R where tail: "ri_boundary_cuts G T Q ps R" using Cons.IH[OF wf di_tail sub'] by (elim exE)
  show ?case by (rule exI[where x=R], rule ri_boundary_cuts.BCCons[OF cut tail])
qed

lemma ri_boundary_cuts_nil_inv:
  assumes h: "ri_boundary_cuts G T P [] Q"
  shows "P = Q"
  using h by (cases rule: ri_boundary_cuts.cases) simp_all

lemma ri_boundary_cuts_cons_inv:
  assumes h: "ri_boundary_cuts G T P (i # ps) R"
  shows "\<exists>Q. ri_boundary_cut G T P i Q \<and> ri_boundary_cuts G T Q ps R"
  using h by (cases rule: ri_boundary_cuts.cases) auto

lemma ri_boundary_cuts_unique:
  assumes h: "ri_boundary_cuts G T P ps Q" and k: "ri_boundary_cuts H U P ps R"
  shows "Q = R"
  using h k
proof (induction arbitrary: R rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by (rule ri_boundary_cuts_nil_inv[OF BCNil.prems])
next
  case (BCCons G T P i Q ps S)
  obtain B where c: "ri_boundary_cut H U P i B" and r: "ri_boundary_cuts H U B ps R"
    using ri_boundary_cuts_cons_inv[OF BCCons.prems] by (elim exE conjE)
  have same: "B = Q" by (rule ri_boundary_cut_unique[OF c BCCons.hyps(1)])
  have r': "ri_boundary_cuts H U Q ps R" by (fact r[unfolded same])
  show ?case by (rule BCCons.IH[OF r'])
qed

lemma ri_boundary_cuts_exists_unique:
  assumes wf: "ri_proc_wf G T P" and di: "distinct ps" and sub: "set ps \<subseteq> ri_output_positions P"
  shows "\<exists>!Q. ri_boundary_cuts G T P ps Q"
proof -
  obtain Q where q: "ri_boundary_cuts G T P ps Q" using ri_boundary_cuts_total[OF wf di sub] by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Q])
    show "ri_boundary_cuts G T P ps Q" by (rule q)
    fix R assume r: "ri_boundary_cuts G T P ps R"
    show "R = Q" by (rule ri_boundary_cuts_unique[OF r q])
  qed
qed

text \<open>Small but actual SC residual at an algebraic output generator.
  It uses the same output slot on each side; no fresh output is chosen.
  The generic certificate induction (especially Trans and scope
  extrusion) is not claimed by this lemma.\<close>
lemma ri_boundary_cut_root:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPVOut a v)"
  shows "ri_boundary_cut G T (RIPVOut a v) [] RIPZero"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have c: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have p: "(RIPVOut a v :: 'd ri_proc) = ri_act_plug [] (RIPVOut a v)" by simp
  have z: "(RIPZero :: 'd ri_proc) = ri_act_plug [] RIPZero" by simp
  show ?thesis unfolding ri_boundary_cut_def
    by (rule exI[where x="[]"], rule exI[where x=G], rule exI[where x=T], rule exI[where x=a], rule exI[where x=v],
        rule conjI, rule c, rule conjI, rule wf, rule conjI, rule p, rule conjI, simp, rule z)
qed

lemma ri_boundary_algout_cut_residual:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPVOut a v)" "ri_proc_wf G T (RIPVOut a w)"
    and left: "ri_boundary_cut G T (RIPVOut a v) [] A" and right: "ri_boundary_cut G T (RIPVOut a w) [] B"
  shows "ri_sc G T A B"
proof -
  have l: "A = RIPZero" by (rule ri_boundary_cut_unique[OF left ri_boundary_cut_root[OF wf(1)]])
  have r: "B = RIPZero" by (rule ri_boundary_cut_unique[OF right ri_boundary_cut_root[OF wf(2)]])
  have z: "ri_proc_wf G T RIPZero" by (rule ri_boundary_cut_typed[OF ri_boundary_cut_root[OF wf(1)]])
  show ?thesis unfolding l r by (rule ri_sc.SCRef[OF z])
qed


text \<open>Regression: removing one of two identical outputs preserves
  the other physical slot; their erased alpha classes are different
  even though a subsequent SC can exchange them.\<close>
lemma ri_boundary_equal_outputs_distinct_cuts:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPVOut a v)"
  shows "ri_boundary_cut G T (RIPPar (RIPVOut a v) (RIPVOut a v)) [RIBLeft]
      (RIPPar RIPZero (RIPVOut a v)) \<and>
    ri_boundary_cut G T (RIPPar (RIPVOut a v) (RIPVOut a v)) [RIBRight]
      (RIPPar (RIPVOut a v) RIPZero) \<and>
    (RIPPar RIPZero (RIPVOut a v) :: 'd ri_proc) \<noteq> RIPPar (RIPVOut a v) RIPZero"
proof -
  let ?O = "(RIPVOut a v :: 'd ri_proc)"
  let ?L = "[RIAParL ?O]"
  let ?R = "[RIAParR ?O]"
  note fin = ri_proc_wf_finite[OF wf]
  have hole: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have lc: "ri_act_wf G T ?L G T" by (rule ri_act_wf.ALeft[OF hole wf])
  have rc: "ri_act_wf G T ?R G T" by (rule ri_act_wf.ARight[OF wf hole])
  have l: "ri_boundary_cut G T (RIPPar ?O ?O) [RIBLeft] (RIPPar RIPZero ?O)"
    unfolding ri_boundary_cut_def
    by (rule exI[where x="?L"], rule exI[where x=G], rule exI[where x=T], rule exI[where x=a], rule exI[where x=v],
      rule conjI, rule lc, rule conjI, rule wf, simp)
  have r: "ri_boundary_cut G T (RIPPar ?O ?O) [RIBRight] (RIPPar ?O RIPZero)"
    unfolding ri_boundary_cut_def
    by (rule exI[where x="?R"], rule exI[where x=G], rule exI[where x=T], rule exI[where x=a], rule exI[where x=v],
      rule conjI, rule rc, rule conjI, rule wf, simp)
  have ne: "RIPPar RIPZero ?O \<noteq> RIPPar ?O RIPZero" by (simp add: ri_proc.eq_iff)
  show ?thesis by (rule conjI, rule l, rule conjI, rule r, rule ne)
qed

end
