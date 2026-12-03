theory RI_Causal_Joint_Cut_Sequence
  imports RI_Causal_Joint_Cut_Context
begin

theorem ri_sc_route_joint_cut_square:
  assumes h: "ri_sc_route G T P Q c M"
  shows "ri_joint_cut_square G T P Q c M"
  using h
proof (induction rule: ri_sc_route.induct)
  case SCRef
  show ?case by (rule ri_joint_cut_square_ref[OF SCRef.hyps])
next
  case SCSym
  show ?case by (rule ri_joint_cut_square_sym[OF SCSym.IH])
next
  case SCTrans
  show ?case by (rule ri_joint_cut_square_trans[OF SCTrans.hyps(1,2) SCTrans.IH(1,2)])
next
  case SCParUnit
  show ?case by (rule ri_joint_cut_square_parunit[OF SCParUnit.hyps])
next
  case SCParComm
  show ?case by (rule ri_joint_cut_square_parcomm[OF SCParComm.hyps])
next
  case SCParAssoc
  show ?case by (rule ri_joint_cut_square_parassoc[OF SCParAssoc.hyps])
next
  case SCNewUnit
  show ?case by (rule ri_joint_cut_square_empty)
next
  case SCNewComm
  show ?case by (rule ri_joint_cut_square_newcomm[OF SCNewComm.hyps])
next
  case SCExtr
  show ?case by (rule ri_joint_cut_square_extr[OF SCExtr.hyps])
next
  case SCAlgOut
  show ?case by (rule ri_joint_cut_square_algout, fact SCAlgOut.hyps(3), fact SCAlgOut.hyps(4))
next
  case SCAlgNGuard
  show ?case by (rule ri_joint_cut_square_empty)
next
  case SCAlgVGuard
  show ?case by (rule ri_joint_cut_square_empty)
next
  case SCPar
  show ?case by (rule ri_joint_cut_square_par[OF SCPar.hyps(1,2) SCPar.IH(1,2)])
next
  case SCRep
  show ?case by (rule ri_joint_cut_square_empty)
next
  case SCNew
  show ?case by (rule ri_joint_cut_square_new[OF SCNew.IH SCNew.hyps(1,2,3)])
next
  case SCNIn
  show ?case by (rule ri_joint_cut_square_empty)
next
  case SCVIn
  show ?case by (rule ri_joint_cut_square_empty)
next
  case SCNGuard
  show ?case by (rule ri_joint_cut_square_empty)
next
  case SCVGuard
  show ?case by (rule ri_joint_cut_square_empty)
qed


lemma ri_sc_route_joint_cut_residual:
  assumes h: "ri_sc_route G T P Q c M" and ij: "(i,j) \<in> M"
    and l: "ri_boundary_cut G T P i A" and r: "ri_boundary_cut G T Q j B"
  shows "\<exists>d. ri_sc_route G T A B d (M - {(i,j)}) \<and> ri_prefix_agree c d"
proof -
  obtain A' B' d where a: "ri_boundary_cut G T P i A'" and b: "ri_boundary_cut G T Q j B'"
    and sc: "ri_sc_route G T A' B' d (M - {(i,j)})" and keep: "ri_prefix_agree c d"
    using ri_joint_cut_squareD[OF ri_sc_route_joint_cut_square[OF h] ij] by (elim exE conjE)
  have ea: "A' = A" by (rule ri_boundary_cut_unique[OF a l])
  have eb: "B' = B" by (rule ri_boundary_cut_unique[OF b r])
  show ?thesis by (rule exI[where x=d], rule conjI, fact sc[unfolded ea eb], fact keep)
qed

theorem ri_sc_route_joint_cuts_exists:
  fixes ps :: "(ri_boundary_path \<times> ri_boundary_path) list"
  assumes h: "ri_sc_route G T P Q c M"
    and di: "distinct ps" and sub: "set ps \<subseteq> M"
  shows "\<exists>A B d. ri_boundary_cuts G T P (map fst ps) A \<and>
    ri_boundary_cuts G T Q (map snd ps) B \<and> ri_sc_route G T A B d (M - set ps) \<and> ri_prefix_agree c d"
  using h di sub
proof (induction ps arbitrary: P Q c M)
  case Nil
  note wf = ri_sc_typed[OF ri_sc_route_forget[OF Nil.prems(1)]]
  have l: "ri_boundary_cuts G T P [] P" by (rule ri_boundary_cuts.BCNil, rule wf[THEN conjunct1])
  have r: "ri_boundary_cuts G T Q [] Q" by (rule ri_boundary_cuts.BCNil, rule wf[THEN conjunct2])
  show ?case by (simp only: list.map list.set Diff_empty, rule exI[where x=P], rule exI[where x=Q],
      rule exI[where x=c], rule conjI, rule l, rule conjI, rule r, rule conjI, rule Nil.prems(1), rule ri_prefix_agree_refl)
next
  case (Cons e ps)
  obtain i j where e: "e = (i,j)" by (cases e) simp
  have mem: "(i,j) \<in> M" using Cons.prems(3) unfolding e by auto
  obtain A B d where l: "ri_boundary_cut G T P i A" and r: "ri_boundary_cut G T Q j B"
    and sc: "ri_sc_route G T A B d (M - {(i,j)})" and keep: "ri_prefix_agree c d"
    using ri_joint_cut_squareD[OF ri_sc_route_joint_cut_square[OF Cons.prems(1)] mem] by (elim exE conjE)
  have tail: "distinct ps" using Cons.prems(2) by simp
  have sub': "set ps \<subseteq> M - {(i,j)}" using Cons.prems(2,3) unfolding e by auto
  obtain A' B' d' where a: "ri_boundary_cuts G T A (map fst ps) A'"
    and b: "ri_boundary_cuts G T B (map snd ps) B'"
    and sc': "ri_sc_route G T A' B' d' ((M - {(i,j)}) - set ps)" and keep': "ri_prefix_agree d d'"
    using Cons.IH[OF sc tail sub'] by (elim exE conjE)
  have ca: "ri_boundary_cuts G T P (map fst (e # ps)) A'"
    unfolding e by (simp only: list.map fst_conv, rule ri_boundary_cuts.BCCons[OF l a])
  have cb: "ri_boundary_cuts G T Q (map snd (e # ps)) B'"
    unfolding e by (simp only: list.map snd_conv, rule ri_boundary_cuts.BCCons[OF r b])
  have eq: "(M - {(i,j)}) - set ps = M - set (e # ps)" unfolding e by auto
  have res: "ri_sc_route G T A' B' d' (M - set (e # ps))" by (fact sc'[unfolded eq])
  show ?case by (rule exI, rule exI, rule exI, rule conjI, rule ca, rule conjI, rule cb, rule conjI, rule res, rule ri_prefix_agree_trans, fact keep, fact keep')
qed

lemma ri_sc_route_joint_cuts_residual:
  fixes ps :: "(ri_boundary_path \<times> ri_boundary_path) list"
  assumes h: "ri_sc_route G T P Q c M" and di: "distinct ps" and sub: "set ps \<subseteq> M"
    and l: "ri_boundary_cuts G T P (map fst ps) A" and r: "ri_boundary_cuts G T Q (map snd ps) B"
  shows "\<exists>d. ri_sc_route G T A B d (M - set ps) \<and> ri_prefix_agree c d"
proof -
  obtain A' B' d where a: "ri_boundary_cuts G T P (map fst ps) A'"
    and b: "ri_boundary_cuts G T Q (map snd ps) B'"
    and sc: "ri_sc_route G T A' B' d (M - set ps)" and keep: "ri_prefix_agree c d"
    using ri_sc_route_joint_cuts_exists[OF h di sub] by (elim exE conjE)
  have ea: "A' = A" by (rule ri_boundary_cuts_unique[OF a l])
  have eb: "B' = B" by (rule ri_boundary_cuts_unique[OF b r])
  show ?thesis by (rule exI[where x=d], rule conjI, fact sc[unfolded ea eb], fact keep)
qed


end
