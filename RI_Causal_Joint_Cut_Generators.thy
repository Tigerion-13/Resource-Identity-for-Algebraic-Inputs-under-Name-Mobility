theory RI_Causal_Joint_Cut_Generators
  imports RI_Causal_Joint_Cut_Core
begin

lemma ri_joint_cut_square_parunit:
  fixes G :: "'d::fs ri_nctx"
  assumes wl: "ri_proc_wf G T (RIPPar P RIPZero)"
    and wr: "ri_proc_wf G T P"
  shows "ri_joint_cut_square G T (RIPPar P RIPZero) P (RIBCParUnit G T P) ((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions P))))"
proof (rule ri_joint_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions P)))"
  note left_parts = ri_completion_wf_par_components[OF wl]
  show "\<exists>A B c. ri_boundary_cut G T (RIPPar P RIPZero) i A \<and> ri_boundary_cut G T P j B \<and> ri_sc_route G T A B c (((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions P)))) - {(i,j)}) \<and> ri_prefix_agree (RIBCParUnit G T P) c"
  proof -
    note mem = ij
    obtain u where pos: "u \<in> ri_output_positions P" and ix: "i = [RIBLeft] @ u" and jx: "j = [] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_boundary_cut G T P u A" using ri_boundary_cut_exists[OF left_parts[THEN conjunct1] pos] by (elim exE)
    have cut_r: "ri_boundary_cut G T P u A" by (rule ri_boundary_cut_retype[OF cut wr])
    have left_cut_0: "ri_boundary_cut G T (RIPPar P RIPZero) ([RIBLeft] @ u) (RIPPar A RIPZero)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_left[OF cut left_parts[THEN conjunct2]])
    have lcut: "ri_boundary_cut G T (RIPPar P RIPZero) i (RIPPar A RIPZero)" unfolding ix by (fact left_cut_0)
    have rcut: "ri_boundary_cut G T P j A" unfolding jx append_Nil by (fact cut_r)
    note wla = ri_boundary_cut_typed[OF lcut]
    note wra = ri_boundary_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions A))) = ((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions P)))) - {(i,j)}"
      unfolding ri_boundary_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have rr: "ri_sc_route G T (RIPPar A RIPZero) A (RIBCParUnit G T A) (((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions P)))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule ri_sc_route.SCParUnit[OF wla wra])
    have keep: "ri_prefix_agree (RIBCParUnit G T P) (RIBCParUnit G T A)"
      unfolding ri_prefix_agree_def
    proof (intro allI impI)
      fix t assume tag: "t \<noteq> RITagVOut"
      note same = ri_prefix_cut_other_tag[OF cut tag]
      show "ri_prefix_route t (RIBCParUnit G T A) = ri_prefix_route t (RIBCParUnit G T P)"
        by (simp only: ri_prefix_route.simps same)
    qed
    show ?thesis by (rule exI, rule exI, rule exI[where x="RIBCParUnit G T A"],
        rule conjI, fact lcut, rule conjI, fact rcut, rule conjI, fact rr, fact keep)
  qed
qed

lemma ri_joint_cut_square_parcomm:
  fixes G :: "'d::fs ri_nctx"
  assumes wl: "ri_proc_wf G T (RIPPar P Q)"
    and wr: "ri_proc_wf G T (RIPPar Q P)"
  shows "ri_joint_cut_square G T (RIPPar P Q) (RIPPar Q P) (RIBCParComm G T P Q) ((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q)))))"
proof (rule ri_joint_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))"
  note left_parts = ri_completion_wf_par_components[OF wl]
  note right_parts = ri_completion_wf_par_components[OF wr]
  from ij show "\<exists>A B c. ri_boundary_cut G T (RIPPar P Q) i A \<and> ri_boundary_cut G T (RIPPar Q P) j B \<and> ri_sc_route G T A B c (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))) - {(i,j)}) \<and> ri_prefix_agree (RIBCParComm G T P Q) c"
  proof (elim UnE)
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P)))"
    obtain u where pos: "u \<in> ri_output_positions P" and ix: "i = [RIBLeft] @ u" and jx: "j = [RIBRight] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_boundary_cut G T P u A" using ri_boundary_cut_exists[OF left_parts[THEN conjunct1] pos] by (elim exE)
    have cut_r: "ri_boundary_cut G T P u A" by (rule ri_boundary_cut_retype[OF cut right_parts[THEN conjunct2]])
    have left_cut_0: "ri_boundary_cut G T (RIPPar P Q) ([RIBLeft] @ u) (RIPPar A Q)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_left[OF cut left_parts[THEN conjunct2]])
    have right_cut_0: "ri_boundary_cut G T (RIPPar Q P) ([RIBRight] @ u) (RIPPar Q A)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_right[OF cut_r right_parts[THEN conjunct1]])
    have lcut: "ri_boundary_cut G T (RIPPar P Q) i (RIPPar A Q)" unfolding ix by (fact left_cut_0)
    have rcut: "ri_boundary_cut G T (RIPPar Q P) j (RIPPar Q A)" unfolding jx by (fact right_cut_0)
    note wla = ri_boundary_cut_typed[OF lcut]
    note wra = ri_boundary_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions A))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q)))) = ((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))) - {(i,j)}"
      unfolding ri_boundary_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have rr: "ri_sc_route G T (RIPPar A Q) (RIPPar Q A) (RIBCParComm G T A Q) (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule ri_sc_route.SCParComm[OF wla wra])
    have keep: "ri_prefix_agree (RIBCParComm G T P Q) (RIBCParComm G T A Q)"
      unfolding ri_prefix_agree_def
    proof (intro allI impI)
      fix t assume tag: "t \<noteq> RITagVOut"
      note same = ri_prefix_cut_other_tag[OF cut tag]
      show "ri_prefix_route t (RIBCParComm G T A Q) = ri_prefix_route t (RIBCParComm G T P Q)"
        by (simp only: ri_prefix_route.simps same)
    qed
    show ?thesis by (rule exI, rule exI, rule exI[where x="RIBCParComm G T A Q"],
        rule conjI, fact lcut, rule conjI, fact rcut, rule conjI, fact rr, fact keep)
  next
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q)))"
    obtain u where pos: "u \<in> ri_output_positions Q" and ix: "i = [RIBRight] @ u" and jx: "j = [RIBLeft] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_boundary_cut G T Q u A" using ri_boundary_cut_exists[OF left_parts[THEN conjunct2] pos] by (elim exE)
    have cut_r: "ri_boundary_cut G T Q u A" by (rule ri_boundary_cut_retype[OF cut right_parts[THEN conjunct1]])
    have left_cut_0: "ri_boundary_cut G T (RIPPar P Q) ([RIBRight] @ u) (RIPPar P A)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_right[OF cut left_parts[THEN conjunct1]])
    have right_cut_0: "ri_boundary_cut G T (RIPPar Q P) ([RIBLeft] @ u) (RIPPar A P)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_left[OF cut_r right_parts[THEN conjunct2]])
    have lcut: "ri_boundary_cut G T (RIPPar P Q) i (RIPPar P A)" unfolding ix by (fact left_cut_0)
    have rcut: "ri_boundary_cut G T (RIPPar Q P) j (RIPPar A P)" unfolding jx by (fact right_cut_0)
    note wla = ri_boundary_cut_typed[OF lcut]
    note wra = ri_boundary_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions A)))) = ((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))) - {(i,j)}"
      unfolding ri_boundary_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have rr: "ri_sc_route G T (RIPPar P A) (RIPPar A P) (RIBCParComm G T P A) (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule ri_sc_route.SCParComm[OF wla wra])
    have keep: "ri_prefix_agree (RIBCParComm G T P Q) (RIBCParComm G T P A)"
      unfolding ri_prefix_agree_def
    proof (intro allI impI)
      fix t assume tag: "t \<noteq> RITagVOut"
      note same = ri_prefix_cut_other_tag[OF cut tag]
      show "ri_prefix_route t (RIBCParComm G T P A) = ri_prefix_route t (RIBCParComm G T P Q)"
        by (simp only: ri_prefix_route.simps same)
    qed
    show ?thesis by (rule exI, rule exI, rule exI[where x="RIBCParComm G T P A"],
        rule conjI, fact lcut, rule conjI, fact rcut, rule conjI, fact rr, fact keep)
  qed
qed

lemma ri_joint_cut_square_parassoc:
  fixes G :: "'d::fs ri_nctx"
  assumes wl: "ri_proc_wf G T (RIPPar (RIPPar P Q) R)"
    and wr: "ri_proc_wf G T (RIPPar P (RIPPar Q R))"
  shows "ri_joint_cut_square G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R)) (RIBCParAssoc G T P Q R) ((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R))))))"
proof (rule ri_joint_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))"
  note left_parts = ri_completion_wf_par_components[OF wl]
  note leftL_parts = ri_completion_wf_par_components[OF left_parts[THEN conjunct1]]
  note right_parts = ri_completion_wf_par_components[OF wr]
  note rightR_parts = ri_completion_wf_par_components[OF right_parts[THEN conjunct2]]
  from ij show "\<exists>A B c. ri_boundary_cut G T (RIPPar (RIPPar P Q) R) i A \<and> ri_boundary_cut G T (RIPPar P (RIPPar Q R)) j B \<and> ri_sc_route G T A B c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)}) \<and> ri_prefix_agree (RIBCParAssoc G T P Q R) c"
  proof (elim UnE)
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P)))"
    obtain u where pos: "u \<in> ri_output_positions P" and ix: "i = [RIBLeft, RIBLeft] @ u" and jx: "j = [RIBLeft] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_boundary_cut G T P u A" using ri_boundary_cut_exists[OF leftL_parts[THEN conjunct1] pos] by (elim exE)
    have cut_r: "ri_boundary_cut G T P u A" by (rule ri_boundary_cut_retype[OF cut right_parts[THEN conjunct1]])
    have left_cut_1: "ri_boundary_cut G T (RIPPar P Q) ([RIBLeft] @ u) (RIPPar A Q)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_left[OF cut leftL_parts[THEN conjunct2]])
    have left_cut_0: "ri_boundary_cut G T (RIPPar (RIPPar P Q) R) ([RIBLeft, RIBLeft] @ u) (RIPPar (RIPPar A Q) R)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_left[OF left_cut_1[unfolded append_Cons append_Nil] left_parts[THEN conjunct2]])
    have right_cut_0: "ri_boundary_cut G T (RIPPar P (RIPPar Q R)) ([RIBLeft] @ u) (RIPPar A (RIPPar Q R))"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_left[OF cut_r right_parts[THEN conjunct2]])
    have lcut: "ri_boundary_cut G T (RIPPar (RIPPar P Q) R) i (RIPPar (RIPPar A Q) R)" unfolding ix by (fact left_cut_0)
    have rcut: "ri_boundary_cut G T (RIPPar P (RIPPar Q R)) j (RIPPar A (RIPPar Q R))" unfolding jx by (fact right_cut_0)
    note wla = ri_boundary_cut_typed[OF lcut]
    note wra = ri_boundary_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions A))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R))))) = ((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)}"
      unfolding ri_boundary_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have rr: "ri_sc_route G T (RIPPar (RIPPar A Q) R) (RIPPar A (RIPPar Q R)) (RIBCParAssoc G T A Q R) (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule ri_sc_route.SCParAssoc[OF wla wra])
    have keep: "ri_prefix_agree (RIBCParAssoc G T P Q R) (RIBCParAssoc G T A Q R)"
      unfolding ri_prefix_agree_def
    proof (intro allI impI)
      fix t assume tag: "t \<noteq> RITagVOut"
      note same = ri_prefix_cut_other_tag[OF cut tag]
      show "ri_prefix_route t (RIBCParAssoc G T A Q R) = ri_prefix_route t (RIBCParAssoc G T P Q R)"
        by (simp only: ri_prefix_route.simps same)
    qed
    show ?thesis by (rule exI, rule exI, rule exI[where x="RIBCParAssoc G T A Q R"],
        rule conjI, fact lcut, rule conjI, fact rcut, rule conjI, fact rr, fact keep)
  next
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q)))"
    obtain u where pos: "u \<in> ri_output_positions Q" and ix: "i = [RIBLeft, RIBRight] @ u" and jx: "j = [RIBRight, RIBLeft] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_boundary_cut G T Q u A" using ri_boundary_cut_exists[OF leftL_parts[THEN conjunct2] pos] by (elim exE)
    have cut_r: "ri_boundary_cut G T Q u A" by (rule ri_boundary_cut_retype[OF cut rightR_parts[THEN conjunct1]])
    have left_cut_1: "ri_boundary_cut G T (RIPPar P Q) ([RIBRight] @ u) (RIPPar P A)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_right[OF cut leftL_parts[THEN conjunct1]])
    have left_cut_0: "ri_boundary_cut G T (RIPPar (RIPPar P Q) R) ([RIBLeft, RIBRight] @ u) (RIPPar (RIPPar P A) R)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_left[OF left_cut_1[unfolded append_Cons append_Nil] left_parts[THEN conjunct2]])
    have right_cut_1: "ri_boundary_cut G T (RIPPar Q R) ([RIBLeft] @ u) (RIPPar A R)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_left[OF cut_r rightR_parts[THEN conjunct2]])
    have right_cut_0: "ri_boundary_cut G T (RIPPar P (RIPPar Q R)) ([RIBRight, RIBLeft] @ u) (RIPPar P (RIPPar A R))"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_right[OF right_cut_1[unfolded append_Cons append_Nil] right_parts[THEN conjunct1]])
    have lcut: "ri_boundary_cut G T (RIPPar (RIPPar P Q) R) i (RIPPar (RIPPar P A) R)" unfolding ix by (fact left_cut_0)
    have rcut: "ri_boundary_cut G T (RIPPar P (RIPPar Q R)) j (RIPPar P (RIPPar A R))" unfolding jx by (fact right_cut_0)
    note wla = ri_boundary_cut_typed[OF lcut]
    note wra = ri_boundary_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions A))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R))))) = ((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)}"
      unfolding ri_boundary_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have rr: "ri_sc_route G T (RIPPar (RIPPar P A) R) (RIPPar P (RIPPar A R)) (RIBCParAssoc G T P A R) (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule ri_sc_route.SCParAssoc[OF wla wra])
    have keep: "ri_prefix_agree (RIBCParAssoc G T P Q R) (RIBCParAssoc G T P A R)"
      unfolding ri_prefix_agree_def
    proof (intro allI impI)
      fix t assume tag: "t \<noteq> RITagVOut"
      note same = ri_prefix_cut_other_tag[OF cut tag]
      show "ri_prefix_route t (RIBCParAssoc G T P A R) = ri_prefix_route t (RIBCParAssoc G T P Q R)"
        by (simp only: ri_prefix_route.simps same)
    qed
    show ?thesis by (rule exI, rule exI, rule exI[where x="RIBCParAssoc G T P A R"],
        rule conjI, fact lcut, rule conjI, fact rcut, rule conjI, fact rr, fact keep)
  next
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))"
    obtain u where pos: "u \<in> ri_output_positions R" and ix: "i = [RIBRight] @ u" and jx: "j = [RIBRight, RIBRight] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_boundary_cut G T R u A" using ri_boundary_cut_exists[OF left_parts[THEN conjunct2] pos] by (elim exE)
    have cut_r: "ri_boundary_cut G T R u A" by (rule ri_boundary_cut_retype[OF cut rightR_parts[THEN conjunct2]])
    have left_cut_0: "ri_boundary_cut G T (RIPPar (RIPPar P Q) R) ([RIBRight] @ u) (RIPPar (RIPPar P Q) A)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_right[OF cut left_parts[THEN conjunct1]])
    have right_cut_1: "ri_boundary_cut G T (RIPPar Q R) ([RIBRight] @ u) (RIPPar Q A)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_right[OF cut_r rightR_parts[THEN conjunct1]])
    have right_cut_0: "ri_boundary_cut G T (RIPPar P (RIPPar Q R)) ([RIBRight, RIBRight] @ u) (RIPPar P (RIPPar Q A))"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_right[OF right_cut_1[unfolded append_Cons append_Nil] right_parts[THEN conjunct1]])
    have lcut: "ri_boundary_cut G T (RIPPar (RIPPar P Q) R) i (RIPPar (RIPPar P Q) A)" unfolding ix by (fact left_cut_0)
    have rcut: "ri_boundary_cut G T (RIPPar P (RIPPar Q R)) j (RIPPar P (RIPPar Q A))" unfolding jx by (fact right_cut_0)
    note wla = ri_boundary_cut_typed[OF lcut]
    note wra = ri_boundary_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions A))))) = ((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)}"
      unfolding ri_boundary_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have rr: "ri_sc_route G T (RIPPar (RIPPar P Q) A) (RIPPar P (RIPPar Q A)) (RIBCParAssoc G T P Q A) (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule ri_sc_route.SCParAssoc[OF wla wra])
    have keep: "ri_prefix_agree (RIBCParAssoc G T P Q R) (RIBCParAssoc G T P Q A)"
      unfolding ri_prefix_agree_def
    proof (intro allI impI)
      fix t assume tag: "t \<noteq> RITagVOut"
      note same = ri_prefix_cut_other_tag[OF cut tag]
      show "ri_prefix_route t (RIBCParAssoc G T P Q A) = ri_prefix_route t (RIBCParAssoc G T P Q R)"
        by (simp only: ri_prefix_route.simps same)
    qed
    show ?thesis by (rule exI, rule exI, rule exI[where x="RIBCParAssoc G T P Q A"],
        rule conjI, fact lcut, rule conjI, fact rcut, rule conjI, fact rr, fact keep)
  qed
qed

lemma ri_joint_cut_square_newcomm:
  fixes G :: "'d::fs ri_nctx"
  assumes fa: "a \<notin> dom G"
    and fb: "b \<notin> dom G"
    and ne: "a \<noteq> b"
    and wl: "ri_proc_wf G T (RIPNew a K (RIPNew b L P))"
    and wr: "ri_proc_wf G T (RIPNew b L (RIPNew a K P))"
  shows "ri_joint_cut_square G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P)) (RIBCNewComm G T a b K L P) ((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions P))))"
proof (rule ri_joint_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions P)))"
  have left_body: "ri_proc_wf (G(a := Some K)) T (RIPNew b L P)" by (rule ri_boundary_wf_new_body[OF wl fa])
  have leftB_fresh: "b \<notin> dom (G(a := Some K))" using fb ne unfolding ri_scope_dom_update by auto
  have leftB_body: "ri_proc_wf ((G(a := Some K))(b := Some L)) T P" by (rule ri_boundary_wf_new_body[OF left_body leftB_fresh])
  have right_body: "ri_proc_wf (G(b := Some L)) T (RIPNew a K P)" by (rule ri_boundary_wf_new_body[OF wr fb])
  have rightB_fresh: "a \<notin> dom (G(b := Some L))" using fa ne unfolding ri_scope_dom_update by auto
  have rightB_body: "ri_proc_wf ((G(b := Some L))(a := Some K)) T P" by (rule ri_boundary_wf_new_body[OF right_body rightB_fresh])
  show "\<exists>A B c. ri_boundary_cut G T (RIPNew a K (RIPNew b L P)) i A \<and> ri_boundary_cut G T (RIPNew b L (RIPNew a K P)) j B \<and> ri_sc_route G T A B c (((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions P)))) - {(i,j)}) \<and> ri_prefix_agree (RIBCNewComm G T a b K L P) c"
  proof -
    note mem = ij
    obtain u where pos: "u \<in> ri_output_positions P" and ix: "i = [RIBBody, RIBBody] @ u" and jx: "j = [RIBBody, RIBBody] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_boundary_cut ((G(a := Some K))(b := Some L)) T P u A" using ri_boundary_cut_exists[OF leftB_body pos] by (elim exE)
    have cut_r: "ri_boundary_cut ((G(b := Some L))(a := Some K)) T P u A" by (rule ri_boundary_cut_retype[OF cut rightB_body])
    note left_fin_1 = ri_proc_wf_finite[OF left_body]
    have left_cut_1: "ri_boundary_cut (G(a := Some K)) T (RIPNew b L P) ([RIBBody] @ u) (RIPNew b L A)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_new[OF cut left_fin_1[THEN conjunct1] left_fin_1[THEN conjunct2] leftB_fresh])
    note left_fin_0 = ri_proc_wf_finite[OF wl]
    have left_cut_0: "ri_boundary_cut G T (RIPNew a K (RIPNew b L P)) ([RIBBody, RIBBody] @ u) (RIPNew a K (RIPNew b L A))"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_new[OF left_cut_1[unfolded append_Cons append_Nil] left_fin_0[THEN conjunct1] left_fin_0[THEN conjunct2] fa])
    note right_fin_1 = ri_proc_wf_finite[OF right_body]
    have right_cut_1: "ri_boundary_cut (G(b := Some L)) T (RIPNew a K P) ([RIBBody] @ u) (RIPNew a K A)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_new[OF cut_r right_fin_1[THEN conjunct1] right_fin_1[THEN conjunct2] rightB_fresh])
    note right_fin_0 = ri_proc_wf_finite[OF wr]
    have right_cut_0: "ri_boundary_cut G T (RIPNew b L (RIPNew a K P)) ([RIBBody, RIBBody] @ u) (RIPNew b L (RIPNew a K A))"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_new[OF right_cut_1[unfolded append_Cons append_Nil] right_fin_0[THEN conjunct1] right_fin_0[THEN conjunct2] fb])
    have lcut: "ri_boundary_cut G T (RIPNew a K (RIPNew b L P)) i (RIPNew a K (RIPNew b L A))" unfolding ix by (fact left_cut_0)
    have rcut: "ri_boundary_cut G T (RIPNew b L (RIPNew a K P)) j (RIPNew b L (RIPNew a K A))" unfolding jx by (fact right_cut_0)
    note wla = ri_boundary_cut_typed[OF lcut]
    note wra = ri_boundary_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions A))) = ((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions P)))) - {(i,j)}"
      unfolding ri_boundary_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have rr: "ri_sc_route G T (RIPNew a K (RIPNew b L A)) (RIPNew b L (RIPNew a K A)) (RIBCNewComm G T a b K L A) (((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions P)))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule ri_sc_route.SCNewComm[OF fa fb ne wla wra])
    have keep: "ri_prefix_agree (RIBCNewComm G T a b K L P) (RIBCNewComm G T a b K L A)"
      unfolding ri_prefix_agree_def
    proof (intro allI impI)
      fix t assume tag: "t \<noteq> RITagVOut"
      note same = ri_prefix_cut_other_tag[OF cut tag]
      show "ri_prefix_route t (RIBCNewComm G T a b K L A) = ri_prefix_route t (RIBCNewComm G T a b K L P)"
        by (simp only: ri_prefix_route.simps same)
    qed
    show ?thesis by (rule exI, rule exI, rule exI[where x="RIBCNewComm G T a b K L A"],
        rule conjI, fact lcut, rule conjI, fact rcut, rule conjI, fact rr, fact keep)
  qed
qed

lemma ri_joint_cut_square_extr:
  fixes G :: "'d::fs ri_nctx"
  assumes fa: "a \<notin> dom G"
    and fr: "a \<notin> ri_proc_names P"
    and wl: "ri_proc_wf G T (RIPNew a K (RIPPar P Q))"
    and wr: "ri_proc_wf G T (RIPPar P (RIPNew a K Q))"
  shows "ri_joint_cut_square G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q)) (RIBCExtr G T a K P Q) ((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q)))))"
proof (rule ri_joint_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))"
  have left_body: "ri_proc_wf (G(a := Some K)) T (RIPPar P Q)" by (rule ri_boundary_wf_new_body[OF wl fa])
  note leftB_parts = ri_completion_wf_par_components[OF left_body]
  note right_parts = ri_completion_wf_par_components[OF wr]
  have rightR_body: "ri_proc_wf (G(a := Some K)) T Q" by (rule ri_boundary_wf_new_body[OF right_parts[THEN conjunct2] fa])
  from ij show "\<exists>A B c. ri_boundary_cut G T (RIPNew a K (RIPPar P Q)) i A \<and> ri_boundary_cut G T (RIPPar P (RIPNew a K Q)) j B \<and> ri_sc_route G T A B c (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))) - {(i,j)}) \<and> ri_prefix_agree (RIBCExtr G T a K P Q) c"
  proof (elim UnE)
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P)))"
    obtain u where pos: "u \<in> ri_output_positions P" and ix: "i = [RIBBody, RIBLeft] @ u" and jx: "j = [RIBLeft] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_boundary_cut (G(a := Some K)) T P u A" using ri_boundary_cut_exists[OF leftB_parts[THEN conjunct1] pos] by (elim exE)
    have cut_r: "ri_boundary_cut G T P u A" by (rule ri_boundary_cut_retype[OF cut right_parts[THEN conjunct1]])
    have left_cut_1: "ri_boundary_cut (G(a := Some K)) T (RIPPar P Q) ([RIBLeft] @ u) (RIPPar A Q)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_left[OF cut leftB_parts[THEN conjunct2]])
    note left_fin_0 = ri_proc_wf_finite[OF wl]
    have left_cut_0: "ri_boundary_cut G T (RIPNew a K (RIPPar P Q)) ([RIBBody, RIBLeft] @ u) (RIPNew a K (RIPPar A Q))"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_new[OF left_cut_1[unfolded append_Cons append_Nil] left_fin_0[THEN conjunct1] left_fin_0[THEN conjunct2] fa])
    have right_cut_0: "ri_boundary_cut G T (RIPPar P (RIPNew a K Q)) ([RIBLeft] @ u) (RIPPar A (RIPNew a K Q))"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_left[OF cut_r right_parts[THEN conjunct2]])
    have lcut: "ri_boundary_cut G T (RIPNew a K (RIPPar P Q)) i (RIPNew a K (RIPPar A Q))" unfolding ix by (fact left_cut_0)
    have rcut: "ri_boundary_cut G T (RIPPar P (RIPNew a K Q)) j (RIPPar A (RIPNew a K Q))" unfolding jx by (fact right_cut_0)
    note wla = ri_boundary_cut_typed[OF lcut]
    note wra = ri_boundary_cut_typed[OF rcut]
    have fr_a: "a \<notin> ri_proc_names A" by (rule ri_boundary_cut_fresh_name[OF cut fr])
    have route_eq: "(ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions A))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q)))) = ((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))) - {(i,j)}"
      unfolding ri_boundary_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have rr: "ri_sc_route G T (RIPNew a K (RIPPar A Q)) (RIPPar A (RIPNew a K Q)) (RIBCExtr G T a K A Q) (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule ri_sc_route.SCExtr[OF fa fr_a wla wra])
    have keep: "ri_prefix_agree (RIBCExtr G T a K P Q) (RIBCExtr G T a K A Q)"
      unfolding ri_prefix_agree_def
    proof (intro allI impI)
      fix t assume tag: "t \<noteq> RITagVOut"
      note same = ri_prefix_cut_other_tag[OF cut tag]
      show "ri_prefix_route t (RIBCExtr G T a K A Q) = ri_prefix_route t (RIBCExtr G T a K P Q)"
        by (simp only: ri_prefix_route.simps same)
    qed
    show ?thesis by (rule exI, rule exI, rule exI[where x="RIBCExtr G T a K A Q"],
        rule conjI, fact lcut, rule conjI, fact rcut, rule conjI, fact rr, fact keep)
  next
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q)))"
    obtain u where pos: "u \<in> ri_output_positions Q" and ix: "i = [RIBBody, RIBRight] @ u" and jx: "j = [RIBRight, RIBBody] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_boundary_cut (G(a := Some K)) T Q u A" using ri_boundary_cut_exists[OF leftB_parts[THEN conjunct2] pos] by (elim exE)
    have cut_r: "ri_boundary_cut (G(a := Some K)) T Q u A" by (rule ri_boundary_cut_retype[OF cut rightR_body])
    have left_cut_1: "ri_boundary_cut (G(a := Some K)) T (RIPPar P Q) ([RIBRight] @ u) (RIPPar P A)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_right[OF cut leftB_parts[THEN conjunct1]])
    note left_fin_0 = ri_proc_wf_finite[OF wl]
    have left_cut_0: "ri_boundary_cut G T (RIPNew a K (RIPPar P Q)) ([RIBBody, RIBRight] @ u) (RIPNew a K (RIPPar P A))"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_new[OF left_cut_1[unfolded append_Cons append_Nil] left_fin_0[THEN conjunct1] left_fin_0[THEN conjunct2] fa])
    note right_fin_1 = ri_proc_wf_finite[OF right_parts[THEN conjunct2]]
    have right_cut_1: "ri_boundary_cut G T (RIPNew a K Q) ([RIBBody] @ u) (RIPNew a K A)"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_new[OF cut_r right_fin_1[THEN conjunct1] right_fin_1[THEN conjunct2] fa])
    have right_cut_0: "ri_boundary_cut G T (RIPPar P (RIPNew a K Q)) ([RIBRight, RIBBody] @ u) (RIPPar P (RIPNew a K A))"
      by (simp only: append_Cons append_Nil, rule ri_boundary_cut_right[OF right_cut_1[unfolded append_Cons append_Nil] right_parts[THEN conjunct1]])
    have lcut: "ri_boundary_cut G T (RIPNew a K (RIPPar P Q)) i (RIPNew a K (RIPPar P A))" unfolding ix by (fact left_cut_0)
    have rcut: "ri_boundary_cut G T (RIPPar P (RIPNew a K Q)) j (RIPPar P (RIPNew a K A))" unfolding jx by (fact right_cut_0)
    note wla = ri_boundary_cut_typed[OF lcut]
    note wra = ri_boundary_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions A)))) = ((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))) - {(i,j)}"
      unfolding ri_boundary_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have rr: "ri_sc_route G T (RIPNew a K (RIPPar P A)) (RIPPar P (RIPNew a K A)) (RIBCExtr G T a K P A) (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule ri_sc_route.SCExtr[OF fa fr wla wra])
    have keep: "ri_prefix_agree (RIBCExtr G T a K P Q) (RIBCExtr G T a K P A)"
      unfolding ri_prefix_agree_def
    proof (intro allI impI)
      fix t assume tag: "t \<noteq> RITagVOut"
      note same = ri_prefix_cut_other_tag[OF cut tag]
      show "ri_prefix_route t (RIBCExtr G T a K P A) = ri_prefix_route t (RIBCExtr G T a K P Q)"
        by (simp only: ri_prefix_route.simps same)
    qed
    show ?thesis by (rule exI, rule exI, rule exI[where x="RIBCExtr G T a K P A"],
        rule conjI, fact lcut, rule conjI, fact rcut, rule conjI, fact rr, fact keep)
  qed
qed

end
