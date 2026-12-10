theory RI_Causal_Joint_VSync
  imports RI_Causal_Receiver_Cuts
begin

section \<open>Causal Joint Cut Core\<close>

(* Source theory: RI_Causal_Joint_Cut_Core (v1.1.0). Original body follows. *)

text \<open>One residual certificate must preserve all six non-output
  routes simultaneously. Equality of address sets alone is insufficient.
  The value-output relation is still the exact old route minus the cut pair.\<close>

definition ri_prefix_agree :: "'d::fs ri_sc_record \<Rightarrow> 'd ri_sc_record \<Rightarrow> bool" where
  "ri_prefix_agree c d \<longleftrightarrow>
    (\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_prefix_route t c)"

lemma ri_prefix_agree_refl: "ri_prefix_agree c c"
  unfolding ri_prefix_agree_def by simp

lemma ri_prefix_agree_trans:
  assumes a: "ri_prefix_agree c d" and b: "ri_prefix_agree d e"
  shows "ri_prefix_agree c e"
  using a b unfolding ri_prefix_agree_def by auto

lemma ri_prefix_agree_at:
  assumes a: "ri_prefix_agree c d" and t: "t \<noteq> RITagVOut"
  shows "ri_prefix_route t d = ri_prefix_route t c"
  using a t unfolding ri_prefix_agree_def by blast

lemma ri_prefix_agree_sym_record:
  assumes a: "ri_prefix_agree c d"
  shows "ri_prefix_agree (RIBCSym c) (RIBCSym d)"
  unfolding ri_prefix_agree_def
proof (intro allI impI)
  fix t assume tag: "t \<noteq> RITagVOut"
  note left = ri_prefix_agree_at[OF a tag]
  show "ri_prefix_route t (RIBCSym d) = ri_prefix_route t (RIBCSym c)"
    by (simp only: ri_prefix_route.simps left)
qed

lemma ri_prefix_agree_comp_record:
  assumes a: "ri_prefix_agree c d" and b: "ri_prefix_agree e f"
  shows "ri_prefix_agree (RIBCTrans c e) (RIBCTrans d f)"
  unfolding ri_prefix_agree_def
proof (intro allI impI)
  fix t assume tag: "t \<noteq> RITagVOut"
  note left = ri_prefix_agree_at[OF a tag]
  note right = ri_prefix_agree_at[OF b tag]
  show "ri_prefix_route t (RIBCTrans d f) = ri_prefix_route t (RIBCTrans c e)"
    by (simp only: ri_prefix_route.simps left right)
qed

lemma ri_prefix_agree_par_record:
  assumes a: "ri_prefix_agree c d" and b: "ri_prefix_agree e f"
  shows "ri_prefix_agree (RIBCPar c e) (RIBCPar d f)"
  unfolding ri_prefix_agree_def
proof (intro allI impI)
  fix t assume tag: "t \<noteq> RITagVOut"
  note left = ri_prefix_agree_at[OF a tag]
  note right = ri_prefix_agree_at[OF b tag]
  show "ri_prefix_route t (RIBCPar d f) = ri_prefix_route t (RIBCPar c e)"
    by (simp only: ri_prefix_route.simps left right)
qed

lemma ri_prefix_agree_new_record:
  assumes a: "ri_prefix_agree c d"
  shows "ri_prefix_agree (RIBCNew G T n K c) (RIBCNew G T n K d)"
  unfolding ri_prefix_agree_def
proof (intro allI impI)
  fix t assume tag: "t \<noteq> RITagVOut"
  note left = ri_prefix_agree_at[OF a tag]
  show "ri_prefix_route t (RIBCNew G T n K d) = ri_prefix_route t (RIBCNew G T n K c)"
    by (simp only: ri_prefix_route.simps left)
qed

definition ri_joint_cut_square where
  "ri_joint_cut_square G T P Q c M \<longleftrightarrow>
    (\<forall>i j. (i,j) \<in> M \<longrightarrow> (\<exists>A B d.
      ri_boundary_cut G T P i A \<and> ri_boundary_cut G T Q j B \<and>
      ri_sc_route G T A B d (M - {(i,j)}) \<and> ri_prefix_agree c d))"

lemma ri_joint_cut_squareI:
  assumes h: "\<And>i j. (i,j) \<in> M \<Longrightarrow> \<exists>A B d.
      ri_boundary_cut G T P i A \<and> ri_boundary_cut G T Q j B \<and>
      ri_sc_route G T A B d (M - {(i,j)}) \<and> ri_prefix_agree c d"
  shows "ri_joint_cut_square G T P Q c M"
  unfolding ri_joint_cut_square_def by (intro allI impI, rule h)

lemma ri_joint_cut_squareD:
  assumes h: "ri_joint_cut_square G T P Q c M" and ij: "(i,j) \<in> M"
  shows "\<exists>A B d. ri_boundary_cut G T P i A \<and> ri_boundary_cut G T Q j B \<and>
      ri_sc_route G T A B d (M - {(i,j)}) \<and> ri_prefix_agree c d"
proof -
  note at = h[unfolded ri_joint_cut_square_def, THEN spec[where x=i], THEN spec[where x=j]]
  show ?thesis by (rule mp[OF at ij])
qed

lemma ri_joint_cut_square_empty: "ri_joint_cut_square G T P Q c {}"
  unfolding ri_joint_cut_square_def by simp

lemma ri_joint_cut_square_ref:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_joint_cut_square G T P P (RIBCRef G T P) (ri_route_id (ri_output_positions P))"
proof (rule ri_joint_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> ri_route_id (ri_output_positions P)"
  have pos: "i \<in> ri_output_positions P" and eq: "j = i" using ij unfolding ri_route_id_def by auto
  obtain A where cut: "ri_boundary_cut G T P i A" using ri_boundary_cut_exists[OF wf pos] by (elim exE)
  have route: "ri_sc_route G T A A (RIBCRef G T A) (ri_route_id (ri_output_positions A))"
    by (rule ri_sc_route.SCRef, rule ri_boundary_cut_typed[OF cut])
  have rr: "ri_sc_route G T A A (RIBCRef G T A) (ri_route_id (ri_output_positions P) - {(i,i)})"
    by (fact route[unfolded ri_boundary_cut_positions[OF cut] ri_route_id_delete])
  have keep: "ri_prefix_agree (RIBCRef G T P) (RIBCRef G T A)"
    unfolding ri_prefix_agree_def
  proof (intro allI impI)
    fix t assume tag: "t \<noteq> RITagVOut"
    note same = ri_prefix_cut_other_tag[OF cut tag]
    show "ri_prefix_route t (RIBCRef G T A) = ri_prefix_route t (RIBCRef G T P)"
      by (simp only: ri_prefix_route.simps same)
  qed
  show "\<exists>A B d. ri_boundary_cut G T P i A \<and> ri_boundary_cut G T P j B \<and>
      ri_sc_route G T A B d (ri_route_id (ri_output_positions P) - {(i,j)}) \<and> ri_prefix_agree (RIBCRef G T P) d"
    unfolding eq by (rule exI[where x=A], rule exI[where x=A], rule exI[where x="RIBCRef G T A"],
      rule conjI, fact cut, rule conjI, fact cut, rule conjI, fact rr, fact keep)
qed

lemma ri_joint_cut_square_sym:
  assumes sq: "ri_joint_cut_square G T P Q c M"
  shows "ri_joint_cut_square G T Q P (RIBCSym c) (converse M)"
proof (rule ri_joint_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> converse M"
  have ji: "(j,i) \<in> M" by (rule converseD[OF ij])
  obtain A B d where l: "ri_boundary_cut G T P j A" and r: "ri_boundary_cut G T Q i B"
    and res: "ri_sc_route G T A B d (M - {(j,i)})" and keep: "ri_prefix_agree c d"
    using ri_joint_cut_squareD[OF sq ji] by (elim exE conjE)
  have out: "ri_sc_route G T B A (RIBCSym d) (converse M - {(i,j)})"
    using ri_sc_route.SCSym[OF res] by (simp only: ri_route_delete_converse)
  show "\<exists>A B z. ri_boundary_cut G T Q i A \<and> ri_boundary_cut G T P j B \<and>
    ri_sc_route G T A B z (converse M - {(i,j)}) \<and> ri_prefix_agree (RIBCSym c) z"
    by (rule exI[where x=B], rule exI[where x=A], rule exI[where x="RIBCSym d"],
      rule conjI, fact r, rule conjI, fact l, rule conjI, fact out, rule ri_prefix_agree_sym_record, fact keep)
qed

lemma ri_joint_cut_square_trans:
  assumes l: "ri_sc_route G T P Q c M" and r: "ri_sc_route G T Q R d N"
    and sq: "ri_joint_cut_square G T P Q c M" "ri_joint_cut_square G T Q R d N"
  shows "ri_joint_cut_square G T P R (RIBCTrans c d) (ri_route_comp M N)"
proof (rule ri_joint_cut_squareI)
  fix i k :: ri_boundary_path
  assume ik: "(i,k) \<in> ri_route_comp M N"
  obtain j where ij: "(i,j) \<in> M" and jk: "(j,k) \<in> N" using ik unfolding ri_route_comp_def by auto
  obtain A B c' where a: "ri_boundary_cut G T P i A" and b: "ri_boundary_cut G T Q j B"
    and first: "ri_sc_route G T A B c' (M - {(i,j)})" and kc: "ri_prefix_agree c c'" using ri_joint_cut_squareD[OF sq(1) ij] by (elim exE conjE)
  obtain B' C d' where b': "ri_boundary_cut G T Q j B'" and cc: "ri_boundary_cut G T R k C"
    and second: "ri_sc_route G T B' C d' (N - {(j,k)})" and kd: "ri_prefix_agree d d'" using ri_joint_cut_squareD[OF sq(2) jk] by (elim exE conjE)
  have eq: "B' = B" by (rule ri_boundary_cut_unique[OF b' b])
  have second': "ri_sc_route G T B C d' (N - {(j,k)})" by (fact second[unfolded eq])
  note mp = ri_route_bij_parts[OF ri_sc_route_bij[OF l]]
  note np = ri_route_bij_parts[OF ri_sc_route_bij[OF r]]
  note route_eq = ri_route_delete_comp[OF ij jk mp(3) mp(4) np(3) np(4)]
  have res: "ri_sc_route G T A C (RIBCTrans c' d') (ri_route_comp M N - {(i,k)})"
    by (fact ri_sc_route.SCTrans[OF first second', unfolded route_eq])
  show "\<exists>A B z. ri_boundary_cut G T P i A \<and> ri_boundary_cut G T R k B \<and>
    ri_sc_route G T A B z (ri_route_comp M N - {(i,k)}) \<and> ri_prefix_agree (RIBCTrans c d) z"
    by (rule exI[where x=A], rule exI[where x=C], rule exI[where x="RIBCTrans c' d'"],
      rule conjI, fact a, rule conjI, fact cc, rule conjI, fact res, rule ri_prefix_agree_comp_record, fact kc, fact kd)
qed


section \<open>Causal Joint Cut Generators\<close>

(* Source theory: RI_Causal_Joint_Cut_Generators (v1.1.0). Original body follows. *)

lemma ri_joint_cut_square_parunit:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Causal Joint Cut Context\<close>

(* Source theory: RI_Causal_Joint_Cut_Context (v1.1.0). Original body follows. *)

lemma ri_joint_cut_square_new:
  assumes sq: "ri_joint_cut_square (G(a := Some K)) T P Q orig M"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "a \<notin> dom G"
  shows "ri_joint_cut_square G T (RIPNew a K P) (RIPNew a K Q) (RIBCNew G T a K orig) (ri_route_prefix [RIBBody] [RIBBody] M)"
proof (rule ri_joint_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> ri_route_prefix [RIBBody] [RIBBody] M"
  obtain u v where uv: "(u,v) \<in> M" and ix: "i = [RIBBody] @ u" and jx: "j = [RIBBody] @ v"
    using ij by (elim ri_route_prefix_pair)
  obtain A B c where l: "ri_boundary_cut (G(a := Some K)) T P u A"
    and r: "ri_boundary_cut (G(a := Some K)) T Q v B"
    and sc: "ri_sc_route (G(a := Some K)) T A B c (M - {(u,v)})" and keep: "ri_prefix_agree orig c"
    using ri_joint_cut_squareD[OF sq uv] by (elim exE conjE)
  have lc: "ri_boundary_cut G T (RIPNew a K P) i (RIPNew a K A)"
    unfolding ix append_Cons append_Nil by (rule ri_boundary_cut_new[OF l fg ft fr])
  have rc: "ri_boundary_cut G T (RIPNew a K Q) j (RIPNew a K B)"
    unfolding jx append_Cons append_Nil by (rule ri_boundary_cut_new[OF r fg ft fr])
  have res: "ri_sc_route G T (RIPNew a K A) (RIPNew a K B) (RIBCNew G T a K c)
       (ri_route_prefix [RIBBody] [RIBBody] M - {(i,j)})"
    unfolding ix jx using ri_sc_route.SCNew[OF fg ft fr sc] by (simp only: ri_route_prefix_delete)
  show "\<exists>A B c. ri_boundary_cut G T (RIPNew a K P) i A \<and> ri_boundary_cut G T (RIPNew a K Q) j B \<and>
    ri_sc_route G T A B c (ri_route_prefix [RIBBody] [RIBBody] M - {(i,j)}) \<and> ri_prefix_agree (RIBCNew G T a K orig) c"
    by (rule exI, rule exI, rule exI[where x="RIBCNew G T a K c"], rule conjI, fact lc, rule conjI, fact rc, rule conjI, fact res, rule ri_prefix_agree_new_record, fact keep)
qed

lemma ri_joint_cut_square_par:
  assumes l: "ri_sc_route G T P P' c M" and r: "ri_sc_route G T Q Q' d N"
    and sq: "ri_joint_cut_square G T P P' c M" "ri_joint_cut_square G T Q Q' d N"
  shows "ri_joint_cut_square G T (RIPPar P Q) (RIPPar P' Q') (RIBCPar c d)
    (ri_route_prefix [RIBLeft] [RIBLeft] M \<union> ri_route_prefix [RIBRight] [RIBRight] N)"
proof (rule ri_joint_cut_squareI)
  let ?M = "ri_route_prefix [RIBLeft] [RIBLeft] M"
  let ?N = "ri_route_prefix [RIBRight] [RIBRight] N"
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> ?M \<union> ?N"
  note lw = ri_sc_typed[OF ri_sc_route_forget[OF l]]
  note rw = ri_sc_typed[OF ri_sc_route_forget[OF r]]
  from ij show "\<exists>A B z. ri_boundary_cut G T (RIPPar P Q) i A \<and> ri_boundary_cut G T (RIPPar P' Q') j B \<and>
    ri_sc_route G T A B z ((?M \<union> ?N) - {(i,j)}) \<and> ri_prefix_agree (RIBCPar c d) z"
  proof (rule UnE)
    assume mem: "(i,j) \<in> ?M"
    obtain u v where uv: "(u,v) \<in> M" and ix: "i = [RIBLeft] @ u" and jx: "j = [RIBLeft] @ v"
      using mem by (elim ri_route_prefix_pair)
    obtain A B e where a: "ri_boundary_cut G T P u A" and b: "ri_boundary_cut G T P' v B"
      and sc: "ri_sc_route G T A B e (M - {(u,v)})" and keep: "ri_prefix_agree c e" using ri_joint_cut_squareD[OF sq(1) uv] by (elim exE conjE)
    have ca: "ri_boundary_cut G T (RIPPar P Q) i (RIPPar A Q)"
      unfolding ix append_Cons append_Nil by (rule ri_boundary_cut_left[OF a rw[THEN conjunct1]])
    have cb: "ri_boundary_cut G T (RIPPar P' Q') j (RIPPar B Q')"
      unfolding jx append_Cons append_Nil by (rule ri_boundary_cut_left[OF b rw[THEN conjunct2]])
    have no: "(i,j) \<notin> ?N" unfolding ix jx ri_route_prefix_def by auto
    have eq: "ri_route_prefix [RIBLeft] [RIBLeft] (M - {(u,v)}) \<union> ?N = (?M \<union> ?N) - {(i,j)}"
      using ri_route_delete_union_left[OF no] by (simp only: ri_route_prefix_delete ix jx)
    have res: "ri_sc_route G T (RIPPar A Q) (RIPPar B Q') (RIBCPar e d) ((?M \<union> ?N) - {(i,j)})"
      by (fact ri_sc_route.SCPar[OF sc r, unfolded eq])
    show ?thesis by (rule exI, rule exI, rule exI[where x="RIBCPar e d"], rule conjI, fact ca, rule conjI, fact cb, rule conjI, fact res, rule ri_prefix_agree_par_record, fact keep, rule ri_prefix_agree_refl)
  next
    assume mem: "(i,j) \<in> ?N"
    obtain u v where uv: "(u,v) \<in> N" and ix: "i = [RIBRight] @ u" and jx: "j = [RIBRight] @ v"
      using mem by (elim ri_route_prefix_pair)
    obtain A B e where a: "ri_boundary_cut G T Q u A" and b: "ri_boundary_cut G T Q' v B"
      and sc: "ri_sc_route G T A B e (N - {(u,v)})" and keep: "ri_prefix_agree d e" using ri_joint_cut_squareD[OF sq(2) uv] by (elim exE conjE)
    have ca: "ri_boundary_cut G T (RIPPar P Q) i (RIPPar P A)"
      unfolding ix append_Cons append_Nil by (rule ri_boundary_cut_right[OF a lw[THEN conjunct1]])
    have cb: "ri_boundary_cut G T (RIPPar P' Q') j (RIPPar P' B)"
      unfolding jx append_Cons append_Nil by (rule ri_boundary_cut_right[OF b lw[THEN conjunct2]])
    have no: "(i,j) \<notin> ?M" unfolding ix jx ri_route_prefix_def by auto
    have eq: "?M \<union> ri_route_prefix [RIBRight] [RIBRight] (N - {(u,v)}) = (?M \<union> ?N) - {(i,j)}"
      using ri_route_delete_union_right[OF no] by (simp only: ri_route_prefix_delete ix jx)
    have res: "ri_sc_route G T (RIPPar P A) (RIPPar P' B) (RIBCPar c e) ((?M \<union> ?N) - {(i,j)})"
      by (fact ri_sc_route.SCPar[OF l sc, unfolded eq])
    show ?thesis by (rule exI, rule exI, rule exI[where x="RIBCPar c e"], rule conjI, fact ca, rule conjI, fact cb, rule conjI, fact res, rule ri_prefix_agree_par_record, rule ri_prefix_agree_refl, fact keep)
  qed
qed

lemma ri_joint_cut_square_algout:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes l: "ri_proc_wf G T (RIPVOut a v)" and r: "ri_proc_wf G T (RIPVOut a w)"
  shows "ri_joint_cut_square G T (RIPVOut a v) (RIPVOut a w) (RIBCAlgOut G T a D v w) (ri_route_id {[]})"
proof (rule ri_joint_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> ri_route_id {[]}"
  have ix: "i = []" and jx: "j = []" using ij unfolding ri_route_id_def by auto
  have lc: "ri_boundary_cut G T (RIPVOut a v) [] RIPZero" by (rule ri_boundary_cut_root[OF l])
  have rc: "ri_boundary_cut G T (RIPVOut a w) [] RIPZero" by (rule ri_boundary_cut_root[OF r])
  have res: "ri_sc_route G T RIPZero RIPZero (RIBCRef G T RIPZero) (ri_route_id {[]} - {(i,j)})"
  proof -
    have eq: "ri_route_id {[]} - {(i,j)} = ri_route_id (ri_output_positions (RIPZero :: 'd ri_proc))"
      unfolding ix jx ri_output_positions_zero ri_route_id_def by auto
    show ?thesis unfolding eq by (rule ri_sc_route.SCRef, rule ri_boundary_cut_typed[OF lc])
  qed
  have keep: "ri_prefix_agree (RIBCAlgOut G T a D v w) (RIBCRef G T RIPZero)"
    unfolding ri_prefix_agree_def
  proof (intro allI impI)
    fix t assume tag: "t \<noteq> RITagVOut"
    show "ri_prefix_route t (RIBCRef G T RIPZero) = ri_prefix_route t (RIBCAlgOut G T a D v w)"
      using tag by (simp add: ri_prefix_positions_zero)
  qed
  show "\<exists>A B c. ri_boundary_cut G T (RIPVOut a v) i A \<and> ri_boundary_cut G T (RIPVOut a w) j B \<and>
    ri_sc_route G T A B c (ri_route_id {[]} - {(i,j)}) \<and> ri_prefix_agree (RIBCAlgOut G T a D v w) c"
    unfolding ix jx by (rule exI, rule exI, rule exI[where x="RIBCRef G T RIPZero"], rule conjI, fact lc, rule conjI, fact rc, rule conjI, fact res[unfolded ix jx], fact keep)
qed


section \<open>Causal Joint Cut Sequence\<close>

(* Source theory: RI_Causal_Joint_Cut_Sequence (v1.1.0). Original body follows. *)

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



section \<open>Causal Joint Normalization\<close>

(* Source theory: RI_Causal_Joint_Normalization (v1.1.0). Original body follows. *)

lemma ri_act_plug_prefix_routes:
  assumes ctx: "ri_act_wf G T C H U" and h: "ri_sc_route H U P Q c M"
  shows "\<exists>d. ri_sc_route G T (ri_act_plug C P) (ri_act_plug C Q) d (ri_context_route C M) \<and>
    (\<forall>t. ri_prefix_route t d = ri_prefix_context_route t C (ri_prefix_route t c))"
  using ctx h
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps ri_context_route.simps ri_prefix_context_route.simps
    by (rule exI[where x=c], rule conjI, fact AHole.prems, simp)
next
  case (ALeft G T C H U R)
  obtain d where d: "ri_sc_route G T (ri_act_plug C P) (ri_act_plug C Q) d (ri_context_route C M)"
    and keep: "\<forall>t. ri_prefix_route t d = ri_prefix_context_route t C (ri_prefix_route t c)"
    using ALeft.IH[OF ALeft.prems] by (elim exE conjE)
  show ?case unfolding ri_act_plug.simps ri_context_route.simps
    by (rule exI[where x="RIBCPar d (RIBCRef G T R)"], rule conjI,
      rule ri_sc_route.SCPar, fact d, rule ri_sc_route.SCRef, fact ALeft.hyps(2),
      rule allI, simp only: ri_prefix_route.simps ri_prefix_context_route.simps keep)
next
  case (ARight G T R C H U)
  obtain d where d: "ri_sc_route G T (ri_act_plug C P) (ri_act_plug C Q) d (ri_context_route C M)"
    and keep: "\<forall>t. ri_prefix_route t d = ri_prefix_context_route t C (ri_prefix_route t c)"
    using ARight.IH[OF ARight.prems] by (elim exE conjE)
  show ?case unfolding ri_act_plug.simps ri_context_route.simps
    by (rule exI[where x="RIBCPar (RIBCRef G T R) d"], rule conjI,
      rule ri_sc_route.SCPar, rule ri_sc_route.SCRef, fact ARight.hyps(1), fact d,
      rule allI, simp only: ri_prefix_route.simps ri_prefix_context_route.simps keep)
next
  case (ANew G T n K C H U)
  obtain d where d: "ri_sc_route (G(n := Some K)) T (ri_act_plug C P) (ri_act_plug C Q) d (ri_context_route C M)"
    and keep: "\<forall>t. ri_prefix_route t d = ri_prefix_context_route t C (ri_prefix_route t c)"
    using ANew.IH[OF ANew.prems] by (elim exE conjE)
  show ?case unfolding ri_act_plug.simps ri_context_route.simps
    by (rule exI[where x="RIBCNew G T n K d"], rule conjI,
      rule ri_sc_route.SCNew, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), fact d,
      rule allI, simp only: ri_prefix_route.simps ri_prefix_context_route.simps keep)
qed

definition ri_red_joint_exposure where
  "ri_red_joint_exposure k G T P Q r \<longleftrightarrow>
    (\<exists>H U L R p c d. ri_red_leaf r = (H,U,L,R,p) \<and>
      ri_act_wf G T (ri_red_path r) H U \<and> ri_prim_cert k H U L R p \<and>
      ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r) \<and>
      ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r) \<and>
      (\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r) \<and>
      (\<forall>t. ri_prefix_route t d = ri_red_prefix_post t r))"

lemma ri_red_joint_exposureI:
  assumes leaf: "ri_red_leaf r = (H,U,L,R,p)"
    and ctx: "ri_act_wf G T (ri_red_path r) H U"
    and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)"
    and pre_all: "\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r"
    and post_all: "\<forall>t. ri_prefix_route t d = ri_red_prefix_post t r"
  shows "ri_red_joint_exposure k G T P Q r"
  unfolding ri_red_joint_exposure_def
  by (rule exI[where x=H], rule exI[where x=U], rule exI[where x=L], rule exI[where x=R],
      rule exI[where x=p], rule exI[where x=c], rule exI[where x=d],
      rule conjI, rule leaf, rule conjI, rule ctx, rule conjI, rule prim, rule conjI, rule pre, rule conjI, rule post, rule conjI, fact pre_all, fact post_all)

lemma ri_red_joint_exposure_prim:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes p: "ri_prim_cert k G T P Q p"
  shows "ri_red_joint_exposure k G T P Q (RIBRPrim (G,T,P,Q,p))"
proof -
  let ?r = "(RIBRPrim (G,T,P,Q,p) :: 'd ri_red_record)"
  note wf = ri_prim_typed[OF ri_prim_cert_forget[OF p]]
  note fin = ri_proc_wf_finite[OF wf[THEN conjunct1]]
  have ctx: "ri_act_wf G T [] G T"
    by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have pre: "ri_sc_route G T P P (RIBCRef G T P) (ri_route_id (ri_output_positions P))"
    by (rule ri_sc_route.SCRef, rule wf[THEN conjunct1])
  have post: "ri_sc_route G T Q Q (RIBCRef G T Q) (ri_route_id (ri_output_positions Q))"
    by (rule ri_sc_route.SCRef, rule wf[THEN conjunct2])
  show ?thesis
  proof (rule ri_red_joint_exposureI[where H=G and U=T and L=P and R=Q and p=p and c="RIBCRef G T P" and d="RIBCRef G T Q"])
    show "ri_red_leaf ?r = (G,T,P,Q,p)" by (rule ri_red_leaf.simps(1))
    show "ri_act_wf G T (ri_red_path ?r) G T"
      unfolding ri_red_path.simps by (rule ctx)
    show "ri_prim_cert k G T P Q p" by (rule p)
    show "ri_sc_route G T P (ri_act_plug (ri_red_path ?r) P)
      (RIBCRef G T P) (ri_red_pre_route ?r)"
      unfolding ri_red_path.simps ri_act_plug.simps ri_red_pre_route.simps by (rule pre)
    show "ri_sc_route G T (ri_act_plug (ri_red_path ?r) Q) Q
      (RIBCRef G T Q) (ri_red_post_route ?r)"
      unfolding ri_red_path.simps ri_act_plug.simps ri_red_post_route.simps by (rule post)
    show "\<forall>t. ri_prefix_route t (RIBCRef G T P) = ri_red_prefix_pre t ?r"
      by (intro allI, simp only: ri_prefix_route.simps ri_red_prefix_pre.simps)
    show "\<forall>t. ri_prefix_route t (RIBCRef G T Q) = ri_red_prefix_post t ?r"
      by (intro allI, simp only: ri_prefix_route.simps ri_red_prefix_post.simps)
  qed
qed

lemma ri_red_joint_exposure_act:
  assumes ctx: "ri_act_wf G T C H U" and h: "ri_red_joint_exposure k H U P Q r"
  shows "ri_red_joint_exposure k G T (ri_act_plug C P) (ri_act_plug C Q) (RIBRAct C r)"
proof -
  from h obtain J W L R p c d where leaf: "ri_red_leaf r = (J,W,L,R,p)"
    and inner: "ri_act_wf H U (ri_red_path r) J W" and prim: "ri_prim_cert k J W L R p"
    and pre: "ri_sc_route H U P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)"
    and post: "ri_sc_route H U (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)"
    and pa: "\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r"
    and sa: "\<forall>t. ri_prefix_route t d = ri_red_prefix_post t r"
    unfolding ri_red_joint_exposure_def by (elim exE conjE)
  have path: "ri_act_wf G T (C @ ri_red_path r) J W"
    by (rule ri_act_append, rule ctx, rule inner)
  obtain c' where l: "ri_sc_route G T (ri_act_plug C P) (ri_act_plug C (ri_act_plug (ri_red_path r) L)) c'
    (ri_context_route C (ri_red_pre_route r))"
    and la: "\<forall>t. ri_prefix_route t c' = ri_prefix_context_route t C (ri_prefix_route t c)"
    using ri_act_plug_prefix_routes[OF ctx pre] by (elim exE conjE)
  obtain d' where s: "ri_sc_route G T (ri_act_plug C (ri_act_plug (ri_red_path r) R)) (ri_act_plug C Q) d'
    (ri_context_route C (ri_red_post_route r))"
    and ra: "\<forall>t. ri_prefix_route t d' = ri_prefix_context_route t C (ri_prefix_route t d)"
    using ri_act_plug_prefix_routes[OF ctx post] by (elim exE conjE)
  show ?thesis
  proof (rule ri_red_joint_exposureI[where H=J and U=W and L=L and R=R and p=p and c=c' and d=d'])
    show "ri_red_leaf (RIBRAct C r) = (J,W,L,R,p)" unfolding ri_red_leaf.simps by (rule leaf)
    show "ri_act_wf G T (ri_red_path (RIBRAct C r)) J W" unfolding ri_red_path.simps by (rule path)
    show "ri_prim_cert k J W L R p" by (rule prim)
    show "ri_sc_route G T (ri_act_plug C P) (ri_act_plug (ri_red_path (RIBRAct C r)) L) c' (ri_red_pre_route (RIBRAct C r))"
      unfolding ri_red_path.simps ri_act_plug_append ri_red_pre_route.simps by (rule l)
    show "ri_sc_route G T (ri_act_plug (ri_red_path (RIBRAct C r)) R) (ri_act_plug C Q) d' (ri_red_post_route (RIBRAct C r))"
      unfolding ri_red_path.simps ri_act_plug_append ri_red_post_route.simps by (rule s)
    show "\<forall>t. ri_prefix_route t c' = ri_red_prefix_pre t (RIBRAct C r)"
      by (intro allI, simp only: la pa ri_red_prefix_pre.simps)
    show "\<forall>t. ri_prefix_route t d' = ri_red_prefix_post t (RIBRAct C r)"
      by (intro allI, simp only: ra sa ri_red_prefix_post.simps)
  qed
qed

lemma ri_red_joint_exposure_cong:
  assumes l: "ri_sc_route G T P P' c M" and h: "ri_red_joint_exposure k G T P' Q' r"
    and s: "ri_sc_route G T Q' Q d N"
  shows "ri_red_joint_exposure k G T P Q (RIBRCong c M r d N)"
proof -
  from h obtain H U L R p c' d' where leaf: "ri_red_leaf r = (H,U,L,R,p)"
    and ctx: "ri_act_wf G T (ri_red_path r) H U" and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P' (ri_act_plug (ri_red_path r) L) c' (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q' d' (ri_red_post_route r)"
    and pa: "\<forall>t. ri_prefix_route t c' = ri_red_prefix_pre t r"
    and sa: "\<forall>t. ri_prefix_route t d' = ri_red_prefix_post t r"
    unfolding ri_red_joint_exposure_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_red_joint_exposureI[where H=H and U=U and L=L and R=R and p=p and c="RIBCTrans c c'" and d="RIBCTrans d' d"])
    show "ri_red_leaf (RIBRCong c M r d N) = (H,U,L,R,p)" unfolding ri_red_leaf.simps by (rule leaf)
    show "ri_act_wf G T (ri_red_path (RIBRCong c M r d N)) H U" unfolding ri_red_path.simps by (rule ctx)
    show "ri_prim_cert k H U L R p" by (rule prim)
    show "ri_sc_route G T P (ri_act_plug (ri_red_path (RIBRCong c M r d N)) L) (RIBCTrans c c')
        (ri_red_pre_route (RIBRCong c M r d N))"
      unfolding ri_red_path.simps ri_red_pre_route.simps by (rule ri_sc_route.SCTrans, rule l, rule pre)
    show "ri_sc_route G T (ri_act_plug (ri_red_path (RIBRCong c M r d N)) R) Q (RIBCTrans d' d)
        (ri_red_post_route (RIBRCong c M r d N))"
      unfolding ri_red_path.simps ri_red_post_route.simps by (rule ri_sc_route.SCTrans, rule post, rule s)
    show "\<forall>t. ri_prefix_route t (RIBCTrans c c') = ri_red_prefix_pre t (RIBRCong c M r d N)"
      by (intro allI, simp only: ri_prefix_route.simps ri_red_prefix_pre.simps pa)
    show "\<forall>t. ri_prefix_route t (RIBCTrans d' d) = ri_red_prefix_post t (RIBRCong c M r d N)"
      by (intro allI, simp only: ri_prefix_route.simps ri_red_prefix_post.simps sa)
  qed
qed

theorem ri_red_cert_joint_normalize:
  assumes h: "ri_red_cert k G T P Q r"
  shows "ri_red_joint_exposure k G T P Q r"
  using h
proof (induction rule: ri_red_cert.induct)
  case RecPrim
  show ?case by (rule ri_red_joint_exposure_prim, rule RecPrim.hyps)
next
  case RecAct
  show ?case by (rule ri_red_joint_exposure_act, rule RecAct.hyps(1), rule RecAct.IH)
next
  case RecCong
  show ?case by (rule ri_red_joint_exposure_cong, rule RecCong.hyps(1), rule RecCong.IH, rule RecCong.hyps(3))
qed

lemma ri_red_cert_joint_normalize_fixed_leaf:
  assumes h: "ri_red_cert k G T P Q r" and leaf_eq: "ri_red_leaf r = (H,U,L,R,p)"
  shows "\<exists>c d. ri_act_wf G T (ri_red_path r) H U \<and> ri_prim_cert k H U L R p \<and>
      ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r) \<and>
      ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r) \<and>
      (\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r) \<and>
      (\<forall>t. ri_prefix_route t d = ri_red_prefix_post t r)"
proof -
  from ri_red_cert_joint_normalize[OF h] obtain H' U' L' R' p' c d where leaf: "ri_red_leaf r = (H',U',L',R',p')"
    and ctx: "ri_act_wf G T (ri_red_path r) H' U'" and prim: "ri_prim_cert k H' U' L' R' p'"
    and pre: "ri_sc_route G T P (ri_act_plug (ri_red_path r) L') c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R') Q d (ri_red_post_route r)"
    and pa: "\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r"
    and sa: "\<forall>t. ri_prefix_route t d = ri_red_prefix_post t r"
    unfolding ri_red_joint_exposure_def by (elim exE conjE)
  have eq: "(H',U',L',R',p') = (H,U,L,R,p)" by (rule trans[OF leaf[symmetric] leaf_eq])
  have hs: "H' = H" and us: "U' = U" and ls: "L' = L" and rs: "R' = R" and ps: "p' = p"
    using eq by simp_all
  show ?thesis
    by (rule exI[where x=c], rule exI[where x=d], rule conjI, fact ctx[unfolded hs us],
        rule conjI, fact prim[unfolded hs us ls rs ps], rule conjI, fact pre[unfolded ls], rule conjI, fact post[unfolded rs], rule conjI, fact pa, fact sa)
qed


section \<open>Causal Joint VSync\<close>

(* Source theory: RI_Causal_Joint_VSync (v1.1.0). Original body follows. *)

theorem ri_cpar_joint_route_pullback_cuts:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes route: "ri_sc_route G T (RIPPar F P) X c M"
    and dis: "distinct js" and sub: "set js \<subseteq> ri_output_positions X"
  shows "\<exists>A B Z d.
    ri_boundary_cuts G T F (ri_cpar_left_paths (map (ri_route_at (converse M)) js)) A \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (map (ri_route_at (converse M)) js)) B \<and>
    ri_boundary_cuts G T X js Z \<and>
    ri_sc_route G T (RIPPar A B) Z d
      (M - set (map (\<lambda>j. (ri_route_at (converse M) j,j)) js)) \<and> ri_prefix_agree c d"
proof -
  let ?f = "ri_route_at (converse M)"
  let ?ps = "map (\<lambda>j. (?f j,j)) js"
  have bij: "ri_route_bij (ri_output_positions (RIPPar F P)) (ri_output_positions X) M"
    by (rule ri_sc_route_bij, fact route)
  have inj: "inj_on (\<lambda>j. (?f j,j)) (set js)" by (rule inj_onI) simp
  have dp: "distinct ?ps" using dis inj by (simp add: distinct_map)
  have sp: "set ?ps \<subseteq> M"
  proof (rule subsetI)
    fix pair assume mem: "pair \<in> set ?ps"
    from mem obtain j where j: "j \<in> set js" and eq: "pair = (?f j,j)" by auto
    have pos: "j \<in> ri_output_positions X" by (rule subsetD, fact sub, fact j)
    show "pair \<in> M" unfolding eq by (rule ri_cpar_route_inverse_pair, fact bij, fact pos)
  qed
  have ex: "\<exists>U Z d. ri_boundary_cuts G T (RIPPar F P) (map fst ?ps) U \<and>
    ri_boundary_cuts G T X (map snd ?ps) Z \<and> ri_sc_route G T U Z d (M - set ?ps) \<and> ri_prefix_agree c d"
    by (rule ri_sc_route_joint_cuts_exists, fact route, fact dp, fact sp)
  from ex obtain U Z d where l: "ri_boundary_cuts G T (RIPPar F P) (map fst ?ps) U"
    and r: "ri_boundary_cuts G T X (map snd ?ps) Z" and sc: "ri_sc_route G T U Z d (M - set ?ps)" and keep: "ri_prefix_agree c d"
    by (elim exE conjE)
  have fst_eq: "map fst ?ps = map ?f js" by (simp add: map_map comp_def)
  have snd_eq: "map snd ?ps = js" by (simp add: map_map comp_def)
  have lc: "ri_boundary_cuts G T (RIPPar F P) (map ?f js) U" by (fact l[unfolded fst_eq])
  have rc: "ri_boundary_cuts G T X js Z" by (fact r[unfolded snd_eq])
  from ri_cpar_cuts_invert[OF lc] obtain A B where
    a: "ri_boundary_cuts G T F (ri_cpar_left_paths (map ?f js)) A"
    and b: "ri_boundary_cuts G T P (ri_cpar_right_paths (map ?f js)) B"
    and eq: "U = RIPPar A B" by (elim exE conjE)
  have res: "ri_sc_route G T (RIPPar A B) Z d (M - set ?ps)" by (fact sc[unfolded eq])
  show ?thesis by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule exI[where x=d],
      rule conjI, fact a, rule conjI, fact b, rule conjI, fact rc, rule conjI, fact res, fact keep)
qed

theorem ri_cpar_record_vsync_joint_partition:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>i\<in>set js. i < length rs" and dis: "distinct js"
  shows "\<exists>F0 P0 Z d q.
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r js)) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r js) Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)) \<and>
    ri_sc G T Z (ri_act_plug (ri_red_path r)
      (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs)))) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    (\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r) \<and>
    (\<forall>t. ri_prefix_route t q = ri_red_prefix_post t r)"
proof -
  let ?C = "ri_red_path r"
  let ?M = "ri_red_pre_route r"
  let ?slots = "ri_cpar_vsync_slots r js"
  let ?srcs = "ri_cpar_vsync_sources r js"
  let ?pairs = "ri_cpar_vsync_pairs r js"
  let ?remain = "ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs) :: 'd ri_proc"
  have ex: "\<exists>c q. ri_act_wf G T ?C H U \<and> ri_prim_cert k H U L R (RIBPVSync e D x A W rs v) \<and>
      ri_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c ?M \<and>
      ri_sc_route G T (ri_act_plug ?C R) V q (ri_red_post_route r) \<and>
      (\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r) \<and>
      (\<forall>t. ri_prefix_route t q = ri_red_prefix_post t r)"
    by (rule ri_red_cert_joint_normalize_fixed_leaf, fact red, fact leaf)
  from ex obtain c q where ctx: "ri_act_wf G T ?C H U"
    and prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)"
    and pre: "ri_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c ?M"
    and post: "ri_sc_route G T (ri_act_plug ?C R) V q (ri_red_post_route r)"
    and pa: "\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r"
    and qa: "\<forall>t. ri_prefix_route t q = ri_red_prefix_post t r" by (elim exE conjE)
  note data = ri_prim_cert_vsync_data[OF prim]
  note src_eq = data[THEN conjunct1]
  note dst_eq = data[THEN conjunct2, THEN conjunct1]
  note en = data[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note pay = data[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  have slots_dis: "distinct ?slots"
    unfolding ri_cpar_vsync_slots_def using dis ri_vsync_slot_inj[where C="?C" and A="set js"]
    by (simp add: distinct_map)
  have slots_sub: "set ?slots \<subseteq> ri_output_positions (ri_act_plug ?C L)"
  proof (rule subsetI)
    fix j assume mem: "j \<in> set ?slots"
    from mem obtain i where i: "i \<in> set js" and eq: "j = ri_vsync_slot ?C i"
      unfolding ri_cpar_vsync_slots_def by auto
    have b: "i < length rs" using idx i by blast
    show "j \<in> ri_output_positions (ri_act_plug ?C L)"
      unfolding eq src_eq by (rule ri_vsync_slot_member, fact b)
  qed
  have cut_ex: "\<exists>F0 P0 Z d.
    ri_boundary_cuts G T F (ri_cpar_left_paths ?srcs) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths ?srcs) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug ?C L) ?slots Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (?M - set ?pairs) \<and> ri_prefix_agree c d"
    unfolding ri_cpar_vsync_sources_def ri_cpar_vsync_pairs_def
    by (rule ri_cpar_joint_route_pullback_cuts, fact pre, fact slots_dis, fact slots_sub)
  from cut_ex obtain F0 P0 Z d where f: "ri_boundary_cuts G T F (ri_cpar_left_paths ?srcs) F0"
    and p: "ri_boundary_cuts G T P (ri_cpar_right_paths ?srcs) P0"
    and cut: "ri_boundary_cuts G T (ri_act_plug ?C L) ?slots Z"
    and sc: "ri_sc_route G T (RIPPar F0 P0) Z d (?M - set ?pairs)" and keep: "ri_prefix_agree c d" by (elim exE conjE)
  have dr: "distinct rs" using en unfolding ri_provider_enum_def by auto
  have sub: "set js \<subseteq> {i. i < length rs}" using idx by auto
  have inj: "inj_on ((!) rs) (set js)"
    by (rule inj_on_subset, rule ri_boundary_nth_inj, fact dr, fact sub)
  have dj: "distinct (map ((!) rs) js)" using dis inj by (simp add: distinct_map)
  have wf: "ri_proc_wf H U L" by (rule ri_prim_typed[THEN conjunct1], rule ri_prim_cert_forget, fact prim)
  have vin: "ri_proc_wf H U (RIPVIn e x A)"
    by (rule ri_completion_wf_par_components[THEN conjunct2], fact wf[unfolded src_eq])
  have leaf_ex: "\<exists>Z0. ri_boundary_cuts G T (ri_act_plug ?C L) ?slots Z0 \<and>
    ri_sc G T Z0 (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?remain))"
    unfolding src_eq ri_cpar_vsync_slots_def
    by (rule ri_boundary_leaf_cuts, fact ctx, fact en, fact pay, fact vin, fact idx, fact dj)
  from leaf_ex obtain Z0 where cut0: "ri_boundary_cuts G T (ri_act_plug ?C L) ?slots Z0"
    and sc0: "ri_sc G T Z0 (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?remain))" by (elim exE conjE)
  have eq: "Z0 = Z" by (rule ri_boundary_cuts_unique, fact cut0, fact cut)
  have res: "ri_sc G T Z (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?remain))" by (fact sc0[unfolded eq])
  have endpoint: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)" by (fact post[unfolded dst_eq])
  have all_keep: "\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r"
  proof (intro allI impI)
    fix t assume tag: "t \<noteq> RITagVOut"
    have a: "ri_prefix_route t d = ri_prefix_route t c"
      by (rule ri_prefix_agree_at, fact keep, fact tag)
    have b: "ri_prefix_route t c = ri_red_prefix_pre t r" by (rule spec, fact pa)
    show "ri_prefix_route t d = ri_red_prefix_pre t r" by (rule trans, fact a, fact b)
  qed
  show ?thesis by (rule exI[where x=F0], rule exI[where x=P0], rule exI[where x=Z], rule exI[where x=d],
      rule exI[where x=q], rule conjI, fact f, rule conjI, fact p, rule conjI, fact cut,
      rule conjI, fact sc, rule conjI, fact res, rule conjI, fact endpoint, rule conjI, fact all_keep, fact qa)
qed

text \<open>Use the full enumeration: every consumed occurrence is
pulled back to its original owner. The remaining primitive-side term
is the still-unfired input, with a zero provider list. The receive
continuation and actual post-route are preserved separately.\<close>
corollary ri_cpar_record_vsync_joint_all_providers:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
  shows "\<exists>F0 P0 Z d q.
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r [0..<length rs])) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r [0..<length rs])) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r [0..<length rs]) Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r [0..<length rs])) \<and>
    ri_sc G T Z (ri_act_plug (ri_red_path r) (RIPPar (RIPVIn e x A) RIPZero)) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    (\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r) \<and>
    (\<forall>t. ri_prefix_route t q = ri_red_prefix_post t r)"
proof -
  have idx: "\<forall>i\<in>set [0..<length rs]. i < length rs" by simp
  have dis: "distinct [0..<length rs]" by simp
  note parts = ri_cpar_record_vsync_joint_partition[OF red leaf idx dis]
  have all: "map ((!) rs) [0..<length rs] = rs" by (rule ri_boundary_nth_enum)
  have empty: "filter (\<lambda>a. a \<notin> set rs) rs = []" by (rule ri_boundary_filter_none, rule subset_refl)
  show ?thesis by (fact parts[unfolded all empty ri_provider_list.simps])
qed


text \<open>The unique source of the actual receiver in the residual
  certificate is the original receiver, not an equal-looking prefix.
  The premise on d is produced by the joint partition theorem.\<close>
lemma ri_cpar_joint_receiver_pair:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and d :: "'d ri_sc_record"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and keep: "\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r"
  shows "(ri_record_prefix_origin r RITagVIn [RIBRight],
      ri_active_address (ri_red_path r) @ [RIBRight]) \<in> ri_prefix_route RITagVIn d"
    and "\<exists>!j. (j,ri_active_address (ri_red_path r) @ [RIBRight]) \<in> ri_prefix_route RITagVIn d"
proof -
  have sel: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by simp
  have ne: "RITagVIn \<noteq> RITagVOut" by simp
  have imp: "RITagVIn \<noteq> RITagVOut \<longrightarrow> ri_prefix_route RITagVIn d = ri_red_prefix_pre RITagVIn r"
    by (rule spec, fact keep)
  have eq: "ri_prefix_route RITagVIn d = ri_red_prefix_pre RITagVIn r"
    by (rule mp, fact imp, fact ne)
  show "(ri_record_prefix_origin r RITagVIn [RIBRight],
      ri_active_address (ri_red_path r) @ [RIBRight]) \<in> ri_prefix_route RITagVIn d"
    unfolding eq by (rule ri_record_prefix_slot_pair(1), fact red, fact leaf, fact sel)
  show "\<exists>!j. (j,ri_active_address (ri_red_path r) @ [RIBRight]) \<in> ri_prefix_route RITagVIn d"
    unfolding eq by (rule ri_record_prefix_slot_pair(2), fact red, fact leaf, fact sel)
qed

end
