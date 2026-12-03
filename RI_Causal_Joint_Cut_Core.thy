theory RI_Causal_Joint_Cut_Core
  imports RI_Causal_Receiver_Cuts
begin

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

end
