theory RI_Causal_All_Residual_Core
imports RI_Causal_All_Routes
begin

definition ri_all_cut_square where
  "ri_all_cut_square G T P Q M \<longleftrightarrow>
    (\<forall>i j. (i,j) \<in> M \<longrightarrow> (\<exists>A B c.
      ri_all_cut G T P i A \<and> ri_all_cut G T Q j B \<and>
      ri_all_sc_route G T A B c (M - {(i,j)})))"

lemma ri_all_cut_squareI:
  assumes h: "\<And>i j. (i,j) \<in> M \<Longrightarrow> \<exists>A B c.
      ri_all_cut G T P i A \<and> ri_all_cut G T Q j B \<and>
      ri_all_sc_route G T A B c (M - {(i,j)})"
  shows "ri_all_cut_square G T P Q M"
  unfolding ri_all_cut_square_def by (intro allI impI, rule h)
lemma ri_all_cut_squareD:
  assumes h: "ri_all_cut_square G T P Q M" and ij: "(i,j) \<in> M"
  shows "\<exists>A B c. ri_all_cut G T P i A \<and> ri_all_cut G T Q j B \<and>
      ri_all_sc_route G T A B c (M - {(i,j)})"
  proof -
  note at = h[unfolded ri_all_cut_square_def, THEN spec[where x=i], THEN spec[where x=j]]
  show ?thesis by (rule mp[OF at ij])
qed

lemma ri_all_cut_square_empty: "ri_all_cut_square G T P Q {}"
  unfolding ri_all_cut_square_def by simp

lemma ri_all_cut_square_ref:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_all_cut_square G T P P (ri_route_id (ri_all_positions P))"
proof (rule ri_all_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> ri_route_id (ri_all_positions P)"
  have pos: "i \<in> ri_all_positions P" and eq: "j = i" using ij unfolding ri_route_id_def by auto
  obtain A where cut: "ri_all_cut G T P i A" using ri_all_cut_exists[OF wf pos] by (elim exE)
  have route: "ri_all_sc_route G T A A (RIBCRef G T A) (ri_route_id (ri_all_positions A))"
    by (rule ri_all_sc_route.SCRef, rule ri_all_cut_typed[OF cut])
  have r: "ri_all_sc_route G T A A (RIBCRef G T A) (ri_route_id (ri_all_positions P) - {(i,i)})"
    by (fact route[unfolded ri_all_cut_positions[OF cut] ri_route_id_delete])
  show "\<exists>A B c. ri_all_cut G T P i A \<and> ri_all_cut G T P j B \<and>
      ri_all_sc_route G T A B c (ri_route_id (ri_all_positions P) - {(i,j)})"
    unfolding eq by (rule exI, rule exI, rule exI, rule conjI, rule cut, rule conjI, rule cut, rule r)
qed

lemma ri_all_cut_square_sym:
  assumes sq: "ri_all_cut_square G T P Q M"
  shows "ri_all_cut_square G T Q P (converse M)"
proof (rule ri_all_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> converse M"
  have ji: "(j,i) \<in> M" by (rule converseD[OF ij])
  obtain A B c where l: "ri_all_cut G T P j A" and r: "ri_all_cut G T Q i B"
    and res: "ri_all_sc_route G T A B c (M - {(j,i)})" using ri_all_cut_squareD[OF sq ji] by (elim exE conjE)
  have out: "ri_all_sc_route G T B A (RIBCSym c) (converse M - {(i,j)})"
    using ri_all_sc_route.SCSym[OF res] by (simp only: ri_route_delete_converse)
  show "\<exists>A B c. ri_all_cut G T Q i A \<and> ri_all_cut G T P j B \<and>
    ri_all_sc_route G T A B c (converse M - {(i,j)})"
    by (rule exI, rule exI, rule exI, rule conjI, rule r, rule conjI, rule l, rule out)
qed

lemma ri_all_cut_square_trans:
  assumes l: "ri_all_sc_route G T P Q c M" and r: "ri_all_sc_route G T Q R d N"
    and sq: "ri_all_cut_square G T P Q M" "ri_all_cut_square G T Q R N"
  shows "ri_all_cut_square G T P R (ri_route_comp M N)"
proof (rule ri_all_cut_squareI)
  fix i k :: ri_boundary_path
  assume ik: "(i,k) \<in> ri_route_comp M N"
  obtain j where ij: "(i,j) \<in> M" and jk: "(j,k) \<in> N" using ik unfolding ri_route_comp_def by auto
  obtain A B c' where a: "ri_all_cut G T P i A" and b: "ri_all_cut G T Q j B"
    and first: "ri_all_sc_route G T A B c' (M - {(i,j)})" using ri_all_cut_squareD[OF sq(1) ij] by (elim exE conjE)
  obtain B' C d' where b': "ri_all_cut G T Q j B'" and cc: "ri_all_cut G T R k C"
    and second: "ri_all_sc_route G T B' C d' (N - {(j,k)})" using ri_all_cut_squareD[OF sq(2) jk] by (elim exE conjE)
  have eq: "B' = B" by (rule ri_all_cut_unique[OF b' b])
  have second': "ri_all_sc_route G T B C d' (N - {(j,k)})" by (fact second[unfolded eq])
  note mp = ri_route_bij_parts[OF ri_all_sc_route_bij[OF l]]
  note np = ri_route_bij_parts[OF ri_all_sc_route_bij[OF r]]
  note route_eq = ri_route_delete_comp[OF ij jk mp(3) mp(4) np(3) np(4)]
  have res: "ri_all_sc_route G T A C (RIBCTrans c' d') (ri_route_comp M N - {(i,k)})"
    by (fact ri_all_sc_route.SCTrans[OF first second', unfolded route_eq])
  show "\<exists>A B c. ri_all_cut G T P i A \<and> ri_all_cut G T R k B \<and>
    ri_all_sc_route G T A B c (ri_route_comp M N - {(i,k)})"
    by (rule exI, rule exI, rule exI, rule conjI, rule a, rule conjI, rule cc, rule res)
qed

end
