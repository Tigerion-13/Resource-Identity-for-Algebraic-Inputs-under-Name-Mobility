theory RI_Boundary_Route_Residual
  imports RI_Boundary_Cut_Lifting
begin

text \<open>Delete one paired occurrence, without rematching any survivor.\<close>
lemma ri_route_id_delete:
  "ri_route_id (A - {i}) = ri_route_id A - {(i,i)}"
  unfolding ri_route_id_def by auto

lemma ri_route_prefix_delete:
  "ri_route_prefix xs ys (M - {(i,j)}) =
    ri_route_prefix xs ys M - {(xs @ i,ys @ j)}"
  unfolding ri_route_prefix_def by auto

lemma ri_route_delete_union_left:
  assumes no: "(i,j) \<notin> N"
  shows "(M - {(i,j)}) \<union> N = (M \<union> N) - {(i,j)}"
  using no by auto
lemma ri_route_delete_union_right:
  assumes no: "(i,j) \<notin> M"
  shows "M \<union> (N - {(i,j)}) = (M \<union> N) - {(i,j)}"
  using no by auto

lemma ri_route_delete_converse:
  "converse (M - {(i,j)}) = converse M - {(j,i)}"
  by auto

lemma ri_route_delete_comp:
  assumes l: "(i,j) \<in> M" and r: "(j,k) \<in> N"
    and f: "ri_route_functional M" and g: "ri_route_functional (converse M)"
    and h: "ri_route_functional N" and t: "ri_route_functional (converse N)"
  shows "ri_route_comp (M - {(i,j)}) (N - {(j,k)}) = ri_route_comp M N - {(i,k)}"
proof (rule equalityI)
  show "ri_route_comp (M - {(i,j)}) (N - {(j,k)}) \<subseteq> ri_route_comp M N - {(i,k)}"
  proof (rule subsetI)
    fix e assume e: "e \<in> ri_route_comp (M - {(i,j)}) (N - {(j,k)})"
    obtain a b where ab: "e = (a,b)" by (cases e) simp
    obtain x where ax: "(a,x) \<in> M - {(i,j)}" and xb: "(x,b) \<in> N - {(j,k)}"
      using e unfolding ab ri_route_comp_def by auto
    have ax0: "(a,x) \<in> M" by (rule DiffD1[OF ax])
    have xb0: "(x,b) \<in> N" by (rule DiffD1[OF xb])
    have mem: "(a,b) \<in> ri_route_comp M N" unfolding ri_route_comp_def using ax0 xb0 by auto
    have ne: "(a,b) \<notin> {(i,k)}"
    proof
      assume eq: "(a,b) \<in> {(i,k)}"
      have ai: "a = i" using eq by simp
      have ix: "(i,x) \<in> M" by (fact ax0[unfolded ai])
      have xj: "x = j" by (rule ri_route_functional_at[OF f ix l])
      have bad: "(i,j) \<in> M - {(i,j)}" by (fact ax[unfolded ai xj])
      show False using bad by simp
    qed
    show "e \<in> ri_route_comp M N - {(i,k)}" unfolding ab by (rule DiffI[OF mem ne])
  qed
next
  show "ri_route_comp M N - {(i,k)} \<subseteq> ri_route_comp (M - {(i,j)}) (N - {(j,k)})"
  proof (rule subsetI)
    fix e assume e: "e \<in> ri_route_comp M N - {(i,k)}"
    obtain a b where ab: "e = (a,b)" by (cases e) simp
    have mem: "(a,b) \<in> ri_route_comp M N" using e unfolding ab by (rule DiffD1)
    obtain x where ax: "(a,x) \<in> M" and xb: "(x,b) \<in> N"
      using mem unfolding ri_route_comp_def by auto
    have ax1: "(a,x) \<notin> {(i,j)}"
    proof
      assume eq: "(a,x) \<in> {(i,j)}"
      have ai: "a = i" and xj: "x = j" using eq by simp_all
      have jb: "(j,b) \<in> N" by (fact xb[unfolded xj])
      have bk: "b = k" by (rule ri_route_functional_at[OF h jb r])
      show False using e unfolding ab ai bk by simp
    qed
    have xb1: "(x,b) \<notin> {(j,k)}"
    proof
      assume eq: "(x,b) \<in> {(j,k)}"
      have xj: "x = j" and bk: "b = k" using eq by simp_all
      have ja: "(j,a) \<in> converse M" using ax unfolding xj by (rule converseI)
      have ji: "(j,i) \<in> converse M" by (rule converseI[OF l])
      have ai: "a = i" by (rule ri_route_functional_at[OF g ja ji])
      show False using e unfolding ab ai bk by simp
    qed
    have ax2: "(a,x) \<in> M - {(i,j)}" by (rule DiffI[OF ax ax1])
    have xb2: "(x,b) \<in> N - {(j,k)}" by (rule DiffI[OF xb xb1])
    show "e \<in> ri_route_comp (M - {(i,j)}) (N - {(j,k)})"
      unfolding ab ri_route_comp_def using ax2 xb2 by auto
  qed
qed

text \<open>A residual route is stronger than an unlabelled SC proof:
  the entire surviving relation is prescribed.\<close>
definition ri_cut_square where
  "ri_cut_square G T P Q M \<longleftrightarrow>
    (\<forall>i j. (i,j) \<in> M \<longrightarrow> (\<exists>A B c.
      ri_boundary_cut G T P i A \<and> ri_boundary_cut G T Q j B \<and>
      ri_sc_route G T A B c (M - {(i,j)})))"

lemma ri_cut_squareI:
  assumes h: "\<And>i j. (i,j) \<in> M \<Longrightarrow> \<exists>A B c.
      ri_boundary_cut G T P i A \<and> ri_boundary_cut G T Q j B \<and>
      ri_sc_route G T A B c (M - {(i,j)})"
  shows "ri_cut_square G T P Q M"
  unfolding ri_cut_square_def by (intro allI impI, rule h)
lemma ri_cut_squareD:
  assumes h: "ri_cut_square G T P Q M" and ij: "(i,j) \<in> M"
  shows "\<exists>A B c. ri_boundary_cut G T P i A \<and> ri_boundary_cut G T Q j B \<and>
      ri_sc_route G T A B c (M - {(i,j)})"
  proof -
  note at = h[unfolded ri_cut_square_def, THEN spec[where x=i], THEN spec[where x=j]]
  show ?thesis by (rule mp[OF at ij])
qed

lemma ri_cut_square_empty: "ri_cut_square G T P Q {}"
  unfolding ri_cut_square_def by simp

lemma ri_cut_square_ref:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_cut_square G T P P (ri_route_id (ri_output_positions P))"
proof (rule ri_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> ri_route_id (ri_output_positions P)"
  have pos: "i \<in> ri_output_positions P" and eq: "j = i" using ij unfolding ri_route_id_def by auto
  obtain A where cut: "ri_boundary_cut G T P i A" using ri_boundary_cut_exists[OF wf pos] by (elim exE)
  have route: "ri_sc_route G T A A (RIBCRef G T A) (ri_route_id (ri_output_positions A))"
    by (rule ri_sc_route.SCRef, rule ri_boundary_cut_typed[OF cut])
  have r: "ri_sc_route G T A A (RIBCRef G T A) (ri_route_id (ri_output_positions P) - {(i,i)})"
    by (fact route[unfolded ri_boundary_cut_positions[OF cut] ri_route_id_delete])
  show "\<exists>A B c. ri_boundary_cut G T P i A \<and> ri_boundary_cut G T P j B \<and>
      ri_sc_route G T A B c (ri_route_id (ri_output_positions P) - {(i,j)})"
    unfolding eq by (rule exI, rule exI, rule exI, rule conjI, rule cut, rule conjI, rule cut, rule r)
qed

lemma ri_cut_square_sym:
  assumes sq: "ri_cut_square G T P Q M"
  shows "ri_cut_square G T Q P (converse M)"
proof (rule ri_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> converse M"
  have ji: "(j,i) \<in> M" by (rule converseD[OF ij])
  obtain A B c where l: "ri_boundary_cut G T P j A" and r: "ri_boundary_cut G T Q i B"
    and res: "ri_sc_route G T A B c (M - {(j,i)})" using ri_cut_squareD[OF sq ji] by (elim exE conjE)
  have out: "ri_sc_route G T B A (RIBCSym c) (converse M - {(i,j)})"
    using ri_sc_route.SCSym[OF res] by (simp only: ri_route_delete_converse)
  show "\<exists>A B c. ri_boundary_cut G T Q i A \<and> ri_boundary_cut G T P j B \<and>
    ri_sc_route G T A B c (converse M - {(i,j)})"
    by (rule exI, rule exI, rule exI, rule conjI, rule r, rule conjI, rule l, rule out)
qed

lemma ri_cut_square_trans:
  assumes l: "ri_sc_route G T P Q c M" and r: "ri_sc_route G T Q R d N"
    and sq: "ri_cut_square G T P Q M" "ri_cut_square G T Q R N"
  shows "ri_cut_square G T P R (ri_route_comp M N)"
proof (rule ri_cut_squareI)
  fix i k :: ri_boundary_path
  assume ik: "(i,k) \<in> ri_route_comp M N"
  obtain j where ij: "(i,j) \<in> M" and jk: "(j,k) \<in> N" using ik unfolding ri_route_comp_def by auto
  obtain A B c' where a: "ri_boundary_cut G T P i A" and b: "ri_boundary_cut G T Q j B"
    and first: "ri_sc_route G T A B c' (M - {(i,j)})" using ri_cut_squareD[OF sq(1) ij] by (elim exE conjE)
  obtain B' C d' where b': "ri_boundary_cut G T Q j B'" and cc: "ri_boundary_cut G T R k C"
    and second: "ri_sc_route G T B' C d' (N - {(j,k)})" using ri_cut_squareD[OF sq(2) jk] by (elim exE conjE)
  have eq: "B' = B" by (rule ri_boundary_cut_unique[OF b' b])
  have second': "ri_sc_route G T B C d' (N - {(j,k)})" by (fact second[unfolded eq])
  note mp = ri_route_bij_parts[OF ri_sc_route_bij[OF l]]
  note np = ri_route_bij_parts[OF ri_sc_route_bij[OF r]]
  note route_eq = ri_route_delete_comp[OF ij jk mp(3) mp(4) np(3) np(4)]
  have res: "ri_sc_route G T A C (RIBCTrans c' d') (ri_route_comp M N - {(i,k)})"
    by (fact ri_sc_route.SCTrans[OF first second', unfolded route_eq])
  show "\<exists>A B c. ri_boundary_cut G T P i A \<and> ri_boundary_cut G T R k B \<and>
    ri_sc_route G T A B c (ri_route_comp M N - {(i,k)})"
    by (rule exI, rule exI, rule exI, rule conjI, rule a, rule conjI, rule cc, rule res)
qed

end
