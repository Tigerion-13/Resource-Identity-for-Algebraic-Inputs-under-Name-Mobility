theory RI_Boundary_Demand_Semantics
  imports RI_Boundary_Cut_Lifting
begin

section \<open>Boundary Route Residual\<close>

(* Source theory: RI_Boundary_Route_Residual (v1.1.0). Original body follows. *)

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


section \<open>Boundary Residual Context\<close>

(* Source theory: RI_Boundary_Residual_Context (v1.1.0). Original body follows. *)

lemma ri_route_prefix_pair:
  assumes h: "(i,j) \<in> ri_route_prefix xs ys M"
  obtains u v where "(u,v) \<in> M" "i = xs @ u" "j = ys @ v"
  using h unfolding ri_route_prefix_def by auto

lemma ri_route_prefix_id_pair:
  assumes h: "(i,j) \<in> ri_route_prefix xs ys (ri_route_id A)"
  obtains u where "u \<in> A" "i = xs @ u" "j = ys @ u"
  using h unfolding ri_route_prefix_def ri_route_id_def by auto

lemma ri_cut_square_new:
  assumes sq: "ri_cut_square (G(a := Some K)) T P Q M"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "a \<notin> dom G"
  shows "ri_cut_square G T (RIPNew a K P) (RIPNew a K Q) (ri_route_prefix [RIBBody] [RIBBody] M)"
proof (rule ri_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> ri_route_prefix [RIBBody] [RIBBody] M"
  obtain u v where uv: "(u,v) \<in> M" and ix: "i = [RIBBody] @ u" and jx: "j = [RIBBody] @ v"
    using ij by (elim ri_route_prefix_pair)
  obtain A B c where l: "ri_boundary_cut (G(a := Some K)) T P u A"
    and r: "ri_boundary_cut (G(a := Some K)) T Q v B"
    and sc: "ri_sc_route (G(a := Some K)) T A B c (M - {(u,v)})"
    using ri_cut_squareD[OF sq uv] by (elim exE conjE)
  have lc: "ri_boundary_cut G T (RIPNew a K P) i (RIPNew a K A)"
    unfolding ix append_Cons append_Nil by (rule ri_boundary_cut_new[OF l fg ft fr])
  have rc: "ri_boundary_cut G T (RIPNew a K Q) j (RIPNew a K B)"
    unfolding jx append_Cons append_Nil by (rule ri_boundary_cut_new[OF r fg ft fr])
  have res: "ri_sc_route G T (RIPNew a K A) (RIPNew a K B) (RIBCNew G T a K c)
       (ri_route_prefix [RIBBody] [RIBBody] M - {(i,j)})"
    unfolding ix jx using ri_sc_route.SCNew[OF fg ft fr sc] by (simp only: ri_route_prefix_delete)
  show "\<exists>A B c. ri_boundary_cut G T (RIPNew a K P) i A \<and> ri_boundary_cut G T (RIPNew a K Q) j B \<and>
    ri_sc_route G T A B c (ri_route_prefix [RIBBody] [RIBBody] M - {(i,j)})"
    by (rule exI, rule exI, rule exI, rule conjI, rule lc, rule conjI, rule rc, rule res)
qed

lemma ri_cut_square_par:
  assumes l: "ri_sc_route G T P P' c M" and r: "ri_sc_route G T Q Q' d N"
    and sq: "ri_cut_square G T P P' M" "ri_cut_square G T Q Q' N"
  shows "ri_cut_square G T (RIPPar P Q) (RIPPar P' Q')
    (ri_route_prefix [RIBLeft] [RIBLeft] M \<union> ri_route_prefix [RIBRight] [RIBRight] N)"
proof (rule ri_cut_squareI)
  let ?M = "ri_route_prefix [RIBLeft] [RIBLeft] M"
  let ?N = "ri_route_prefix [RIBRight] [RIBRight] N"
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> ?M \<union> ?N"
  note lw = ri_sc_typed[OF ri_sc_route_forget[OF l]]
  note rw = ri_sc_typed[OF ri_sc_route_forget[OF r]]
  from ij show "\<exists>A B c. ri_boundary_cut G T (RIPPar P Q) i A \<and> ri_boundary_cut G T (RIPPar P' Q') j B \<and>
    ri_sc_route G T A B c ((?M \<union> ?N) - {(i,j)})"
  proof (rule UnE)
    assume mem: "(i,j) \<in> ?M"
    obtain u v where uv: "(u,v) \<in> M" and ix: "i = [RIBLeft] @ u" and jx: "j = [RIBLeft] @ v"
      using mem by (elim ri_route_prefix_pair)
    obtain A B e where a: "ri_boundary_cut G T P u A" and b: "ri_boundary_cut G T P' v B"
      and sc: "ri_sc_route G T A B e (M - {(u,v)})" using ri_cut_squareD[OF sq(1) uv] by (elim exE conjE)
    have ca: "ri_boundary_cut G T (RIPPar P Q) i (RIPPar A Q)"
      unfolding ix append_Cons append_Nil by (rule ri_boundary_cut_left[OF a rw[THEN conjunct1]])
    have cb: "ri_boundary_cut G T (RIPPar P' Q') j (RIPPar B Q')"
      unfolding jx append_Cons append_Nil by (rule ri_boundary_cut_left[OF b rw[THEN conjunct2]])
    have no: "(i,j) \<notin> ?N" unfolding ix jx ri_route_prefix_def by auto
    have eq: "ri_route_prefix [RIBLeft] [RIBLeft] (M - {(u,v)}) \<union> ?N = (?M \<union> ?N) - {(i,j)}"
      using ri_route_delete_union_left[OF no] by (simp only: ri_route_prefix_delete ix jx)
    have res: "ri_sc_route G T (RIPPar A Q) (RIPPar B Q') (RIBCPar e d) ((?M \<union> ?N) - {(i,j)})"
      by (fact ri_sc_route.SCPar[OF sc r, unfolded eq])
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule ca, rule conjI, rule cb, rule res)
  next
    assume mem: "(i,j) \<in> ?N"
    obtain u v where uv: "(u,v) \<in> N" and ix: "i = [RIBRight] @ u" and jx: "j = [RIBRight] @ v"
      using mem by (elim ri_route_prefix_pair)
    obtain A B e where a: "ri_boundary_cut G T Q u A" and b: "ri_boundary_cut G T Q' v B"
      and sc: "ri_sc_route G T A B e (N - {(u,v)})" using ri_cut_squareD[OF sq(2) uv] by (elim exE conjE)
    have ca: "ri_boundary_cut G T (RIPPar P Q) i (RIPPar P A)"
      unfolding ix append_Cons append_Nil by (rule ri_boundary_cut_right[OF a lw[THEN conjunct1]])
    have cb: "ri_boundary_cut G T (RIPPar P' Q') j (RIPPar P' B)"
      unfolding jx append_Cons append_Nil by (rule ri_boundary_cut_right[OF b lw[THEN conjunct2]])
    have no: "(i,j) \<notin> ?M" unfolding ix jx ri_route_prefix_def by auto
    have eq: "?M \<union> ri_route_prefix [RIBRight] [RIBRight] (N - {(u,v)}) = (?M \<union> ?N) - {(i,j)}"
      using ri_route_delete_union_right[OF no] by (simp only: ri_route_prefix_delete ix jx)
    have res: "ri_sc_route G T (RIPPar P A) (RIPPar P' B) (RIBCPar c e) ((?M \<union> ?N) - {(i,j)})"
      by (fact ri_sc_route.SCPar[OF l sc, unfolded eq])
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule ca, rule conjI, rule cb, rule res)
  qed
qed

lemma ri_cut_square_algout:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes l: "ri_proc_wf G T (RIPVOut a v)" and r: "ri_proc_wf G T (RIPVOut a w)"
  shows "ri_cut_square G T (RIPVOut a v) (RIPVOut a w) (ri_route_id {[]})"
proof (rule ri_cut_squareI)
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
  show "\<exists>A B c. ri_boundary_cut G T (RIPVOut a v) i A \<and> ri_boundary_cut G T (RIPVOut a w) j B \<and>
    ri_sc_route G T A B c (ri_route_id {[]} - {(i,j)})"
    unfolding ix jx by (rule exI, rule exI, rule exI, rule conjI, rule lc, rule conjI, rule rc, rule res[unfolded ix jx])
qed


section \<open>Boundary Residual Generators\<close>

(* Source theory: RI_Boundary_Residual_Generators (v1.1.0). Original body follows. *)

lemma ri_cut_square_parunit:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wl: "ri_proc_wf G T (RIPPar P RIPZero)"
    and wr: "ri_proc_wf G T P"
  shows "ri_cut_square G T (RIPPar P RIPZero) P ((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions P))))"
proof (rule ri_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions P)))"
  note left_parts = ri_completion_wf_par_components[OF wl]
  show "\<exists>A B c. ri_boundary_cut G T (RIPPar P RIPZero) i A \<and> ri_boundary_cut G T P j B \<and> ri_sc_route G T A B c (((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions P)))) - {(i,j)})"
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
    have res: "\<exists>c. ri_sc_route G T (RIPPar A RIPZero) A c (((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions P)))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_sc_route.SCParUnit[OF wla wra])
    from res obtain c where rr: "ri_sc_route G T (RIPPar A RIPZero) A c (((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions P)))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  qed
qed

lemma ri_cut_square_parcomm:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wl: "ri_proc_wf G T (RIPPar P Q)"
    and wr: "ri_proc_wf G T (RIPPar Q P)"
  shows "ri_cut_square G T (RIPPar P Q) (RIPPar Q P) ((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q)))))"
proof (rule ri_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))"
  note left_parts = ri_completion_wf_par_components[OF wl]
  note right_parts = ri_completion_wf_par_components[OF wr]
  from ij show "\<exists>A B c. ri_boundary_cut G T (RIPPar P Q) i A \<and> ri_boundary_cut G T (RIPPar Q P) j B \<and> ri_sc_route G T A B c (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))) - {(i,j)})"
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
    have res: "\<exists>c. ri_sc_route G T (RIPPar A Q) (RIPPar Q A) c (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_sc_route.SCParComm[OF wla wra])
    from res obtain c where rr: "ri_sc_route G T (RIPPar A Q) (RIPPar Q A) c (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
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
    have res: "\<exists>c. ri_sc_route G T (RIPPar P A) (RIPPar A P) c (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_sc_route.SCParComm[OF wla wra])
    from res obtain c where rr: "ri_sc_route G T (RIPPar P A) (RIPPar A P) c (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  qed
qed

lemma ri_cut_square_parassoc:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wl: "ri_proc_wf G T (RIPPar (RIPPar P Q) R)"
    and wr: "ri_proc_wf G T (RIPPar P (RIPPar Q R))"
  shows "ri_cut_square G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R)) ((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R))))))"
proof (rule ri_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))"
  note left_parts = ri_completion_wf_par_components[OF wl]
  note leftL_parts = ri_completion_wf_par_components[OF left_parts[THEN conjunct1]]
  note right_parts = ri_completion_wf_par_components[OF wr]
  note rightR_parts = ri_completion_wf_par_components[OF right_parts[THEN conjunct2]]
  from ij show "\<exists>A B c. ri_boundary_cut G T (RIPPar (RIPPar P Q) R) i A \<and> ri_boundary_cut G T (RIPPar P (RIPPar Q R)) j B \<and> ri_sc_route G T A B c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)})"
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
    have res: "\<exists>c. ri_sc_route G T (RIPPar (RIPPar A Q) R) (RIPPar A (RIPPar Q R)) c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_sc_route.SCParAssoc[OF wla wra])
    from res obtain c where rr: "ri_sc_route G T (RIPPar (RIPPar A Q) R) (RIPPar A (RIPPar Q R)) c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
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
    have res: "\<exists>c. ri_sc_route G T (RIPPar (RIPPar P A) R) (RIPPar P (RIPPar A R)) c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_sc_route.SCParAssoc[OF wla wra])
    from res obtain c where rr: "ri_sc_route G T (RIPPar (RIPPar P A) R) (RIPPar P (RIPPar A R)) c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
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
    have res: "\<exists>c. ri_sc_route G T (RIPPar (RIPPar P Q) A) (RIPPar P (RIPPar Q A)) c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_sc_route.SCParAssoc[OF wla wra])
    from res obtain c where rr: "ri_sc_route G T (RIPPar (RIPPar P Q) A) (RIPPar P (RIPPar Q A)) c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  qed
qed

lemma ri_cut_square_newcomm:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fa: "a \<notin> dom G"
    and fb: "b \<notin> dom G"
    and ne: "a \<noteq> b"
    and wl: "ri_proc_wf G T (RIPNew a K (RIPNew b L P))"
    and wr: "ri_proc_wf G T (RIPNew b L (RIPNew a K P))"
  shows "ri_cut_square G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P)) ((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions P))))"
proof (rule ri_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions P)))"
  have left_body: "ri_proc_wf (G(a := Some K)) T (RIPNew b L P)" by (rule ri_boundary_wf_new_body[OF wl fa])
  have leftB_fresh: "b \<notin> dom (G(a := Some K))" using fb ne unfolding ri_scope_dom_update by auto
  have leftB_body: "ri_proc_wf ((G(a := Some K))(b := Some L)) T P" by (rule ri_boundary_wf_new_body[OF left_body leftB_fresh])
  have right_body: "ri_proc_wf (G(b := Some L)) T (RIPNew a K P)" by (rule ri_boundary_wf_new_body[OF wr fb])
  have rightB_fresh: "a \<notin> dom (G(b := Some L))" using fa ne unfolding ri_scope_dom_update by auto
  have rightB_body: "ri_proc_wf ((G(b := Some L))(a := Some K)) T P" by (rule ri_boundary_wf_new_body[OF right_body rightB_fresh])
  show "\<exists>A B c. ri_boundary_cut G T (RIPNew a K (RIPNew b L P)) i A \<and> ri_boundary_cut G T (RIPNew b L (RIPNew a K P)) j B \<and> ri_sc_route G T A B c (((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions P)))) - {(i,j)})"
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
    have res: "\<exists>c. ri_sc_route G T (RIPNew a K (RIPNew b L A)) (RIPNew b L (RIPNew a K A)) c (((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions P)))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_sc_route.SCNewComm[OF fa fb ne wla wra])
    from res obtain c where rr: "ri_sc_route G T (RIPNew a K (RIPNew b L A)) (RIPNew b L (RIPNew a K A)) c (((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions P)))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  qed
qed

lemma ri_cut_square_extr:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fa: "a \<notin> dom G"
    and fr: "a \<notin> ri_proc_names P"
    and wl: "ri_proc_wf G T (RIPNew a K (RIPPar P Q))"
    and wr: "ri_proc_wf G T (RIPPar P (RIPNew a K Q))"
  shows "ri_cut_square G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q)) ((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q)))))"
proof (rule ri_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))"
  have left_body: "ri_proc_wf (G(a := Some K)) T (RIPPar P Q)" by (rule ri_boundary_wf_new_body[OF wl fa])
  note leftB_parts = ri_completion_wf_par_components[OF left_body]
  note right_parts = ri_completion_wf_par_components[OF wr]
  have rightR_body: "ri_proc_wf (G(a := Some K)) T Q" by (rule ri_boundary_wf_new_body[OF right_parts[THEN conjunct2] fa])
  from ij show "\<exists>A B c. ri_boundary_cut G T (RIPNew a K (RIPPar P Q)) i A \<and> ri_boundary_cut G T (RIPPar P (RIPNew a K Q)) j B \<and> ri_sc_route G T A B c (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))) - {(i,j)})"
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
    have res: "\<exists>c. ri_sc_route G T (RIPNew a K (RIPPar A Q)) (RIPPar A (RIPNew a K Q)) c (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_sc_route.SCExtr[OF fa fr_a wla wra])
    from res obtain c where rr: "ri_sc_route G T (RIPNew a K (RIPPar A Q)) (RIPPar A (RIPNew a K Q)) c (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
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
    have res: "\<exists>c. ri_sc_route G T (RIPNew a K (RIPPar P A)) (RIPPar P (RIPNew a K A)) c (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_sc_route.SCExtr[OF fa fr wla wra])
    from res obtain c where rr: "ri_sc_route G T (RIPNew a K (RIPPar P A)) (RIPPar P (RIPNew a K A)) c (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  qed
qed


section \<open>Boundary SC Residual\<close>

(* Source theory: RI_Boundary_SC_Residual (v1.1.0). Original body follows. *)

text \<open>Every original SC certificate supports a residual square at
  each of its actual pairs. No independent matching is chosen.\<close>
theorem ri_sc_route_cut_square:
  assumes h: "ri_sc_route G T P Q c M"
  shows "ri_cut_square G T P Q M"
  using h
proof (induction rule: ri_sc_route.induct)
  case SCRef
  show ?case by (rule ri_cut_square_ref[OF SCRef.hyps])
next
  case SCSym
  show ?case by (rule ri_cut_square_sym[OF SCSym.IH])
next
  case SCTrans
  show ?case by (rule ri_cut_square_trans[OF SCTrans.hyps(1,2) SCTrans.IH(1,2)])
next
  case SCParUnit
  show ?case by (rule ri_cut_square_parunit[OF SCParUnit.hyps])
next
  case SCParComm
  show ?case by (rule ri_cut_square_parcomm[OF SCParComm.hyps])
next
  case SCParAssoc
  show ?case by (rule ri_cut_square_parassoc[OF SCParAssoc.hyps])
next
  case SCNewUnit
  show ?case by (rule ri_cut_square_empty)
next
  case SCNewComm
  show ?case by (rule ri_cut_square_newcomm[OF SCNewComm.hyps])
next
  case SCExtr
  show ?case by (rule ri_cut_square_extr[OF SCExtr.hyps])
next
  case SCAlgOut
  show ?case by (rule ri_cut_square_algout[OF SCAlgOut.hyps(3,4)])
next
  case SCAlgNGuard
  show ?case by (rule ri_cut_square_empty)
next
  case SCAlgVGuard
  show ?case by (rule ri_cut_square_empty)
next
  case SCPar
  show ?case by (rule ri_cut_square_par[OF SCPar.hyps(1,2) SCPar.IH(1,2)])
next
  case SCRep
  show ?case by (rule ri_cut_square_empty)
next
  case SCNew
  show ?case by (rule ri_cut_square_new[OF SCNew.IH SCNew.hyps(1,2,3)])
next
  case SCNIn
  show ?case by (rule ri_cut_square_empty)
next
  case SCVIn
  show ?case by (rule ri_cut_square_empty)
next
  case SCNGuard
  show ?case by (rule ri_cut_square_empty)
next
  case SCVGuard
  show ?case by (rule ri_cut_square_empty)
qed

lemma ri_sc_route_cut_residual:
  assumes h: "ri_sc_route G T P Q c M" and ij: "(i,j) \<in> M"
    and l: "ri_boundary_cut G T P i A" and r: "ri_boundary_cut G T Q j B"
  shows "\<exists>d. ri_sc_route G T A B d (M - {(i,j)})"
proof -
  obtain A' B' d where a: "ri_boundary_cut G T P i A'" and b: "ri_boundary_cut G T Q j B'"
    and sc: "ri_sc_route G T A' B' d (M - {(i,j)})"
    using ri_cut_squareD[OF ri_sc_route_cut_square[OF h] ij] by (elim exE conjE)
  have ea: "A' = A" by (rule ri_boundary_cut_unique[OF a l])
  have eb: "B' = B" by (rule ri_boundary_cut_unique[OF b r])
  show ?thesis by (rule exI[where x=d], fact sc[unfolded ea eb])
qed

text \<open>Iterate along a list of actual pairs of the original relation.
  Residual certificates are generated by the preceding theorem and the
  next pair is still in the exact residual relation. The endpoints are
  the existing ordered cuts, not a new erasure judgement.\<close>
theorem ri_sc_route_cuts_exists:
  fixes ps :: "(ri_boundary_path \<times> ri_boundary_path) list"
  assumes h: "ri_sc_route G T P Q c M"
    and di: "distinct ps" and sub: "set ps \<subseteq> M"
  shows "\<exists>A B d. ri_boundary_cuts G T P (map fst ps) A \<and>
    ri_boundary_cuts G T Q (map snd ps) B \<and> ri_sc_route G T A B d (M - set ps)"
  using h di sub
proof (induction ps arbitrary: P Q c M)
  case Nil
  note wf = ri_sc_typed[OF ri_sc_route_forget[OF Nil.prems(1)]]
  have l: "ri_boundary_cuts G T P [] P" by (rule ri_boundary_cuts.BCNil, rule wf[THEN conjunct1])
  have r: "ri_boundary_cuts G T Q [] Q" by (rule ri_boundary_cuts.BCNil, rule wf[THEN conjunct2])
  show ?case by (simp only: list.map list.set Diff_empty, rule exI[where x=P], rule exI[where x=Q],
      rule exI[where x=c], rule conjI, rule l, rule conjI, rule r, rule Nil.prems(1))
next
  case (Cons e ps)
  obtain i j where e: "e = (i,j)" by (cases e) simp
  have mem: "(i,j) \<in> M" using Cons.prems(3) unfolding e by auto
  obtain A B d where l: "ri_boundary_cut G T P i A" and r: "ri_boundary_cut G T Q j B"
    and sc: "ri_sc_route G T A B d (M - {(i,j)})"
    using ri_cut_squareD[OF ri_sc_route_cut_square[OF Cons.prems(1)] mem] by (elim exE conjE)
  have tail: "distinct ps" using Cons.prems(2) by simp
  have sub': "set ps \<subseteq> M - {(i,j)}" using Cons.prems(2,3) unfolding e by auto
  obtain A' B' d' where a: "ri_boundary_cuts G T A (map fst ps) A'"
    and b: "ri_boundary_cuts G T B (map snd ps) B'"
    and sc': "ri_sc_route G T A' B' d' ((M - {(i,j)}) - set ps)"
    using Cons.IH[OF sc tail sub'] by (elim exE conjE)
  have ca: "ri_boundary_cuts G T P (map fst (e # ps)) A'"
    unfolding e by (simp only: list.map fst_conv, rule ri_boundary_cuts.BCCons[OF l a])
  have cb: "ri_boundary_cuts G T Q (map snd (e # ps)) B'"
    unfolding e by (simp only: list.map snd_conv, rule ri_boundary_cuts.BCCons[OF r b])
  have eq: "(M - {(i,j)}) - set ps = M - set (e # ps)" unfolding e by auto
  have res: "ri_sc_route G T A' B' d' (M - set (e # ps))" by (fact sc'[unfolded eq])
  show ?case by (rule exI, rule exI, rule exI, rule conjI, rule ca, rule conjI, rule cb, rule res)
qed

lemma ri_sc_route_cuts_residual:
  fixes ps :: "(ri_boundary_path \<times> ri_boundary_path) list"
  assumes h: "ri_sc_route G T P Q c M" and di: "distinct ps" and sub: "set ps \<subseteq> M"
    and l: "ri_boundary_cuts G T P (map fst ps) A" and r: "ri_boundary_cuts G T Q (map snd ps) B"
  shows "\<exists>d. ri_sc_route G T A B d (M - set ps)"
proof -
  obtain A' B' d where a: "ri_boundary_cuts G T P (map fst ps) A'"
    and b: "ri_boundary_cuts G T Q (map snd ps) B'"
    and sc: "ri_sc_route G T A' B' d (M - set ps)"
    using ri_sc_route_cuts_exists[OF h di sub] by (elim exE conjE)
  have ea: "A' = A" by (rule ri_boundary_cuts_unique[OF a l])
  have eb: "B' = B" by (rule ri_boundary_cuts_unique[OF b r])
  show ?thesis by (rule exI[where x=d], fact sc[unfolded ea eb])
qed

lemma ri_sc_cuts_residual:
  fixes ps :: "(ri_boundary_path \<times> ri_boundary_path) list"
  assumes h: "ri_sc_route G T P Q c M" and di: "distinct ps" and sub: "set ps \<subseteq> M"
    and l: "ri_boundary_cuts G T P (map fst ps) A" and r: "ri_boundary_cuts G T Q (map snd ps) B"
  shows "ri_sc G T A B"
proof -
  obtain d where sc: "ri_sc_route G T A B d (M - set ps)"
    using ri_sc_route_cuts_residual[OF h di sub l r] by (elim exE)
  show ?thesis by (rule ri_sc_route_forget[OF sc])
qed


text \<open>Regression: the left output in the source of a commutation
  of two equal outputs is paired with the right output in the target.
  Cutting this pair leaves the opposite pair, rather than an arbitrary
  matching of identical payloads.\<close>
lemma ri_boundary_equal_outputs_cross_residual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPVOut a v)"
  shows "\<exists>c. ri_sc_route G T
    (RIPPar RIPZero (RIPVOut a v)) (RIPPar (RIPVOut a v) RIPZero) c
    {([RIBRight], [RIBLeft])}"
proof -
  let ?O = "(RIPVOut a v :: 'd ri_proc)"
  let ?P = "RIPPar ?O ?O"
  let ?M = "ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions ?O)) \<union>
    ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions ?O))"
  note fin = ri_proc_wf_finite[OF wf]
  have p: "ri_proc_wf G T ?P"
    by (rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] wf wf])
  have orig: "ri_sc_route G T ?P ?P (RIBCParComm G T ?O ?O) ?M"
    by (rule ri_sc_route.SCParComm[OF p p])
  have l: "ri_boundary_cut G T ?P [RIBLeft] (RIPPar RIPZero ?O)"
    by (rule ri_boundary_equal_outputs_distinct_cuts[OF wf, THEN conjunct1])
  have r: "ri_boundary_cut G T ?P [RIBRight] (RIPPar ?O RIPZero)"
    by (rule ri_boundary_equal_outputs_distinct_cuts[OF wf, THEN conjunct2, THEN conjunct1])
  have eq: "?M = {([RIBLeft], [RIBRight]), ([RIBRight], [RIBLeft])}"
    by (auto simp: ri_output_positions_out ri_route_prefix_def ri_route_id_def)
  have mem: "([RIBLeft], [RIBRight]) \<in> ?M" unfolding eq by simp
  have res: "\<exists>c. ri_sc_route G T (RIPPar RIPZero ?O) (RIPPar ?O RIPZero) c
    (?M - {([RIBLeft], [RIBRight])})"
    by (rule ri_sc_route_cut_residual[OF orig mem l r])
  have rest: "?M - {([RIBLeft], [RIBRight])} = {([RIBRight], [RIBLeft])}"
    unfolding eq by auto
  show ?thesis by (fact res[unfolded rest])
qed


section \<open>Boundary Demand Semantics\<close>

(* Source theory: RI_Boundary_Demand_Semantics (v1.1.0). Original body follows. *)

text \<open>Change the external assignment at its declared demand coordinates,
without changing the primitive, the demand label, or its derivative.
The original full substitution graph is retained as the comparison graph.\<close>
lemma ri_boundary_demand_maps_equiv:
  assumes ok: "ri_demand_ok G T d"
    and sem: "\<And>z a D. d z = Some a \<Longrightarrow> G a = Some (RIValueKind D) \<Longrightarrow> ri_value_eq T D (u z) (v z)"
  shows "ri_vmaps_equiv (ri_demand_target G T d) T
    (ri_demand_subst (dom d) u) (ri_demand_subst (dom d) v)"
proof (unfold ri_vmaps_equiv_def, intro allI impI)
  fix z D assume dec: "ri_demand_target G T d z = Some D"
  show "ri_value_eq T D (ri_demand_subst (dom d) u z) (ri_demand_subst (dom d) v z)"
  proof (cases "d z")
    case None
    have no: "z \<notin> dom d" using None by (simp add: dom_def)
    have at: "ri_demand_target G T d z = T z" by (rule ri_demand_target_old[OF no])
    have old: "T z = Some D" by (fact dec[unfolded at])
    have adm: "ri_value_adm T (RI_X z) D" by (rule ri_value_adm.Var, rule old)
    show ?thesis unfolding ri_demand_subst_def by (simp only: no if_False, rule ri_value_eq_self, rule adm)
  next
    case (Some a)
    have mem: "z \<in> dom d" using Some by (simp add: dom_def)
    obtain E where a: "G a = Some (RIValueKind E)" using ok Some unfolding ri_demand_ok_def by blast
    have target: "ri_demand_target G T d z = Some E" by (rule ri_demand_target_new[where G=G and T=T and d=d and z=z and a=a and D=E], rule Some, rule a)
    have eq: "E = D" using target dec by simp
    have a': "G a = Some (RIValueKind D)" by (fact a[unfolded eq])
    have ev: "ri_value_eq T D (u z) (v z)" by (rule sem, rule Some, rule a')
    show ?thesis unfolding ri_demand_subst_def by (simp only: mem if_True, rule ev)
  qed
qed

lemma ri_boundary_demand_replace:
  assumes ok: "ri_demand_ok G T d"
    and pay: "ri_demand_assignment G T d v"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    and sem: "\<And>z a D. d z = Some a \<Longrightarrow> G a = Some (RIValueKind D) \<Longrightarrow> ri_value_eq T D (v z) (u z)"
  shows "\<exists>W. ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) v) A W \<and> ri_sc G T W R"
proof -
  have wf: "ri_proc_wf G (ri_demand_target G T d) A" by (rule ri_proc_subst_source[OF graph])
  have dst: "ri_proc_wf G T R" by (rule ri_proc_subst_target[OF graph])
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[OF dst, THEN conjunct2])
  obtain W where w: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) v) A W"
    using ri_demand_full_total[OF ok pay wf ft] by (elim exE)
  have eq: "ri_vmaps_equiv (ri_demand_target G T d) T (ri_demand_subst (dom d) v) (ri_demand_subst (dom d) u)"
  proof (rule ri_boundary_demand_maps_equiv[OF ok])
    fix z a D assume at: "d z = Some a" and dec: "G a = Some (RIValueKind D)"
    show "ri_value_eq T D (v z) (u z)" by (rule sem[OF at dec])
  qed
  have sc: "ri_sc G T W R" by (rule ri_proc_subst_value_cong[OF w graph eq])
  show ?thesis by (rule exI[where x=W], rule conjI, rule w, rule sc)
qed

end
