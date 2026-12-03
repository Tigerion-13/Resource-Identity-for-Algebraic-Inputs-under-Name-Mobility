theory RI_Boundary_Residual_Context
  imports RI_Boundary_Route_Residual
begin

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
  fixes G :: "'d::fs ri_nctx"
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

end
