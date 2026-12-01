theory RI_Marked_SC_Transport
  imports RI_Marked_Inversion
begin

text \<open>Existential commuting square for the paired replacement relation.
The horizontal edges are original typed SC, not replacement steps.
The square is proved simultaneously in both directions, as SC-Sym
requires the reverse direction of the actual premise. This is an
alpha-class comparison theorem, not a physical occurrence-ID bijection.\<close>

definition ri_marked_sc_transfer where
  "ri_marked_sc_transfer k G T P Q \<longleftrightarrow>
    (\<forall>A. ri_marked k G T P A \<longrightarrow>
      (\<exists>B. ri_sc G T A B \<and> ri_marked k G T Q B))"

lemma ri_marked_sc_transferI:
  assumes step: "\<And>A. ri_marked k G T P A \<Longrightarrow>
    \<exists>B. ri_sc G T A B \<and> ri_marked k G T Q B"
  shows "ri_marked_sc_transfer k G T P Q"
  unfolding ri_marked_sc_transfer_def by (intro allI impI, rule step, assumption)

lemma ri_marked_sc_transferE:
  assumes tr: "ri_marked_sc_transfer k G T P Q" and m: "ri_marked k G T P A"
  obtains B where "ri_sc G T A B" "ri_marked k G T Q B"
proof -
  note point = tr[unfolded ri_marked_sc_transfer_def, THEN spec[where x=A]]
  have ex: "\<exists>B. ri_sc G T A B \<and> ri_marked k G T Q B"
    by (rule mp, rule point, rule m)
  from ex show thesis by (elim exE conjE) (rule that; assumption)
qed

lemma ri_marked_sc_transfer_refl:
  "ri_marked_sc_transfer k G T P P"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T P A"
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T P B"
    by (rule exI[where x=A], rule conjI, rule ri_sc.SCRef, rule ri_marked_target, rule m, rule m)
qed

lemma ri_marked_sc_transfer_trans:
  assumes l: "ri_marked_sc_transfer k G T P Q" and r: "ri_marked_sc_transfer k G T Q R"
  shows "ri_marked_sc_transfer k G T P R"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T P A"
  obtain B where ab: "ri_sc G T A B" and mb: "ri_marked k G T Q B"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule l, rule m)
  obtain C where bc: "ri_sc G T B C" and mc: "ri_marked k G T R C"
    by (rule ri_marked_sc_transferE[where P=Q and Q=R], rule r, rule mb)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T R B"
    by (rule exI[where x=C], rule conjI, rule ri_sc.SCTrans, rule ab, rule bc, rule mc)
qed

text \<open>Each clause below is a directional square. Keeping them
separate avoids repeated expansion of the higher-order transfer predicate.\<close>

lemma ri_marked_transfer_par_unit:
  shows "ri_marked_sc_transfer k G T (RIPPar P RIPZero) (P)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPPar P RIPZero) A"
  obtain X Y where eq: "A = RIPPar X Y"
    and xm: "ri_marked k G T (P) X" and ym: "ri_marked k G T (RIPZero) Y"
    by (rule ri_marked_par_inv[where P="P" and Q="RIPZero" and R=A], rule m)
  have yz: "Y = RIPZero" by (rule ri_marked_zero_inv, rule ym)
  have sc: "ri_sc G T A X" unfolding eq yz
    by (rule ri_sc_par_unit, rule ri_marked_target, rule xm)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (P) B"
    by (rule exI[where x="X"], rule conjI, rule sc, rule xm)
qed

lemma ri_marked_transfer_par_unit_back:
  shows "ri_marked_sc_transfer k G T (P) (RIPPar P RIPZero)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (P) A"
  note fin = ri_proc_wf_finite[OF ri_marked_source[OF m]]
  have z: "ri_marked k G T RIPZero RIPZero"
    by (rule ri_marked.MBase, rule ri_proc_wf.WFZero, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have rel: "ri_marked k G T (RIPPar P RIPZero) (RIPPar A RIPZero)"
    by (rule ri_marked.MPar, rule m, rule z)
  have sc: "ri_sc G T A (RIPPar A RIPZero)"
    by (rule ri_sc.SCSym, rule ri_sc_par_unit, rule ri_marked_target, rule m)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPPar P RIPZero) B"
    by (rule exI[where x="RIPPar A RIPZero"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_par_comm:
  shows "ri_marked_sc_transfer k G T (RIPPar P Q) (RIPPar Q P)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPPar P Q) A"
  obtain X Y where eq: "A = RIPPar X Y"
    and xm: "ri_marked k G T (P) X" and ym: "ri_marked k G T (Q) Y"
    by (rule ri_marked_par_inv[where P="P" and Q="Q" and R=A], rule m)
  have rel: "ri_marked k G T (RIPPar Q P) (RIPPar Y X)"
    by (rule ri_marked.MPar, rule ym, rule xm)
  have sc: "ri_sc G T A (RIPPar Y X)" unfolding eq
    by (rule ri_sc.SCParComm, rule ri_marked_target, rule m[unfolded eq], rule ri_marked_target, rule rel)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPPar Q P) B"
    by (rule exI[where x="RIPPar Y X"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_par_assoc:
  shows "ri_marked_sc_transfer k G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPPar (RIPPar P Q) R) A"
  obtain XY Z where eq: "A = RIPPar XY Z"
    and xym: "ri_marked k G T (RIPPar P Q) XY" and zm: "ri_marked k G T (R) Z"
    by (rule ri_marked_par_inv[where P="RIPPar P Q" and Q="R" and R=A], rule m)
  obtain X Y where eq2: "XY = RIPPar X Y"
    and xm: "ri_marked k G T (P) X" and ym: "ri_marked k G T (Q) Y"
    by (rule ri_marked_par_inv[where P="P" and Q="Q" and R=XY], rule xym)
  have rel: "ri_marked k G T (RIPPar P (RIPPar Q R)) (RIPPar X (RIPPar Y Z))"
    by (rule ri_marked.MPar, rule xm, rule ri_marked.MPar, rule ym, rule zm)
  have sc: "ri_sc G T A (RIPPar X (RIPPar Y Z))" unfolding eq eq2
    by (rule ri_sc.SCParAssoc, rule ri_marked_target, rule m[unfolded eq eq2], rule ri_marked_target, rule rel)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPPar P (RIPPar Q R)) B"
    by (rule exI[where x="RIPPar X (RIPPar Y Z)"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_par_assoc_back:
  shows "ri_marked_sc_transfer k G T (RIPPar P (RIPPar Q R)) (RIPPar (RIPPar P Q) R)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPPar P (RIPPar Q R)) A"
  obtain X YZ where eq: "A = RIPPar X YZ"
    and xm: "ri_marked k G T (P) X" and yzm: "ri_marked k G T (RIPPar Q R) YZ"
    by (rule ri_marked_par_inv[where P="P" and Q="RIPPar Q R" and R=A], rule m)
  obtain Y Z where eq2: "YZ = RIPPar Y Z"
    and ym: "ri_marked k G T (Q) Y" and zm: "ri_marked k G T (R) Z"
    by (rule ri_marked_par_inv[where P="Q" and Q="R" and R=YZ], rule yzm)
  have rel: "ri_marked k G T (RIPPar (RIPPar P Q) R) (RIPPar (RIPPar X Y) Z)"
    by (rule ri_marked.MPar, rule ri_marked.MPar, rule xm, rule ym, rule zm)
  have sc: "ri_sc G T A (RIPPar (RIPPar X Y) Z)" unfolding eq eq2
    by (rule ri_sc.SCSym, rule ri_sc.SCParAssoc, rule ri_marked_target, rule rel, rule ri_marked_target, rule m[unfolded eq eq2])
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPPar (RIPPar P Q) R) B"
    by (rule exI[where x="RIPPar (RIPPar X Y) Z"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_new_unit:
  assumes fr: "a \<notin> dom G"
  shows "ri_marked_sc_transfer k G T (RIPNew a K RIPZero) (RIPZero)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNew a K RIPZero) A"
  obtain X where eq: "A = RIPNew a K X" and xm: "ri_marked k (G(a := Some K)) T RIPZero X"
    by (rule ri_marked_new_at[where a=a and K=K and P=RIPZero and R=A], rule m, rule fr)
  have xz: "X = RIPZero" by (rule ri_marked_zero_inv, rule xm)
  note fin = ri_proc_wf_finite[OF ri_marked_source[OF m]]
  have rel: "ri_marked k G T RIPZero RIPZero"
    by (rule ri_marked.MBase, rule ri_proc_wf.WFZero, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have sc: "ri_sc G T A RIPZero" unfolding eq xz
    by (rule ri_sc_new_unit, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule fr)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPZero) B"
    by (rule exI[where x="RIPZero"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_new_unit_back:
  assumes fr: "a \<notin> dom G"
  shows "ri_marked_sc_transfer k G T (RIPZero) (RIPNew a K RIPZero)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPZero) A"
  have eq: "A = RIPZero" by (rule ri_marked_zero_inv, rule m)
  note fin = ri_proc_wf_finite[OF ri_marked_source[OF m]]
  have orig: "ri_sc G T (RIPNew a K RIPZero) RIPZero"
    by (rule ri_sc_new_unit, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule fr)
  have rel: "ri_marked k G T (RIPNew a K RIPZero) (RIPNew a K RIPZero)"
    by (rule ri_marked.MBase, rule ri_sc_source, rule orig)
  have sc: "ri_sc G T A (RIPNew a K RIPZero)" unfolding eq by (rule ri_sc.SCSym, rule orig)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNew a K RIPZero) B"
    by (rule exI[where x="RIPNew a K RIPZero"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_new_comm:
  assumes a: "a \<notin> dom G" and b: "b \<notin> dom G" and ab: "a \<noteq> b"
  shows "ri_marked_sc_transfer k G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNew a K (RIPNew b L P)) A"
  note fin = ri_proc_wf_finite[OF ri_marked_source[OF m]]
  obtain X where eq: "A = RIPNew a K X" and xm: "ri_marked k (G(a := Some K)) T (RIPNew b L P) X"
    by (rule ri_marked_new_at[where a=a and K=K and P="RIPNew b L P" and R=A], rule m, rule a)
  have ba: "b \<notin> dom (G(a := Some K))" using b ab unfolding ri_scope_dom_update by auto
  have aa: "a \<notin> dom (G(b := Some L))" using a ab unfolding ri_scope_dom_update by auto
  obtain Y where eq2: "X = RIPNew b L Y" and ym: "ri_marked k ((G(a := Some K))(b := Some L)) T P Y"
    by (rule ri_marked_new_at[where a=b and K=L and P=P and R=X], rule xm, rule ba)
  have comm: "(G(a := Some K))(b := Some L) = (G(b := Some L))(a := Some K)"
    by (rule ri_sc_update_comm, rule ab)
  have fb: "finite (dom (G(b := Some L)))" by (rule ri_ctx_update_finite, rule fin[THEN conjunct1])
  have rel: "ri_marked k G T (RIPNew b L (RIPNew a K P)) (RIPNew b L (RIPNew a K Y))"
    by (rule ri_marked.MNew, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule b,
        rule ri_marked.MNew, rule fb, rule fin[THEN conjunct2], rule aa, rule ym[unfolded comm])
  have sc: "ri_sc G T A (RIPNew b L (RIPNew a K Y))" unfolding eq eq2
    by (rule ri_sc.SCNewComm, rule a, rule b, rule ab, rule ri_marked_target, rule m[unfolded eq eq2], rule ri_marked_target, rule rel)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNew b L (RIPNew a K P)) B"
    by (rule exI[where x="RIPNew b L (RIPNew a K Y)"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_extr:
  assumes fr: "a \<notin> dom G" and unused: "a \<notin> ri_proc_names P"
  shows "ri_marked_sc_transfer k G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNew a K (RIPPar P Q)) A"
  obtain Z where eq: "A = RIPNew a K Z" and zm: "ri_marked k (G(a := Some K)) T (RIPPar P Q) Z"
    by (rule ri_marked_new_at[where a=a and K=K and P="RIPPar P Q" and R=A], rule m, rule fr)
  obtain X Y where eq2: "Z = RIPPar X Y"
    and xm: "ri_marked k (G(a := Some K)) T (P) X" and ym: "ri_marked k (G(a := Some K)) T (Q) Y"
    by (rule ri_marked_par_inv[where P="P" and Q="Q" and R=Z], rule zm)
  have sc: "ri_sc G T A (RIPPar X (RIPNew a K Y))" unfolding eq eq2
    by (rule ri_marked_extrusion_square_from_body(1), rule fr, rule unused, rule xm, rule ym)
  have rel: "ri_marked k G T (RIPPar P (RIPNew a K Q)) (RIPPar X (RIPNew a K Y))"
    by (rule ri_marked_extrusion_square_from_body(2), rule fr, rule unused, rule xm, rule ym)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPPar P (RIPNew a K Q)) B"
    by (rule exI[where x="RIPPar X (RIPNew a K Y)"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_extr_back:
  assumes fr: "a \<notin> dom G"
  shows "ri_marked_sc_transfer k G T (RIPPar P (RIPNew a K Q)) (RIPNew a K (RIPPar P Q))"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPPar P (RIPNew a K Q)) A"
  obtain X Z where eq: "A = RIPPar X Z"
    and xm: "ri_marked k G T (P) X" and zm: "ri_marked k G T (RIPNew a K Q) Z"
    by (rule ri_marked_par_inv[where P="P" and Q="RIPNew a K Q" and R=A], rule m)
  obtain Y where eq2: "Z = RIPNew a K Y" and ym: "ri_marked k (G(a := Some K)) T Q Y"
    by (rule ri_marked_new_at[where a=a and K=K and P=Q and R=Z], rule zm, rule fr)
  have rel: "ri_marked k G T (RIPNew a K (RIPPar P Q)) (RIPNew a K (RIPPar X Y))"
    by (rule ri_marked_extrusion_square(1), rule fr, rule xm, rule ym)
  have sc: "ri_sc G T A (RIPNew a K (RIPPar X Y))" unfolding eq eq2
    by (rule ri_sc.SCSym, rule ri_marked_extrusion_square(3), rule fr, rule xm, rule ym)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNew a K (RIPPar P Q)) B"
    by (rule exI[where x="RIPNew a K (RIPPar X Y)"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_alg_out:
  assumes orig: "ri_sc G T (RIPVOut a v) (RIPVOut a w)"
  shows "ri_marked_sc_transfer k G T (RIPVOut a v) (RIPVOut a w)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPVOut a v) A"
  have eq: "A = RIPVOut a v" by (rule ri_marked_vout_inv, rule m)
  have sc: "ri_sc G T A (RIPVOut a w)" unfolding eq by (fact orig)
  have rel: "ri_marked k G T (RIPVOut a w) (RIPVOut a w)"
    by (rule ri_marked.MBase, rule ri_sc_target, rule orig)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPVOut a w) B"
    by (rule exI[where x="RIPVOut a w"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_alg_ng:
  assumes equiv: "ri_ncond_eq G c d"
  shows "ri_marked_sc_transfer k G T (RIPNGuard c P) (RIPNGuard d P)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNGuard c P) A"
  obtain X where eq: "A = RIPNGuard c X" and xm: "ri_marked k G T P X"
    by (rule ri_marked_ng_inv[where c=c and P=P and R=A], rule m)
  note fin = ri_proc_wf_finite[OF ri_marked_source[OF m]]
  have dw: "ri_ncond_wf G d" using equiv unfolding ri_ncond_eq_def by (rule conjunct2[THEN conjunct1])
  have rel: "ri_marked k G T (RIPNGuard d P) (RIPNGuard d X)"
    by (rule ri_marked.MNG, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule dw, rule xm)
  have sc: "ri_sc G T A (RIPNGuard d X)" unfolding eq
    by (rule ri_sc.SCAlgNGuard, rule equiv, rule ri_marked_target, rule m[unfolded eq], rule ri_marked_target, rule rel)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNGuard d P) B"
    by (rule exI[where x="RIPNGuard d X"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_alg_vg:
  assumes equiv: "ri_vcond_eq T c d"
  shows "ri_marked_sc_transfer k G T (RIPVGuard c P) (RIPVGuard d P)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPVGuard c P) A"
  obtain X where eq: "A = RIPVGuard c X" and xm: "ri_marked k G T P X"
    by (rule ri_marked_vg_inv[where c=c and P=P and R=A], rule m)
  note fin = ri_proc_wf_finite[OF ri_marked_source[OF m]]
  have dw: "ri_vcond_wf T d" using equiv unfolding ri_vcond_eq_def by (rule conjunct2[THEN conjunct1])
  have rel: "ri_marked k G T (RIPVGuard d P) (RIPVGuard d X)"
    by (rule ri_marked.MVG, rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule dw, rule xm)
  have sc: "ri_sc G T A (RIPVGuard d X)" unfolding eq
    by (rule ri_sc.SCAlgVGuard, rule equiv, rule ri_marked_target, rule m[unfolded eq], rule ri_marked_target, rule rel)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPVGuard d P) B"
    by (rule exI[where x="RIPVGuard d X"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_par:
  assumes left: "ri_marked_sc_transfer k G T P P'" and right: "ri_marked_sc_transfer k G T Q Q'"
  shows "ri_marked_sc_transfer k G T (RIPPar P Q) (RIPPar P' Q')"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPPar P Q) A"
  obtain X Y where eq: "A = RIPPar X Y"
    and xm: "ri_marked k G T (P) X" and ym: "ri_marked k G T (Q) Y"
    by (rule ri_marked_par_inv[where P="P" and Q="Q" and R=A], rule m)
  obtain X' where xx: "ri_sc G T X X'" and xr: "ri_marked k G T P' X'"
    by (rule ri_marked_sc_transferE[where P=P and Q="P'"], rule left, rule xm)
  obtain Y' where yy: "ri_sc G T Y Y'" and yr: "ri_marked k G T Q' Y'"
    by (rule ri_marked_sc_transferE[where P=Q and Q="Q'"], rule right, rule ym)
  have rel: "ri_marked k G T (RIPPar P' Q') (RIPPar X' Y')" by (rule ri_marked.MPar, rule xr, rule yr)
  have sc: "ri_sc G T A (RIPPar X' Y')" unfolding eq by (rule ri_sc.SCPar, rule xx, rule yy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPPar P' Q') B"
    by (rule exI[where x="RIPPar X' Y'"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_rep:
  assumes tr: "ri_marked_sc_transfer k G T P Q"
  shows "ri_marked_sc_transfer k G T (RIPRep P) (RIPRep Q)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPRep P) A"
  obtain X where eq: "A = RIPRep X" and xm: "ri_marked k G T P X"
    by (rule ri_marked_rep_inv[where P=P and R=A], rule m)
  obtain Y where xy: "ri_sc G T X Y" and ym: "ri_marked k G T Q Y"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule xm)
  have rel: "ri_marked k G T (RIPRep Q) (RIPRep Y)" by (rule ri_marked.MRep, rule ym)
  have sc: "ri_sc G T A (RIPRep Y)" unfolding eq by (rule ri_sc.SCRep, rule xy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPRep Q) B"
    by (rule exI[where x="RIPRep Y"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_new:
  assumes tr: "ri_marked_sc_transfer k (G(a := Some K)) T P Q"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "a \<notin> dom G"
  shows "ri_marked_sc_transfer k G T (RIPNew a K P) (RIPNew a K Q)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNew a K P) A"
  obtain X where eq: "A = RIPNew a K X" and xm: "ri_marked k (G(a := Some K)) T P X"
    by (rule ri_marked_new_at[where a=a and K=K and P=P and R=A], rule m, rule fr)
  obtain Y where xy: "ri_sc (G(a := Some K)) T X Y" and ym: "ri_marked k (G(a := Some K)) T Q Y"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule xm)
  have rel: "ri_marked k G T (RIPNew a K Q) (RIPNew a K Y)" by (rule ri_marked.MNew, rule fg, rule ft, rule fr, rule ym)
  have sc: "ri_sc G T A (RIPNew a K Y)" unfolding eq by (rule ri_sc.SCNew, rule fg, rule ft, rule fr, rule xy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNew a K Q) B"
    by (rule exI[where x="RIPNew a K Y"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_nin:
  assumes tr: "ri_marked_sc_transfer k (G(n := Some K)) T P Q"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and ch: "G a = Some RINameKind" and fr: "n \<notin> dom G"
  shows "ri_marked_sc_transfer k G T (RIPNIn a n K P) (RIPNIn a n K Q)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNIn a n K P) A"
  obtain X where eq: "A = RIPNIn a n K X" and xm: "ri_marked k (G(n := Some K)) T P X"
    by (rule ri_marked_nin_at[where a=a and n=n and K=K and P=P and R=A], rule m, rule fr)
  obtain Y where xy: "ri_sc (G(n := Some K)) T X Y" and ym: "ri_marked k (G(n := Some K)) T Q Y"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule xm)
  have rel: "ri_marked k G T (RIPNIn a n K Q) (RIPNIn a n K Y)" by (rule ri_marked.MNIn, rule fg, rule ft, rule ch, rule fr, rule ym)
  have sc: "ri_sc G T A (RIPNIn a n K Y)" unfolding eq by (rule ri_sc.SCNIn, rule fg, rule ft, rule ch, rule fr, rule xy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNIn a n K Q) B"
    by (rule exI[where x="RIPNIn a n K Y"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_ng:
  assumes tr: "ri_marked_sc_transfer k G T P Q"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and cw: "ri_ncond_wf G c"
  shows "ri_marked_sc_transfer k G T (RIPNGuard c P) (RIPNGuard c Q)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPNGuard c P) A"
  obtain X where eq: "A = RIPNGuard c X" and xm: "ri_marked k G T P X"
    by (rule ri_marked_ng_inv[where c=c and P=P and R=A], rule m)
  obtain Y where xy: "ri_sc G T X Y" and ym: "ri_marked k G T Q Y"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule xm)
  have rel: "ri_marked k G T (RIPNGuard c Q) (RIPNGuard c Y)" by (rule ri_marked.MNG, rule fg, rule ft, rule cw, rule ym)
  have sc: "ri_sc G T A (RIPNGuard c Y)" unfolding eq by (rule ri_sc.SCNGuard, rule fg, rule ft, rule cw, rule xy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPNGuard c Q) B"
    by (rule exI[where x="RIPNGuard c Y"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_vg:
  assumes tr: "ri_marked_sc_transfer k G T P Q"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and cw: "ri_vcond_wf T c"
  shows "ri_marked_sc_transfer k G T (RIPVGuard c P) (RIPVGuard c Q)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPVGuard c P) A"
  obtain X where eq: "A = RIPVGuard c X" and xm: "ri_marked k G T P X"
    by (rule ri_marked_vg_inv[where c=c and P=P and R=A], rule m)
  obtain Y where xy: "ri_sc G T X Y" and ym: "ri_marked k G T Q Y"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule xm)
  have rel: "ri_marked k G T (RIPVGuard c Q) (RIPVGuard c Y)" by (rule ri_marked.MVG, rule fg, rule ft, rule cw, rule ym)
  have sc: "ri_sc G T A (RIPVGuard c Y)" unfolding eq by (rule ri_sc.SCVGuard, rule fg, rule ft, rule cw, rule xy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPVGuard c Q) B"
    by (rule exI[where x="RIPVGuard c Y"], rule conjI, rule sc, rule rel)
qed

lemma ri_marked_transfer_vin:
  assumes tr: "ri_marked_sc_transfer k G (T(x := Some D)) P Q"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
  shows "ri_marked_sc_transfer k G T (RIPVIn e x P) (RIPVIn e x Q)"
proof (rule ri_marked_sc_transferI)
  fix A assume m: "ri_marked k G T (RIPVIn e x P) A"
  obtain f X where eq: "A = RIPVIn f x X" and df: "ri_input_dim G f D" and iso: "ri_input_iso k e k f"
    and xm: "ri_marked k G (T(x := Some D)) P X"
    by (rule ri_marked_vin_at[where e=e and x=x and D=D and P=P and R=A], rule m, rule fr, rule dim)
  obtain Y where xy: "ri_sc G (T(x := Some D)) X Y" and ym: "ri_marked k G (T(x := Some D)) Q Y"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule xm)
  have rel: "ri_marked k G T (RIPVIn e x Q) (RIPVIn f x Y)"
    by (rule ri_marked.MVIn, rule fg, rule ft, rule dim, rule df, rule fr, rule iso, rule ym)
  have sc: "ri_sc G T A (RIPVIn f x Y)" unfolding eq by (rule ri_sc.SCVIn, rule fg, rule ft, rule df, rule fr, rule xy)
  show "\<exists>B. ri_sc G T A B \<and> ri_marked k G T (RIPVIn e x Q) B"
    by (rule exI[where x="RIPVIn f x Y"], rule conjI, rule sc, rule rel)
qed

text \<open>Full original-SC relational transport, both orientations.
SCTrans explicitly composes the two squares at the intermediate alpha class.\<close>
lemma ri_marked_sc_transfer_both:
  assumes sc: "ri_sc G T P Q"
  shows "ri_marked_sc_transfer k G T P Q \<and> ri_marked_sc_transfer k G T Q P"
  using sc
proof (induction rule: ri_sc.induct)
  case SCRef
  show ?case by (rule conjI, rule ri_marked_sc_transfer_refl, rule ri_marked_sc_transfer_refl)
next
  case SCSym
  show ?case by (rule conjI, rule SCSym.IH[THEN conjunct2], rule SCSym.IH[THEN conjunct1])
next
  case SCTrans
  show ?case by (rule conjI,
      rule ri_marked_sc_transfer_trans, rule SCTrans.IH(1)[THEN conjunct1], rule SCTrans.IH(2)[THEN conjunct1],
      rule ri_marked_sc_transfer_trans, rule SCTrans.IH(2)[THEN conjunct2], rule SCTrans.IH(1)[THEN conjunct2])
next
  case SCParUnit
  show ?case by (rule conjI,
      rule ri_marked_transfer_par_unit,
      rule ri_marked_transfer_par_unit_back)
next
  case SCParComm
  show ?case by (rule conjI,
      rule ri_marked_transfer_par_comm,
      rule ri_marked_transfer_par_comm)
next
  case SCParAssoc
  show ?case by (rule conjI,
      rule ri_marked_transfer_par_assoc,
      rule ri_marked_transfer_par_assoc_back)
next
  case SCNewUnit
  show ?case by (rule conjI,
      rule ri_marked_transfer_new_unit, rule SCNewUnit.hyps(1),
      rule ri_marked_transfer_new_unit_back, rule SCNewUnit.hyps(1))
next
  case SCNewComm
  show ?case by (rule conjI,
      rule ri_marked_transfer_new_comm, rule SCNewComm.hyps(1), rule SCNewComm.hyps(2), rule SCNewComm.hyps(3),
      rule ri_marked_transfer_new_comm, rule SCNewComm.hyps(2), rule SCNewComm.hyps(1), rule not_sym, rule SCNewComm.hyps(3))
next
  case SCExtr
  show ?case by (rule conjI,
      rule ri_marked_transfer_extr, rule SCExtr.hyps(1), rule SCExtr.hyps(2),
      rule ri_marked_transfer_extr_back, rule SCExtr.hyps(1))
next
  case SCAlgOut
  show ?case by (rule conjI,
      rule ri_marked_transfer_alg_out, rule ri_sc.SCAlgOut, rule SCAlgOut.hyps(1), rule SCAlgOut.hyps(2), rule SCAlgOut.hyps(3), rule SCAlgOut.hyps(4),
      rule ri_marked_transfer_alg_out, rule ri_sc.SCSym, rule ri_sc.SCAlgOut, rule SCAlgOut.hyps(1), rule SCAlgOut.hyps(2), rule SCAlgOut.hyps(3), rule SCAlgOut.hyps(4))
next
  case SCAlgNGuard
  show ?case by (rule conjI,
      rule ri_marked_transfer_alg_ng, rule SCAlgNGuard.hyps(1),
      rule ri_marked_transfer_alg_ng, rule ri_ncond_eq_sym, rule SCAlgNGuard.hyps(1))
next
  case SCAlgVGuard
  show ?case by (rule conjI,
      rule ri_marked_transfer_alg_vg, rule SCAlgVGuard.hyps(1),
      rule ri_marked_transfer_alg_vg, rule ri_vcond_eq_sym, rule SCAlgVGuard.hyps(1))
next
  case SCPar
  show ?case by (rule conjI,
      rule ri_marked_transfer_par, rule SCPar.IH(1)[THEN conjunct1], rule SCPar.IH(2)[THEN conjunct1],
      rule ri_marked_transfer_par, rule SCPar.IH(1)[THEN conjunct2], rule SCPar.IH(2)[THEN conjunct2])
next
  case SCRep
  show ?case by (rule conjI,
      rule ri_marked_transfer_rep, rule SCRep.IH[THEN conjunct1],
      rule ri_marked_transfer_rep, rule SCRep.IH[THEN conjunct2])
next
  case SCNew
  show ?case by (rule conjI,
      rule ri_marked_transfer_new, rule SCNew.IH[THEN conjunct1], rule SCNew.hyps(1), rule SCNew.hyps(2), rule SCNew.hyps(3),
      rule ri_marked_transfer_new, rule SCNew.IH[THEN conjunct2], rule SCNew.hyps(1), rule SCNew.hyps(2), rule SCNew.hyps(3))
next
  case SCNIn
  show ?case by (rule conjI,
      rule ri_marked_transfer_nin, rule SCNIn.IH[THEN conjunct1], rule SCNIn.hyps(1), rule SCNIn.hyps(2), rule SCNIn.hyps(3), rule SCNIn.hyps(4),
      rule ri_marked_transfer_nin, rule SCNIn.IH[THEN conjunct2], rule SCNIn.hyps(1), rule SCNIn.hyps(2), rule SCNIn.hyps(3), rule SCNIn.hyps(4))
next
  case SCVIn
  show ?case by (rule conjI,
      rule ri_marked_transfer_vin, rule SCVIn.IH[THEN conjunct1], rule SCVIn.hyps(1), rule SCVIn.hyps(2), rule SCVIn.hyps(3), rule SCVIn.hyps(4),
      rule ri_marked_transfer_vin, rule SCVIn.IH[THEN conjunct2], rule SCVIn.hyps(1), rule SCVIn.hyps(2), rule SCVIn.hyps(3), rule SCVIn.hyps(4))
next
  case SCNGuard
  show ?case by (rule conjI,
      rule ri_marked_transfer_ng, rule SCNGuard.IH[THEN conjunct1], rule SCNGuard.hyps(1), rule SCNGuard.hyps(2), rule SCNGuard.hyps(3),
      rule ri_marked_transfer_ng, rule SCNGuard.IH[THEN conjunct2], rule SCNGuard.hyps(1), rule SCNGuard.hyps(2), rule SCNGuard.hyps(3))
next
  case SCVGuard
  show ?case by (rule conjI,
      rule ri_marked_transfer_vg, rule SCVGuard.IH[THEN conjunct1], rule SCVGuard.hyps(1), rule SCVGuard.hyps(2), rule SCVGuard.hyps(3),
      rule ri_marked_transfer_vg, rule SCVGuard.IH[THEN conjunct2], rule SCVGuard.hyps(1), rule SCVGuard.hyps(2), rule SCVGuard.hyps(3))
qed

lemma ri_marked_sc_square:
  assumes sc: "ri_sc G T P Q" and m: "ri_marked k G T P A"
  obtains B where "ri_sc G T A B" "ri_marked k G T Q B"
proof -
  have tr: "ri_marked_sc_transfer k G T P Q"
    by (rule ri_marked_sc_transfer_both[THEN conjunct1], rule sc)
  obtain B where ab: "ri_sc G T A B" and mb: "ri_marked k G T Q B"
    by (rule ri_marked_sc_transferE[where P=P and Q=Q], rule tr, rule m)
  show thesis by (rule that, rule ab, rule mb)
qed

end
