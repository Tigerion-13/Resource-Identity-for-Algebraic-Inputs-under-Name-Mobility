theory RI_Regression_Marked_SC_Transport
  imports RI_Marked_SC_Transport
    RI_Regression_Fixed_Sync_Transport
begin

text \<open>Nontrivial replacement under an enlarged name environment.
The crossed branch is constructed ONLY at that enlarged environment;
the new strengthening theorem supplies its smaller typing. The full
SC transfer theorem is then applied to a derivation containing
extrusion followed by parallel commutation, and to its symmetry.\<close>
lemma ri_marked_extrusion_trans_example:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and fr: "a \<notin> dom G" and dec: "G b = Some (RIValueKind D)"
    and fx: "x \<notin> dom T"
  shows "\<exists>B. ri_sc G T
      (RIPNew a K (RIPPar (RIPVIn (RINeg (RINeg (RILeaf b))) x RIPZero) RIPZero)) B
      \<and> ri_marked k G T
      (RIPPar (RIPNew a K RIPZero) (RIPVIn (RILeaf b) x RIPZero)) B"
proof -
  let ?H = "G(a := Some K)"
  let ?e = "RILeaf b"
  let ?f = "RINeg (RINeg ?e)"
  let ?P = "RIPVIn ?e x RIPZero"
  let ?Q = "RIPVIn ?f x RIPZero"
  have fh: "finite (dom ?H)" by (rule ri_ctx_update_finite, rule fg)
  have ext: "ri_ctx_extends G ?H" by (rule ri_ctx_fresh_extend, rule fr)
  have dh: "?H b = Some (RIValueKind D)" by (rule ri_ctx_extends_at, rule ext, rule dec)
  have de: "ri_input_dim ?H ?e D" by (rule ri_input_dim.Leaf, rule dh)
  have df: "ri_input_dim ?H ?f D" by (rule ri_input_dim.Neg, rule ri_input_dim.Neg, rule de)
  have fu: "finite (dom (T(x := Some D)))" by (rule ri_ctx_update_finite, rule ft)
  have z: "ri_proc_wf ?H (T(x := Some D)) RIPZero" by (rule ri_proc_wf.WFZero, rule fh, rule fu)
  have p: "ri_marked k ?H T ?P ?Q"
    by (rule ri_marked.MVIn, rule fh, rule ft, rule de, rule df, rule fx,
        rule ri_double_neg_input_iso, rule ri_marked.MBase, rule z)
  have zz: "ri_marked k ?H T RIPZero RIPZero"
    by (rule ri_marked.MBase, rule ri_proc_wf.WFZero, rule fh, rule ft)
  have bdom: "b \<in> dom G" using dec unfolding dom_def by simp
  have ab: "a \<noteq> b" using fr bdom by auto
  have absent: "a \<notin> ri_proc_names ?P"
    unfolding ri_names_vin ri_input_names_support ri_public_input_names_simps ri_names_zero using ab by simp
  have m: "ri_marked k G T (RIPNew a K (RIPPar ?P RIPZero)) (RIPNew a K (RIPPar ?Q RIPZero))"
    by (rule ri_marked.MNew, rule fg, rule ft, rule fr, rule ri_marked.MPar, rule p, rule zz)
  have sc1: "ri_sc G T (RIPNew a K (RIPPar ?P RIPZero)) (RIPPar ?P (RIPNew a K RIPZero))"
    by (rule ri_sc_extrusion, rule fr, rule absent, rule ri_marked_source, rule p, rule ri_marked_source, rule zz)
  have small: "ri_marked k G T ?P ?Q" by (rule ri_marked_drop_name, rule p, rule fr, rule absent)
  have nz: "ri_proc_wf G T (RIPNew a K RIPZero)"
    by (rule ri_proc_wf.WFNew, rule fg, rule ft, rule fr, rule ri_marked_source, rule zz)
  have target: "ri_proc_wf G T (RIPPar (RIPNew a K RIPZero) ?P)"
    by (rule ri_proc_wf.WFPar, rule fg, rule ft, rule nz, rule ri_marked_source, rule small)
  have sc2: "ri_sc G T (RIPPar ?P (RIPNew a K RIPZero)) (RIPPar (RIPNew a K RIPZero) ?P)"
    by (rule ri_sc.SCParComm, rule ri_sc_target, rule sc1, rule target)
  have sc: "ri_sc G T (RIPNew a K (RIPPar ?P RIPZero)) (RIPPar (RIPNew a K RIPZero) ?P)"
    by (rule ri_sc.SCTrans, rule sc1, rule sc2)
  obtain B where l: "ri_sc G T (RIPNew a K (RIPPar ?Q RIPZero)) B"
    and r: "ri_marked k G T (RIPPar (RIPNew a K RIPZero) ?P) B"
    by (rule ri_marked_sc_square[where P="RIPNew a K (RIPPar ?P RIPZero)" and Q="RIPPar (RIPNew a K RIPZero) ?P"], rule sc, rule m)
  show ?thesis by (rule exI[where x=B], rule conjI, rule l, rule r)
qed

lemma ri_marked_inverse_square_example:
  assumes sc: "ri_sc G T P Q" and m: "ri_marked k G T Q B"
  shows "\<exists>A. ri_sc G T B A \<and> ri_marked k G T P A"
proof -
  have tr: "ri_marked_sc_transfer k G T Q P"
    by (rule ri_marked_sc_transfer_both[THEN conjunct2], rule sc)
  obtain A where ba: "ri_sc G T B A" and pa: "ri_marked k G T P A"
    by (rule ri_marked_sc_transferE[where P=Q and Q=P], rule tr, rule m)
  show ?thesis by (rule exI[where x=A], rule conjI, rule ba, rule pa)
qed

end
