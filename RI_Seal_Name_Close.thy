theory RI_Seal_Name_Close
  imports RI_Seal_Known_Receive
begin

text \<open>Public closing and handle sealing commute on actual class
graphs. Both concrete binders are fresh in the same base environment;
no arbitrary old chart is assumed to realize a public fresh coordinate.\<close>
lemma ri_seal_name_close_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal (G(b := Some L)) H T h K X U"
    and close_at: "ri_name_close_at G (H(h := Some K)) T b L X Y"
  shows "\<exists>V. ri_name_close_at G H T b L U V \<and> ri_handle_seal G H T h K Y V"
proof -
  let ?J = "H(h := Some K)"
  have bf: "b \<notin> dom G" by (fact close_at[unfolded ri_name_close_at_def, THEN conjunct1])
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep (G(b := Some L)) ?J T c P"
    and xx: "X = ri_config_class (G(b := Some L)) ?J T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?F = "ri_chart_env G ?J c"
  let ?n = "c h"
  have chart_big: "ri_chart_ok (G(b := Some L)) ?J c" by (rule ri_config_rep_chart, fact cp)
  have chart: "ri_chart_ok G ?J c" by (rule ri_public_discharge_chart(1)[where n=b and K=L], fact bf, fact chart_big)
  have nf: "?n \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env: "?F = ?E(?n := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have bF: "b \<notin> dom ?F" by (rule ri_public_discharge_chart(2)[where K=L], fact bf, fact chart_big)
  have bE: "b \<notin> dom ?E" using bF unfolding env ri_scope_dom_update by simp
  have bn: "b \<noteq> ?n" using bF unfolding env ri_scope_dom_update by simp
  have env_big: "ri_chart_env (G(b := Some L)) ?J c = ?F(b := Some L)"
    by (rule ri_public_discharge_chart(3), fact bf, fact chart_big)
  have pw: "ri_proc_wf ((?E(?n := Some K))(b := Some L)) T P"
    by (fact ri_config_rep_proc[OF cp, unfolded env_big env])
  have cy: "ri_config_rep G ?J T c (RIPNew b L P)" by (rule ri_name_close_rep_wf, fact bf, fact cp)
  have yy: "Y = ri_config_class G ?J T c (RIPNew b L P)" by (rule ri_name_close_at_rep, fact close_at, fact cp, fact xx)
  have small_p: "ri_config_rep (G(b := Some L)) H T c (RIPNew ?n K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have uu: "U = ri_config_class (G(b := Some L)) H T c (RIPNew ?n K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have mid_rep: "ri_config_rep G H T c (RIPNew ?n K (RIPNew b L P))" by (rule ri_config_seal_rep, fact cy, fact hf)
  note fin_at = ri_proc_wf_finite[OF ri_config_rep_proc[OF mid_rep]]
  have sc_at: "ri_sc ?E T (RIPNew ?n K (RIPNew b L P)) (RIPNew b L (RIPNew ?n K P))"
    by (rule ri_owner_new_comm_wf, fact nf, fact bE, fact bn[symmetric], fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact pw)
  have orb: "ri_config_orbit G H T c (RIPNew ?n K (RIPNew b L P)) c (RIPNew b L (RIPNew ?n K P))"
    by (rule ri_config_orbit_sc, fact mid_rep, fact sc_at)
  have eq_at: "ri_config_class G H T c (RIPNew ?n K (RIPNew b L P)) = ri_config_class G H T c (RIPNew b L (RIPNew ?n K P))"
    by (rule ri_config_class_eq[THEN iffD2], fact mid_rep, rule ri_config_orbit_rep(2), fact orb, fact orb)
  let ?V = "ri_config_class G H T c (RIPNew b L (RIPNew ?n K P))"
  have close_new: "ri_name_close_at G H T b L U ?V" unfolding uu by (rule ri_name_close_atI, fact bf, fact small_p)
  have seal_mid: "ri_handle_seal G H T h K Y (ri_config_class G H T c (RIPNew ?n K (RIPNew b L P)))"
    unfolding yy by (rule ri_handle_sealI, fact hf, fact cy)
  have seal_new: "ri_handle_seal G H T h K Y ?V" by (fact seal_mid[unfolded eq_at])
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact close_new, fact seal_new)
qed

end
