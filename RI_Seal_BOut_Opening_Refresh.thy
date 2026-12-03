theory RI_Seal_BOut_Opening_Refresh
  imports RI_Seal_Bound_Output_Inversion RI_NWSS_Seal_Foreign_Residual
begin

text \<open>Refresh only the concrete object of an actual bound output.
The source chart and source process stay fixed, and the opened target
class stays fixed. This lets the raw seal inversion use a distinct
retained coordinate without any extra semantic freshness premise.\<close>
lemma ri_seal_bout_swap_refresh:
  assumes nf: "n \<notin> dom (ri_chart_env G H c)"
    and mf: "m \<notin> dom (ri_chart_env G H c)"
  shows "ri_chart_refresh G H T c c (atom n \<rightleftharpoons> atom m)"
proof (rule ri_chart_refresh_from_refs)
  show "ri_name_only_perm (atom n \<rightleftharpoons> atom m)" by (rule ri_name_only_swap)
next
  fix u assume u: "u \<in> ri_refs G H"
  have im: "ri_realize_ref c u \<in> ri_realize_ref c ` ri_refs G H" by (rule imageI, fact u)
  have hit: "ri_realize_ref c u \<in> dom (ri_chart_env G H c)" by (fact im[unfolded ri_chart_ref_image])
  have na: "atom n \<noteq> atom (ri_realize_ref c u)" using nf hit by auto
  have ma: "atom m \<noteq> atom (ri_realize_ref c u)" using mf hit by auto
  show "(atom n \<rightleftharpoons> atom m) \<bullet> ri_realize_ref c u = ri_realize_ref c u"
    by (rule ri_swap_fix_atom, fact na, fact ma)
qed

lemma ri_seal_bout_opening_refresh:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H"
    and bf: "b \<notin> dom H" and df: "d \<notin> dom (ri_chart_env G H c)"
    and edge_at: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m L) Q"
  shows "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) d L) ((atom m \<rightleftharpoons> atom d) \<bullet> Q)"
    and "ri_config_class G (H(b := Some L)) T (c(b := m)) Q =
      ri_config_class G (H(b := Some L)) T (c(b := d)) ((atom m \<rightleftharpoons> atom d) \<bullet> Q)"
proof -
  let ?p = "(atom m \<rightleftharpoons> atom d)"
  have label_at: "ri_action_wf (ri_chart_env G H c) T (RIABOut (ri_realize_ref c u) m L)"
    by (rule ri_lts_label, fact edge_at)
  have mf: "m \<notin> dom (ri_chart_env G H c)" by (fact label_at[unfolded ri_action_wf.simps, THEN conjunct2])
  have r: "ri_chart_refresh G H T c c ?p" by (rule ri_seal_bout_swap_refresh, fact mf, fact df)
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have fixed_at: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact cp, fact mf, fact df)
  have pm: "?p \<bullet> m = d" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have moved: "ri_lts k (ri_chart_env G H c) T (?p \<bullet> P) (RIABOut (ri_realize_ref c u) (?p \<bullet> m) L) (?p \<bullet> Q)"
    by (rule ri_bout_step_refresh, fact r, fact chart_at, fact chart_at, fact ref_at, fact edge_at)
  show new_edge: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) d L) (?p \<bullet> Q)"
    by (fact moved[unfolded fixed_at pm])
  have cq: "ri_config_rep G (H(b := Some L)) T (c(b := m)) Q" by (rule ri_bout_endpoint, fact cp, fact bf, fact edge_at)
  have dq: "ri_config_rep G (H(b := Some L)) T (c(b := d)) (?p \<bullet> Q)" by (rule ri_bout_endpoint, fact cp, fact bf, fact new_edge)
  have r_mid: "ri_chart_refresh G (H(b := Some L)) T (c(b := m)) (c(b := ?p \<bullet> m)) ?p"
    by (rule ri_chart_refresh_handle_single, fact r)
  have r_new: "ri_chart_refresh G (H(b := Some L)) T (c(b := m)) (c(b := d)) ?p" by (fact r_mid[unfolded pm])
  have orb: "ri_config_orbit G (H(b := Some L)) T (c(b := m)) Q (c(b := d)) (?p \<bullet> Q)"
    by (rule ri_config_refresh_rep, fact cq, rule ri_config_rep_chart, fact dq, fact r_new)
  show "ri_config_class G (H(b := Some L)) T (c(b := m)) Q = ri_config_class G (H(b := Some L)) T (c(b := d)) (?p \<bullet> Q)"
    by (rule ri_config_class_eq[THEN iffD2], fact cq, fact dq, fact orb)
qed

lemma ri_seal_bout_class_fresh_raw:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H"
    and bf: "b \<notin> dom H" and fin_at: "finite F"
    and st: "ri_bout_class_step k G H T (ri_config_class G H T c P) u L b A"
  shows "\<exists>m Q. m \<notin> F \<and> ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m L) Q \<and>
      A = ri_config_class G (H(b := Some L)) T (c(b := m)) Q"
proof -
  have ex_at: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m L) Q \<and>
    A = ri_config_class G (H(b := Some L)) T (c(b := m)) Q"
    by (rule ri_bout_class_step_rep[THEN iffD1], fact cp, fact ref_at, fact bf, fact st)
  from ex_at obtain m Q where raw_at: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m L) Q"
    and aa: "A = ri_config_class G (H(b := Some L)) T (c(b := m)) Q" by (elim exE conjE)
  have finite_env: "finite (dom (ri_chart_env G H c))" by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_config_rep_proc, fact cp)
  have fin: "finite (atom ` (F \<union> dom (ri_chart_env G H c)))" using fin_at finite_env by simp
  obtain d :: ri_name where d_at: "atom d \<notin> atom ` (F \<union> dom (ri_chart_env G H c))" by (rule obtain_at_base[OF fin])
  have df: "d \<notin> dom (ri_chart_env G H c)" and avoid: "d \<notin> F" using d_at by auto+
  let ?Q = "(atom m \<rightleftharpoons> atom d) \<bullet> Q"
  have edge_new: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) d L) ?Q"
    by (rule ri_seal_bout_opening_refresh(1)[where b=b], fact cp, fact ref_at, fact bf, fact df, fact raw_at)
  have eq_at: "ri_config_class G (H(b := Some L)) T (c(b := m)) Q = ri_config_class G (H(b := Some L)) T (c(b := d)) ?Q"
    by (rule ri_seal_bout_opening_refresh(2), fact cp, fact ref_at, fact bf, fact df, fact raw_at)
  have aa_new: "A = ri_config_class G (H(b := Some L)) T (c(b := d)) ?Q" by (rule trans, fact aa, fact eq_at)
  show ?thesis by (rule exI[where x=d], rule exI[where x="?Q"], rule conjI, fact avoid, rule conjI, fact edge_new, fact aa_new)
qed

end
