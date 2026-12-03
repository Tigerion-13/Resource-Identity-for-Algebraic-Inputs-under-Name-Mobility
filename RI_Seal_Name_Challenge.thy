theory RI_Seal_Name_Challenge
  imports RI_Seal_Name_Close
begin

text \<open>The known challenge moves the complete provider before the
child weak path. The provider is typed in the smaller world, so both
its subject and its payload avoid the sealed concrete coordinate.\<close>
lemma ri_seal_known_challenge_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U"
    and chan_at: "ri_ref_kind G H u = Some RINameKind"
    and val_at: "ri_ref_kind G H w = Some L"
    and ch_at: "ri_known_challenge G (H(h := Some K)) T u w L X Y"
  shows "\<exists>V. ri_known_challenge G H T u w L U V \<and> ri_handle_seal G H T h K Y V"
proof -
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?J = "H(h := Some K)"
  let ?E = "ri_chart_env G H c"
  let ?F = "ri_chart_env G ?J c"
  let ?B = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c w) :: 'd ri_proc"
  let ?n = "c h"
  have chan_big: "ri_ref_kind G ?J u = Some RINameKind" by (rule ri_seal_decl_preserved, fact chan_at, fact hf)
  have val_big: "ri_ref_kind G ?J w = Some L" by (rule ri_seal_decl_preserved, fact val_at, fact hf)
  have cy: "ri_config_rep G ?J T c (RIPPar ?B P)" by (rule ri_known_challenge_rep_wf, fact cp, fact chan_big, fact val_big)
  have yy: "Y = ri_config_class G ?J T c (RIPPar ?B P)" by (rule ri_known_challenge_rep, fact ch_at, fact cp, fact xx)
  have small_p: "ri_config_rep G H T c (RIPNew ?n K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have uu: "U = ri_config_class G H T c (RIPNew ?n K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have chart: "ri_chart_ok G ?J c" by (rule ri_config_rep_chart, fact cp)
  have small_chart: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, fact chart)
  have nf: "?n \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env: "?F = ?E(?n := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have um: "u \<in> ri_refs G H" unfolding ri_refs_declared using chan_at by simp
  have wm: "w \<in> ri_refs G H" unfolding ri_refs_declared using val_at by simp
  have u_at: "?E (ri_realize_ref c u) = Some RINameKind" by (rule trans, rule ri_chart_ref_at, fact small_chart, fact um, fact chan_at)
  have w_at: "?E (ri_realize_ref c w) = Some L" by (rule trans, rule ri_chart_ref_at, fact small_chart, fact wm, fact val_at)
  note fin_at = ri_proc_wf_finite[OF ri_config_rep_proc[OF small_p]]
  have bw: "ri_proc_wf ?E T ?B" by (rule ri_proc_wf.WFNOut, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact u_at, fact w_at)
  note names_sub = ri_proc_wf_names[OF bw]
  have avoid: "?n \<notin> ri_proc_names ?B"
  proof
    assume hit: "?n \<in> ri_proc_names ?B"
    have hit_env: "?n \<in> dom ?E" by (rule subsetD[OF names_sub hit])
    show False by (fact notE[OF nf hit_env])
  qed
  have bw_big: "ri_proc_wf (?E(?n := Some K)) T ?B" by (rule ri_owner_weaken_one, fact bw, fact nf)
  have pw: "ri_proc_wf (?E(?n := Some K)) T P" by (fact ri_config_rep_proc[OF cp, unfolded env])
  have sc_at: "ri_sc ?E T (RIPNew ?n K (RIPPar ?B P)) (RIPPar ?B (RIPNew ?n K P))"
    by (rule ri_sc_extrusion, fact nf, fact avoid, fact bw_big, fact pw)
  have mid_rep: "ri_config_rep G H T c (RIPNew ?n K (RIPPar ?B P))" by (rule ri_config_seal_rep, fact cy, fact hf)
  have orb: "ri_config_orbit G H T c (RIPNew ?n K (RIPPar ?B P)) c (RIPPar ?B (RIPNew ?n K P))"
    by (rule ri_config_orbit_sc, fact mid_rep, fact sc_at)
  have eq_at: "ri_config_class G H T c (RIPNew ?n K (RIPPar ?B P)) = ri_config_class G H T c (RIPPar ?B (RIPNew ?n K P))"
    by (rule ri_config_class_eq[THEN iffD2], fact mid_rep, rule ri_config_orbit_rep(2), fact orb, fact orb)
  let ?V = "ri_config_class G H T c (RIPPar ?B (RIPNew ?n K P))"
  have ch_new: "ri_known_challenge G H T u w L U ?V" unfolding uu by (rule ri_known_challengeI, fact small_p, fact chan_at, fact val_at)
  have seal_mid: "ri_handle_seal G H T h K Y (ri_config_class G H T c (RIPNew ?n K (RIPPar ?B P)))"
    unfolding yy by (rule ri_handle_sealI, fact hf, fact cy)
  have seal_new: "ri_handle_seal G H T h K Y ?V" by (fact seal_mid[unfolded eq_at])
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact ch_new, fact seal_new)
qed

text \<open>For the fresh challenge, use the actual inner extension
edge, then the known challenge at the enlarged public world, then
public closing. B.97 and the preceding squares implement C.53 without
imposing chart-relative freshness on the requested public coordinate.\<close>
lemma ri_seal_fresh_challenge_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U"
    and chan_at: "ri_ref_kind G H u = Some RINameKind"
    and ch_at: "ri_fresh_challenge G (H(h := Some K)) T u b L X Y"
  shows "\<exists>V. ri_fresh_challenge G H T u b L U V \<and> ri_handle_seal G H T h K Y V"
proof -
  let ?J = "H(h := Some K)"
  let ?G = "G(b := Some L)"
  from ch_at obtain A B where bf: "b \<notin> dom G"
    and ext_at: "ri_public_extension G ?J T ?G X A"
    and old_ch: "ri_known_challenge ?G ?J T u (RIPublic b) L A B"
    and old_close: "ri_name_close_at G ?J T b L B Y"
    unfolding ri_fresh_challenge_def by (elim conjE exE)
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have uc: "U \<in> ri_config_carrier G H T" by (rule ri_handle_seal_target, fact sx)
  have ac: "A \<in> ri_config_carrier ?G ?J T" by (rule ri_public_extension_target, fact ext_at)
  have fg: "finite (dom ?G)" by (rule ri_world_finite_parts(1), rule ri_config_carrier_world, fact ac)
  have ext: "ri_ctx_extends G ?G" by (rule ri_ctx_fresh_extend, fact bf)
  from ri_public_extension_total[OF uc ext fg] obtain U' where outer_ext: "ri_public_extension G H T ?G U U'" by (elim exE)
  from ri_handle_seal_total[OF hf ac] obtain A' where sa: "ri_handle_seal ?G H T h K A A'" by (elim exE)
  have eq_at: "U' = A'" by (rule ri_seal_extension_naturality, fact sx, fact ext_at, fact outer_ext, fact sa)
  have outer_ext': "ri_public_extension G H T ?G U A'" by (fact outer_ext[unfolded eq_at])
  have chan_big: "ri_ref_kind ?G H u = Some RINameKind" by (rule ri_ref_kind_public_fresh_update, fact bf, fact chan_at)
  have val_big: "ri_ref_kind ?G H (RIPublic b) = Some L" by simp
  from ri_seal_known_challenge_forward[OF sa chan_big val_big old_ch] obtain B' where new_ch: "ri_known_challenge ?G H T u (RIPublic b) L A' B'"
    and sb: "ri_handle_seal ?G H T h K B B'" by (elim exE conjE)
  from ri_seal_name_close_forward[OF sb old_close] obtain V where new_close: "ri_name_close_at G H T b L B' V"
    and sv: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
  have ch_new: "ri_fresh_challenge G H T u b L U V" unfolding ri_fresh_challenge_def
    by (rule conjI, fact bf, rule conjI, fact chan_at, rule exI[where x=A'], rule exI[where x=B'], rule conjI, fact outer_ext', rule conjI, fact new_ch, fact new_close)
  show ?thesis by (rule exI[where x=V], rule conjI, fact ch_new, fact sv)
qed

end
