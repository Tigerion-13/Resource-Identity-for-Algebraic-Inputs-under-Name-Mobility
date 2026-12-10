theory RI_NWSS_Seal_NIn_Field
  imports RI_Seal_Semantic_NIn_Inversion
begin

section \<open>Seal Known Receive\<close>

(* Source theory: RI_Seal_Known_Receive (v1.1.0). Original body follows. *)

lemma ri_seal_decl_preserved:
  assumes decl: "ri_ref_kind G H u = Some L" and hf: "h \<notin> dom H"
  shows "ri_ref_kind G (H(h := Some K)) u = Some L"
proof -
  have mem: "u \<in> ri_refs G H" unfolding ri_refs_declared using decl by simp
  show ?thesis by (rule trans, rule ri_seal_ref_kind_preserved, fact mem, fact hf, fact decl)
qed

text \<open>Noninjective reception under a retained restriction. The
restriction coordinate is outside the receiver's base environment and
is not the discharged public binder. The original substitution graph
is closed with PSNew; injectivity is not required.\<close>
lemma ri_seal_known_receive_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sx: "ri_handle_seal (G(b := Some L)) H T h K X U"
    and decl: "ri_ref_kind G H w = Some L"
    and recv: "ri_known_receive G (H(h := Some K)) T b L w X Y"
  shows "\<exists>V. ri_known_receive G H T b L w U V \<and> ri_handle_seal G H T h K Y V"
proof -
  let ?J = "H(h := Some K)"
  have bf: "b \<notin> dom G" by (fact recv[unfolded ri_known_receive_def, THEN conjunct1])
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep (G(b := Some L)) ?J T c P"
    and xx: "X = ri_config_class (G(b := Some L)) ?J T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?F = "ri_chart_env G ?J c"
  let ?n = "c h"
  let ?w = "ri_realize_ref c w"
  have chart_big: "ri_chart_ok (G(b := Some L)) ?J c" by (rule ri_config_rep_chart, fact cp)
  have chart: "ri_chart_ok G ?J c" by (rule ri_public_discharge_chart(1)[where n=b and K=L], fact bf, fact chart_big)
  have chart_small: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, fact chart)
  have nf: "?n \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env: "?F = ?E(?n := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have bF: "b \<notin> dom ?F" by (rule ri_public_discharge_chart(2)[where K=L], fact bf, fact chart_big)
  have bE: "b \<notin> dom ?E" using bF unfolding env ri_scope_dom_update by simp
  have bn: "b \<noteq> ?n" using bF unfolding env ri_scope_dom_update by simp
  have wmem: "w \<in> ri_refs G H" unfolding ri_refs_declared using decl by simp
  have wat: "?E ?w = Some L" by (rule trans, rule ri_chart_ref_at, fact chart_small, fact wmem, fact decl)
  from ri_known_receive_rep[OF recv cp xx] obtain Q where graph: "ri_known_receive_raw G ?J T b L w c P Q"
    and cq: "ri_config_rep G ?J T c Q" and yy: "Y = ri_config_class G ?J T c Q" by (elim exE conjE)
  have small_p: "ri_config_rep (G(b := Some L)) H T c (RIPNew ?n K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have uu: "U = ri_config_class (G(b := Some L)) H T c (RIPNew ?n K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have small_q: "ri_config_rep G H T c (RIPNew ?n K Q)" by (rule ri_config_seal_rep, fact cq, fact hf)
  note fin_at = ri_proc_wf_finite[OF ri_config_rep_proc[OF small_q]]
  have map_at: "ri_typed_map (?E(b := Some L)) ?E (id(b := ?w))"
    by (rule ri_name_receive_map, fact fin_at[THEN conjunct1], fact bE, fact wat)
  have val_at: "ri_typed_vsubst T T RI_X" by (rule ri_typed_vsubst_id, fact fin_at[THEN conjunct2])
  have pair_at: "ri_subst_pair (?E(b := Some L)) T ?E T (id(b := ?w)) RI_X"
    unfolding ri_subst_pair_def by (rule conjI, fact map_at, fact val_at)
  have nf_src: "?n \<notin> dom (?E(b := Some L))" using nf bn unfolding ri_scope_dom_update by auto
  have comm_at: "(?E(?n := Some K))(b := Some L) = (?E(b := Some L))(?n := Some K)"
    by (rule ri_sc_update_comm, fact bn[symmetric])
  have map_eq: "(id(b := ?w))(?n := ?n) = id(b := ?w)"
  proof (rule ext)
    fix z :: ri_name
    show "((id(b := ?w))(?n := ?n)) z = (id(b := ?w)) z"
      using bn by (simp add: fun_upd_apply)
  qed
  have inner: "ri_proc_subst ((?E(b := Some L))(?n := Some K)) T (?E(?n := Some K)) T ((id(b := ?w))(?n := ?n)) RI_X P Q"
    unfolding map_eq by (fact graph[unfolded ri_known_receive_raw_def env comm_at])
  have raw: "ri_known_receive_raw G H T b L w c (RIPNew ?n K P) (RIPNew ?n K Q)"
    unfolding ri_known_receive_raw_def by (rule ri_proc_subst.PSNew, fact pair_at, fact nf_src, fact nf, fact inner)
  let ?V = "ri_config_class G H T c (RIPNew ?n K Q)"
  have new_recv: "ri_known_receive G H T b L w U ?V" unfolding uu
    by (rule ri_known_receiveI, fact bf, fact decl, fact small_p, fact raw)
  have seal_at: "ri_handle_seal G H T h K Y ?V" unfolding yy by (rule ri_handle_sealI, fact hf, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_recv, fact seal_at)
qed


section \<open>Seal Name Close\<close>

(* Source theory: RI_Seal_Name_Close (v1.1.0). Original body follows. *)

text \<open>Public closing and handle sealing commute on actual class
graphs. Both concrete binders are fresh in the same base environment;
no arbitrary old chart is assumed to realize a public fresh coordinate.\<close>
lemma ri_seal_name_close_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Seal Name Challenge\<close>

(* Source theory: RI_Seal_Name_Challenge (v1.1.0). Original body follows. *)

text \<open>The known challenge moves the complete provider before the
child weak path. The provider is typed in the smaller world, so both
its subject and its payload avoid the sealed concrete coordinate.\<close>
lemma ri_seal_known_challenge_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>NWSS Seal NIn Field\<close>

(* Source theory: RI_NWSS_Seal_NIn_Field (v1.1.0). Original body follows. *)

text \<open>Consume one reflected inner residual and its common opening.
Known reception uses the original noninjective substitution graph;
fresh reception closes the opening. Fresh challenges retain the
requested public index, which need not equal the common opening.\<close>
lemma ri_nwss_seal_nin_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_nin_at k (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_nin_at_def, intro allI impI)
  fix u L C assume edge_at: "ri_nin_res_step k G H T U u L C"
  let ?J = "H(h := Some K)"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have chan_at: "ri_ref_kind G H u = Some RINameKind" by (fact ri_nin_step_source_parts(2)[OF edge_at])
  have ex_at: "\<exists>D b A B. b \<notin> {} \<and> b \<notin> dom G \<and>
    ri_nin_res_step k G ?J T X u L D \<and>
    ri_name_res_open G ?J T L D b A \<and> ri_name_res_open G H T L C b B \<and>
    ri_handle_seal (G(b := Some L)) H T h K A B"
    by (rule ri_seal_nin_res_inversion, fact sx, fact edge_at, simp)
  from ex_at obtain D b A B where inner_at: "ri_nin_res_step k G ?J T X u L D"
    and oi: "ri_name_res_open G ?J T L D b A" and oo: "ri_name_res_open G H T L C b B"
    and sb: "ri_handle_seal (G(b := Some L)) H T h K A B" by (elim exE conjE)
  have cc: "C \<in> ri_name_res_carrier G H T L" by (rule ri_nin_res_step_target, fact edge_at)
  have obs_at: "ri_nwss_obligations k R G ?J T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have nin_at: "ri_nwss_nin_at k R G ?J T X Y" by (rule ri_nwss_obligations_parts(2), fact obs_at)
  have matches_at: "(\<forall>w. ri_ref_kind G ?J w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G ?J T L w D A \<and>
        ri_known_challenge G ?J T u w L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z)) \<and>
    (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G ?J T L D A \<and>
        ri_fresh_challenge G ?J T u d L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z))"
    using nin_at inner_at unfolding ri_nwss_nin_at_def by blast
  show "(\<forall>w. ri_ref_kind G H w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
        ri_known_challenge G H T u w L V B \<and> ri_sem_tau_star k G H T B Z \<and> ri_nwss_seal_image R G H T A Z)) \<and>
    (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
        ri_fresh_challenge G H T u d L V B \<and> ri_sem_tau_star k G H T B Z \<and> ri_nwss_seal_image R G H T A Z))"
  proof (rule conjI)
    show "\<forall>w. ri_ref_kind G H w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
        ri_known_challenge G H T u w L V B \<and> ri_sem_tau_star k G H T B Z \<and> ri_nwss_seal_image R G H T A Z)"
    proof (intro allI impI)
      fix w assume kind_at: "ri_ref_kind G H w = Some L"
      have kind_big: "ri_ref_kind G ?J w = Some L" by (rule ri_seal_decl_preserved, fact kind_at, fact hf)
      have ex_match: "\<exists>A B Z. ri_known_receive_res G ?J T L w D A \<and>
        ri_known_challenge G ?J T u w L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z"
        using matches_at kind_big by blast
      from ex_match obtain A0 B0 Z0 where recv_at: "ri_known_receive_res G ?J T L w D A0"
        and ch_at: "ri_known_challenge G ?J T u w L Y B0" and path_at: "ri_sem_tau_star k G ?J T B0 Z0"
        and rel_end: "R G ?J T A0 Z0" by (elim exE conjE)
      have recv_open: "ri_known_receive G ?J T b L w A A0" by (rule ri_known_receive_res_open, fact recv_at, fact oi)
      from ri_seal_known_receive_forward[OF sb kind_at recv_open] obtain A1 where recv_new: "ri_known_receive G H T b L w B A1"
        and sa: "ri_handle_seal G H T h K A0 A1" by (elim exE conjE)
      have res_new: "ri_known_receive_res G H T L w C A1" unfolding ri_known_receive_res_def
        by (rule conjI, fact cc, rule exI[where x=b], rule exI[where x=B], rule conjI, fact oo, fact recv_new)
      from ri_seal_known_challenge_forward[OF sy chan_at kind_at ch_at] obtain B1 where ch_new: "ri_known_challenge G H T u w L V B1"
        and s1: "ri_handle_seal G H T h K B0 B1" by (elim exE conjE)
      from ri_seal_tau_star_forward[OF s1 path_at] obtain Z where new_path: "ri_sem_tau_star k G H T B1 Z"
        and sz: "ri_handle_seal G H T h K Z0 Z" by (elim exE conjE)
      show "\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
        ri_known_challenge G H T u w L V B \<and> ri_sem_tau_star k G H T B Z \<and> ri_nwss_seal_image R G H T A Z"
        by (rule exI[where x=A1], rule exI[where x=B1], rule exI[where x=Z], rule conjI, fact res_new,
          rule conjI, fact ch_new, rule conjI, fact new_path, rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sz)
    qed
  next
    show "\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
        ri_fresh_challenge G H T u d L V B \<and> ri_sem_tau_star k G H T B Z \<and> ri_nwss_seal_image R G H T A Z)"
    proof (intro allI impI)
      fix d assume df: "d \<notin> dom G"
      have ex_match: "\<exists>A B Z. ri_fresh_receive G ?J T L D A \<and>
        ri_fresh_challenge G ?J T u d L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z"
        using matches_at df by blast
      from ex_match obtain A0 B0 Z0 where recv_at: "ri_fresh_receive G ?J T L D A0"
        and ch_at: "ri_fresh_challenge G ?J T u d L Y B0" and path_at: "ri_sem_tau_star k G ?J T B0 Z0"
        and rel_end: "R G ?J T A0 Z0" by (elim exE conjE)
      have recv_open: "ri_name_close_at G ?J T b L A A0" by (rule ri_fresh_receive_open, fact recv_at, fact oi)
      from ri_seal_name_close_forward[OF sb recv_open] obtain A1 where recv_new: "ri_name_close_at G H T b L B A1"
        and sa: "ri_handle_seal G H T h K A0 A1" by (elim exE conjE)
      have res_new: "ri_fresh_receive G H T L C A1" unfolding ri_fresh_receive_def
        by (rule conjI, fact cc, rule exI[where x=b], rule exI[where x=B], rule conjI, fact oo, fact recv_new)
      from ri_seal_fresh_challenge_forward[OF sy chan_at ch_at] obtain B1 where ch_new: "ri_fresh_challenge G H T u d L V B1"
        and s1: "ri_handle_seal G H T h K B0 B1" by (elim exE conjE)
      from ri_seal_tau_star_forward[OF s1 path_at] obtain Z where new_path: "ri_sem_tau_star k G H T B1 Z"
        and sz: "ri_handle_seal G H T h K Z0 Z" by (elim exE conjE)
      show "\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
        ri_fresh_challenge G H T u d L V B \<and> ri_sem_tau_star k G H T B Z \<and> ri_nwss_seal_image R G H T A Z"
        by (rule exI[where x=A1], rule exI[where x=B1], rule exI[where x=Z], rule conjI, fact res_new,
          rule conjI, fact ch_new, rule conjI, fact new_path, rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sz)
    qed
  qed
qed

lemma ri_nwss_seal_image_nin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_nin_at k (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_nin_at k R G H T U V" by (rule ri_nwss_obligations_parts(2), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_nin_mono[where R=R])
      fix J L T' A B assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_nin_at k R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_nin_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_six_fields:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_nin_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_vin_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_tau_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
  by (rule conjI, rule ri_nwss_seal_image_nin, fact family_at, fact pair_at,
      rule ri_nwss_seal_image_five_fields, fact family_at, fact pair_at)

end
