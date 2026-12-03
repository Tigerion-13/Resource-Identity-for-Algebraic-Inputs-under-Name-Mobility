theory RI_Seal_Known_Receive
  imports RI_Seal_Semantic_NIn_Inversion
begin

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
  fixes G :: "'d::fs ri_nctx"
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

end
