theory RI_Fresh_Name_Challenge
  imports RI_Name_Challenge_Providers
begin

text \<open>The fresh challenge has three actual edges: public extension,
addition of the name output, and restriction of that public coordinate.
The representative equation below recovers the paper's chart-relative
Loc operation whenever the prescribed concrete name is fresh in the chart.\<close>
lemma ri_ref_kind_public_fresh_update:
  assumes fresh_at: "d \<notin> dom G" and decl_at: "ri_ref_kind G H u = Some L"
  shows "ri_ref_kind (G(d := Some K)) H u = Some L"
  using decl_at fresh_at by (cases u) (auto simp: dom_def)

definition ri_fresh_challenge :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_reference \<Rightarrow> ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_fresh_challenge G H T u d K X Y \<longleftrightarrow>
    d \<notin> dom G \<and> ri_ref_kind G H u = Some RINameKind \<and>
    (\<exists>A B. ri_public_extension G H T (G(d := Some K)) X A \<and>
      ri_known_challenge (G(d := Some K)) H T u (RIPublic d) K A B \<and> ri_name_close_at G H T d K B Y)"

lemma ri_fresh_challenge_unique:
  assumes ch_y: "ri_fresh_challenge G H T u d K X Y" and ch_z: "ri_fresh_challenge G H T u d K X Z"
  shows "Y = Z"
proof -
  from ch_y obtain A B where ea: "ri_public_extension G H T (G(d := Some K)) X A"
    and ka: "ri_known_challenge (G(d := Some K)) H T u (RIPublic d) K A B"
    and ca: "ri_name_close_at G H T d K B Y" unfolding ri_fresh_challenge_def by (elim conjE exE)
  from ch_z obtain C D where ec: "ri_public_extension G H T (G(d := Some K)) X C"
    and kc: "ri_known_challenge (G(d := Some K)) H T u (RIPublic d) K C D"
    and cc: "ri_name_close_at G H T d K D Z" unfolding ri_fresh_challenge_def by (elim conjE exE)
  have ac: "A = C" by (rule ri_public_extension_unique, fact ea, fact ec)
  have carrier_at: "A \<in> ri_config_carrier (G(d := Some K)) H T" by (rule ri_public_extension_target, fact ea)
  from carrier_at obtain c P where cp: "ri_config_rep (G(d := Some K)) H T c P" and xx: "A = ri_config_class (G(d := Some K)) H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim conjE exE)
  have bb: "B = ri_config_class (G(d := Some K)) H T c (RIPPar (RIPNOut (ri_realize_ref c u) d) P)"
    by (rule ri_known_challenge_rep[where v="RIPublic d", unfolded ri_realize_ref.simps], fact ka, fact cp, fact xx)
  have kc_at: "ri_known_challenge (G(d := Some K)) H T u (RIPublic d) K A D" by (fact kc[unfolded ac[symmetric]])
  have dd: "D = ri_config_class (G(d := Some K)) H T c (RIPPar (RIPNOut (ri_realize_ref c u) d) P)"
    by (rule ri_known_challenge_rep[where v="RIPublic d", unfolded ri_realize_ref.simps], fact kc_at, fact cp, fact xx)
  have bd: "B = D" by (rule trans, fact bb, fact dd[symmetric])
  show ?thesis by (rule ri_name_close_at_unique, fact ca, fact cc[unfolded bd[symmetric]])
qed

lemma ri_fresh_challengeI:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and chan_at: "ri_ref_kind G H u = Some RINameKind"
    and fresh_at: "d \<notin> dom (ri_chart_env G H c)"
  shows "ri_fresh_challenge G H T u d K (ri_config_class G H T c P)
    (ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) P)))"
proof -
  let ?J = "G(d := Some K)"
  let ?A = "ri_config_class ?J H T c P"
  let ?R = "RIPPar (RIPNOut (ri_realize_ref c u) d) P"
  let ?B = "ri_config_class ?J H T c ?R"
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have nf: "d \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact chart_at, fact fresh_at)
  have ext_at: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact nf)
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have new_chart: "ri_chart_ok ?J H c" by (rule ri_chart_public_single, fact chart_at, fact fresh_at)
  have ext_graph: "ri_public_extension G H T ?J (ri_config_class G H T c P) ?A"
    unfolding ri_public_extension_def by (rule conjI, fact ext_at, rule conjI, fact fj,
      rule exI[where x=c], rule exI[where x=P], rule conjI, fact cp, rule conjI, fact new_chart, rule conjI, rule refl, rule refl)
  have cpj: "ri_config_rep ?J H T c P" by (rule ri_config_public_rep, fact cp, fact ext_at, fact fj, fact new_chart)
  have chan_j: "ri_ref_kind ?J H u = Some RINameKind" by (rule ri_ref_kind_public_fresh_update, fact nf, fact chan_at)
  have val_j: "ri_ref_kind ?J H (RIPublic d) = Some K" by simp
  have graph_at: "ri_known_challenge ?J H T u (RIPublic d) K ?A ?B"
    by (rule ri_known_challengeI[where v="RIPublic d", unfolded ri_realize_ref.simps], fact cpj, fact chan_j, fact val_j)
  have rep_b: "ri_config_rep ?J H T c ?R"
    by (rule ri_known_challenge_rep_wf[where v="RIPublic d", unfolded ri_realize_ref.simps], fact cpj, fact chan_j, fact val_j)
  have close_at: "ri_name_close_at G H T d K ?B (ri_config_class G H T c (RIPNew d K ?R))"
    by (rule ri_name_close_atI, fact nf, fact rep_b)
  show ?thesis unfolding ri_fresh_challenge_def
    by (rule conjI, fact nf, rule conjI, fact chan_at, rule exI[where x="?A"], rule exI[where x="?B"],
        rule conjI, fact ext_graph, rule conjI, fact graph_at, fact close_at)
qed

lemma ri_fresh_challenge_rep:
  assumes ch_at: "ri_fresh_challenge G H T u d K X Y" and cp: "ri_config_rep G H T c P"
    and xx: "X = ri_config_class G H T c P" and fresh_at: "d \<notin> dom (ri_chart_env G H c)"
  shows "Y = ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) P))"
proof -
  note chan_at = ch_at[unfolded ri_fresh_challenge_def, THEN conjunct2, THEN conjunct1]
  have built_at: "ri_fresh_challenge G H T u d K X (ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) P)))"
    unfolding xx by (rule ri_fresh_challengeI, fact cp, fact chan_at, fact fresh_at)
  show ?thesis by (rule ri_fresh_challenge_unique, fact ch_at, fact built_at)
qed

lemma ri_fresh_challenge_exists_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes xc: "X \<in> ri_config_carrier G H T" and chan_at: "ri_ref_kind G H u = Some RINameKind"
    and nf: "d \<notin> dom G"
  shows "\<exists>!Y. ri_fresh_challenge G H T u d K X Y"
proof -
  from xc obtain c P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have fj: "finite (dom (G(d := Some K)))" by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have chart_ex: "\<exists>j. ri_chart_ok (G(d := Some K)) H j" by (rule ri_chart_exists, fact fj, fact fh)
  from chart_ex obtain j where jj: "ri_chart_ok (G(d := Some K)) H j" by (elim exE)
  have small_at: "ri_chart_ok G H j" by (rule ri_public_discharge_chart(1)[where n=d and K=K], fact nf, fact jj)
  have fresh_at: "d \<notin> dom (ri_chart_env G H j)" by (rule ri_public_discharge_chart(2)[where K=K], fact nf, fact jj)
  have rep_ex: "\<exists>Q. ri_config_orbit G H T c P j Q" by (rule ri_config_common_chart, fact cp, fact small_at)
  from rep_ex obtain Q where orb: "ri_config_orbit G H T c P j Q" by (elim exE)
  have jq: "ri_config_rep G H T j Q" by (rule ri_config_orbit_rep(2), fact orb)
  have eq_at: "ri_config_class G H T c P = ri_config_class G H T j Q" by (rule ri_config_class_eq[THEN iffD2], fact cp, fact jq, fact orb)
  let ?Y = "ri_config_class G H T j (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref j u) d) Q))"
  have ch_at: "ri_fresh_challenge G H T u d K X ?Y" unfolding xx eq_at by (rule ri_fresh_challengeI, fact jq, fact chan_at, fact fresh_at)
  show ?thesis
  proof (rule ex1I[where a="?Y"], fact ch_at)
    fix Z :: "'d ri_conf_class"
    assume z_at: "ri_fresh_challenge G H T u d K X Z"
    show "Z = ?Y" by (rule ri_fresh_challenge_unique, fact z_at, fact ch_at)
  qed
qed

end
