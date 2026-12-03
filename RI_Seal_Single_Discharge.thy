theory RI_Seal_Single_Discharge
  imports RI_NWSS_Seal_NIn_Field
begin

text \<open>Public discharge is precisely known reception at a public
reference. Establish the equality of the raw graph functions before
rewriting the class graph (including its partially applied predicate).\<close>
lemma ri_public_known_receive_raw_eq:
  fixes G :: "'d::fs ri_nctx"
  shows "ri_known_receive_raw G H T n K (RIPublic b) = ri_public_discharge_raw G H T n K b"
proof (rule ext)
  fix c :: ri_chart
  show "ri_known_receive_raw G H T n K (RIPublic b) c = ri_public_discharge_raw G H T n K b c"
  proof (rule ext)
    fix P :: "'d ri_proc"
    show "ri_known_receive_raw G H T n K (RIPublic b) c P = ri_public_discharge_raw G H T n K b c P"
    proof (rule ext)
      fix Q :: "'d ri_proc"
      show "ri_known_receive_raw G H T n K (RIPublic b) c P Q = ri_public_discharge_raw G H T n K b c P Q"
        by (simp only: ri_known_receive_raw_def ri_public_discharge_raw_def ri_realize_ref.simps)
    qed
  qed
qed

lemma ri_public_known_receive_iff:
  fixes G :: "'d::fs ri_nctx"
  shows "ri_public_discharge G H T n K b X Y \<longleftrightarrow> ri_known_receive G H T n K (RIPublic b) X Y"
  by (simp only: ri_public_discharge_def ri_known_receive_def ri_ref_kind.simps ri_public_known_receive_raw_eq)

lemma ri_seal_public_discharge_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal (G(n := Some L)) H T h K X U"
    and dis_at: "ri_public_discharge G (H(h := Some K)) T n L b X Y"
  shows "\<exists>V. ri_public_discharge G H T n L b U V \<and> ri_handle_seal G H T h K Y V"
proof -
  have decl: "G b = Some L" by (fact dis_at[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1])
  have kind_at: "ri_ref_kind G H (RIPublic b) = Some L" by (simp only: ri_ref_kind.simps decl)
  have recv: "ri_known_receive G (H(h := Some K)) T n L (RIPublic b) X Y"
    by (rule ri_public_known_receive_iff[THEN iffD1], fact dis_at)
  from ri_seal_known_receive_forward[OF sx kind_at recv] obtain V where recv_new: "ri_known_receive G H T n L (RIPublic b) U V"
    and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
  have dis_new: "ri_public_discharge G H T n L b U V" by (rule ri_public_known_receive_iff[THEN iffD2], fact recv_new)
  show ?thesis by (rule exI[where x=V], rule conjI, fact dis_new, fact sy)
qed

text \<open>The requested outer endpoint is fixed by functionality,
not replaced by an independently chosen outer derivative.\<close>
lemma ri_seal_public_discharge_pull:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal (G(n := Some L)) H T h K X U"
    and dis_at: "ri_public_discharge G H T n L b U V"
    and xc: "X \<in> ri_config_carrier (G(n := Some L)) (H(h := Some K)) T"
  shows "\<exists>Y. ri_public_discharge G (H(h := Some K)) T n L b X Y \<and> ri_handle_seal G H T h K Y V"
proof -
  have nf: "n \<notin> dom G" by (fact dis_at[unfolded ri_public_discharge_def, THEN conjunct1])
  have decl: "G b = Some L" by (fact dis_at[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1])
  from ri_public_discharge_total[OF nf decl xc] obtain Y where dy: "ri_public_discharge G (H(h := Some K)) T n L b X Y" by (elim exE)
  from ri_seal_public_discharge_forward[OF sx dy] obtain V' where dv: "ri_public_discharge G H T n L b U V'"
    and sy: "ri_handle_seal G H T h K Y V'" by (elim exE conjE)
  have eq_at: "V' = V" by (rule ri_public_discharge_unique, fact dv, fact dis_at)
  show ?thesis by (rule exI[where x=Y], rule conjI, fact dy, fact sy[unfolded eq_at])
qed

text \<open>Single-value discharge is an instance of the actual
value-only PSNew square. The chart is shared at both value contexts.\<close>
lemma ri_seal_value_discharge_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H (T(x := Some D)) h K X U"
    and dis_at: "ri_value_discharge G (H(h := Some K)) T x D v X Y"
  shows "\<exists>V. ri_value_discharge G H T x D v U V \<and> ri_handle_seal G H T h K Y V"
proof -
  let ?J = "H(h := Some K)"
  let ?T = "T(x := Some D)"
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G ?J ?T c P" and xx: "X = ri_config_class G ?J ?T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  have chart: "ri_chart_ok G ?J c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_at: "ri_chart_env G ?J c = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have xf: "x \<notin> dom T" by (fact dis_at[unfolded ri_value_discharge_def, THEN conjunct1])
  have adm: "ri_value_adm T v D" by (fact dis_at[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1])
  from ri_value_discharge_rep[OF dis_at cp xx] obtain Q where graph: "ri_value_discharge_raw G ?J T x D v c P Q"
    and cq: "ri_config_rep G ?J T c Q" and yy: "Y = ri_config_class G ?J T c Q" by (elim exE conjE)
  have small_p: "ri_config_rep G H ?T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have uu: "U = ri_config_class G H ?T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have inner: "ri_proc_subst (?E(c h := Some K)) ?T (?E(c h := Some K)) T id (RI_X(x := v)) P Q"
    by (fact graph[unfolded ri_value_discharge_raw_def env_at])
  have raw: "ri_value_discharge_raw G H T x D v c (RIPNew (c h) K P) (RIPNew (c h) K Q)"
    unfolding ri_value_discharge_raw_def by (rule ri_seal_value_graph_new, fact nf, fact inner)
  let ?V = "ri_config_class G H T c (RIPNew (c h) K Q)"
  have dv: "ri_value_discharge G H T x D v U ?V" unfolding uu
    by (rule ri_value_dischargeI, fact xf, fact adm, fact small_p, fact raw)
  have sy: "ri_handle_seal G H T h K Y ?V" unfolding yy by (rule ri_handle_sealI, fact hf, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact dv, fact sy)
qed

lemma ri_seal_value_discharge_pull:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H (T(x := Some D)) h K X U"
    and dis_at: "ri_value_discharge G H T x D v U V"
    and xc: "X \<in> ri_config_carrier G (H(h := Some K)) (T(x := Some D))"
  shows "\<exists>Y. ri_value_discharge G (H(h := Some K)) T x D v X Y \<and> ri_handle_seal G H T h K Y V"
proof -
  have xf: "x \<notin> dom T" by (fact dis_at[unfolded ri_value_discharge_def, THEN conjunct1])
  have adm: "ri_value_adm T v D" by (fact dis_at[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1])
  from ri_value_discharge_total[OF xf adm xc] obtain Y where dy: "ri_value_discharge G (H(h := Some K)) T x D v X Y" by (elim exE)
  from ri_seal_value_discharge_forward[OF sx dy] obtain V' where dv: "ri_value_discharge G H T x D v U V'"
    and sy: "ri_handle_seal G H T h K Y V'" by (elim exE conjE)
  have eq_at: "V' = V" by (rule ri_value_discharge_unique, fact dv, fact dis_at)
  show ?thesis by (rule exI[where x=Y], rule conjI, fact dy, fact sy[unfolded eq_at])
qed

end
