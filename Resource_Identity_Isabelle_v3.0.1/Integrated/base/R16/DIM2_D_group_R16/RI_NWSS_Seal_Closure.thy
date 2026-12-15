theory RI_NWSS_Seal_Closure
  imports RI_NWSS_Seal_NIn_Field
begin

section \<open>Seal Single Discharge\<close>

(* Source theory: RI_Seal_Single_Discharge (v1.1.0). Original body follows. *)

text \<open>Public discharge is precisely known reception at a public
reference. Establish the equality of the raw graph functions before
rewriting the class graph (including its partially applied predicate).\<close>
lemma ri_public_known_receive_raw_eq:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  shows "ri_public_discharge G H T n K b X Y \<longleftrightarrow> ri_known_receive G H T n K (RIPublic b) X Y"
  by (simp only: ri_public_discharge_def ri_known_receive_def ri_ref_kind.simps ri_public_known_receive_raw_eq)

lemma ri_seal_public_discharge_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>NWSS Seal Operations\<close>

(* Source theory: RI_NWSS_Seal_Operations (v1.1.0). Original body follows. *)

lemma ri_nwss_seal_pdis_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_pdis_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J n L b A B
  assume env_at: "G = J(n := Some L)" and dx: "ri_public_discharge J H T n L b U A"
    and dy: "ri_public_discharge J H T n L b V B"
  let ?H = "H(h := Some K)"
  have xc: "X \<in> ri_config_carrier G ?H T" by (rule ri_nwss_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G ?H T" by (rule ri_nwss_parts(2), fact family_at, fact rel_at)
  from ri_seal_public_discharge_pull[OF sx[unfolded env_at] dx xc[unfolded env_at]] obtain A0 where da: "ri_public_discharge J ?H T n L b X A0"
    and sa: "ri_handle_seal J H T h K A0 A" by (elim exE conjE)
  from ri_seal_public_discharge_pull[OF sy[unfolded env_at] dy yc[unfolded env_at]] obtain B0 where db: "ri_public_discharge J ?H T n L b Y B0"
    and sb: "ri_handle_seal J H T h K B0 B" by (elim exE conjE)
  have field_at: "ri_nwss_pdis_at R G ?H T X Y" by (rule ri_nwss_obligations_parts(6), rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have rel_end: "R J ?H T A0 B0" using field_at env_at da db unfolding ri_nwss_pdis_at_def by blast
  show "ri_nwss_seal_image R J H T A B" by (rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sb)
qed

lemma ri_nwss_seal_vdis_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_vdis_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix E x D v A B
  assume env_at: "T = E(x := Some D)" and dx: "ri_value_discharge G H E x D v U A"
    and dy: "ri_value_discharge G H E x D v V B"
  let ?H = "H(h := Some K)"
  have xc: "X \<in> ri_config_carrier G ?H T" by (rule ri_nwss_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G ?H T" by (rule ri_nwss_parts(2), fact family_at, fact rel_at)
  from ri_seal_value_discharge_pull[OF sx[unfolded env_at] dx xc[unfolded env_at]] obtain A0 where da: "ri_value_discharge G ?H E x D v X A0"
    and sa: "ri_handle_seal G H E h K A0 A" by (elim exE conjE)
  from ri_seal_value_discharge_pull[OF sy[unfolded env_at] dy yc[unfolded env_at]] obtain B0 where db: "ri_value_discharge G ?H E x D v Y B0"
    and sb: "ri_handle_seal G H E h K B0 B" by (elim exE conjE)
  have field_at: "ri_nwss_vdis_at R G ?H T X Y" by (rule ri_nwss_obligations_parts(7), rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have rel_end: "R G ?H E A0 B0" using field_at env_at da db unfolding ri_nwss_vdis_at_def by blast
  show "ri_nwss_seal_image R G H E A B" by (rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sb)
qed

text \<open>B.97 with the actual outer extensions fixed. Inner chart
normalization is performed by the original public extension graph.\<close>
lemma ri_nwss_seal_mon_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_mon_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J A B assume ax: "ri_public_extension G H T J U A" and ay: "ri_public_extension G H T J V B"
  let ?H = "H(h := Some K)"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have ext: "ri_ctx_extends G J" by (fact ax[unfolded ri_public_extension_def, THEN conjunct1])
  have fj: "finite (dom J)" by (fact ax[unfolded ri_public_extension_def, THEN conjunct2, THEN conjunct1])
  have xc: "X \<in> ri_config_carrier G ?H T" by (rule ri_nwss_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G ?H T" by (rule ri_nwss_parts(2), fact family_at, fact rel_at)
  from ri_public_extension_total[OF xc ext fj] obtain A0 where ex_at: "ri_public_extension G ?H T J X A0" by (elim exE)
  from ri_public_extension_total[OF yc ext fj] obtain B0 where ey_at: "ri_public_extension G ?H T J Y B0" by (elim exE)
  have ac: "A0 \<in> ri_config_carrier J ?H T" by (rule ri_public_extension_target, fact ex_at)
  have bc: "B0 \<in> ri_config_carrier J ?H T" by (rule ri_public_extension_target, fact ey_at)
  from ri_handle_seal_total[OF hf ac] obtain A' where sa: "ri_handle_seal J H T h K A0 A'" by (elim exE)
  from ri_handle_seal_total[OF hf bc] obtain B' where sb: "ri_handle_seal J H T h K B0 B'" by (elim exE)
  have eq_a: "A = A'" by (rule ri_seal_extension_naturality, fact sx, fact ex_at, fact ax, fact sa)
  have eq_b: "B = B'" by (rule ri_seal_extension_naturality, fact sy, fact ey_at, fact ay, fact sb)
  have rel_end: "R J ?H T A0 B0" by (rule ri_nwss_mon_apply, fact family_at, fact rel_at, fact ex_at, fact ey_at)
  show "ri_nwss_seal_image R J H T A B" unfolding eq_a eq_b
    by (rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sb)
qed

lemma ri_nwss_seal_image_pdis:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_pdis_at (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_pdis_at R G H T U V"
      by (rule ri_nwss_obligations_parts(6), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_pdis_mono[where R=R])
      fix J L T' A B
      assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_pdis_at R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_pdis_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_vdis:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_vdis_at (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_vdis_at R G H T U V"
      by (rule ri_nwss_obligations_parts(7), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_vdis_mono[where R=R])
      fix J L T' A B
      assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_vdis_at R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_vdis_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_mon:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_mon_at (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_mon_at R G H T U V"
      by (rule ri_nwss_obligations_parts(8), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_mon_mono[where R=R])
      fix J L T' A B
      assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_mon_at R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_mon_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed


section \<open>NWSS Seal Closure\<close>

(* Source theory: RI_NWSS_Seal_Closure (v1.1.0). Original body follows. *)

text \<open>All nine clauses for the unchanged one-Seal image. Neither
common parallel nor transitivity, Root, or Pack is used. FV157
r29:lem:c1-r11-unary-recheck, single Seal part.\<close>
lemma ri_nwss_seal_image_obligations:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_obligations k (ri_nwss_seal_image R) G H T U V"
proof -
  have six_at: "ri_nwss_nin_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_vin_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_tau_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
    by (rule ri_nwss_seal_image_six_fields, fact family_at, fact pair_at)
  have pd: "ri_nwss_pdis_at (ri_nwss_seal_image R) G H T U V" by (rule ri_nwss_seal_image_pdis, fact family_at, fact pair_at)
  have vd: "ri_nwss_vdis_at (ri_nwss_seal_image R) G H T U V" by (rule ri_nwss_seal_image_vdis, fact family_at, fact pair_at)
  have mo: "ri_nwss_mon_at (ri_nwss_seal_image R) G H T U V" by (rule ri_nwss_seal_image_mon, fact family_at, fact pair_at)
  show ?thesis
    by (rule ri_nwss_obligationsI,
        fact six_at[THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact six_at[THEN conjunct1], fact six_at[THEN conjunct2, THEN conjunct1],
        fact six_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact six_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact pd, fact vd, fact mo,
        fact six_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2])
qed

lemma ri_nwss_seal_image_is_nwss:
  fixes R :: "'d::{fs,ab_group_add} ri_nwss_family"
  assumes family_at: "ri_nwss k R"
  shows "ri_nwss k (ri_nwss_seal_image R)"
proof (rule ri_nwssI)
  fix G H T X Y assume pair_at: "ri_nwss_seal_image R G H T X Y"
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    by (rule ri_nwss_seal_image_carriers, fact family_at, fact pair_at)
next
  fix G H T X Y assume pair_at: "ri_nwss_seal_image R G H T X Y"
  show "ri_nwss_seal_image R G H T Y X" by (rule ri_nwss_seal_image_sym, fact family_at, fact pair_at)
next
  fix G H T X Y assume pair_at: "ri_nwss_seal_image R G H T X Y"
  show "ri_nwss_obligations k (ri_nwss_seal_image R) G H T X Y"
    by (rule ri_nwss_seal_image_obligations, fact family_at, fact pair_at)
qed

lemma ri_nwss_equiv_sealing:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel_at: "ri_nwss_equiv k G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_equiv k G H T U V"
proof -
  have nwss_at: "ri_nwss k (ri_nwss_seal_image (ri_nwss_equiv k :: 'd ri_nwss_family))"
    by (rule ri_nwss_seal_image_is_nwss, rule ri_nwss_equiv_is_nwss)
  have pair_at: "ri_nwss_seal_image (ri_nwss_equiv k) G H T U V"
    by (rule ri_nwss_seal_imageI, fact rel_at, fact sx, fact sy)
  show ?thesis by (rule ri_nwss_equiv_greatest, fact nwss_at, fact pair_at)
qed

end
