theory RI_Promotion_Name_Challenge
  imports RI_NWSS_Promotion_VIn
begin

text \<open>Known supplies include handles. The same concrete noninjective
substitution is used on a normalized representative of the residual.\<close>
lemma ri_prom_known_receive_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes prom_at: "ri_name_res_promote G H T n h K L C D"
    and recv_at: "ri_known_receive_res (G(n := Some K)) H T L w C Y"
  shows "\<exists>Z. ri_known_receive_res G (H(h := Some K)) T L (ri_prom_ref n h w) D Z \<and>
    ri_promotion G H T n h K Y Z"
proof -
  from prom_at obtain a X U where af: "a \<notin> dom (G(n := Some K))"
    and pu: "ri_promotion (G(a := Some L)) H T n h K X U"
    and cc: "C = ri_name_res_class (G(n := Some K)) H T L a X"
    and dd: "D = ri_name_res_class G (H(h := Some K)) T L a U"
    unfolding ri_name_res_promote_def by (elim exE conjE)
  have af_small: "a \<notin> dom G" by (rule ri_name_res_promote_common_fresh(2), fact af)
  have an: "a \<noteq> n" by (rule ri_name_res_promote_common_fresh(3), fact af)
  have comm_at: "(G(a := Some L))(n := Some K) = (G(n := Some K))(a := Some L)"
    by (rule ri_prom_distinct_updates, fact an)
  have xc: "X \<in> ri_config_carrier ((G(n := Some K))(a := Some L)) H T"
    by (rule ri_name_res_promote_body_carriers(1), fact af, fact pu)
  have uc: "U \<in> ri_config_carrier (G(a := Some L)) (H(h := Some K)) T"
    by (rule ri_name_res_promote_body_carriers(2), fact af, fact pu)
  have ox: "ri_name_res_open (G(n := Some K)) H T L C a X" unfolding cc ri_name_res_open_rep
    by (rule ri_name_res_alpha_refl, fact af, fact xc)
  have ou: "ri_name_res_open G (H(h := Some K)) T L D a U" unfolding dd ri_name_res_open_rep
    by (rule ri_name_res_alpha_refl, fact af_small, fact uc)
  have recv_body: "ri_known_receive (G(n := Some K)) H T a L w X Y"
    by (rule ri_known_receive_res_open, fact recv_at, fact ox)
  from pu obtain c P where nf_big: "n \<notin> dom (G(a := Some L))" and hf: "h \<notin> dom H"
    and norm_at: "c h = n" and cp_big: "ri_config_rep ((G(a := Some L))(n := Some K)) H T c P"
    and xx: "X = ri_config_class ((G(a := Some L))(n := Some K)) H T c P"
    and uu: "U = ri_config_class (G(a := Some L)) (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have nf: "n \<notin> dom G" using nf_big unfolding ri_scope_dom_update by simp
  have cp: "ri_config_rep ((G(n := Some K))(a := Some L)) H T c P" by (fact cp_big[unfolded comm_at])
  have up: "ri_config_rep (G(a := Some L)) (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf_big, fact hf, fact norm_at, fact cp_big)
  have ex_at: "\<exists>S. ri_known_receive_raw (G(n := Some K)) H T a L w c P S \<and>
      ri_config_rep (G(n := Some K)) H T c S \<and> Y = ri_config_class (G(n := Some K)) H T c S"
    by (rule ri_known_receive_rep, fact recv_body, fact cp, fact xx[unfolded comm_at])
  from ex_at obtain S where raw_at: "ri_known_receive_raw (G(n := Some K)) H T a L w c P S"
    and sp: "ri_config_rep (G(n := Some K)) H T c S" and yy: "Y = ri_config_class (G(n := Some K)) H T c S"
    by (elim exE conjE)
  have env_eq: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact nf, fact hf, fact norm_at, rule ri_config_rep_chart, fact sp)
  have real_eq: "ri_realize_ref c (ri_prom_ref n h w) = ri_realize_ref c w"
    by (rule ri_prom_ref_realize, fact norm_at)
  have new_raw: "ri_known_receive_raw G (H(h := Some K)) T a L (ri_prom_ref n h w) c P S"
    unfolding ri_known_receive_raw_def env_eq real_eq by (fact raw_at[unfolded ri_known_receive_raw_def])
  have old_kind: "ri_ref_kind (G(n := Some K)) H w = Some L"
    by (fact recv_body[unfolded ri_known_receive_def, THEN conjunct2, THEN conjunct1])
  have new_kind: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h w) = Some L"
    by (rule trans, rule ri_prom_ref_kind, fact nf, fact hf, fact old_kind)
  let ?Z = "ri_config_class G (H(h := Some K)) T c S"
  have new_body: "ri_known_receive G (H(h := Some K)) T a L (ri_prom_ref n h w) U ?Z"
    unfolding uu by (rule ri_known_receiveI, fact af_small, fact new_kind, fact up, fact new_raw)
  have dc: "D \<in> ri_name_res_carrier G (H(h := Some K)) T L" by (rule ri_name_res_promote_carriers(2), fact prom_at)
  have new_recv: "ri_known_receive_res G (H(h := Some K)) T L (ri_prom_ref n h w) D ?Z"
    unfolding ri_known_receive_res_def by (rule conjI, fact dc, rule exI[where x=a], rule exI[where x=U], rule conjI, fact ou, fact new_body)
  have end_prom: "ri_promotion G H T n h K Y ?Z" unfolding yy
    by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact sp)
  show ?thesis by (rule exI[where x="?Z"], rule conjI, fact new_recv, fact end_prom)
qed

lemma ri_prom_known_challenge_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes prom_at: "ri_promotion G H T n h K X U"
    and ch_at: "ri_known_challenge (G(n := Some K)) H T u w L X Y"
  shows "\<exists>V. ri_known_challenge G (H(h := Some K)) T (ri_prom_ref n h u) (ri_prom_ref n h w) L U V \<and>
    ri_promotion G H T n h K Y V"
proof -
  from prom_at obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and norm_at: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P" unfolding ri_promotion_def by (elim conjE exE)
  have old_chan: "ri_ref_kind (G(n := Some K)) H u = Some RINameKind" by (fact ch_at[unfolded ri_known_challenge_def, THEN conjunct1])
  have old_kind: "ri_ref_kind (G(n := Some K)) H w = Some L" by (fact ch_at[unfolded ri_known_challenge_def, THEN conjunct2, THEN conjunct1])
  have new_chan: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h u) = Some RINameKind"
    by (rule trans, rule ri_prom_ref_kind, fact nf, fact hf, fact old_chan)
  have new_kind: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h w) = Some L"
    by (rule trans, rule ri_prom_ref_kind, fact nf, fact hf, fact old_kind)
  let ?Q = "RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) P"
  have yy: "Y = ri_config_class (G(n := Some K)) H T c ?Q" by (rule ri_known_challenge_rep, fact ch_at, fact cp, fact xx)
  have cq: "ri_config_rep (G(n := Some K)) H T c ?Q"
    by (rule ri_known_challenge_rep_wf, fact cp, fact old_chan, fact old_kind)
  have up: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact cp)
  have real_u: "ri_realize_ref c (ri_prom_ref n h u) = ri_realize_ref c u" by (rule ri_prom_ref_realize, fact norm_at)
  have real_w: "ri_realize_ref c (ri_prom_ref n h w) = ri_realize_ref c w" by (rule ri_prom_ref_realize, fact norm_at)
  let ?V = "ri_config_class G (H(h := Some K)) T c ?Q"
  have new_ch: "ri_known_challenge G (H(h := Some K)) T (ri_prom_ref n h u) (ri_prom_ref n h w) L U ?V"
  proof -
    have ch_mid: "ri_known_challenge G (H(h := Some K)) T (ri_prom_ref n h u) (ri_prom_ref n h w) L
      (ri_config_class G (H(h := Some K)) T c P)
      (ri_config_class G (H(h := Some K)) T c
        (RIPPar (RIPNOut (ri_realize_ref c (ri_prom_ref n h u))
          (ri_realize_ref c (ri_prom_ref n h w))) P))"
      by (rule ri_known_challengeI, fact up, fact new_chan, fact new_kind)
    show ?thesis unfolding uu by (fact ch_mid[unfolded real_u real_w])
  qed
  have end_prom: "ri_promotion G H T n h K Y ?V" unfolding yy
    by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_ch, fact end_prom)
qed

lemma ri_prom_fresh_receive_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes prom_at: "ri_name_res_promote G H T n h K L C D"
    and recv_at: "ri_fresh_receive (G(n := Some K)) H T L C Y"
  shows "\<exists>Z. ri_fresh_receive G (H(h := Some K)) T L D Z \<and> ri_promotion G H T n h K Y Z"
proof -
  from prom_at obtain a X U where af: "a \<notin> dom (G(n := Some K))"
    and pu: "ri_promotion (G(a := Some L)) H T n h K X U"
    and cc: "C = ri_name_res_class (G(n := Some K)) H T L a X"
    and dd: "D = ri_name_res_class G (H(h := Some K)) T L a U"
    unfolding ri_name_res_promote_def by (elim exE conjE)
  have af_small: "a \<notin> dom G" by (rule ri_name_res_promote_common_fresh(2), fact af)
  have an: "a \<noteq> n" by (rule ri_name_res_promote_common_fresh(3), fact af)
  have comm_at: "(G(a := Some L))(n := Some K) = (G(n := Some K))(a := Some L)"
    by (rule ri_prom_distinct_updates, fact an)
  have xc: "X \<in> ri_config_carrier ((G(n := Some K))(a := Some L)) H T"
    by (rule ri_name_res_promote_body_carriers(1), fact af, fact pu)
  have uc: "U \<in> ri_config_carrier (G(a := Some L)) (H(h := Some K)) T"
    by (rule ri_name_res_promote_body_carriers(2), fact af, fact pu)
  have ox: "ri_name_res_open (G(n := Some K)) H T L C a X" unfolding cc ri_name_res_open_rep
    by (rule ri_name_res_alpha_refl, fact af, fact xc)
  have ou: "ri_name_res_open G (H(h := Some K)) T L D a U" unfolding dd ri_name_res_open_rep
    by (rule ri_name_res_alpha_refl, fact af_small, fact uc)
  have close_at: "ri_name_close_at (G(n := Some K)) H T a L X Y" by (rule ri_fresh_receive_open, fact recv_at, fact ox)
  from pu obtain c P where nf_big: "n \<notin> dom (G(a := Some L))" and hf: "h \<notin> dom H"
    and norm_at: "c h = n" and cp_big: "ri_config_rep ((G(a := Some L))(n := Some K)) H T c P"
    and xx: "X = ri_config_class ((G(a := Some L))(n := Some K)) H T c P"
    and uu: "U = ri_config_class (G(a := Some L)) (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have nf: "n \<notin> dom G" using nf_big unfolding ri_scope_dom_update by simp
  have cp: "ri_config_rep ((G(n := Some K))(a := Some L)) H T c P" by (fact cp_big[unfolded comm_at])
  have up: "ri_config_rep (G(a := Some L)) (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf_big, fact hf, fact norm_at, fact cp_big)
  have yy: "Y = ri_config_class (G(n := Some K)) H T c (RIPNew a L P)"
    by (rule ri_name_close_at_rep, fact close_at, fact cp, fact xx[unfolded comm_at])
  have closed_rep: "ri_config_rep (G(n := Some K)) H T c (RIPNew a L P)"
    by (rule ri_name_close_rep_wf, fact af, fact cp)
  let ?Z = "ri_config_class G (H(h := Some K)) T c (RIPNew a L P)"
  have new_close: "ri_name_close_at G (H(h := Some K)) T a L U ?Z" unfolding uu
    by (rule ri_name_close_atI, fact af_small, fact up)
  have dc: "D \<in> ri_name_res_carrier G (H(h := Some K)) T L" by (rule ri_name_res_promote_carriers(2), fact prom_at)
  have new_recv: "ri_fresh_receive G (H(h := Some K)) T L D ?Z"
    unfolding ri_fresh_receive_def by (rule conjI, fact dc, rule exI[where x=a], rule exI[where x=U], rule conjI, fact ou, fact new_close)
  have end_prom: "ri_promotion G H T n h K Y ?Z" unfolding yy
    by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact closed_rep)
  show ?thesis by (rule exI[where x="?Z"], rule conjI, fact new_recv, fact end_prom)
qed

end
