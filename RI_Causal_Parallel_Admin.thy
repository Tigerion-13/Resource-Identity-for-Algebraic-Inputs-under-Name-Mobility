theory RI_Causal_Parallel_Admin
  imports RI_Causal_Admin_Core
begin

text \<open>Actual C-Par administrative squares. Discharge transports the
spectator by the same typed substitution as the child, including
noninjective name substitution. Mon chooses one chart fresh for the
entire enlarged world, and World uses one common realization.\<close>

lemma ri_cpar_public_raw:
  assumes f: "ri_public_discharge_raw G H T n K b c F F'" and p: "ri_public_discharge_raw G H T n K b c P P'"
  shows "ri_public_discharge_raw G H T n K b c (RIPPar F P) (RIPPar F' P')"
  unfolding ri_public_discharge_raw_def
  by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, fact f[unfolded ri_public_discharge_raw_def],
      fact f[unfolded ri_public_discharge_raw_def], fact p[unfolded ri_public_discharge_raw_def])

lemma ri_cpar_value_raw:
  assumes f: "ri_value_discharge_raw G H T x D v c F F'" and p: "ri_value_discharge_raw G H T x D v c P P'"
  shows "ri_value_discharge_raw G H T x D v c (RIPPar F P) (RIPPar F' P')"
  unfolding ri_value_discharge_raw_def
  by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, fact f[unfolded ri_value_discharge_raw_def],
      fact f[unfolded ri_value_discharge_raw_def], fact p[unfolded ri_value_discharge_raw_def])

lemma ri_admin_par_pdis_field:
  assumes family_at: "ri_admin_closed R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_nwss_pdis_at (ri_cpar_image R) G H T
    (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J n K b A B
  assume env_at: "G = J(n := Some K)"
    and dx: "ri_public_discharge J H T n K b (ri_config_class G H T c (RIPPar F P)) A"
    and dy: "ri_public_discharge J H T n K b (ri_config_class G H T c (RIPPar F Q)) B"
  have fr: "n \<notin> dom J" by (fact dx[unfolded ri_public_discharge_def, THEN conjunct1])
  have adm: "J b = Some K" by (fact dx[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1])
  have f0: "ri_config_rep (J(n := Some K)) H T c F" by (fact cf[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm f0] obtain F' where fg: "ri_public_discharge_raw J H T n K b c F F'"
    and f1: "ri_config_rep J H T c F'" by (elim exE conjE)
  have p0: "ri_config_rep (J(n := Some K)) H T c P" by (fact cp[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm p0] obtain P' where pg: "ri_public_discharge_raw J H T n K b c P P'"
    and p1: "ri_config_rep J H T c P'" by (elim exE conjE)
  have q0: "ri_config_rep (J(n := Some K)) H T c Q" by (fact cq[unfolded env_at])
  from ri_public_discharge_raw_total[OF fr adm q0] obtain Q' where qg: "ri_public_discharge_raw J H T n K b c Q Q'"
    and q1: "ri_config_rep J H T c Q'" by (elim exE conjE)
  have dp: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c P) (ri_config_class J H T c P')"
    by (rule ri_public_dischargeI, fact fr, fact adm, fact p0, fact pg)
  have dfp: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c (RIPPar F P))
    (ri_config_class J H T c (RIPPar F' P'))"
    by (rule ri_public_dischargeI, fact fr, fact adm, rule ri_cpar_rep, fact f0, fact p0,
      rule ri_cpar_public_raw, fact fg, fact pg)
  have dq: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c Q) (ri_config_class J H T c Q')"
    by (rule ri_public_dischargeI, fact fr, fact adm, fact q0, fact qg)
  have dfq: "ri_public_discharge J H T n K b (ri_config_class (J(n := Some K)) H T c (RIPPar F Q))
    (ri_config_class J H T c (RIPPar F' Q'))"
    by (rule ri_public_dischargeI, fact fr, fact adm, rule ri_cpar_rep, fact f0, fact q0,
      rule ri_cpar_public_raw, fact fg, fact qg)
  have aeq: "A = ri_config_class J H T c (RIPPar F' P')"
    by (rule ri_public_discharge_unique, fact dx[unfolded env_at], fact dfp)
  have beq: "B = ri_config_class J H T c (RIPPar F' Q')"
    by (rule ri_public_discharge_unique, fact dy[unfolded env_at], fact dfq)
  have field: "ri_nwss_pdis_at R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_admin_parts(3), fact family_at, fact rel)
  have field0: "ri_nwss_pdis_at R (J(n := Some K)) H T (ri_config_class (J(n := Some K)) H T c P) (ri_config_class (J(n := Some K)) H T c Q)"
    by (fact field[unfolded env_at])
  have inner: "R J H T (ri_config_class J H T c P') (ri_config_class J H T c Q')"
    using field0 dp dq unfolding ri_nwss_pdis_at_def by blast
  show "ri_cpar_image R J H T A B" unfolding aeq beq
    by (rule ri_cpar_imageI, fact f1, fact p1, fact q1, fact inner)
qed

lemma ri_admin_par_vdis_field:
  assumes family_at: "ri_admin_closed R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_nwss_vdis_at (ri_cpar_image R) G H T
    (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix W x D v A B
  assume env_at: "T = W(x := Some D)"
    and dx: "ri_value_discharge G H W x D v (ri_config_class G H T c (RIPPar F P)) A"
    and dy: "ri_value_discharge G H W x D v (ri_config_class G H T c (RIPPar F Q)) B"
  have fr: "x \<notin> dom W" by (fact dx[unfolded ri_value_discharge_def, THEN conjunct1])
  have adm: "ri_value_adm W v D" by (fact dx[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1])
  have f0: "ri_config_rep G H (W(x := Some D)) c F" by (fact cf[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm f0] obtain F' where fg: "ri_value_discharge_raw G H W x D v c F F'"
    and f1: "ri_config_rep G H W c F'" by (elim exE conjE)
  have p0: "ri_config_rep G H (W(x := Some D)) c P" by (fact cp[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm p0] obtain P' where pg: "ri_value_discharge_raw G H W x D v c P P'"
    and p1: "ri_config_rep G H W c P'" by (elim exE conjE)
  have q0: "ri_config_rep G H (W(x := Some D)) c Q" by (fact cq[unfolded env_at])
  from ri_value_discharge_raw_total[OF fr adm q0] obtain Q' where qg: "ri_value_discharge_raw G H W x D v c Q Q'"
    and q1: "ri_config_rep G H W c Q'" by (elim exE conjE)
  have dp: "ri_value_discharge G H W x D v (ri_config_class G H (W(x := Some D)) c P) (ri_config_class G H W c P')"
    by (rule ri_value_dischargeI, fact fr, fact adm, fact p0, fact pg)
  have dfp: "ri_value_discharge G H W x D v (ri_config_class G H (W(x := Some D)) c (RIPPar F P))
    (ri_config_class G H W c (RIPPar F' P'))"
    by (rule ri_value_dischargeI, fact fr, fact adm, rule ri_cpar_rep, fact f0, fact p0,
      rule ri_cpar_value_raw, fact fg, fact pg)
  have dq: "ri_value_discharge G H W x D v (ri_config_class G H (W(x := Some D)) c Q) (ri_config_class G H W c Q')"
    by (rule ri_value_dischargeI, fact fr, fact adm, fact q0, fact qg)
  have dfq: "ri_value_discharge G H W x D v (ri_config_class G H (W(x := Some D)) c (RIPPar F Q))
    (ri_config_class G H W c (RIPPar F' Q'))"
    by (rule ri_value_dischargeI, fact fr, fact adm, rule ri_cpar_rep, fact f0, fact q0,
      rule ri_cpar_value_raw, fact fg, fact qg)
  have aeq: "A = ri_config_class G H W c (RIPPar F' P')"
    by (rule ri_value_discharge_unique, fact dx[unfolded env_at], fact dfp)
  have beq: "B = ri_config_class G H W c (RIPPar F' Q')"
    by (rule ri_value_discharge_unique, fact dy[unfolded env_at], fact dfq)
  have field: "ri_nwss_vdis_at R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_admin_parts(4), fact family_at, fact rel)
  have field0: "ri_nwss_vdis_at R G H (W(x := Some D)) (ri_config_class G H (W(x := Some D)) c P) (ri_config_class G H (W(x := Some D)) c Q)"
    by (fact field[unfolded env_at])
  have inner: "R G H W (ri_config_class G H W c P') (ri_config_class G H W c Q')"
    using field0 dp dq unfolding ri_nwss_vdis_at_def by blast
  show "ri_cpar_image R G H W A B" unfolding aeq beq
    by (rule ri_cpar_imageI, fact f1, fact p1, fact q1, fact inner)
qed

lemma ri_cpar_extension_intro:
  assumes cp: "ri_config_rep G H T c P" and ext: "ri_ctx_extends G J" and fin: "finite (dom J)"
    and cj: "ri_chart_ok J H c"
  shows "ri_public_extension G H T J (ri_config_class G H T c P) (ri_config_class J H T c P)"
  unfolding ri_public_extension_def
  by (rule conjI, fact ext, rule conjI, fact fin, rule exI[where x=c], rule exI[where x=P],
      rule conjI, fact cp, rule conjI, fact cj, rule conjI, rule refl, rule refl)

lemma ri_admin_par_mon_field:
  assumes family_at: "ri_admin_closed R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_nwss_mon_at (ri_cpar_image R) G H T
    (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J A B
  assume dx: "ri_public_extension G H T J (ri_config_class G H T c (RIPPar F P)) A"
    and dy: "ri_public_extension G H T J (ri_config_class G H T c (RIPPar F Q)) B"
  have ext: "ri_ctx_extends G J" by (fact dx[unfolded ri_public_extension_def, THEN conjunct1])
  have fin: "finite (dom J)" by (fact dx[unfolded ri_public_extension_def, THEN conjunct2, THEN conjunct1])
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  from ri_chart_exists[OF fin fh] obtain d where dj: "ri_chart_ok J H d" by (elim exE)
  have dg: "ri_chart_ok G H d" by (rule ri_chart_public_shrink, fact ext, fact dj)
  have refresh_ex: "\<exists>p. ri_chart_refresh G H T c d p"
    by (rule ri_chart_refresh_exists, fact fh, rule ri_config_rep_chart, fact cp, fact dg)
  from refresh_ex obtain p where pr: "ri_chart_refresh G H T c d p" by (elim exE)
  note left = ri_cpar_refresh[OF cf cp dg pr]
  note right = ri_cpar_refresh[OF cf cq dg pr]
  let ?F = "p \<bullet> F"
  let ?P = "p \<bullet> P"
  let ?Q = "p \<bullet> Q"
  have fj: "ri_config_rep J H T d ?F" by (rule ri_config_public_rep, fact left(1), fact ext, fact fin, fact dj)
  have pj: "ri_config_rep J H T d ?P" by (rule ri_config_public_rep, fact left(2), fact ext, fact fin, fact dj)
  have qj: "ri_config_rep J H T d ?Q" by (rule ri_config_public_rep, fact right(2), fact ext, fact fin, fact dj)
  have dp: "ri_public_extension G H T J (ri_config_class G H T d ?P) (ri_config_class J H T d ?P)"
    by (rule ri_cpar_extension_intro, fact left(2), fact ext, fact fin, fact dj)
  have dq: "ri_public_extension G H T J (ri_config_class G H T d ?Q) (ri_config_class J H T d ?Q)"
    by (rule ri_cpar_extension_intro, fact right(2), fact ext, fact fin, fact dj)
  have dfp: "ri_public_extension G H T J (ri_config_class G H T d (RIPPar ?F ?P)) (ri_config_class J H T d (RIPPar ?F ?P))"
    by (rule ri_cpar_extension_intro, rule ri_cpar_rep, fact left(1), fact left(2), fact ext, fact fin, fact dj)
  have dfq: "ri_public_extension G H T J (ri_config_class G H T d (RIPPar ?F ?Q)) (ri_config_class J H T d (RIPPar ?F ?Q))"
    by (rule ri_cpar_extension_intro, rule ri_cpar_rep, fact right(1), fact right(2), fact ext, fact fin, fact dj)
  have aeq: "A = ri_config_class J H T d (RIPPar ?F ?P)"
    by (rule ri_public_extension_unique, fact dx[unfolded left(4)], fact dfp)
  have beq: "B = ri_config_class J H T d (RIPPar ?F ?Q)"
    by (rule ri_public_extension_unique, fact dy[unfolded right(4)], fact dfq)
  have rel0: "R G H T (ri_config_class G H T d ?P) (ri_config_class G H T d ?Q)"
    by (fact rel[unfolded left(3) right(3)])
  have rel1: "R J H T (ri_config_class J H T d ?P) (ri_config_class J H T d ?Q)"
    by (rule ri_admin_mon_apply, fact family_at, fact rel0, fact dp, fact dq)
  show "ri_cpar_image R J H T A B" unfolding aeq beq
    by (rule ri_cpar_imageI, fact fj, fact pj, fact qj, fact rel1)
qed

lemma ri_admin_par_world_field:
  assumes family_at: "ri_admin_closed R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_nwss_world_at (ri_cpar_image R) G H T
    (ri_config_class G H T c (RIPPar F P)) (ri_config_class G H T c (RIPPar F Q))"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J L f g A B
  assume dx: "ri_world_action G H T J L f g (ri_config_class G H T c (RIPPar F P)) A"
    and dy: "ri_world_action G H T J L f g (ri_config_class G H T c (RIPPar F Q)) B"
  have iso: "ri_world_iso G H J L f g" by (fact dx[unfolded ri_world_action_def, THEN conjunct1])
  have w: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have wj: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact w)
  from ri_chart_exists[OF ri_world_finite_parts(1)[OF wj] ri_world_finite_parts(2)[OF wj]]
    obtain d where dj: "ri_chart_ok J L d" by (elim exE)
  from ri_iso_realizes_exists[OF iso w ri_config_rep_chart[OF cp] dj]
    obtain p where pr: "ri_iso_realizes G H f g c d p" by (elim exE)
  let ?F = "p \<bullet> F"
  let ?P = "p \<bullet> P"
  let ?Q = "p \<bullet> Q"
  have fj: "ri_config_rep J L T d ?F" by (rule ri_iso_config_rep, fact iso, fact cf, fact dj, fact pr)
  have pj: "ri_config_rep J L T d ?P" by (rule ri_iso_config_rep, fact iso, fact cp, fact dj, fact pr)
  have qj: "ri_config_rep J L T d ?Q" by (rule ri_iso_config_rep, fact iso, fact cq, fact dj, fact pr)
  have dp: "ri_world_action G H T J L f g (ri_config_class G H T c P) (ri_config_class J L T d ?P)"
    by (rule ri_world_action_intro, fact iso, fact cp, fact dj, fact pr)
  have dq: "ri_world_action G H T J L f g (ri_config_class G H T c Q) (ri_config_class J L T d ?Q)"
    by (rule ri_world_action_intro, fact iso, fact cq, fact dj, fact pr)
  have dfp0: "ri_world_action G H T J L f g (ri_config_class G H T c (RIPPar F P)) (ri_config_class J L T d (p \<bullet> RIPPar F P))"
    by (rule ri_world_action_intro, fact iso, rule ri_cpar_rep, fact cf, fact cp, fact dj, fact pr)
  have dfq0: "ri_world_action G H T J L f g (ri_config_class G H T c (RIPPar F Q)) (ri_config_class J L T d (p \<bullet> RIPPar F Q))"
    by (rule ri_world_action_intro, fact iso, rule ri_cpar_rep, fact cf, fact cq, fact dj, fact pr)
  have dfp: "ri_world_action G H T J L f g (ri_config_class G H T c (RIPPar F P)) (ri_config_class J L T d (RIPPar ?F ?P))"
    by (fact dfp0[unfolded ri_proc.perm_simps])
  have dfq: "ri_world_action G H T J L f g (ri_config_class G H T c (RIPPar F Q)) (ri_config_class J L T d (RIPPar ?F ?Q))"
    by (fact dfq0[unfolded ri_proc.perm_simps])
  have aeq: "A = ri_config_class J L T d (RIPPar ?F ?P)" by (rule ri_world_action_unique, fact dx, fact dfp)
  have beq: "B = ri_config_class J L T d (RIPPar ?F ?Q)" by (rule ri_world_action_unique, fact dy, fact dfq)
  have rel1: "R J L T (ri_config_class J L T d ?P) (ri_config_class J L T d ?Q)"
    by (rule ri_admin_world_apply, fact family_at, fact rel, fact dp, fact dq)
  show "ri_cpar_image R J L T A B" unfolding aeq beq
    by (rule ri_cpar_imageI, fact fj, fact pj, fact qj, fact rel1)
qed

lemma ri_admin_par_image:
  assumes family_at: "ri_admin_closed R"
  shows "ri_admin_closed (ri_cpar_image R)"
proof (rule ri_admin_closedI)
  fix G H T U V assume pair_at: "ri_cpar_image R G H T U V"
  from pair_at obtain c F P Q where cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and ue: "U = ri_config_class G H T c (RIPPar F P)" and ve: "V = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  show "U \<in> ri_config_carrier G H T \<and> V \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at (ri_cpar_image R) G H T U V \<and> ri_nwss_vdis_at (ri_cpar_image R) G H T U V \<and>
    ri_nwss_mon_at (ri_cpar_image R) G H T U V \<and> ri_nwss_world_at (ri_cpar_image R) G H T U V"
    unfolding ue ve
    by (rule conjI, rule ri_config_class_member, rule ri_cpar_rep, fact cf, fact cp,
        rule conjI, rule ri_config_class_member, rule ri_cpar_rep, fact cf, fact cq,
        rule conjI, rule ri_admin_par_pdis_field, fact family_at, fact cf, fact cp, fact cq, fact rel,
        rule conjI, rule ri_admin_par_vdis_field, fact family_at, fact cf, fact cp, fact cq, fact rel,
        rule conjI, rule ri_admin_par_mon_field, fact family_at, fact cf, fact cp, fact cq, fact rel,
        rule ri_admin_par_world_field, fact family_at, fact cf, fact cp, fact cq, fact rel)
qed

end
