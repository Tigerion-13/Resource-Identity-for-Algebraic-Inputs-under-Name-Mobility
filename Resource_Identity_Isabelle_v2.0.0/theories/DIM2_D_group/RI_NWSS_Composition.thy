theory RI_NWSS_Composition
  imports RI_Causal_Closure_Complete
begin

section \<open>NWSS Challenge Congruence\<close>

(* Source theory: RI_NWSS_Challenge_Congruence (v1.1.0). Original body follows. *)

text \<open>Fixed-challenge preservation for greatest NWSS, at arbitrary handle worlds.
No transitivity is assumed. Both challenge graphs use the same semantic data.\<close>
lemma ri_nwss_equiv_common_par:
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F"
    and rel: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPPar F P))
    (ri_config_class G H T c (RIPPar F Q))"
  by (rule ri_cpar_equiv_closed, rule ri_cpar_imageI, fact cf, fact cp, fact cq, fact rel)

lemma ri_nwss_equiv_common_chart:
  assumes rel: "ri_nwss_equiv k G H T X Y"
  shows "\<exists>c P Q. ri_config_rep G H T c P \<and> ri_config_rep G H T c Q \<and>
    X = ri_config_class G H T c P \<and> Y = ri_config_class G H T c Q"
proof -
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nwss_equiv_parts(1), fact rel)
  have yc: "Y \<in> ri_config_carrier G H T" by (rule ri_nwss_equiv_parts(2), fact rel)
  from xc obtain c P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  from ri_nwss_config_at_chart[OF yc ri_config_rep_chart[OF cp]] obtain Q where
    cq: "ri_config_rep G H T c Q" and yy: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  show ?thesis by (rule exI[where x=c], rule exI[where x=P], rule exI[where x=Q],
    rule conjI, fact cp, rule conjI, fact cq, rule conjI, fact xx, fact yy)
qed

lemma ri_nwss_equiv_known_challenge:
  assumes rel: "ri_nwss_equiv k G H T X Y"
    and chx: "ri_known_challenge G H T u w K X A"
    and chy: "ri_known_challenge G H T u w K Y B"
  shows "ri_nwss_equiv k G H T A B"
proof -
  from ri_nwss_equiv_common_chart[OF rel] obtain c P Q where cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and xx: "X = ri_config_class G H T c P"
    and yy: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  let ?F = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)"
  have aa: "A = ri_config_class G H T c (RIPPar ?F P)" by (rule ri_known_challenge_rep, fact chx, fact cp, fact xx)
  have bb: "B = ri_config_class G H T c (RIPPar ?F Q)" by (rule ri_known_challenge_rep, fact chy, fact cq, fact yy)
  have chan: "ri_ref_kind G H u = Some RINameKind" and val: "ri_ref_kind G H w = Some K"
    using chx unfolding ri_known_challenge_def by blast+
  have full: "ri_config_rep G H T c (RIPPar ?F P)" by (rule ri_known_challenge_rep_wf, fact cp, fact chan, fact val)
  have cf: "ri_config_rep G H T c ?F"
    by (rule ri_causal_rep_from_wf, fact cp, rule ri_completion_wf_par_components[THEN conjunct1], rule ri_config_rep_proc, fact full)
  show ?thesis unfolding aa bb by (rule ri_nwss_equiv_common_par, fact cp, fact cq, fact cf, fact rel[unfolded xx yy])
qed

lemma ri_nwss_equiv_demand_challenge:
  assumes rel: "ri_nwss_equiv k G H T X Y"
    and chx: "ri_demand_challenge G H T d v X A"
    and chy: "ri_demand_challenge G H T d v Y B"
  shows "ri_nwss_equiv k G H T A B"
proof -
  from ri_nwss_equiv_common_chart[OF rel] obtain c P Q where cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and xx: "X = ri_config_class G H T c P"
    and yy: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  from chx obtain zs where dem: "ri_sem_demand_ok G H T d" and pay: "ri_sem_supply_ok G H T d v"
    and dist: "distinct zs" and sets: "set zs = dom d" unfolding ri_demand_challenge_def by blast
  let ?F = "ri_demand_providers (ri_realize_demand c d) v zs"
  have aa: "A = ri_config_class G H T c (RIPPar ?F P)"
    by (rule ri_demand_challenge_rep, fact chx, fact cp, fact xx, fact dist, fact sets)
  have bb: "B = ri_config_class G H T c (RIPPar ?F Q)"
    by (rule ri_demand_challenge_rep, fact chy, fact cq, fact yy, fact dist, fact sets)
  have cf: "ri_config_rep G H T c ?F"
    by (rule ri_sem_provider_rep, rule ri_config_rep_world, fact cp, rule ri_config_rep_chart, fact cp, fact dem, fact pay, fact sets)
  show ?thesis unfolding aa bb by (rule ri_nwss_equiv_common_par, fact cp, fact cq, fact cf, fact rel[unfolded xx yy])
qed

lemma ri_nwss_equiv_fresh_challenge:
  assumes rel: "ri_nwss_equiv k G H T X Y"
    and chx: "ri_fresh_challenge G H T u d K X A"
    and chy: "ri_fresh_challenge G H T u d K Y B"
  shows "ri_nwss_equiv k G H T A B"
proof -
  let ?J = "G(d := Some K)"
  from chx obtain U M where ex: "ri_public_extension G H T ?J X U"
    and kx: "ri_known_challenge ?J H T u (RIPublic d) K U M"
    and cx: "ri_name_close_at G H T d K M A" unfolding ri_fresh_challenge_def by (elim conjE exE)
  from chy obtain V N where ey: "ri_public_extension G H T ?J Y V"
    and ky: "ri_known_challenge ?J H T u (RIPublic d) K V N"
    and cy: "ri_name_close_at G H T d K N B" unfolding ri_fresh_challenge_def by (elim conjE exE)
  have mid: "ri_nwss_equiv k ?J H T U V" by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact rel, fact ex, fact ey)
  have supplied: "ri_nwss_equiv k ?J H T M N" by (rule ri_nwss_equiv_known_challenge, fact mid, fact kx, fact ky)
  show ?thesis by (rule ri_nwss_equiv_close, fact supplied, fact cx, fact cy)
qed


section \<open>NWSS Composition\<close>

(* Source theory: RI_NWSS_Composition (v1.1.0). Original body follows. *)

text \<open>FV157 Appendix C: literal common intermediate configuration.
The square candidate is proved NWSS without using transitivity of E.\<close>
definition ri_nwss_square where
  "ri_nwss_square k G H T X Y \<longleftrightarrow>
    (\<exists>M. ri_nwss_equiv k G H T X M \<and> ri_nwss_equiv k G H T M Y)"

lemma ri_nwss_squareI:
  assumes xm: "ri_nwss_equiv k G H T X M" and my: "ri_nwss_equiv k G H T M Y"
  shows "ri_nwss_square k G H T X Y"
  unfolding ri_nwss_square_def by (rule exI[where x=M], rule conjI, fact xm, fact my)

lemma ri_nwss_square_action_fields:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes xm: "ri_nwss_equiv k G H T X M" and my: "ri_nwss_equiv k G H T M Y"
  shows "ri_nwss_tau_at k (ri_nwss_square k) G H T X Y"
    and "ri_nwss_nin_at k (ri_nwss_square k) G H T X Y"
    and "ri_nwss_vin_at k (ri_nwss_square k) G H T X Y"
    and "ri_nwss_out_at k (ri_nwss_square k) G H T X Y"
    and "ri_nwss_bout_at k (ri_nwss_square k) G H T X Y"
proof -
  have nw: "ri_nwss k (ri_nwss_equiv k :: 'd ri_nwss_family)" by (rule ri_nwss_equiv_is_nwss)
  have yc: "Y \<in> ri_config_carrier G H T" by (rule ri_nwss_equiv_parts(2), fact my)
  show "ri_nwss_tau_at k (ri_nwss_square k) G H T X Y"
    unfolding ri_nwss_tau_at_def
  proof (intro allI impI)
    fix A assume step_at: "ri_sem_tau k G H T X A"
    from ri_nwss_tau_match[OF nw xm step_at] obtain B where run: "ri_sem_tau_star k G H T M B" and ab: "ri_nwss_equiv k G H T A B" by (elim exE conjE)
    from ri_nwss_equiv_tau_star_match[OF my run] obtain C where tail: "ri_sem_tau_star k G H T Y C" and bc: "ri_nwss_equiv k G H T B C" by (elim exE conjE)
    show "\<exists>C. ri_sem_tau_star k G H T Y C \<and> ri_nwss_square k G H T A C"
      by (rule exI[where x=C], rule conjI, fact tail, rule ri_nwss_squareI, fact ab, fact bc)
  qed
  show "ri_nwss_nin_at k (ri_nwss_square k) G H T X Y"
    unfolding ri_nwss_nin_at_def
  proof (intro allI impI conjI)
    fix u K C w
    assume step_at: "ri_nin_res_step k G H T X u K C" and wk: "ri_ref_kind G H w = Some K"
    have field: "ri_nwss_nin_at k (ri_nwss_equiv k) G H T X M"
      by (rule ri_nwss_obligations_parts(2), rule ri_nwss_equiv_parts(4), fact xm)
    from field step_at wk obtain A B Z where recv: "ri_known_receive_res G H T K w C A"
      and ch: "ri_known_challenge G H T u w K M B" and run: "ri_sem_tau_star k G H T B Z"
      and az: "ri_nwss_equiv k G H T A Z" unfolding ri_nwss_nin_at_def by blast
    have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
    from ri_known_challenge_exists_unique[OF yc chan wk] obtain D where chd: "ri_known_challenge G H T u w K Y D" by (elim ex1E)
    have bd: "ri_nwss_equiv k G H T B D" by (rule ri_nwss_equiv_known_challenge, fact my, fact ch, fact chd)
    from ri_nwss_equiv_tau_star_match[OF bd run] obtain V where tail: "ri_sem_tau_star k G H T D V" and zv: "ri_nwss_equiv k G H T Z V" by (elim exE conjE)
    show "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K Y B \<and>
      ri_sem_tau_star k G H T B Z \<and> ri_nwss_square k G H T A Z"
      by (rule exI[where x=A], rule exI[where x=D], rule exI[where x=V], rule conjI, fact recv, rule conjI, fact chd, rule conjI, fact tail, rule ri_nwss_squareI, fact az, fact zv)
  next
    fix u K C d
    assume step_at: "ri_nin_res_step k G H T X u K C" and df: "d \<notin> dom G"
    have field: "ri_nwss_nin_at k (ri_nwss_equiv k) G H T X M"
      by (rule ri_nwss_obligations_parts(2), rule ri_nwss_equiv_parts(4), fact xm)
    from field step_at df obtain A B Z where recv: "ri_fresh_receive G H T K C A"
      and ch: "ri_fresh_challenge G H T u d K M B" and run: "ri_sem_tau_star k G H T B Z"
      and az: "ri_nwss_equiv k G H T A Z" unfolding ri_nwss_nin_at_def by blast
    have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
    from ri_fresh_challenge_exists_unique[OF yc chan df, where K=K] obtain D where chd: "ri_fresh_challenge G H T u d K Y D" by (elim ex1E)
    have bd: "ri_nwss_equiv k G H T B D" by (rule ri_nwss_equiv_fresh_challenge, fact my, fact ch, fact chd)
    from ri_nwss_equiv_tau_star_match[OF bd run] obtain V where tail: "ri_sem_tau_star k G H T D V" and zv: "ri_nwss_equiv k G H T Z V" by (elim exE conjE)
    show "\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K Y B \<and>
      ri_sem_tau_star k G H T B Z \<and> ri_nwss_square k G H T A Z"
      by (rule exI[where x=A], rule exI[where x=D], rule exI[where x=V], rule conjI, fact recv, rule conjI, fact chd, rule conjI, fact tail, rule ri_nwss_squareI, fact az, fact zv)
  qed
  show "ri_nwss_vin_at k (ri_nwss_square k) G H T X Y"
    unfolding ri_nwss_vin_at_def
  proof (intro allI impI)
    fix d A v assume step_at: "ri_sem_demand_class_step k G H T X d A" and pay: "ri_sem_supply_ok G H T d v"
    have field: "ri_nwss_vin_at k (ri_nwss_equiv k) G H T X M"
      by (rule ri_nwss_obligations_parts(3), rule ri_nwss_equiv_parts(4), fact xm)
    from field step_at pay obtain B C Z where dis: "ri_sem_discharge G H T d v A B"
      and ch: "ri_demand_challenge G H T d v M C" and run: "ri_sem_tau_star k G H T C Z"
      and bz: "ri_nwss_equiv k G H T B Z" unfolding ri_nwss_vin_at_def by blast
    have dem: "ri_sem_demand_ok G H T d" by (fact step_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
    from ri_demand_challenge_exists_unique[OF yc dem pay] obtain D where chd: "ri_demand_challenge G H T d v Y D" by (elim ex1E)
    have cd: "ri_nwss_equiv k G H T C D" by (rule ri_nwss_equiv_demand_challenge, fact my, fact ch, fact chd)
    from ri_nwss_equiv_tau_star_match[OF cd run] obtain V where tail: "ri_sem_tau_star k G H T D V" and zv: "ri_nwss_equiv k G H T Z V" by (elim exE conjE)
    show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and> ri_demand_challenge G H T d v Y C \<and>
      ri_sem_tau_star k G H T C Z \<and> ri_nwss_square k G H T B Z"
      by (rule exI[where x=B], rule exI[where x=D], rule exI[where x=V], rule conjI, fact dis, rule conjI, fact chd, rule conjI, fact tail, rule ri_nwss_squareI, fact bz, fact zv)
  qed
  show "ri_nwss_out_at k (ri_nwss_square k) G H T X Y"
    unfolding ri_nwss_out_at_def
  proof (intro allI impI)
    fix l A assume lab: "ri_sem_output_label l" and step_at: "ri_nb_class_step k G H T X l A"
    from ri_nwss_out_match[OF nw xm lab step_at] obtain B where weak: "ri_sem_weak_out k G H T M l B" and ab: "ri_nwss_equiv k G H T A B" by (elim exE conjE)
    from ri_nwss_weak_out_match[OF nw my weak] obtain C where weakc: "ri_sem_weak_out k G H T Y l C" and bc: "ri_nwss_equiv k G H T B C" by (elim exE conjE)
    show "\<exists>C. ri_sem_weak_out k G H T Y l C \<and> ri_nwss_square k G H T A C"
      by (rule exI[where x=C], rule conjI, fact weakc, rule ri_nwss_squareI, fact ab, fact bc)
  qed
  show "ri_nwss_bout_at k (ri_nwss_square k) G H T X Y"
    unfolding ri_nwss_bout_at_def
  proof (intro allI impI)
    fix u K C a assume step_at: "ri_bout_res_step k G H T X u K C" and af: "a \<notin> dom H"
    from ri_nwss_bout_match[OF nw xm step_at af] obtain D A B where weak: "ri_weak_bout_res k G H T M u K D"
      and oa: "ri_handle_res_open G H T K C a A" and ob: "ri_handle_res_open G H T K D a B"
      and ab: "ri_nwss_equiv k (G :: 'd ri_nctx) (H(a := Some K)) T A B" by (elim exE conjE)
    from ri_nwss_weak_bout_res_match[OF nw my weak af] obtain E B' V where weakv: "ri_weak_bout_res k G H T Y u K E"
      and ob': "ri_handle_res_open G H T K D a B'" and ov: "ri_handle_res_open G H T K E a V"
      and bv': "ri_nwss_equiv k G (H(a := Some K)) T B' V" by (elim exE conjE)
    have dc: "D \<in> ri_handle_res_carrier G H T K" by (rule ri_weak_bout_res_target, fact weak)
    have uniq: "\<exists>!Z. ri_handle_res_open G H T K D a Z" by (rule ri_handle_res_open_total_unique, fact dc, fact af)
    have eq: "B' = B" using uniq ob ob' by blast
    have bv: "ri_nwss_equiv k G (H(a := Some K)) T B V" by (fact bv'[unfolded eq])
    show "\<exists>D A B. ri_weak_bout_res k G H T Y u K D \<and> ri_handle_res_open G H T K C a A \<and>
      ri_handle_res_open G H T K D a B \<and> ri_nwss_square k G (H(a := Some K)) T A B"
      by (rule exI[where x=E], rule exI[where x=A], rule exI[where x=V], rule conjI, fact weakv, rule conjI, fact oa, rule conjI, fact ov, rule ri_nwss_squareI, fact ab, fact bv)
  qed
qed

lemma ri_nwss_square_admin_fields:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes xm: "ri_nwss_equiv k G H T X M" and my: "ri_nwss_equiv k G H T M Y"
  shows "ri_nwss_pdis_at (ri_nwss_square k) G H T X Y"
    and "ri_nwss_vdis_at (ri_nwss_square k) G H T X Y"
    and "ri_nwss_mon_at (ri_nwss_square k) G H T X Y"
    and "ri_nwss_world_at (ri_nwss_square k) G H T X Y"
proof -
  have nw: "ri_nwss k (ri_nwss_equiv k :: 'd ri_nwss_family)" by (rule ri_nwss_equiv_is_nwss)
  note left_fields = ri_nwss_obligations_parts[OF ri_nwss_equiv_parts(4)[OF xm]]
  note right_fields = ri_nwss_obligations_parts[OF ri_nwss_equiv_parts(4)[OF my]]
  have mc: "M \<in> ri_config_carrier G H T" by (rule ri_nwss_equiv_parts(2), fact xm)
  show "ri_nwss_pdis_at (ri_nwss_square k) G H T X Y" unfolding ri_nwss_pdis_at_def
  proof (intro allI impI)
    fix J n K b A B
    assume env: "G = J(n := Some K)" and dx: "ri_public_discharge J H T n K b X A" and dy: "ri_public_discharge J H T n K b Y B"
    have nf: "n \<notin> dom J" and decl: "J b = Some K" using dx unfolding ri_public_discharge_def by blast+
    have mc': "M \<in> ri_config_carrier (J(n := Some K)) H T" by (fact mc[unfolded env])
    have ex_mid: "\<exists>N. ri_public_discharge J H T n K b M N" by (rule ri_public_discharge_total, fact nf, fact decl, fact mc')
    from ex_mid obtain N where dm: "ri_public_discharge J H T n K b M N" by (elim exE)
    have an: "ri_nwss_equiv k J H T A N" using left_fields(6) env dx dm unfolding ri_nwss_pdis_at_def by blast
    have nb: "ri_nwss_equiv k J H T N B" using right_fields(6) env dm dy unfolding ri_nwss_pdis_at_def by blast
    show "ri_nwss_square k J H T A B" by (rule ri_nwss_squareI, fact an, fact nb)
  qed
  show "ri_nwss_vdis_at (ri_nwss_square k) G H T X Y" unfolding ri_nwss_vdis_at_def
  proof (intro allI impI)
    fix U x D v A B
    assume env: "T = U(x := Some D)" and dx: "ri_value_discharge G H U x D v X A" and dy: "ri_value_discharge G H U x D v Y B"
    have xf: "x \<notin> dom U" and adm: "ri_value_adm U v D" using dx unfolding ri_value_discharge_def by blast+
    have mc': "M \<in> ri_config_carrier G H (U(x := Some D))" by (fact mc[unfolded env])
    have ex_mid: "\<exists>N. ri_value_discharge G H U x D v M N" by (rule ri_value_discharge_total, fact xf, fact adm, fact mc')
    from ex_mid obtain N where dm: "ri_value_discharge G H U x D v M N" by (elim exE)
    have an: "ri_nwss_equiv k G H U A N" using left_fields(7) env dx dm unfolding ri_nwss_vdis_at_def by blast
    have nb: "ri_nwss_equiv k G H U N B" using right_fields(7) env dm dy unfolding ri_nwss_vdis_at_def by blast
    show "ri_nwss_square k G H U A B" by (rule ri_nwss_squareI, fact an, fact nb)
  qed
  show "ri_nwss_mon_at (ri_nwss_square k) G H T X Y" unfolding ri_nwss_mon_at_def
  proof (intro allI impI)
    fix J A B assume dx: "ri_public_extension G H T J X A" and dy: "ri_public_extension G H T J Y B"
    have incl: "ri_ctx_extends G J" and fj: "finite (dom J)" using dx unfolding ri_public_extension_def by blast+
    from ri_public_extension_total[OF mc incl fj] obtain N where dm: "ri_public_extension G H T J M N" by (elim exE)
    have an: "ri_nwss_equiv k J H T A N" by (rule ri_nwss_mon_apply, fact nw, fact xm, fact dx, fact dm)
    have nb: "ri_nwss_equiv k J H T N B" by (rule ri_nwss_mon_apply, fact nw, fact my, fact dm, fact dy)
    show "ri_nwss_square k J H T A B" by (rule ri_nwss_squareI, fact an, fact nb)
  qed
  show "ri_nwss_world_at (ri_nwss_square k) G H T X Y" unfolding ri_nwss_world_at_def
  proof (intro allI impI)
    fix J L f g A B assume dx: "ri_world_action G H T J L f g X A" and dy: "ri_world_action G H T J L f g Y B"
    have iso: "ri_world_iso G H J L f g" by (fact dx[unfolded ri_world_action_def, THEN conjunct1])
    from ri_world_action_total[OF iso mc] obtain N where dm: "ri_world_action G H T J L f g M N" by (elim exE)
    have an: "ri_nwss_equiv k J L T A N" by (rule ri_nwss_world_apply, fact nw, fact xm, fact dx, fact dm)
    have nb: "ri_nwss_equiv k J L T N B" by (rule ri_nwss_world_apply, fact nw, fact my, fact dm, fact dy)
    show "ri_nwss_square k J L T A B" by (rule ri_nwss_squareI, fact an, fact nb)
  qed
qed

theorem ri_nwss_square_is_nwss:
  "ri_nwss k (ri_nwss_square k :: 'd::{fs,ab_group_add} ri_nwss_family)"
proof (rule ri_nwssI)
  fix G H T X Y assume xy: "ri_nwss_square k G H T X Y"
  from xy obtain M where xm: "ri_nwss_equiv k G H T X M" and my: "ri_nwss_equiv k G H T M Y" unfolding ri_nwss_square_def by (elim exE conjE)
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    by (rule conjI, rule ri_nwss_equiv_parts(1), fact xm, rule ri_nwss_equiv_parts(2), fact my)
next
  fix G H T X Y assume xy: "ri_nwss_square k G H T X Y"
  from xy obtain M where xm: "ri_nwss_equiv k G H T X M" and my: "ri_nwss_equiv k G H T M Y" unfolding ri_nwss_square_def by (elim exE conjE)
  show "ri_nwss_square k G H T Y X"
    by (rule ri_nwss_squareI, rule ri_nwss_equiv_parts(3), fact my, rule ri_nwss_equiv_parts(3), fact xm)
next
  fix G H T X Y assume xy: "ri_nwss_square k G H T X Y"
  from xy obtain M where xm: "ri_nwss_equiv k G H T X M" and my: "ri_nwss_equiv k G H T M Y" unfolding ri_nwss_square_def by (elim exE conjE)
  note actions = ri_nwss_square_action_fields[OF xm my]
  note admin = ri_nwss_square_admin_fields[OF xm my]
  show "ri_nwss_obligations k (ri_nwss_square k) G H T X Y"
    by (rule ri_nwss_obligationsI, fact actions(1), fact actions(2), fact actions(3), fact actions(4), fact actions(5),
      fact admin(1), fact admin(2), fact admin(3), fact admin(4))
qed

theorem ri_nwss_equiv_trans:
  assumes xm: "ri_nwss_equiv k G H T X M" and my: "ri_nwss_equiv k G H T M Y"
  shows "ri_nwss_equiv k G H T X Y"
  by (rule ri_nwss_equiv_greatest, rule ri_nwss_square_is_nwss, rule ri_nwss_squareI, fact xm, fact my)

end
