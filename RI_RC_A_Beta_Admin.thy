theory RI_RC_A_Beta_Admin
  imports RI_RC_A_Beta_Substitution RI_Replication_Admin
begin

lemma ri_rc_a_beta_pairI:
  assumes u: "ri_config_rep G H T c U" and a: "ri_config_rep G H T c A"
    and w: "ri_rc_a_name_witness (ri_chart_env G H c) T U A \<or> ri_rc_a_value_witness (ri_chart_env G H c) T U A"
  shows "ri_rc_a_beta_pair G H T (ri_config_class G H T c U) (ri_config_class G H T c A)"
  unfolding ri_rc_a_beta_pair_def
  by (rule exI[where x=c], rule exI[where x=U], rule exI[where x=A], intro conjI, fact u, fact a, rule refl, rule refl, fact w)

lemma ri_rc_a_beta_pairE:
  assumes r: "ri_rc_a_beta_pair G H T X Y"
  obtains c U A where "ri_config_rep G H T c U" "ri_config_rep G H T c A"
    "X = ri_config_class G H T c U" "Y = ri_config_class G H T c A"
    "ri_rc_a_name_witness (ri_chart_env G H c) T U A \<or> ri_rc_a_value_witness (ri_chart_env G H c) T U A"
  using r unfolding ri_rc_a_beta_pair_def by (elim exE conjE) (rule that; assumption)

lemma ri_rc_a_beta_pair_pdis:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_rc_a_beta_pair G H T X Y"
  shows "ri_nwss_pdis_at ri_rc_a_beta_pair G H T X Y"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J n K b L R
  assume eq: "G = J(n := Some K)" and dx: "ri_public_discharge J H T n K b X L"
    and dy: "ri_public_discharge J H T n K b Y R"
  from ri_rc_a_beta_pairE[OF r] obtain c U A where u: "ri_config_rep G H T c U" and a: "ri_config_rep G H T c A"
    and x: "X = ri_config_class G H T c U" and y: "Y = ri_config_class G H T c A"
    and w: "ri_rc_a_name_witness (ri_chart_env G H c) T U A \<or> ri_rc_a_value_witness (ri_chart_env G H c) T U A" .
  from ri_public_discharge_rep[OF dx u[unfolded eq] x[unfolded eq]]
  obtain V where gu: "ri_public_discharge_raw J H T n K b c U V" and v: "ri_config_rep J H T c V"
    and l: "L = ri_config_class J H T c V" by (elim exE conjE)
  from ri_public_discharge_rep[OF dy a[unfolded eq] y[unfolded eq]]
  obtain B where ga: "ri_public_discharge_raw J H T n K b c A B" and bb: "ri_config_rep J H T c B"
    and rr: "R = ri_config_class J H T c B" by (elim exE conjE)
  have nf: "n \<notin> dom J" by (fact dx[unfolded ri_public_discharge_def, THEN conjunct1])
  have ch: "ri_chart_ok (J(n := Some K)) H c" by (rule ri_config_rep_chart, fact u[unfolded eq])
  have env: "ri_chart_env G H c = (ri_chart_env J H c)(n := Some K)"
    unfolding eq by (rule ri_public_discharge_chart(3)[OF nf ch])
  have new: "ri_rc_a_name_witness (ri_chart_env J H c) T V B \<or> ri_rc_a_value_witness (ri_chart_env J H c) T V B"
    by (rule ri_rc_a_witness_subst, fact w[unfolded env], fact gu[unfolded ri_public_discharge_raw_def], fact ga[unfolded ri_public_discharge_raw_def])
  show "ri_rc_a_beta_pair J H T L R" unfolding l rr by (rule ri_rc_a_beta_pairI[OF v bb new])
qed

lemma ri_rc_a_beta_pair_vdis:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_rc_a_beta_pair G H T X Y"
  shows "ri_nwss_vdis_at ri_rc_a_beta_pair G H T X Y"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix W x D v L R
  assume eq: "T = W(x := Some D)" and dx: "ri_value_discharge G H W x D v X L"
    and dy: "ri_value_discharge G H W x D v Y R"
  from ri_rc_a_beta_pairE[OF r] obtain c U A where u: "ri_config_rep G H T c U" and a: "ri_config_rep G H T c A"
    and xx: "X = ri_config_class G H T c U" and yy: "Y = ri_config_class G H T c A"
    and w: "ri_rc_a_name_witness (ri_chart_env G H c) T U A \<or> ri_rc_a_value_witness (ri_chart_env G H c) T U A" .
  from ri_value_discharge_rep[OF dx u[unfolded eq] xx[unfolded eq]]
  obtain V where gu: "ri_value_discharge_raw G H W x D v c U V" and vv: "ri_config_rep G H W c V"
    and l: "L = ri_config_class G H W c V" by (elim exE conjE)
  from ri_value_discharge_rep[OF dy a[unfolded eq] yy[unfolded eq]]
  obtain B where ga: "ri_value_discharge_raw G H W x D v c A B" and bb: "ri_config_rep G H W c B"
    and rr: "R = ri_config_class G H W c B" by (elim exE conjE)
  have new: "ri_rc_a_name_witness (ri_chart_env G H c) W V B \<or> ri_rc_a_value_witness (ri_chart_env G H c) W V B"
    by (rule ri_rc_a_witness_subst, fact w[unfolded eq], fact gu[unfolded ri_value_discharge_raw_def], fact ga[unfolded ri_value_discharge_raw_def])
  show "ri_rc_a_beta_pair G H W L R" unfolding l rr by (rule ri_rc_a_beta_pairI[OF vv bb new])
qed

lemma ri_rc_a_perm_graph:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T P"
  shows "ri_proc_subst G T (p \<bullet> G) (p \<bullet> T) (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x)) P (p \<bullet> P)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have pair: "ri_subst_pair G T (p \<bullet> G) (p \<bullet> T) (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x))"
    unfolding ri_subst_pair_def by (rule conjI, rule ri_typed_map_perm, fact fin[THEN conjunct1], rule ri_typed_vsubst_perm, fact fin[THEN conjunct2])
  from ri_proc_subst_total[OF wf pair] obtain Q where g: "ri_proc_subst G T (p \<bullet> G) (p \<bullet> T) (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x)) P Q" by (elim exE)
  have ag: "ri_maps_agree G T (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x)) (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x))"
    unfolding ri_maps_agree_def by simp
  have eq: "Q = p \<bullet> P" by (rule ri_proc_subst_perm_result[OF g ag])
  show ?thesis by (fact g[unfolded eq])
qed

lemma ri_rc_a_witness_perm:
  fixes G :: "'d::fs ri_nctx"
  assumes u: "ri_proc_wf G T U" and a: "ri_proc_wf G T A"
    and w: "ri_rc_a_name_witness G T U A \<or> ri_rc_a_value_witness G T U A"
  shows "ri_rc_a_name_witness (p \<bullet> G) (p \<bullet> T) (p \<bullet> U) (p \<bullet> A) \<or>
    ri_rc_a_value_witness (p \<bullet> G) (p \<bullet> T) (p \<bullet> U) (p \<bullet> A)"
  by (rule ri_rc_a_witness_subst, fact w, rule ri_rc_a_perm_graph, fact u, rule ri_rc_a_perm_graph, fact a)

lemma ri_rc_a_beta_pair_world:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_rc_a_beta_pair G H T X Y"
  shows "ri_nwss_world_at ri_rc_a_beta_pair G H T X Y"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J L f g V B
  assume dx: "ri_world_action G H T J L f g X V" and dy: "ri_world_action G H T J L f g Y B"
  from ri_rc_a_beta_pairE[OF r] obtain c U A where u: "ri_config_rep G H T c U" and a: "ri_config_rep G H T c A"
    and x: "X = ri_config_class G H T c U" and y: "Y = ri_config_class G H T c A"
    and w: "ri_rc_a_name_witness (ri_chart_env G H c) T U A \<or> ri_rc_a_value_witness (ri_chart_env G H c) T U A" .
  have iso: "ri_world_iso G H J L f g" by (fact dx[unfolded ri_world_action_def, THEN conjunct1])
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact u)
  have target: "ri_world_wf J L T" by (rule ri_world_iso_world[OF iso world])
  from ri_chart_exists[OF ri_world_finite_parts(1)[OF target] ri_world_finite_parts(2)[OF target]] obtain d where dc: "ri_chart_ok J L d" by (elim exE)
  from ri_iso_realizes_exists[OF iso world ri_config_rep_chart[OF u] dc] obtain p where real: "ri_iso_realizes G H f g c d p" by (elim exE)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d" by (rule ri_iso_realizes_env, fact iso, fact real, rule ri_config_rep_chart, fact u, fact dc)
  have names: "ri_name_only_perm p" by (rule ri_iso_realizes_only[OF real])
  have valctx: "p \<bullet> T = T" by (rule ri_name_only_values[OF names])
  have moved: "ri_rc_a_name_witness (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> U) (p \<bullet> A) \<or>
    ri_rc_a_value_witness (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> U) (p \<bullet> A)"
    by (rule ri_rc_a_witness_perm, rule ri_config_rep_proc, fact u, rule ri_config_rep_proc, fact a, fact w)
  have uu: "ri_config_rep J L T d (p \<bullet> U)" by (rule ri_iso_config_rep[OF iso u dc real])
  have aa: "ri_config_rep J L T d (p \<bullet> A)" by (rule ri_iso_config_rep[OF iso a dc real])
  have ax: "ri_world_action G H T J L f g X (ri_config_class J L T d (p \<bullet> U))"
    unfolding x by (rule ri_world_action_intro[OF iso u dc real])
  have ay: "ri_world_action G H T J L f g Y (ri_config_class J L T d (p \<bullet> A))"
    unfolding y by (rule ri_world_action_intro[OF iso a dc real])
  have ve: "V = ri_config_class J L T d (p \<bullet> U)" by (rule ri_world_action_unique[OF dx ax])
  have be: "B = ri_config_class J L T d (p \<bullet> A)" by (rule ri_world_action_unique[OF dy ay])
  show "ri_rc_a_beta_pair J L T V B" unfolding ve be
    by (rule ri_rc_a_beta_pairI, fact uu, fact aa, fact moved[unfolded env valctx])
qed

lemma ri_rc_a_beta_pair_mon:
  fixes G :: "'d::fs ri_nctx"
  assumes r: "ri_rc_a_beta_pair G H T X Y"
  shows "ri_nwss_mon_at ri_rc_a_beta_pair G H T X Y"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J V B
  assume dx: "ri_public_extension G H T J X V" and dy: "ri_public_extension G H T J Y B"
  from ri_rc_a_beta_pairE[OF r] obtain c U A where u: "ri_config_rep G H T c U" and a: "ri_config_rep G H T c A"
    and x: "X = ri_config_class G H T c U" and y: "Y = ri_config_class G H T c A"
    and w: "ri_rc_a_name_witness (ri_chart_env G H c) T U A \<or> ri_rc_a_value_witness (ri_chart_env G H c) T U A" .
  have ext: "ri_ctx_extends G J" and fj: "finite (dom J)" using dx unfolding ri_public_extension_def by blast+
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact u)
  from ri_chart_exists[OF fj fh] obtain d where dc: "ri_chart_ok J H d" by (elim exE)
  have old: "ri_chart_ok G H d" by (rule ri_chart_public_shrink[OF ext dc])
  have refresh_exists: "\<exists>p. ri_chart_refresh G H T c d p"
    by (rule ri_chart_refresh_exists[OF fh ri_config_rep_chart[OF u] old])
  from refresh_exists obtain p where refresh: "ri_chart_refresh G H T c d p"
    by (elim exE)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d" by (rule ri_chart_refresh_env[OF refresh ri_config_rep_chart[OF u] old])
  have names: "ri_name_only_perm p" by (fact refresh[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  have valctx: "p \<bullet> T = T" by (rule ri_name_only_values[OF names])
  let ?E = "ri_chart_env G H d"
  let ?F = "ri_chart_env J H d"
  have moved0: "ri_rc_a_name_witness (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> U) (p \<bullet> A) \<or>
    ri_rc_a_value_witness (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> U) (p \<bullet> A)"
    by (rule ri_rc_a_witness_perm, rule ri_config_rep_proc, fact u, rule ri_config_rep_proc, fact a, fact w)
  have moved: "ri_rc_a_name_witness ?E T (p \<bullet> U) (p \<bullet> A) \<or> ri_rc_a_value_witness ?E T (p \<bullet> U) (p \<bullet> A)"
    by (fact moved0[unfolded env valctx])
  have ou: "ri_config_orbit G H T c U d (p \<bullet> U)" by (rule ri_config_refresh_rep[OF u old refresh])
  have oa: "ri_config_orbit G H T c A d (p \<bullet> A)" by (rule ri_config_refresh_rep[OF a old refresh])
  have uu: "ri_config_rep G H T d (p \<bullet> U)" by (rule ri_config_orbit_rep(2)[OF ou])
  have aa: "ri_config_rep G H T d (p \<bullet> A)" by (rule ri_config_orbit_rep(2)[OF oa])
  have xe: "X = ri_config_class G H T d (p \<bullet> U)" unfolding x by (rule ri_config_class_eq[THEN iffD2], fact u, fact uu, fact ou)
  have ye: "Y = ri_config_class G H T d (p \<bullet> A)" unfolding y by (rule ri_config_class_eq[THEN iffD2], fact a, fact aa, fact oa)
  have ux: "ri_config_rep J H T d (p \<bullet> U)" by (rule ri_config_public_rep[OF uu ext fj dc])
  have ax: "ri_config_rep J H T d (p \<bullet> A)" by (rule ri_config_public_rep[OF aa ext fj dc])
  have vx: "ri_public_extension G H T J X (ri_config_class J H T d (p \<bullet> U))"
    unfolding xe by (rule ri_pack_extension_rep[OF uu ext fj dc])
  have bx: "ri_public_extension G H T J Y (ri_config_class J H T d (p \<bullet> A))"
    unfolding ye by (rule ri_pack_extension_rep[OF aa ext fj dc])
  have ve: "V = ri_config_class J H T d (p \<bullet> U)" by (rule ri_public_extension_unique[OF dx vx])
  have be: "B = ri_config_class J H T d (p \<bullet> A)" by (rule ri_public_extension_unique[OF dy bx])
  have ee: "ri_ctx_extends ?E ?F" by (rule ri_chart_public_env_extends[OF ext dc])
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF ux]]
  have gu: "ri_proc_subst ?E T ?F T id RI_X (p \<bullet> U) (p \<bullet> U)"
    by (rule ri_proc_subst_extension_id, rule ri_config_rep_proc, fact uu, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact ee, simp add: ri_ctx_extends_def)
  have ga: "ri_proc_subst ?E T ?F T id RI_X (p \<bullet> A) (p \<bullet> A)"
    by (rule ri_proc_subst_extension_id, rule ri_config_rep_proc, fact aa, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact ee, simp add: ri_ctx_extends_def)
  have new: "ri_rc_a_name_witness ?F T (p \<bullet> U) (p \<bullet> A) \<or> ri_rc_a_value_witness ?F T (p \<bullet> U) (p \<bullet> A)"
    by (rule ri_rc_a_witness_subst[OF moved gu ga])
  show "ri_rc_a_beta_pair J H T V B" unfolding ve be by (rule ri_rc_a_beta_pairI[OF ux ax new])
qed

end
