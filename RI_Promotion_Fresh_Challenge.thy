theory RI_Promotion_Fresh_Challenge
  imports RI_Promotion_Name_Challenge
begin

lemma ri_fresh_challenge_concrete_wf:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and chan_at: "ri_ref_kind G H u = Some RINameKind"
    and fresh_at: "d \<notin> dom (ri_chart_env G H c)"
  shows "ri_config_rep G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) P))"
proof -
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have df: "d \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact chart_at, fact fresh_at)
  have ext_at: "ri_ctx_extends G (G(d := Some K))" by (rule ri_ctx_fresh_extend, fact df)
  have fg: "finite (dom (G(d := Some K)))"
    by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have chart_big: "ri_chart_ok (G(d := Some K)) H c" by (rule ri_chart_public_single, fact chart_at, fact fresh_at)
  have cp_big: "ri_config_rep (G(d := Some K)) H T c P"
    by (rule ri_config_public_rep, fact cp, fact ext_at, fact fg, fact chart_big)
  have chan_big: "ri_ref_kind (G(d := Some K)) H u = Some RINameKind"
    by (rule ri_ref_kind_public_fresh_update, fact df, fact chan_at)
  have val_big: "ri_ref_kind (G(d := Some K)) H (RIPublic d) = Some K" by simp
  have body_at: "ri_config_rep (G(d := Some K)) H T c (RIPPar (RIPNOut (ri_realize_ref c u) d) P)"
    by (rule ri_known_challenge_rep_wf[where v="RIPublic d", unfolded ri_realize_ref.simps], fact cp_big, fact chan_big, fact val_big)
  show ?thesis by (rule ri_name_close_rep_wf, fact df, fact body_at)
qed

text \<open>Two public-fresh indices define the same closed challenger.
Choose a single chart avoiding both names, then use a finite swap fixing
all declarations of its concrete base environment.\<close>
lemma ri_fresh_challenge_index_equal:
  fixes G :: "'d::fs ri_nctx"
  assumes xc: "X \<in> ri_config_carrier G H T"
    and ch_d: "ri_fresh_challenge G H T u d K X Y"
    and ch_e: "ri_fresh_challenge G H T u e K X Z"
  shows "Y = Z"
proof -
  have df: "d \<notin> dom G" by (fact ch_d[unfolded ri_fresh_challenge_def, THEN conjunct1])
  have ef: "e \<notin> dom G" by (fact ch_e[unfolded ri_fresh_challenge_def, THEN conjunct1])
  have chan_at: "ri_ref_kind G H u = Some RINameKind" by (fact ch_d[unfolded ri_fresh_challenge_def, THEN conjunct2, THEN conjunct1])
  have world_at: "ri_world_wf G H T" by (rule ri_config_carrier_world, fact xc)
  have fg: "finite (dom G)" by (rule ri_world_finite_parts(1), fact world_at)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), fact world_at)
  have ff: "finite (dom G \<union> {d,e})" using fg by simp
  have ex_at: "\<exists>c::ri_chart. inj_on c (dom H) \<and> c ` dom H \<inter> (dom G \<union> {d,e}) = {}"
    by (rule ri_finite_fresh_chart_names, fact fh, fact ff)
  from ex_at obtain c where inj_at: "inj_on c (dom H)" and dis_at: "c ` dom H \<inter> (dom G \<union> {d,e}) = {}" by (elim exE conjE)
  have chart_at: "ri_chart_ok G H c" unfolding ri_chart_ok_def using inj_at dis_at by blast
  have dc: "d \<notin> dom (ri_chart_env G H c)" using df dis_at unfolding ri_chart_env_dom by blast
  have ec: "e \<notin> dom (ri_chart_env G H c)" using ef dis_at unfolding ri_chart_env_dom by blast
  have rep_ex: "\<exists>P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P"
    by (rule ri_nwss_config_at_chart, fact xc, fact chart_at)
  from rep_ex obtain P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P" by (elim exE conjE)
  let ?a = "ri_realize_ref c u"
  let ?D = "RIPNew d K (RIPPar (RIPNOut ?a d) P)"
  let ?E = "RIPNew e K (RIPPar (RIPNOut ?a e) P)"
  let ?p = "(atom d \<rightleftharpoons> atom e)"
  have yy: "Y = ri_config_class G H T c ?D" by (rule ri_fresh_challenge_rep, fact ch_d, fact cp, fact xx, fact dc)
  have zz: "Z = ri_config_class G H T c ?E" by (rule ri_fresh_challenge_rep, fact ch_e, fact cp, fact xx, fact ec)
  have dp: "ri_config_rep G H T c ?D" by (rule ri_fresh_challenge_concrete_wf, fact cp, fact chan_at, fact dc)
  have um: "u \<in> ri_refs G H" unfolding ri_refs_declared using chan_at by simp
  have am: "?a \<in> dom (ri_chart_env G H c)" unfolding ri_chart_ref_image[symmetric] by (rule imageI, fact um)
  have da: "atom d \<noteq> atom ?a" using dc am by auto
  have ea: "atom e \<noteq> atom ?a" using ec am by auto
  have pa: "?p \<bullet> ?a = ?a" by (rule ri_swap_fix_atom, fact da, fact ea)
  have pd: "?p \<bullet> d = e" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have pp: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact cp, fact dc, fact ec)
  have fix_at: "?p \<bullet> ?D = ?D" by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact dp, fact dc, fact ec)
  have move_at: "?p \<bullet> ?D = ?E" unfolding ri_proc.perm_simps permute_pure pa pd pp by (rule refl)
  have eq_at: "?D = ?E" by (rule trans, fact fix_at[symmetric], fact move_at)
  show ?thesis unfolding yy zz eq_at by (rule refl)
qed

lemma ri_prom_fresh_challenge_forward_at:
  fixes G :: "'d::fs ri_nctx"
  assumes prom_at: "ri_promotion G H T n h K X U"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and norm_at: "c h = n"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and fresh_at: "e \<notin> dom (ri_chart_env (G(n := Some K)) H c)"
    and ch_at: "ri_fresh_challenge (G(n := Some K)) H T u e L X Y"
  shows "\<exists>V. ri_fresh_challenge G (H(h := Some K)) T (ri_prom_ref n h u) e L U V \<and>
    ri_promotion G H T n h K Y V"
proof -
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact prom_at)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact prom_at)
  have uu: "U = ri_config_class G (H(h := Some K)) T c P"
    by (rule ri_promotion_rep, fact prom_at, fact cp, fact norm_at, fact xx)
  have up: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact cp)
  have chan_old: "ri_ref_kind (G(n := Some K)) H u = Some RINameKind"
    by (fact ch_at[unfolded ri_fresh_challenge_def, THEN conjunct2, THEN conjunct1])
  have chan_new: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h u) = Some RINameKind"
    by (rule trans, rule ri_prom_ref_kind, fact nf, fact hf, fact chan_old)
  have env_eq: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact nf, fact hf, fact norm_at, rule ri_config_rep_chart, fact cp)
  have fresh_new: "e \<notin> dom (ri_chart_env G (H(h := Some K)) c)" unfolding env_eq by (fact fresh_at)
  have real_eq: "ri_realize_ref c (ri_prom_ref n h u) = ri_realize_ref c u" by (rule ri_prom_ref_realize, fact norm_at)
  let ?Q = "RIPNew e L (RIPPar (RIPNOut (ri_realize_ref c u) e) P)"
  have yy: "Y = ri_config_class (G(n := Some K)) H T c ?Q"
    by (rule ri_fresh_challenge_rep, fact ch_at, fact cp, fact xx, fact fresh_at)
  have cq: "ri_config_rep (G(n := Some K)) H T c ?Q"
    by (rule ri_fresh_challenge_concrete_wf, fact cp, fact chan_old, fact fresh_at)
  let ?V = "ri_config_class G (H(h := Some K)) T c ?Q"
  have new_ch: "ri_fresh_challenge G (H(h := Some K)) T (ri_prom_ref n h u) e L U ?V"
  proof -
    have ch_mid: "ri_fresh_challenge G (H(h := Some K)) T (ri_prom_ref n h u) e L
      (ri_config_class G (H(h := Some K)) T c P)
      (ri_config_class G (H(h := Some K)) T c
        (RIPNew e L (RIPPar (RIPNOut (ri_realize_ref c (ri_prom_ref n h u)) e) P)))"
      by (rule ri_fresh_challengeI, fact up, fact chan_new, fact fresh_new)
    show ?thesis unfolding uu by (fact ch_mid[unfolded real_eq])
  qed
  have end_prom: "ri_promotion G H T n h K Y ?V" unfolding yy
    by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_ch, fact end_prom)
qed

end
