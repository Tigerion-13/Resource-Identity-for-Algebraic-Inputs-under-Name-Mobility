theory RI_Semantic_Barbs
  imports RI_Promotion_Binding_Lifting RI_Barbs
begin

text \<open>FV157 Semantic-Barb: observations are on declared semantic
references, including handles. Concrete representatives are not fixed.\<close>
definition ri_sem_barb :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> bool" where
  "ri_sem_barb G H T X u \<longleftrightarrow> u \<in> ri_refs G H \<and>
    (\<exists>c P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P \<and>
      ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u))"

lemma ri_sem_barb_orbit_forward:
  assumes orb_at: "ri_config_orbit G H T c P d Q" and ref_at: "u \<in> ri_refs G H"
    and hit_at: "ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
  shows "ri_barb (ri_chart_env G H d) T Q (ri_realize_ref d u)"
proof -
  from orb_at obtain p where refresh_at: "ri_chart_refresh G H T c d p"
    and sc_at: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have env_eq: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d"
    by (rule ri_chart_refresh_env, fact refresh_at,
        rule ri_config_rep_chart, rule ri_config_orbit_rep(1), fact orb_at,
        rule ri_config_rep_chart, rule ri_config_orbit_rep(2), fact orb_at)
  have val_eq: "p \<bullet> T = T"
    by (rule ri_base_contexts_fixed(2), fact refresh_at[unfolded ri_chart_refresh_def, THEN conjunct1])
  have ref_eq: "p \<bullet> ri_realize_ref c u = ri_realize_ref d u"
    by (rule ri_chart_refresh_ref, fact refresh_at, fact ref_at)
  have moved_at: "ri_barb (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P) (p \<bullet> ri_realize_ref c u)"
    by (rule ri_barb_perm_forward, fact hit_at)
  show ?thesis by (rule ri_barb_sc, fact sc_at, fact moved_at[unfolded env_eq val_eq ref_eq])
qed

lemma ri_sem_barb_rep:
  assumes rep_at: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H"
  shows "ri_sem_barb G H T (ri_config_class G H T c P) u \<longleftrightarrow>
    ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
proof (rule iffI)
  assume hit_at: "ri_sem_barb G H T (ri_config_class G H T c P) u"
  from hit_at obtain d Q where rep_other: "ri_config_rep G H T d Q"
    and cls_eq: "ri_config_class G H T c P = ri_config_class G H T d Q"
    and raw_at: "ri_barb (ri_chart_env G H d) T Q (ri_realize_ref d u)"
    unfolding ri_sem_barb_def by (elim conjE exE)
  have orb_at: "ri_config_orbit G H T c P d Q"
    by (rule ri_config_class_eq[THEN iffD1], fact rep_at, fact rep_other, fact cls_eq)
  show "ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
    by (rule ri_sem_barb_orbit_forward, rule ri_config_orbit_sym, fact orb_at, fact ref_at, fact raw_at)
next
  assume raw_at: "ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
  show "ri_sem_barb G H T (ri_config_class G H T c P) u"
    unfolding ri_sem_barb_def
    by (rule conjI, fact ref_at, rule exI[where x=c], rule exI[where x=P],
        rule conjI, fact rep_at, rule conjI, rule refl, fact raw_at)
qed

lemma ri_sem_barb_world_iff:
  assumes act_at: "ri_world_action G H T J L f g X Y" and ref_at: "u \<in> ri_refs G H"
  shows "ri_sem_barb G H T X u \<longleftrightarrow> ri_sem_barb J L T Y (ri_iso_ref f g u)"
proof -
  from act_at obtain c P d p where iso_at: "ri_world_iso G H J L f g"
    and rep_at: "ri_config_rep G H T c P" and chart_at: "ri_chart_ok J L d"
    and realizes_at: "ri_iso_realizes G H f g c d p"
    and x_eq: "X = ri_config_class G H T c P"
    and y_eq: "Y = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have target_rep: "ri_config_rep J L T d (p \<bullet> P)"
    by (rule ri_iso_config_rep, fact iso_at, fact rep_at, fact chart_at, fact realizes_at)
  have target_ref: "ri_iso_ref f g u \<in> ri_refs J L" by (rule ri_iso_ref_mem, fact iso_at, fact ref_at)
  have env_eq: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d"
    by (rule ri_iso_realizes_env, fact iso_at, fact realizes_at, rule ri_config_rep_chart, fact rep_at, fact chart_at)
  have val_eq: "p \<bullet> T = T" by (rule ri_name_only_values, rule ri_iso_realizes_only, fact realizes_at)
  have ref_eq: "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u)"
    by (rule ri_iso_realizes_at, fact realizes_at, fact ref_at)
  have left_eq: "ri_sem_barb G H T X u \<longleftrightarrow> ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
    unfolding x_eq by (rule ri_sem_barb_rep, fact rep_at, fact ref_at)
  have right_eq: "ri_sem_barb J L T Y (ri_iso_ref f g u) \<longleftrightarrow>
    ri_barb (ri_chart_env J L d) T (p \<bullet> P) (ri_realize_ref d (ri_iso_ref f g u))"
    unfolding y_eq by (rule ri_sem_barb_rep, fact target_rep, fact target_ref)
  have concrete_eq: "ri_barb (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P) (p \<bullet> ri_realize_ref c u)
    \<longleftrightarrow> ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
    by (rule ri_barb_perm_iff)
  show ?thesis unfolding left_eq right_eq by (rule sym, fact concrete_eq[unfolded env_eq val_eq ref_eq])
qed

lemma ri_sem_barb_promote_iff:
  assumes prom_at: "ri_promotion G H T n h K X Y"
    and ref_at: "u \<in> ri_refs (G(n := Some K)) H"
  shows "ri_sem_barb (G(n := Some K)) H T X u \<longleftrightarrow>
    ri_sem_barb G (H(h := Some K)) T Y (ri_prom_ref n h u)"
proof -
  from prom_at obtain c P where fresh_n: "n \<notin> dom G" and fresh_h: "h \<notin> dom H"
    and norm_at: "c h = n" and rep_at: "ri_config_rep (G(n := Some K)) H T c P"
    and x_eq: "X = ri_config_class (G(n := Some K)) H T c P"
    and y_eq: "Y = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have target_rep: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact fresh_n, fact fresh_h, fact norm_at, fact rep_at)
  have target_ref: "ri_prom_ref n h u \<in> ri_refs G (H(h := Some K))"
    by (rule ri_prom_ref_mem[THEN iffD2], fact fresh_n, fact fresh_h, fact ref_at)
  have env_eq: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact fresh_n, fact fresh_h, fact norm_at, rule ri_config_rep_chart, fact rep_at)
  have ref_eq: "ri_realize_ref c (ri_prom_ref n h u) = ri_realize_ref c u"
    by (rule ri_prom_ref_realize, fact norm_at)
  have left_eq: "ri_sem_barb (G(n := Some K)) H T X u \<longleftrightarrow>
    ri_barb (ri_chart_env (G(n := Some K)) H c) T P (ri_realize_ref c u)"
    unfolding x_eq by (rule ri_sem_barb_rep, fact rep_at, fact ref_at)
  have right_eq: "ri_sem_barb G (H(h := Some K)) T Y (ri_prom_ref n h u) \<longleftrightarrow>
    ri_barb (ri_chart_env G (H(h := Some K)) c) T P (ri_realize_ref c (ri_prom_ref n h u))"
    unfolding y_eq by (rule ri_sem_barb_rep, fact target_rep, fact target_ref)
  show ?thesis unfolding left_eq right_eq env_eq ref_eq by (rule refl)
qed

end
