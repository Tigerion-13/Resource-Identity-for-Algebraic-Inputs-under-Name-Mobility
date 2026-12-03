theory RI_Promotion_NB
  imports RI_Promotion_Class
begin

text \<open>Pointwise semantic relabelling. It leaves all value indices
and payload expressions unchanged. On a shared chart the concrete
label is literally identical, in both directions.\<close>
definition ri_prom_demand :: "ri_name \<Rightarrow> ri_handle \<Rightarrow> ri_sem_demand \<Rightarrow> ri_sem_demand" where
  "ri_prom_demand n h d z = map_option (ri_prom_ref n h) (d z)"

fun ri_prom_nb :: "ri_name \<Rightarrow> ri_handle \<Rightarrow> ri_sem_nb \<Rightarrow> ri_sem_nb" where
  "ri_prom_nb n h RISNTau = RISNTau"
| "ri_prom_nb n h (RISNVOut u v) = RISNVOut (ri_prom_ref n h u) v"
| "ri_prom_nb n h (RISNNOut u v) = RISNNOut (ri_prom_ref n h u) (ri_prom_ref n h v)"
| "ri_prom_nb n h (RISNDemand d) = RISNDemand (ri_prom_demand n h d)"

lemma ri_prom_demand_dom [simp]: "dom (ri_prom_demand n h d) = dom d"
  unfolding ri_prom_demand_def dom_def by (auto split: option.splits)

lemma ri_prom_demand_invol [simp]: "ri_prom_demand n h (ri_prom_demand n h d) = d"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_prom_demand n h (ri_prom_demand n h d) z = d z"
  proof (cases "d z")
    case None
    show ?thesis unfolding ri_prom_demand_def None by simp
  next
    case (Some u)
    show ?thesis unfolding ri_prom_demand_def Some by simp
  qed
qed

lemma ri_prom_nb_invol [simp]: "ri_prom_nb n h (ri_prom_nb n h l) = l"
  by (cases l) simp_all

lemma ri_prom_demand_ok_iff:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H"
  shows "ri_sem_demand_ok G (H(h := Some K)) T (ri_prom_demand n h d) \<longleftrightarrow> ri_sem_demand_ok (G(n := Some K)) H T d"
proof -
  have rows: "(\<forall>z u. ri_prom_demand n h d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D))) =
    (\<forall>z u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind (G(n := Some K)) H u = Some (RIValueKind D)))"
  proof (rule iffI)
    assume left: "\<forall>z u. ri_prom_demand n h d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D))"
    show "\<forall>z u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind (G(n := Some K)) H u = Some (RIValueKind D))"
    proof (intro allI impI)
      fix z :: ri_vvar and u :: ri_reference
      assume row: "d z = Some u"
      have at: "ri_prom_demand n h d z = Some (ri_prom_ref n h u)" unfolding ri_prom_demand_def row by simp
      have ex: "\<exists>D. ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h u) = Some (RIValueKind D)" using left at by blast
      show "\<exists>D. ri_ref_kind (G(n := Some K)) H u = Some (RIValueKind D)" by (fact ex[unfolded ri_prom_ref_kind[OF n h]])
    qed
  next
    assume right: "\<forall>z u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind (G(n := Some K)) H u = Some (RIValueKind D))"
    show "\<forall>z u. ri_prom_demand n h d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D))"
    proof (intro allI impI)
      fix z :: ri_vvar and u :: ri_reference
      assume at: "ri_prom_demand n h d z = Some u"
      obtain v where row: "d z = Some v" and u: "u = ri_prom_ref n h v" using at unfolding ri_prom_demand_def by (cases "d z") auto
      have ex: "\<exists>D. ri_ref_kind (G(n := Some K)) H v = Some (RIValueKind D)" using right row by blast
      show "\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D)" unfolding u ri_prom_ref_kind[OF n h] by (fact ex)
    qed
  qed
  show ?thesis unfolding ri_sem_demand_ok_def ri_prom_demand_dom rows by (rule refl)
qed

lemma ri_prom_demand_target:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H"
  shows "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d) = ri_sem_demand_target (G(n := Some K)) H T d"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d) z = ri_sem_demand_target (G(n := Some K)) H T d z"
    unfolding ri_sem_demand_target_def ri_prom_demand_def ri_ref_dimension_def
    by (cases "d z") (simp_all add: ri_prom_ref_kind[OF n h])
qed

lemma ri_prom_demand_realize:
  assumes at: "c h = n"
  shows "ri_realize_demand c (ri_prom_demand n h d) = ri_realize_demand c d"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_realize_demand c (ri_prom_demand n h d) z = ri_realize_demand c d z"
    unfolding ri_realize_demand_def ri_prom_demand_def
    by (cases "d z") (simp_all add: ri_prom_ref_realize[where c=c and h=h and n=n, OF at])
qed

lemma ri_prom_nb_ok_iff:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H"
  shows "ri_nb_ok G (H(h := Some K)) T (ri_prom_nb n h l) \<longleftrightarrow> ri_nb_ok (G(n := Some K)) H T l"
  by (cases l) (simp_all only: ri_prom_nb.simps ri_nb_ok.simps ri_prom_ref_kind[OF n h] ri_prom_ref_mem[OF n h] ri_prom_demand_ok_iff[OF n h])

lemma ri_prom_nb_target:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H"
  shows "ri_nb_target G (H(h := Some K)) T (ri_prom_nb n h l) = ri_nb_target (G(n := Some K)) H T l"
  by (cases l) (simp_all only: ri_prom_nb.simps ri_nb_target.simps ri_prom_demand_target[OF n h])

lemma ri_prom_nb_realize:
  assumes at: "c h = n"
  shows "ri_nb_realize c (ri_prom_nb n h l) = ri_nb_realize c l"
  by (cases l) (simp_all only: ri_prom_nb.simps ri_nb_realize.simps ri_prom_ref_realize[where c=c and h=h and n=n, OF at] ri_prom_demand_realize[where c=c and h=h and n=n, OF at])

lemma ri_prom_nb_raw_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n" and ok: "ri_chart_ok (G(n := Some K)) H c"
  shows "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (ri_nb_realize c l) Q \<longleftrightarrow>
    ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (ri_nb_realize c (ri_prom_nb n h l)) Q"
  unfolding ri_prom_chart_env[OF n h at ok] ri_prom_nb_realize[where c=c and h=h and n=n, OF at] by (rule refl)

text \<open>Both source and target are transported by the proved graph.
Reflection uses the very same concrete action and injectivity of promotion.
The demand case here has fixed binder indices (A-NB), not yet DRes.\<close>
lemma ri_prom_nb_step_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes x: "ri_promotion G H T n h K X U"
    and y: "ri_promotion G H (ri_nb_target (G(n := Some K)) H T l) n h K Y V"
    and label: "ri_nb_ok (G(n := Some K)) H T l"
  shows "ri_nb_class_step k (G(n := Some K)) H T X l Y \<longleftrightarrow>
    ri_nb_class_step k G (H(h := Some K)) T U (ri_prom_nb n h l) V"
proof -
  from x obtain c P where n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P" unfolding ri_promotion_def by (elim conjE exE)
  have up: "ri_config_rep G (H(h := Some K)) T c P" by (rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact at, fact cp)
  have ok: "ri_chart_ok (G(n := Some K)) H c" by (rule ri_config_rep_chart, fact cp)
  let ?S = "ri_nb_target (G(n := Some K)) H T l"
  let ?l = "ri_prom_nb n h l"
  have lab: "ri_nb_ok G (H(h := Some K)) T ?l" by (rule ri_prom_nb_ok_iff[OF n h, THEN iffD2], fact label)
  have target: "ri_nb_target G (H(h := Some K)) T ?l = ?S" by (rule ri_prom_nb_target, fact n, fact h)
  show ?thesis
  proof (rule iffI)
    assume st: "ri_nb_class_step k (G(n := Some K)) H T X l Y"
    have ex: "\<exists>Q. ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (ri_nb_realize c l) Q \<and> Y = ri_config_class (G(n := Some K)) H ?S c Q"
      by (rule ri_nb_class_step_rep[THEN iffD1], fact cp, fact label, fact st[unfolded xx])
    from ex obtain Q where step: "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (ri_nb_realize c l) Q" and yy: "Y = ri_config_class (G(n := Some K)) H ?S c Q" by (elim exE conjE)
    have cq: "ri_config_rep (G(n := Some K)) H ?S c Q" by (rule ri_nb_endpoint, fact cp, fact label, fact step)
    have vv: "V = ri_config_class G (H(h := Some K)) ?S c Q" by (rule ri_promotion_rep, fact y, fact cq, fact at, fact yy)
    have moved: "ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (ri_nb_realize c ?l) Q" by (rule ri_prom_nb_raw_iff[THEN iffD1], fact n, fact h, fact at, fact ok, fact step)
    have intro_step: "ri_nb_class_step k G (H(h := Some K)) T U ?l (ri_config_class G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T ?l) c Q)"
      unfolding uu by (rule ri_nb_class_step_intro, fact up, fact lab, fact moved)
    show "ri_nb_class_step k G (H(h := Some K)) T U ?l V" unfolding vv by (fact intro_step[unfolded target])
  next
    assume st: "ri_nb_class_step k G (H(h := Some K)) T U ?l V"
    have ex: "\<exists>Q. ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (ri_nb_realize c ?l) Q \<and> V = ri_config_class G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T ?l) c Q"
      by (rule ri_nb_class_step_rep[THEN iffD1], fact up, fact lab, fact st[unfolded uu])
    from ex obtain Q where step: "ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (ri_nb_realize c ?l) Q" and vv: "V = ri_config_class G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T ?l) c Q" by (elim exE conjE)
    have moved: "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (ri_nb_realize c l) Q" by (rule ri_prom_nb_raw_iff[THEN iffD2], fact n, fact h, fact at, fact ok, fact step)
    have cq: "ri_config_rep (G(n := Some K)) H ?S c Q" by (rule ri_nb_endpoint, fact cp, fact label, fact moved)
    have out: "ri_promotion G H ?S n h K (ri_config_class (G(n := Some K)) H ?S c Q) V"
      unfolding vv target by (rule ri_promotionI, fact n, fact h, fact at, fact cq)
    have yy: "Y = ri_config_class (G(n := Some K)) H ?S c Q" by (rule ri_promotion_injective, fact y, fact out)
    show "ri_nb_class_step k (G(n := Some K)) H T X l Y" unfolding xx yy by (rule ri_nb_class_step_intro, fact cp, fact label, fact moved)
  qed
qed

end
