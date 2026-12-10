theory RI_Guard_Prefix_Image
  imports RI_Control_Head_Reduction
begin

datatype ri_guard_prefix = RIGName ri_ncond | RIGValue ri_vcond

fun ri_guard_wrap :: "ri_guard_prefix \<Rightarrow> 'd::fs ri_proc \<Rightarrow> 'd ri_proc" where
  "ri_guard_wrap (RIGName c) P = RIPNGuard c P"
| "ri_guard_wrap (RIGValue c) P = RIPVGuard c P"

fun ri_guard_ok where
  "ri_guard_ok G T (RIGName c) = ri_ncond_wf G c"
| "ri_guard_ok G T (RIGValue c) = ri_vcond_wf T c"

fun ri_guard_verdict where
  "ri_guard_verdict G T (RIGName c) = ri_nverdict G c"
| "ri_guard_verdict G T (RIGValue c) = ri_vverdict T c"

fun ri_guard_map where
  "ri_guard_map g s (RIGName c) = RIGName (ri_ncond_rename g c)"
| "ri_guard_map g s (RIGValue c) = RIGValue (ri_vcond_subst s c)"

fun ri_guard_move where
  "ri_guard_move p (RIGName c) = RIGName (p \<bullet> c)"
| "ri_guard_move p (RIGValue c) = RIGValue (p \<bullet> c)"

lemma ri_guard_wrap_wf:
  assumes p: "ri_proc_wf G T P" and g: "ri_guard_ok G T a"
  shows "ri_proc_wf G T (ri_guard_wrap a P)"
  using p g ri_proc_wf_finite[OF p]
  by (cases a) (auto intro: ri_proc_wf.WFNGuard ri_proc_wf.WFVGuard)

lemma ri_guard_wrap_inv:
  "ri_proc_wf G T (ri_guard_wrap a P) \<Longrightarrow> ri_proc_wf G T P \<and> ri_guard_ok G T a"
  by (cases a) (auto dest: ri_control_ng_body ri_control_vg_body)

lemma ri_guard_wrap_subst:
  assumes p: "ri_proc_subst G T J U g s P Q" and g: "ri_guard_ok G T a"
  shows "ri_proc_subst G T J U g s (ri_guard_wrap a P) (ri_guard_wrap (ri_guard_map g s a) Q)"
  using p g ri_proc_subst_pair[OF p]
  by (cases a) (auto intro: ri_proc_subst.PSNGuard ri_proc_subst.PSVGuard)

lemma ri_guard_wrap_move:
  "p \<bullet> ri_guard_wrap a P = ri_guard_wrap (ri_guard_move p a) (p \<bullet> P)"
  by (cases a) (simp_all only: ri_guard_wrap.simps ri_guard_move.simps ri_proc.perm_simps)

lemma ri_guard_wrap_visible:
  "ri_lts k G T (ri_guard_wrap a P) l Q \<Longrightarrow> l = RITau"
  by (cases a) (auto dest: ri_isolated_ng_action ri_isolated_vg_action)

lemma ri_guard_wrap_red:
  assumes r: "ri_red k G T (ri_guard_wrap a P) Q"
  shows "ri_guard_verdict G T a \<noteq> RIUnknown \<and>
    ri_sc G T (if ri_guard_verdict G T a = RITrue then P else RIPZero) Q"
  using r by (cases a) (auto dest: ri_control_ng_red ri_control_vg_red)

lemma ri_guard_wrap_fire:
  assumes w: "ri_proc_wf G T (ri_guard_wrap a P)" and v: "ri_guard_verdict G T a \<noteq> RIUnknown"
  shows "ri_red k G T (ri_guard_wrap a P) (if ri_guard_verdict G T a = RITrue then P else RIPZero)"
proof -
  note wf = ri_guard_wrap_inv[OF w]
  show ?thesis
  proof (cases a)
    case (RIGName c)
    show ?thesis using wf v unfolding RIGName ri_guard_wrap.simps ri_guard_verdict.simps ri_guard_ok.simps
      by (cases "ri_nverdict G c") (auto intro: ri_red.Prim ri_prim.NGTrue ri_prim.NGFalse)
  next
    case (RIGValue c)
    show ?thesis using wf v unfolding RIGValue ri_guard_wrap.simps ri_guard_verdict.simps ri_guard_ok.simps
      by (cases "ri_vverdict T c") (auto intro: ri_red.Prim ri_prim.VGTrue ri_prim.VGFalse)
  qed
qed

text \<open>Single guard image. The concrete body relation is the greatest
root NWSS. Finite promotion transports the fired pair to its exact handle
world; no converse of promotion is used.\<close>
definition ri_guard_image :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family" where
  "ri_guard_image k G H T X Y \<longleftrightarrow>
    (\<exists>c a P Q. ri_config_rep G H T c (ri_guard_wrap a P) \<and>
      ri_config_rep G H T c (ri_guard_wrap a Q) \<and>
      ri_root_nwss k (ri_chart_env G H c) T P Q \<and>
      X = ri_config_class G H T c (ri_guard_wrap a P) \<and>
      Y = ri_config_class G H T c (ri_guard_wrap a Q))"

lemma ri_guard_imageI:
  assumes cp: "ri_config_rep G H T c (ri_guard_wrap a P)"
    and cq: "ri_config_rep G H T c (ri_guard_wrap a Q)"
    and rel: "ri_root_nwss k (ri_chart_env G H c) T P Q"
  shows "ri_guard_image k G H T (ri_config_class G H T c (ri_guard_wrap a P)) (ri_config_class G H T c (ri_guard_wrap a Q))"
  unfolding ri_guard_image_def using cp cq rel by blast

lemma ri_guard_image_carriers:
  "ri_guard_image k G H T X Y \<Longrightarrow> X \<in> ri_config_carrier G H T"
  "ri_guard_image k G H T X Y \<Longrightarrow> Y \<in> ri_config_carrier G H T"
  unfolding ri_guard_image_def by (blast intro: ri_config_class_member)+

lemma ri_guard_image_sym:
  "ri_guard_image k G H T X Y \<Longrightarrow> ri_guard_image k G H T Y X"
  unfolding ri_guard_image_def by (blast intro: ri_root_nwss_sym)

lemma ri_guard_image_tau:
  assumes r: "ri_guard_image k G H T X Y"
  shows "ri_nwss_tau_at k (ri_nwss_equiv k) G H T X Y"
proof -
  from r obtain c a P Q where cp: "ri_config_rep G H T c (ri_guard_wrap a P)"
    and cq: "ri_config_rep G H T c (ri_guard_wrap a Q)"
    and rel: "ri_root_nwss k (ri_chart_env G H c) T P Q"
    and xx: "X = ri_config_class G H T c (ri_guard_wrap a P)"
    and yy: "Y = ri_config_class G H T c (ri_guard_wrap a Q)"
    unfolding ri_guard_image_def by blast
  let ?E = "ri_chart_env G H c"
  let ?L = "if ri_guard_verdict ?E T a = RITrue then P else RIPZero"
  let ?R = "if ri_guard_verdict ?E T a = RITrue then Q else RIPZero"
  show ?thesis unfolding ri_nwss_tau_at_def
  proof (intro allI impI)
    fix A assume st: "ri_sem_tau k G H T X A"
    obtain S where raw: "ri_red k ?E T (ri_guard_wrap a P) S" and ae: "A = ri_config_class G H T c S"
      using ri_sem_tau_rep[OF cp, THEN iffD1, OF st[unfolded xx]] by blast
    note inv = ri_guard_wrap_red[OF raw]
    have def: "ri_red k ?E T (ri_guard_wrap a Q) ?R"
      by (rule ri_guard_wrap_fire, rule ri_config_rep_proc, fact cq, fact inv[THEN conjunct1])
    have rr: "ri_root_nwss k ?E T ?L ?R"
    proof (cases "ri_guard_verdict ?E T a = RITrue")
      case True show ?thesis using rel True by simp
    next
      case False
      have zw: "ri_proc_wf ?E T RIPZero" by (rule ri_colour_zero_wf, rule ri_config_rep_proc, fact cp)
      show ?thesis using ri_root_nwss_refl[OF zw, where k=k] False by simp
    qed
    have lc: "ri_config_rep G H T c ?L" by (rule ri_causal_rep_from_wf, fact cp, rule ri_root_nwss_typed(1), fact rr)
    have rc: "ri_config_rep G H T c ?R" by (rule ri_cpar_red_rep, fact cq, fact def)
    have eq: "ri_config_class G H T c ?L = A" unfolding ae
      by (rule ri_cpar_sc_class, fact lc, fact inv[THEN conjunct2])
    have step: "ri_sem_tau k G H T Y (ri_config_class G H T c ?R)" unfolding yy
      by (rule ri_sem_tau_rep[OF cq, THEN iffD2], rule exI[where x="?R"], simp add: def)
    have end_rel: "ri_nwss_equiv k G H T A (ri_config_class G H T c ?R)" unfolding eq[symmetric]
      by (rule ri_root_nwss_promote_chart, fact lc, fact rc, fact rr)
    show "\<exists>B. ri_sem_tau_star k G H T Y B \<and> ri_nwss_equiv k G H T A B"
      using ri_sem_tau_star_one[OF step] end_rel by blast
  qed
qed

lemma ri_guard_no_nin:
  assumes cp: "ri_config_rep G H T c (ri_guard_wrap a P)"
  shows "\<not> ri_nin_res_step k G H T (ri_config_class G H T c (ri_guard_wrap a P)) u K C"
proof
  assume st: "ri_nin_res_step k G H T (ri_config_class G H T c (ri_guard_wrap a P)) u K C"
  have um: "u \<in> ri_refs G H" by (fact st[unfolded ri_nin_res_step_def, THEN conjunct1])
  obtain m Q where edge: "ri_lts k (ri_chart_env G H c) T (ri_guard_wrap a P) (RIANIn (ri_realize_ref c u) m K) Q"
    using ri_nin_res_step_rep[OF cp um, THEN iffD1, OF st] by blast
  from ri_guard_wrap_visible[OF edge] show False by simp
qed

lemma ri_guard_no_vin:
  assumes cp: "ri_config_rep G H T c (ri_guard_wrap a P)"
  shows "\<not> ri_sem_demand_class_step k G H T (ri_config_class G H T c (ri_guard_wrap a P)) d A"
proof
  assume st: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (ri_guard_wrap a P)) d A"
  have ok: "ri_sem_demand_ok G H T d" by (fact st[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  obtain Q where edge: "ri_lts k (ri_chart_env G H c) T (ri_guard_wrap a P) (RIADemand (ri_realize_demand c d)) Q"
    using ri_sem_demand_class_step_rep[OF cp ok, THEN iffD1, OF st] by blast
  from ri_guard_wrap_visible[OF edge] show False by simp
qed

lemma ri_guard_no_out:
  assumes cp: "ri_config_rep G H T c (ri_guard_wrap a P)" and out: "ri_sem_output_label l"
  shows "\<not> ri_nb_class_step k G H T (ri_config_class G H T c (ri_guard_wrap a P)) l A"
proof
  assume st: "ri_nb_class_step k G H T (ri_config_class G H T c (ri_guard_wrap a P)) l A"
  have ok: "ri_nb_ok G H T l" by (fact st[unfolded ri_nb_class_step_def, THEN conjunct1])
  obtain Q where edge: "ri_lts k (ri_chart_env G H c) T (ri_guard_wrap a P) (ri_nb_realize c l) Q"
    using ri_nb_class_step_rep[OF cp ok, THEN iffD1, OF st] by blast
  from ri_guard_wrap_visible[OF edge] out show False by (cases l) simp_all
qed

lemma ri_guard_no_bout:
  assumes cp: "ri_config_rep G H T c (ri_guard_wrap a P)"
  shows "\<not> ri_bout_res_step k G H T (ri_config_class G H T c (ri_guard_wrap a P)) u K C"
proof
  assume st: "ri_bout_res_step k G H T (ri_config_class G H T c (ri_guard_wrap a P)) u K C"
  obtain h A where edge: "ri_bout_class_step k G H T (ri_config_class G H T c (ri_guard_wrap a P)) u K h A"
    using st unfolding ri_bout_res_step_def by blast
  have um: "u \<in> ri_refs G H" by (fact edge[unfolded ri_bout_class_step_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (fact edge[unfolded ri_bout_class_step_def, THEN conjunct2, THEN conjunct1])
  obtain m Q where raw: "ri_lts k (ri_chart_env G H c) T (ri_guard_wrap a P) (RIABOut (ri_realize_ref c u) m K) Q"
    using ri_bout_res_step_rep[OF cp um hf, THEN iffD1, OF st] by blast
  from ri_guard_wrap_visible[OF raw] show False by simp
qed

lemma ri_guard_image_other_actions:
  assumes r: "ri_guard_image k G H T X Y"
  shows "ri_nwss_nin_at k R G H T X Y" "ri_nwss_vin_at k R G H T X Y"
    "ri_nwss_out_at k R G H T X Y" "ri_nwss_bout_at k R G H T X Y"
proof -
  from r obtain c a P where cp: "ri_config_rep G H T c (ri_guard_wrap a P)" and xx: "X = ri_config_class G H T c (ri_guard_wrap a P)"
    unfolding ri_guard_image_def by blast
  show "ri_nwss_nin_at k R G H T X Y" unfolding ri_nwss_nin_at_def xx using ri_guard_no_nin[OF cp] by blast
  show "ri_nwss_vin_at k R G H T X Y" unfolding ri_nwss_vin_at_def xx using ri_guard_no_vin[OF cp] by blast
  show "ri_nwss_out_at k R G H T X Y" unfolding ri_nwss_out_at_def xx using ri_guard_no_out[OF cp] by blast
  show "ri_nwss_bout_at k R G H T X Y" unfolding ri_nwss_bout_at_def xx using ri_guard_no_bout[OF cp] by blast
qed

end
