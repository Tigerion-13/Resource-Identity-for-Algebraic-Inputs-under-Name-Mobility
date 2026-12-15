theory RI_NWSS_Clauses
  imports RI_Demand_Challenge
begin

text \<open>FV157 NWSS: five matching clauses and four closure clauses.
No additional barb clause is imposed. NIn uses semantic known references and
all public-fresh concrete names; each such name can be made chart-fresh.
VIn quantifies over fixed-binder presentations and all admissible supplies.
BOut uses a common arbitrary fresh handle, and compares opened derivatives
in the extended handle world. Closure graphs are the existing actual
operations, not a new structural congruence or reduction relation.\<close>

type_synonym 'd ri_nwss_family = "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool"

definition ri_nwss_tau_at :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_nwss_tau_at k R G H T X Y \<longleftrightarrow>
    (\<forall>A. ri_sem_tau k G H T X A \<longrightarrow>
      (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B))"

definition ri_nwss_nin_at :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_nwss_nin_at k R G H T X Y \<longleftrightarrow>
    (\<forall>u K C. ri_nin_res_step k G H T X u K C \<longrightarrow>
      (\<forall>w. ri_ref_kind G H w = Some K \<longrightarrow>
        (\<exists>A B Z. ri_known_receive_res G H T K w C A \<and>
          ri_known_challenge G H T u w K Y B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z)) \<and>
      (\<forall>d. d \<notin> dom G \<longrightarrow>
        (\<exists>A B Z. ri_fresh_receive G H T K C A \<and>
          ri_fresh_challenge G H T u d K Y B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z)))"

definition ri_nwss_vin_at :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_nwss_vin_at k R G H T X Y \<longleftrightarrow>
    (\<forall>d A. ri_sem_demand_class_step k G H T X d A \<longrightarrow>
      (\<forall>v. ri_sem_supply_ok G H T d v \<longrightarrow>
        (\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
          ri_demand_challenge G H T d v Y C \<and> ri_sem_tau_star k G H T C Z \<and> R G H T B Z)))"

definition ri_nwss_out_at :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_nwss_out_at k R G H T X Y \<longleftrightarrow>
    (\<forall>l A. ri_sem_output_label l \<longrightarrow> ri_nb_class_step k G H T X l A \<longrightarrow>
      (\<exists>B. ri_sem_weak_out k G H T Y l B \<and> R G H T A B))"

definition ri_nwss_bout_at :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_nwss_bout_at k R G H T X Y \<longleftrightarrow>
    (\<forall>u K C. ri_bout_res_step k G H T X u K C \<longrightarrow>
      (\<forall>a. a \<notin> dom H \<longrightarrow>
        (\<exists>D A B. ri_weak_bout_res k G H T Y u K D \<and>
          ri_handle_res_open G H T K C a A \<and> ri_handle_res_open G H T K D a B \<and>
          R G (H(a := Some K)) T A B)))"

definition ri_nwss_pdis_at :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_nwss_pdis_at R G H T X Y \<longleftrightarrow>
    (\<forall>J n K b A B. G = J(n := Some K) \<longrightarrow>
      ri_public_discharge J H T n K b X A \<longrightarrow> ri_public_discharge J H T n K b Y B \<longrightarrow>
      R J H T A B)"

definition ri_nwss_vdis_at :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_nwss_vdis_at R G H T X Y \<longleftrightarrow>
    (\<forall>U x D v A B. T = U(x := Some D) \<longrightarrow>
      ri_value_discharge G H U x D v X A \<longrightarrow> ri_value_discharge G H U x D v Y B \<longrightarrow>
      R G H U A B)"

definition ri_nwss_mon_at :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_nwss_mon_at R G H T X Y \<longleftrightarrow>
    (\<forall>J A B. ri_public_extension G H T J X A \<longrightarrow>
      ri_public_extension G H T J Y B \<longrightarrow> R J H T A B)"

definition ri_nwss_world_at :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_nwss_world_at R G H T X Y \<longleftrightarrow>
    (\<forall>J L f g A B. ri_world_action G H T J L f g X A \<longrightarrow>
      ri_world_action G H T J L f g Y B \<longrightarrow> R J L T A B)"

definition ri_nwss_obligations :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_nwss_obligations k R G H T X Y \<longleftrightarrow>
    ri_nwss_tau_at k R G H T X Y \<and>
    ri_nwss_nin_at k R G H T X Y \<and>
    ri_nwss_vin_at k R G H T X Y \<and>
    ri_nwss_out_at k R G H T X Y \<and>
    ri_nwss_bout_at k R G H T X Y \<and>
    ri_nwss_pdis_at R G H T X Y \<and>
    ri_nwss_vdis_at R G H T X Y \<and>
    ri_nwss_mon_at R G H T X Y \<and>
    ri_nwss_world_at R G H T X Y"

lemma ri_nwss_obligationsI:
  assumes field_tau: "ri_nwss_tau_at k R G H T X Y"
    and field_nin: "ri_nwss_nin_at k R G H T X Y"
    and field_vin: "ri_nwss_vin_at k R G H T X Y"
    and field_out: "ri_nwss_out_at k R G H T X Y"
    and field_bout: "ri_nwss_bout_at k R G H T X Y"
    and field_pdis: "ri_nwss_pdis_at R G H T X Y"
    and field_vdis: "ri_nwss_vdis_at R G H T X Y"
    and field_mon: "ri_nwss_mon_at R G H T X Y"
    and field_world: "ri_nwss_world_at R G H T X Y"
  shows "ri_nwss_obligations k R G H T X Y"
  unfolding ri_nwss_obligations_def
  by (rule conjI, fact field_tau, rule conjI, fact field_nin, rule conjI, fact field_vin, rule conjI, fact field_out, rule conjI, fact field_bout, rule conjI, fact field_pdis, rule conjI, fact field_vdis, rule conjI, fact field_mon, fact field_world)

lemma ri_nwss_obligations_parts:
  assumes obs_at: "ri_nwss_obligations k R G H T X Y"
  shows "ri_nwss_tau_at k R G H T X Y"
    and "ri_nwss_nin_at k R G H T X Y"
    and "ri_nwss_vin_at k R G H T X Y"
    and "ri_nwss_out_at k R G H T X Y"
    and "ri_nwss_bout_at k R G H T X Y"
    and "ri_nwss_pdis_at R G H T X Y"
    and "ri_nwss_vdis_at R G H T X Y"
    and "ri_nwss_mon_at R G H T X Y"
    and "ri_nwss_world_at R G H T X Y"
  using obs_at unfolding ri_nwss_obligations_def by blast+

lemma ri_nwss_tau_mono:
  assumes incl_at: "\<And>J L U A B. R J L U A B \<Longrightarrow> S J L U A B"
    and obs_at: "ri_nwss_tau_at k R G H T X Y"
  shows "ri_nwss_tau_at k S G H T X Y"
  using obs_at unfolding ri_nwss_tau_at_def by (blast intro: incl_at)

lemma ri_nwss_nin_mono:
  assumes incl_at: "\<And>J L U A B. R J L U A B \<Longrightarrow> S J L U A B"
    and obs_at: "ri_nwss_nin_at k R G H T X Y"
  shows "ri_nwss_nin_at k S G H T X Y"
  using obs_at unfolding ri_nwss_nin_at_def by (blast intro: incl_at)

lemma ri_nwss_vin_mono:
  assumes incl_at: "\<And>J L U A B. R J L U A B \<Longrightarrow> S J L U A B"
    and obs_at: "ri_nwss_vin_at k R G H T X Y"
  shows "ri_nwss_vin_at k S G H T X Y"
  using obs_at unfolding ri_nwss_vin_at_def by (blast intro: incl_at)

lemma ri_nwss_out_mono:
  assumes incl_at: "\<And>J L U A B. R J L U A B \<Longrightarrow> S J L U A B"
    and obs_at: "ri_nwss_out_at k R G H T X Y"
  shows "ri_nwss_out_at k S G H T X Y"
  using obs_at unfolding ri_nwss_out_at_def by (blast intro: incl_at)

lemma ri_nwss_bout_mono:
  assumes incl_at: "\<And>J L U A B. R J L U A B \<Longrightarrow> S J L U A B"
    and obs_at: "ri_nwss_bout_at k R G H T X Y"
  shows "ri_nwss_bout_at k S G H T X Y"
  using obs_at unfolding ri_nwss_bout_at_def by (blast intro: incl_at)

lemma ri_nwss_pdis_mono:
  assumes incl_at: "\<And>J L U A B. R J L U A B \<Longrightarrow> S J L U A B"
    and obs_at: "ri_nwss_pdis_at R G H T X Y"
  shows "ri_nwss_pdis_at S G H T X Y"
  using obs_at unfolding ri_nwss_pdis_at_def by (blast intro: incl_at)

lemma ri_nwss_vdis_mono:
  assumes incl_at: "\<And>J L U A B. R J L U A B \<Longrightarrow> S J L U A B"
    and obs_at: "ri_nwss_vdis_at R G H T X Y"
  shows "ri_nwss_vdis_at S G H T X Y"
  using obs_at unfolding ri_nwss_vdis_at_def by (blast intro: incl_at)

lemma ri_nwss_mon_mono:
  assumes incl_at: "\<And>J L U A B. R J L U A B \<Longrightarrow> S J L U A B"
    and obs_at: "ri_nwss_mon_at R G H T X Y"
  shows "ri_nwss_mon_at S G H T X Y"
  using obs_at unfolding ri_nwss_mon_at_def by (blast intro: incl_at)

lemma ri_nwss_world_mono:
  assumes incl_at: "\<And>J L U A B. R J L U A B \<Longrightarrow> S J L U A B"
    and obs_at: "ri_nwss_world_at R G H T X Y"
  shows "ri_nwss_world_at S G H T X Y"
  using obs_at unfolding ri_nwss_world_at_def by (blast intro: incl_at)

lemma ri_nwss_obligations_mono:
  assumes incl_at: "\<And>J L U A B. R J L U A B \<Longrightarrow> S J L U A B"
    and obs_at: "ri_nwss_obligations k R G H T X Y"
  shows "ri_nwss_obligations k S G H T X Y"
proof (rule ri_nwss_obligationsI)
  show "ri_nwss_tau_at k S G H T X Y"
    by (rule ri_nwss_tau_mono[where R=R and S=S], erule incl_at, rule ri_nwss_obligations_parts(1), fact obs_at)
next
  show "ri_nwss_nin_at k S G H T X Y"
    by (rule ri_nwss_nin_mono[where R=R and S=S], erule incl_at, rule ri_nwss_obligations_parts(2), fact obs_at)
next
  show "ri_nwss_vin_at k S G H T X Y"
    by (rule ri_nwss_vin_mono[where R=R and S=S], erule incl_at, rule ri_nwss_obligations_parts(3), fact obs_at)
next
  show "ri_nwss_out_at k S G H T X Y"
    by (rule ri_nwss_out_mono[where R=R and S=S], erule incl_at, rule ri_nwss_obligations_parts(4), fact obs_at)
next
  show "ri_nwss_bout_at k S G H T X Y"
    by (rule ri_nwss_bout_mono[where R=R and S=S], erule incl_at, rule ri_nwss_obligations_parts(5), fact obs_at)
next
  show "ri_nwss_pdis_at S G H T X Y"
    by (rule ri_nwss_pdis_mono[where R=R and S=S], erule incl_at, rule ri_nwss_obligations_parts(6), fact obs_at)
next
  show "ri_nwss_vdis_at S G H T X Y"
    by (rule ri_nwss_vdis_mono[where R=R and S=S], erule incl_at, rule ri_nwss_obligations_parts(7), fact obs_at)
next
  show "ri_nwss_mon_at S G H T X Y"
    by (rule ri_nwss_mon_mono[where R=R and S=S], erule incl_at, rule ri_nwss_obligations_parts(8), fact obs_at)
next
  show "ri_nwss_world_at S G H T X Y"
    by (rule ri_nwss_world_mono[where R=R and S=S], erule incl_at, rule ri_nwss_obligations_parts(9), fact obs_at)
qed

end
