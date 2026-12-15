theory RI_Root_Full_Abstraction
  imports RI_Root_Soundness_Complete
    RI_Pack_Tau
    RI_Pack_Order
    RI_Discharge_Complete
    RI_Completion_Input_Fields
    RI_Completion_Bound_Field
begin

text \<open>All nine obligations concern the original Pack candidate, with
  one family over all worlds. No additional operational or administrative
  contract is assumed. The discipline k remains arbitrary.\<close>

theorem ri_pack_candidate_obligations:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_obligations k (ri_pack_candidate k) G H T X Y"
proof (rule ri_nwss_obligationsI)
  show "ri_nwss_tau_at k (ri_pack_candidate k) G H T X Y"
    by (rule ri_pack_candidate_tau, fact rel)
  show "ri_nwss_nin_at k (ri_pack_candidate k) G H T X Y"
    by (rule ri_pack_candidate_nin, fact rel)
  show "ri_nwss_vin_at k (ri_pack_candidate k) G H T X Y"
    by (rule ri_pack_candidate_vin, fact rel)
  show "ri_nwss_out_at k (ri_pack_candidate k) G H T X Y"
    by (rule ri_pack_candidate_out, fact rel)
  show "ri_nwss_bout_at k (ri_pack_candidate k) G H T X Y"
    by (rule ri_pack_candidate_bout, fact rel)
  show "ri_nwss_pdis_at (ri_pack_candidate k) G H T X Y"
    by (rule ri_pack_candidate_pdis, fact rel)
  show "ri_nwss_vdis_at (ri_pack_candidate k) G H T X Y"
    by (rule ri_pack_candidate_vdis, fact rel)
  show "ri_nwss_mon_at (ri_pack_candidate k) G H T X Y"
    by (rule ri_pack_candidate_mon, fact rel)
  show "ri_nwss_world_at (ri_pack_candidate k) G H T X Y"
    by (rule ri_pack_candidate_world, fact rel)
qed

theorem ri_pack_candidate_nwss:
  fixes k :: ri_discipline
  shows "ri_nwss k (ri_pack_candidate k :: 'd::{fs,ab_group_add} ri_nwss_family)"
proof (rule ri_nwssI)
  fix G :: "'d ri_nctx" and H :: "'d ri_hctx" and T :: "'d ri_vctx"
    and X Y :: "'d ri_conf_class"
  assume rel: "ri_pack_candidate k G H T X Y"
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    by (rule conjI, rule ri_pack_candidate_carriers(1), fact rel,
        rule ri_pack_candidate_carriers(2), fact rel)
next
  fix G :: "'d ri_nctx" and H :: "'d ri_hctx" and T :: "'d ri_vctx"
    and X Y :: "'d ri_conf_class"
  assume rel: "ri_pack_candidate k G H T X Y"
  show "ri_pack_candidate k G H T Y X"
    by (rule ri_pack_candidate_sym, fact rel)
next
  fix G :: "'d ri_nctx" and H :: "'d ri_hctx" and T :: "'d ri_vctx"
    and X Y :: "'d ri_conf_class"
  assume rel: "ri_pack_candidate k G H T X Y"
  show "ri_nwss_obligations k (ri_pack_candidate k) G H T X Y"
    by (rule ri_pack_candidate_obligations, fact rel)
qed

text \<open>Root Completeness: the actual EWBC-based Pack family is an
  NWSS family, so greatestness applies to its empty-handle root members.\<close>
theorem ri_root_completeness_complete:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ew: "ri_ewbc k G T P Q"
  shows "ri_root_nwss k G T P Q"
proof -
  have pack9: "ri_nwss k (ri_pack_candidate k :: 'd ri_nwss_family)"
    by (rule ri_pack_candidate_nwss)
  show ?thesis by (rule ri_root_completeness_if_pack, fact pack9, fact ew)
qed

text \<open>FV157 Theorem 3 (Root weak labelled full abstraction), at the
  empty-handle root. Both sides imply well-typedness, so no separate
  well-typedness premise is necessary in this formulation.\<close>
theorem ri_root_full_abstraction:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  shows "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
proof (rule iffI)
  assume ew: "ri_ewbc k G T P Q"
  show "ri_root_nwss k G T P Q"
    by (rule ri_root_completeness_complete, fact ew)
next
  assume rel: "ri_root_nwss k G T P Q"
  show "ri_ewbc k G T P Q"
    by (rule ri_root_soundness_complete, fact rel)
qed

section \<open>Oracle Dependency Checks\<close>

thm_oracles ri_pack_candidate_nwss
thm_oracles ri_root_soundness_complete
thm_oracles ri_root_completeness_complete
thm_oracles ri_root_full_abstraction

end
