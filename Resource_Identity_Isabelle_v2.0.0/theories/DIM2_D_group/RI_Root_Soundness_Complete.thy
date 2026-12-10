theory RI_Root_Soundness_Complete
  imports RI_Replication_Compatibility
    RI_Root_Soundness_Conditional
begin

text \<open>Original Root Soundness without any constructor-compatibility
or Pack hypothesis. Both resource disciplines are quantified by k.\<close>
theorem ri_root_soundness_complete:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_root_nwss k G T P Q"
  shows "ri_ewbc k G T P Q"
  by (rule ri_root_soundness_if_replication[where G=G and T=T and P=P and Q=Q and k=k],
    rule ri_root_nwss_replication, assumption, fact rel)

theorem ri_root_fa_if_pack:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pack9: "ri_nwss k (ri_pack_candidate k :: 'd ri_nwss_family)"
  shows "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
  by (rule ri_root_fa_if_replication_and_pack[where G=G and T=T and P=P and Q=Q and k=k],
    rule ri_root_nwss_replication, assumption, fact pack9)

end
