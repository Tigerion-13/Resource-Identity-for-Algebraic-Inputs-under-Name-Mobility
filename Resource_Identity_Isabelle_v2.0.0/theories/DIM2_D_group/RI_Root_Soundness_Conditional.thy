theory RI_Root_Soundness_Conditional
  imports RI_Replication_Tau
begin

text \<open>The only remaining constructor premise is replication. This
is deliberately NOT asserted as unconditional Root Soundness.\<close>
theorem ri_root_soundness_if_replication:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "\<And>J V A B. ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow> ri_root_nwss k J V (RIPRep A) (RIPRep B)"
    and rel: "ri_root_nwss k G T P Q"
  shows "ri_ewbc k G T P Q"
  by (rule ri_root_soundness_if_three_constructors[where G=G and T=T and P=P and Q=Q and k=k],
    fact rep_at, rule ri_root_nwss_nguard, assumption, assumption,
    rule ri_root_nwss_vguard, assumption, assumption, fact rel)

theorem ri_root_fa_if_replication_and_pack:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "\<And>J V A B. ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow> ri_root_nwss k J V (RIPRep A) (RIPRep B)"
    and pack9: "ri_nwss k (ri_pack_candidate k :: 'd ri_nwss_family)"
  shows "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
  by (rule ri_root_fa_if_three_constructors_and_pack[where G=G and T=T and P=P and Q=Q and k=k],
    fact rep_at, rule ri_root_nwss_nguard, assumption, assumption,
    rule ri_root_nwss_vguard, assumption, assumption, fact pack9)

end
