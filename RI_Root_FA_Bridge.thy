theory RI_Root_FA_Bridge
  imports RI_Pack_Typing
begin

text \<open>The exact two proof obligations still missing from Root-FA.
The actual original full-context family and the explicit Pack candidate
are used; neither premise is asserted as a theorem here.\<close>
theorem ri_root_fa_if_context_and_pack:
  fixes G :: "'d::fs ri_nctx"
  assumes ctx_at: "\<And>J V L U C A B. ri_root_nwss k (L :: 'd ri_nctx) U A B \<Longrightarrow> ri_ctx_wf J V C L U \<Longrightarrow>
    ri_root_nwss k J V (ri_ctx_plug C A) (ri_ctx_plug C B)"
    and pack9: "ri_nwss k (ri_pack_candidate k :: 'd ri_nwss_family)"
  shows "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
proof (rule iffI)
  assume ew: "ri_ewbc k G T P Q"
  show "ri_root_nwss k G T P Q" by (rule ri_root_completeness_if_pack, fact pack9, fact ew)
next
  assume rel: "ri_root_nwss k G T P Q"
  have fam: "ri_weak_family k True (ri_root_nwss k :: 'd ri_relation_family)"
    by (rule ri_root_family_if_context[where k=k], fact ctx_at)
  show "ri_ewbc k G T P Q" by (rule ri_weak_equivI, fact fam, fact rel)
qed

end
