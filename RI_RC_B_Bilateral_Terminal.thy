theory RI_RC_B_Bilateral_Terminal
  imports RI_RC_B_Supplied_Trace RI_Handle_Residual_World
begin

text \<open>Two already extracted terminal certificates can use different
  concrete charts. The permutation aligning the right chart to the left
  fixes the entire common public pack environment, including all triggers.
  Thus the same sealed EWBC edge is retained, rather than transported to
  a different pair of observations. Only the explicitly fresh lock is
  removed. This theorem does not assert existence of the certificates.\<close>
lemma ri_rc_b_bilateral_terminal_repack:
  fixes G :: "'d::fs ri_nctx"
  assumes ca: "ri_config_rep G H T c A"
    and cb: "ri_config_rep G H T d B"
    and tl: "ri_pack_trigger_ok G H c A A t"
    and tr: "ri_pack_trigger_ok G H d B B t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and lf: "l \<notin> dom (ri_pack_env G H t)"
    and sl: "ri_sc ((ri_pack_env G H t)(l := Some RINameKind)) T (ri_pack_process H c t hs A) U"
    and sr: "ri_sc ((ri_pack_env G H t)(l := Some RINameKind)) T (ri_pack_process H d t hs B) V"
    and ew: "ri_ewbc k ((ri_pack_env G H t)(l := Some RINameKind)) T U V"
  shows "ri_pack_candidate k G H T (ri_config_class G H T c A) (ri_config_class G H T d B)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?PA = "ri_pack_process H c t hs A"
  let ?PB = "ri_pack_process H d t hs B"
  have aw: "ri_proc_wf ?J T ?PA" by (rule ri_pack_process_wf[OF ca tl dist sets])
  have bw: "ri_proc_wf ?J T ?PB" by (rule ri_pack_process_wf[OF cb tr dist sets])
  have big: "ri_ewbc k (?J(l := Some RINameKind)) T ?PA ?PB"
    by (rule ri_pack_ewbc_sc_replace[OF ew], rule ri_sc.SCSym, fact sl, rule ri_sc.SCSym, fact sr)
  have small: "ri_ewbc k ?J T ?PA ?PB"
    by (rule ri_rc_b_ewbc_drop_lock[OF big aw bw lf])
  have tc: "ri_chart_ok (ri_chart_env G H c) H t"
    by (rule ri_pack_trigger_chart[OF ca ca, THEN iffD1], fact tl)
  have td: "ri_chart_ok (ri_chart_env G H d) H t"
    by (rule ri_pack_trigger_chart[OF cb cb, THEN iffD1], fact tr)
  note cc = ri_config_rep_chart[OF ca]
  note dc = ri_config_rep_chart[OF cb]
  have cj: "ri_chart_ok ?J H c"
    using cc tc unfolding ri_chart_ok_def ri_chart_env_dom ri_pack_env_dom by blast
  have dj: "ri_chart_ok ?J H d"
    using dc td unfolding ri_chart_ok_def ri_chart_env_dom ri_pack_env_dom by blast
  have ext: "ri_ctx_extends G ?J"
    using tc unfolding ri_ctx_extends_def ri_pack_env_def ri_chart_ok_def ri_chart_env_dom
    by (auto split: if_splits)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact ca)
  from ri_chart_refresh_exists[OF fh dj cj, where T=T] obtain p where
    refresh: "ri_chart_refresh ?J H T d c p" by (elim exE)
  note base = refresh[unfolded ri_chart_refresh_def, THEN conjunct1]
  have ca_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> d h = c h"
    using refresh unfolding ri_chart_refresh_def by blast
  have ta_at: "\<And>h. h \<in> dom H \<Longrightarrow> p \<bullet> t h = t h"
  proof -
    fix h assume hm: "h \<in> dom H"
    have at: "t h \<in> dom ?J" unfolding ri_pack_env_dom using hm by blast
    show "p \<bullet> t h = t h" using base at unfolding ri_base_fixes_def by blast
  qed
  have shrunk: "ri_chart_refresh G H T d c p"
    by (rule ri_chart_refresh_public_shrink[OF ext refresh])
  have orb: "ri_config_orbit G H T d B c (p \<bullet> B)"
    by (rule ri_config_refresh_rep[OF cb cc shrunk])
  note cb_aligned = ri_config_orbit_rep(2)[OF orb]
  have cls: "ri_config_class G H T d B = ri_config_class G H T c (p \<bullet> B)"
    by (rule ri_config_class_eq[OF cb cb_aligned, THEN iffD2], fact orb)
  have hs_sub: "set hs \<subseteq> dom H" unfolding sets by (rule subset_refl)
  have moved: "p \<bullet> ?PB = ri_pack_process H c t hs (p \<bullet> B)"
    by (rule ri_pack_process_perm[where H=H and c=d and d=c and t=t and u=t and p=p], fact hs_sub, fact ca_at, fact ta_at)
  have fixed: "p \<bullet> ?PB = ?PB" by (rule ri_base_proc_fixed[OF base bw])
  have pack_eq: "?PB = ri_pack_process H c t hs (p \<bullet> B)"
    by (rule trans[OF fixed[symmetric] moved])
  have aligned_ew: "ri_ewbc k ?J T ?PA (ri_pack_process H c t hs (p \<bullet> B))"
    by (fact small[unfolded pack_eq])
  have tok: "ri_pack_trigger_ok G H c A (p \<bullet> B) t"
    by (rule ri_pack_trigger_chart[OF ca cb_aligned, THEN iffD2], fact tc)
  show ?thesis unfolding cls ri_pack_candidate_def
    by (rule exI[where x=c], rule exI[where x=A], rule exI[where x="p \<bullet> B"],
      rule exI[where x=t], rule exI[where x=hs],
      rule conjI, fact ca, rule conjI, fact cb_aligned, rule conjI, rule refl,
      rule conjI, rule refl, rule conjI, fact tok, rule conjI, fact dist, rule conjI, fact sets, fact aligned_ew)
qed

text \<open>When the extracted terminal representatives already inhabit the
  prescribed extended handle world, the preceding alignment preserves
  both opening classes. The concrete owners may differ. This is the
  terminal algebra of BOut, not a selected-Open totality theorem.\<close>
lemma ri_rc_b_bilateral_open_terminal:
  fixes G :: "'d::fs ri_nctx"
  assumes hf: "h \<notin> dom H"
    and ca: "ri_config_rep G (H(h := Some K)) T c A"
    and cb: "ri_config_rep G (H(h := Some K)) T d B"
    and tl: "ri_pack_trigger_ok G (H(h := Some K)) c A A t"
    and tr: "ri_pack_trigger_ok G (H(h := Some K)) d B B t"
    and dist: "distinct hs" and sets: "set hs = dom (H(h := Some K))"
    and lf: "l \<notin> dom (ri_pack_env G (H(h := Some K)) t)"
    and sl: "ri_sc ((ri_pack_env G (H(h := Some K)) t)(l := Some RINameKind)) T
      (ri_pack_process (H(h := Some K)) c t hs A) U"
    and sr: "ri_sc ((ri_pack_env G (H(h := Some K)) t)(l := Some RINameKind)) T
      (ri_pack_process (H(h := Some K)) d t hs B) V"
    and ew: "ri_ewbc k ((ri_pack_env G (H(h := Some K)) t)(l := Some RINameKind)) T U V"
  shows "\<exists>X Y. ri_handle_res_open G H T K
      (ri_handle_res_class G H T K h (ri_config_class G (H(h := Some K)) T c A)) h X \<and>
    ri_handle_res_open G H T K
      (ri_handle_res_class G H T K h (ri_config_class G (H(h := Some K)) T d B)) h Y \<and>
    ri_pack_candidate k G (H(h := Some K)) T X Y"
proof -
  let ?X = "ri_config_class G (H(h := Some K)) T c A"
  let ?Y = "ri_config_class G (H(h := Some K)) T d B"
  have ox: "ri_handle_res_open G H T K (ri_handle_res_class G H T K h ?X) h ?X"
    by (rule ri_handle_res_open_self, fact hf, rule ri_config_class_member, fact ca)
  have oy: "ri_handle_res_open G H T K (ri_handle_res_class G H T K h ?Y) h ?Y"
    by (rule ri_handle_res_open_self, fact hf, rule ri_config_class_member, fact cb)
  have related: "ri_pack_candidate k G (H(h := Some K)) T ?X ?Y"
    by (rule ri_rc_b_bilateral_terminal_repack[OF ca cb tl tr dist sets lf sl sr ew])
  show ?thesis by (rule exI[where x="?X"], rule exI[where x="?Y"], rule conjI, fact ox, rule conjI, fact oy, fact related)
qed

end
