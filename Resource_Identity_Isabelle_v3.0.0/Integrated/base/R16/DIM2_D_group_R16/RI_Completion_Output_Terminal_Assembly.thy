theory RI_Completion_Output_Terminal_Assembly
  imports RI_Completion_Bilateral_Terminal
begin

text \<open>Terminal certificates must refer to the original source challenge
and the selected defender action. Unlike the self-opening corollary
in RI_RC_B_Bilateral_Terminal, this assembly takes the original residual
class C as an input and builds the required weak defender residual.
It does not assert existence of the operational certificates.\<close>

lemma ri_rc_b_bound_terminal_assembly:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes hf: "h \<notin> dom H"
    and source_open: "ri_handle_res_open G H T K C h (ri_config_class G (H(h := Some K)) T c A)"
    and prefix: "ri_sem_tau_star k G H T Y Y0"
    and selected: "ri_bout_class_step k G H T Y0 u K h Y1"
    and suffix: "ri_sem_tau_star k G (H(h := Some K)) T Y1 (ri_config_class G (H(h := Some K)) T d B)"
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
  shows "\<exists>D X' Y'. ri_weak_bout_res k G H T Y u K D \<and>
    ri_handle_res_open G H T K C h X' \<and>
    ri_handle_res_open G H T K D h Y' \<and>
    ri_pack_candidate k G (H(h := Some K)) T X' Y'"
proof -
  let ?X = "ri_config_class G (H(h := Some K)) T c A"
  let ?Y = "ri_config_class G (H(h := Some K)) T d B"
  let ?D = "ri_handle_res_class G H T K h ?Y"
  have weak_at: "ri_weak_bout_at k G H T Y u K h ?Y"
    unfolding ri_weak_bout_at_def
    by (rule exI[where x=Y0], rule exI[where x=Y1], rule conjI, fact prefix, rule conjI, fact selected, fact suffix)
  have weak_res: "ri_weak_bout_res k G H T Y u K ?D"
    unfolding ri_weak_bout_res_def
    by (rule exI[where x=h], rule exI[where x="?Y"], rule conjI, fact weak_at, rule refl)
  have opened: "ri_handle_res_open G H T K ?D h ?Y"
    by (rule ri_handle_res_open_self, fact hf, rule ri_config_class_member, fact cb)
  have related: "ri_pack_candidate k G (H(h := Some K)) T ?X ?Y"
    by (rule ri_rc_b_bilateral_terminal_repack[OF ca cb tl tr dist sets lf sl sr ew])
  show ?thesis
    by (rule exI[where x="?D"], rule exI[where x="?X"], rule exI[where x="?Y"],
        rule conjI, fact weak_res, rule conjI, fact source_open, rule conjI, fact opened, fact related)
qed

end
