theory RI_Fresh_Name_Substitution
  imports RI_Name_Challenge_Residuals
begin

text \<open>Realize the paper's [d:K]P[d/n] using the actual substitution
relation at a prescribed fresh concrete name. The finite swap realizes
that substitution on the declared source domain, even when d = n.\<close>
lemma ri_fresh_receive_subst:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep (G(n := Some K)) H T c P"
    and nf: "n \<notin> dom G" and df: "d \<notin> dom (ri_chart_env G H c)"
  shows "\<exists>Q. ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T
      ((ri_chart_env G H c)(d := Some K)) T (id(n := d)) RI_X P Q \<and>
    ri_config_rep (G(d := Some K)) H T c Q \<and>
    ri_config_class G H T c (RIPNew n K P) = ri_config_class G H T c (RIPNew d K Q)"
proof -
  let ?E = "ri_chart_env G H c"
  let ?p = "(atom n \<rightleftharpoons> atom d)"
  have world_at: "ri_world_wf G H T"
    by (rule ri_public_discharge_world, fact nf, rule ri_config_rep_world, fact cp)
  have chart_at: "ri_chart_ok (G(n := Some K)) H c" by (rule ri_config_rep_chart, fact cp)
  have small_at: "ri_chart_ok G H c"
    by (rule ri_public_discharge_chart(1)[where n=n and K=K], fact nf, fact chart_at)
  have fresh_n: "n \<notin> dom ?E"
    by (rule ri_public_discharge_chart(2)[where K=K], fact nf, fact chart_at)
  have en: "ri_chart_env (G(n := Some K)) H c = ?E(n := Some K)"
    by (rule ri_chart_public_single_env, fact fresh_n)
  have ed: "ri_chart_env (G(d := Some K)) H c = ?E(d := Some K)"
    by (rule ri_chart_public_single_env, fact df)
  have fg: "finite (dom ?E)" by (rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world_at, rule ri_world_finite_parts(2), fact world_at)
  have ft: "finite (dom T)" by (rule ri_world_finite_parts(3), fact world_at)
  have src_at: "ri_proc_wf (?E(n := Some K)) T P" by (fact ri_config_rep_proc[OF cp, unfolded en])
  have pair_at: "ri_subst_pair (?E(n := Some K)) T (?E(d := Some K)) T (id(n := d)) RI_X"
    by (rule ri_subst_pair_name_lift, rule ri_subst_pair_id, fact fg, fact ft, fact fresh_n, fact df)
  have ex_at: "\<exists>Q. ri_proc_subst (?E(n := Some K)) T (?E(d := Some K)) T (id(n := d)) RI_X P Q \<and> ri_proc_wf (?E(d := Some K)) T Q"
    by (rule ri_proc_subst_total_typed, fact src_at, fact pair_at)
  from ex_at obtain Q where graph_at: "ri_proc_subst (?E(n := Some K)) T (?E(d := Some K)) T (id(n := d)) RI_X P Q"
    and wf_at: "ri_proc_wf (?E(d := Some K)) T Q" by (elim exE conjE)
  have pn: "?p \<bullet> n = d" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have only_at: "ri_name_only_perm ?p" by (rule ri_name_only_swap)
  have agree_at: "ri_maps_agree (?E(n := Some K)) T (id(n := d)) RI_X (\<lambda>a. ?p \<bullet> a) (\<lambda>x. RI_X (?p \<bullet> x))"
  unfolding ri_maps_agree_def
  proof (rule conjI)
    show "\<forall>a\<in>dom (?E(n := Some K)). (id(n := d)) a = ?p \<bullet> a"
    proof (rule ballI)
      fix a :: ri_name
      assume aa: "a \<in> dom (?E(n := Some K))"
      show "(id(n := d)) a = ?p \<bullet> a"
      proof (cases "a = n")
        case True
        show ?thesis unfolding True fun_upd_same pn by (rule refl)
      next
        case False
        have old_at: "a \<in> dom ?E" using aa False unfolding ri_scope_dom_update by simp
        have na: "atom n \<noteq> atom a" using old_at fresh_n by auto
        have da: "atom d \<noteq> atom a" using old_at df by auto
        have fixed_at: "?p \<bullet> a = a" by (rule ri_swap_fix_atom, fact na, fact da)
        show ?thesis using False by (simp only: fun_upd_apply if_False id_apply fixed_at)
      qed
    qed
  next
    show "\<forall>x\<in>dom T. RI_X x = RI_X (?p \<bullet> x)"
    proof (rule ballI)
      fix x :: ri_vvar
      assume "x \<in> dom T"
      have px: "?p \<bullet> x = x" by (rule spec, fact only_at[unfolded ri_name_only_perm_def, THEN conjunct1])
      show "RI_X x = RI_X (?p \<bullet> x)" unfolding px by (rule refl)
    qed
  qed
  have q_at: "Q = ?p \<bullet> P" by (rule ri_proc_subst_perm_result, fact graph_at, fact agree_at)
  have closed_rep: "ri_config_rep G H T c (RIPNew n K P)" by (rule ri_name_close_rep_wf, fact nf, fact cp)
  have same_proc: "?p \<bullet> RIPNew n K P = RIPNew n K P"
    by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact closed_rep, fact fresh_n, fact df)
  have moved_at: "?p \<bullet> RIPNew n K P = RIPNew d K Q"
    unfolding ri_proc.perm_simps permute_pure pn q_at by (rule refl)
  have eq_at: "RIPNew n K P = RIPNew d K Q" by (rule trans, fact same_proc[symmetric], fact moved_at)
  have world_d: "ri_world_wf (G(d := Some K)) H T"
    by (rule ri_world_ext_public, fact world_at, rule ri_ctx_update_finite, rule ri_world_finite_parts(1), fact world_at)
  have chart_d: "ri_chart_ok (G(d := Some K)) H c" by (rule ri_chart_public_single, fact small_at, fact df)
  have rep_d: "ri_config_rep (G(d := Some K)) H T c Q" unfolding ri_config_rep_def
    by (rule conjI, fact world_d, rule conjI, fact chart_d, fact wf_at[unfolded ed[symmetric]])
  show ?thesis by (rule exI[where x=Q], rule conjI, fact graph_at, rule conjI, fact rep_d, simp only: eq_at)
qed

end
