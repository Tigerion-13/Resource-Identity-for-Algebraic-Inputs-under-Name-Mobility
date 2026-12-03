theory RI_RC_B_Bound_Terminal
  imports RI_RC_B_Outer_Bound
begin

text \<open>The proof-level lock index is never a semantic handle. The
following algebra transports only a genuinely fresh handle j. The old
restriction stack is unchanged; the new restriction can be moved to its
head by the existing typed restriction-order theorem.\<close>
lemma ri_rc_b_extend_packet_old:
  assumes "j \<notin> set hs"
  shows "ri_pack_outputs (c(j := m)) (t(j := s)) hs = (ri_pack_outputs c t hs :: 'd::fs ri_proc)"
  using assms by (induction hs) auto

lemma ri_rc_b_extend_restrict_old:
  assumes "j \<notin> set hs"
  shows "ri_pack_restrict (H(j := Some K)) (c(j := m)) hs P = ri_pack_restrict H c hs P"
  using assms by (induction hs) auto

lemma ri_rc_b_extend_open_old:
  assumes "j \<notin> set hs"
  shows "ri_pack_open_env J (H(j := Some K)) (c(j := m)) hs = ri_pack_open_env J H c hs"
  using assms by (induction hs arbitrary: J) auto

lemma ri_rc_b_restrict_append:
  "ri_pack_restrict H c (xs @ ys) P = ri_pack_restrict H c xs (ri_pack_restrict H c ys P)"
  by (induction xs) simp_all

lemma ri_rc_b_pack_env_new_trigger:
  assumes jf: "j \<notin> dom H"
  shows "ri_pack_env G (H(j := Some K)) (t(j := s)) = (ri_pack_env G H t)(s := Some RINameKind)"
proof -
  have old: "(t(j := s)) ` dom H = t ` dom H"
    by (rule image_cong, rule refl, use jf in auto)
  have all_at: "(t(j := s)) ` dom (H(j := Some K)) = insert s (t ` dom H)"
    by (simp only: ri_scope_dom_update image_insert fun_upd_same old)
  show ?thesis unfolding ri_pack_env_def all_at by (rule ext, simp add: fun_upd_apply)
qed

lemma ri_rc_b_new_trigger_chart:
  fixes G :: "'d::fs ri_nctx"
  assumes old: "ri_chart_ok G H c" and trig: "ri_chart_ok (ri_chart_env G H c) H t"
    and jf: "j \<notin> dom H" and mf: "m \<notin> dom (ri_chart_env G H c)"
    and mt: "m \<notin> t ` dom H" and sf: "s \<notin> dom (ri_chart_env G H c)" and st: "s \<notin> t ` dom H" and sm: "s \<noteq> m"
  shows "ri_chart_ok (ri_chart_env G (H(j := Some K)) (c(j := m))) (H(j := Some K)) (t(j := s))"
proof -
  let ?E = "ri_chart_env G H c"
  have env: "ri_chart_env G (H(j := Some K)) (c(j := m)) = ?E(m := Some K)" by (rule ri_chart_handle_single_env[OF old jf mf])
  have tj: "\<And>i. i \<in> dom H \<Longrightarrow> (t(j := s)) i = t i" using jf by auto
  have ti: "(t(j := s)) ` dom H = t ` dom H" by (rule image_cong, rule refl, rule tj, assumption)
  have inject: "inj_on (t(j := s)) (insert j (dom H))" using trig jf st unfolding ri_chart_ok_def inj_on_def by auto
  have dis: "insert s (t ` dom H) \<inter> insert m (dom ?E) = {}" using trig mt sf sm unfolding ri_chart_ok_def by blast
  show ?thesis unfolding ri_chart_ok_def env ri_scope_dom_update image_insert fun_upd_same ti
    by (rule conjI, fact inject, fact dis)
qed

text \<open>Raw actual terminal after X/G/L is converted to the existing
Pack with the prescribed fresh handle; no new packing definition.\<close>
lemma ri_rc_b_bound_terminal_pack:
  fixes G :: "'d::fs ri_nctx"
  assumes rep: "ri_config_rep G (H(j := Some K)) T (c(j := m)) R"
    and tok: "ri_pack_trigger_ok G (H(j := Some K)) (c(j := m)) R R (t(j := s))"
    and jf: "j \<notin> dom H" and dist: "distinct hs" and sets: "set hs = dom H"
    and lf: "l \<notin> dom (ri_pack_env G (H(j := Some K)) (t(j := s)))"
    and raw: "ri_sc ((ri_pack_env G (H(j := Some K)) (t(j := s)))(l := Some RINameKind)) T
       (ri_pack_restrict H c hs (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) R))) V"
  shows "ri_sc ((ri_pack_env G (H(j := Some K)) (t(j := s)))(l := Some RINameKind)) T
    (ri_pack_process (H(j := Some K)) (c(j := m)) (t(j := s)) (j # hs) R) V"
proof -
  let ?H = "H(j := Some K)"
  let ?c = "c(j := m)"
  let ?t = "t(j := s)"
  let ?J = "ri_pack_env G ?H ?t"
  let ?Body = "RIPPar (ri_pack_outputs ?c ?t (j # hs)) R"
  have jh: "j \<notin> set hs" unfolding sets by (fact jf)
  have dx: "distinct (j # hs)" using dist jh by simp
  have dy: "distinct (hs @ [j])" using dist jh by simp
  have sx: "set (j # hs) = dom ?H"
    by (simp only: list.set ri_scope_dom_update sets)
  have sy: "set (j # hs) = set (hs @ [j])" by auto
  note lay = ri_pack_open_layout[OF rep tok dx sx]
  have bw: "ri_proc_wf (ri_pack_open_env ?J ?H ?c (j # hs)) T ?Body"
    by (rule ri_colour_par_wf, rule ri_pack_outputs_wf, fact lay(6), fact lay(2), fact lay(8), fact lay(9))
  have order_at: "ri_sc ?J T (ri_pack_restrict ?H ?c (j # hs) ?Body) (ri_pack_restrict ?H ?c (hs @ [j]) ?Body)"
    by (rule ri_pack_restrict_order[OF lay(1) lay(2) dx dy sy lay(3) lay(4) lay(5) bw])
  have right_eq: "ri_pack_restrict ?H ?c (hs @ [j]) ?Body = ri_pack_restrict H c hs (RIPNew m K ?Body)"
    by (simp only: ri_rc_b_restrict_append ri_pack_restrict.simps fun_upd_same option.sel ri_rc_b_extend_restrict_old[OF jh])
  have lifted: "ri_sc (?J(l := Some RINameKind)) T (ri_pack_process ?H ?c ?t (j # hs) R) (ri_pack_restrict H c hs (RIPNew m K ?Body))"
    unfolding ri_pack_process_def right_eq[symmetric]
    by (rule ri_sc_weaken, fact order_at, rule ri_ctx_update_finite, fact lay(1), fact lay(2), rule ri_ctx_fresh_extend, fact lf, simp add: ri_ctx_extends_def)
  show ?thesis by (rule ri_sc.SCTrans[OF lifted raw])
qed

end
