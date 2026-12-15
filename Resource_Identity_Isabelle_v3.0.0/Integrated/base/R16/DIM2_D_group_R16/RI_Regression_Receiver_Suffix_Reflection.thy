theory RI_Regression_Receiver_Suffix_Reflection
  imports RI_Test_Suffix_Reflection
    RI_Regression_Actual_Test_Aggregate
begin

text \<open>Even an arbitrarily active continuation cannot be reached from
  a failed guard. A same-subject observation is not fabricated by SC.
  This example is intentionally independent of the pending input-body
  extraction lemma.\<close>
lemma ri_false_guard_hides_continuation:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and P :: "'d ri_proc"
  assumes pub: "s \<in> dom G"
  shows "\<not> ri_weak_barb k G T (RIPVGuard (ri_veq_atom (RI_C 0) (RI_C 1)) P) s"
proof -
  let ?K = "RIPVGuard (ri_veq_atom (RI_C 0) (RI_C 1)) P"
  have neq: "ri_closed_eval (RI_C 0) \<noteq> of_int (1::int)"
    unfolding ri_closed_eval_def by simp
  have d0: "\<not> ri_live_guard (RIPVGuard (ri_veq_atom (RI_C 0) (RI_C (of_int (1::int)))) P)"
    by (rule ri_false_equality_no_live[OF neq])
  have dead: "\<not> ri_live_guard ?K" using d0 by simp
  have sf: "ri_test_surface (dom G) ?K {#RITHVG#}" by (rule ri_test_surface.FVG)
  have inert: "ri_inert_test (dom G) s ?K" unfolding ri_inert_test_def
    by (rule conjI, rule exI[where x="{#RITHVG#}"], rule conjI, rule sf, rule ri_inert_heads_guard, rule dead)
  show ?thesis by (rule ri_inert_test_no_success, rule subset_refl, rule pub, rule inert)
qed

lemma ri_true_guard_is_not_inert:
  fixes P :: "'d::fs ri_proc"
  shows "\<not> ri_inert_test A s (RIPVGuard (ri_veq_atom (RI_C 0) (RI_C 0)) P)"
proof (rule notI)
  assume h: "ri_inert_test A s (RIPVGuard (ri_veq_atom (RI_C 0) (RI_C 0)) P)"
  have dead: "\<not> ri_live_guard (RIPVGuard (ri_veq_atom (RI_C 0) (RI_C 0)) P)"
    by (fact h[unfolded ri_inert_test_def, THEN conjunct2])
  have tr: "ri_vtruth (\<lambda>_. 0) (ri_veq_atom (RI_C 0) (RI_C 0))"
    by (simp add: ri_vtruth_def)
  have live: "ri_live_guard (RIPVGuard (ri_veq_atom (RI_C 0) (RI_C 0)) P)"
    by (rule ri_live_guard.Here[OF tr])
  show False by (rule notE[OF dead live])
qed

end
