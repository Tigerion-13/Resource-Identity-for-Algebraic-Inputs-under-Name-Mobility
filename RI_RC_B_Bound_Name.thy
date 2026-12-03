theory RI_RC_B_Bound_Name
  imports RI_RC_B_Name_Field RI_RC_B_Output_Terminal_Assembly RI_Seal_BOut_Opening_Refresh
begin

lemma ri_rc_b_bound_name_success:
  fixes G :: "'d::fs ri_nctx"
  assumes initial: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s))) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and rows: "\<forall>i\<in>set (h # hs). G (t i) = Some RINameKind \<and> G (c i) \<noteq> None"
    and af: "a \<notin> t ` set (h # hs)" and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and enum: "set names = {m. G m = Some K}"
    and trig: "G s = Some RINameKind" and sf: "s \<notin> ri_proc_names P" and jf: "j \<notin> set hs" and gm: "G (c h) = Some RINameKind"
    and run: "ri_rc_b_record_path k G T Start rs V" and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>Q R m Y. m \<notin> dom G \<and> ri_red_star k G T P Q \<and> ri_lts k G T Q (RIABOut a m K) R \<and>
    ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y)) V"
proof -
  have xnot: "x \<notin> set names" using xf enum by auto
  have rows_guard: "\<forall>m\<in>set names. (G(x := Some K)) m = Some K" using enum xnot by auto
  have guard: "ri_ncond_wf (G(x := Some K)) (ri_rc_b_fresh_test x names)" by (rule ri_rc_b_fresh_test_wf, rule fun_upd_same, fact rows_guard)
  have lock: "G (t h) = Some RINameKind" using rows by simp
  have trigger: "\<forall>n. Some s = Some n \<longrightarrow> G n = Some RINameKind \<and> n \<notin> ri_proc_names P" using trig sf by simp
  from ri_rc_b_name_reflect[where j=j, OF initial fresh rows af inj dist xf bf bx lock gm guard trigger jf run absent]
  have raw: "\<exists>Q R m Y. ri_red_star k G T P Q \<and>
    ((G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_rc_b_fresh_test m names) = RITrue \<and>
      ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V) \<or>
     (m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and>
      ri_nverdict (G(m := Some K)) (ri_rc_b_fresh_test m names) = RITrue \<and>
      ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y)) V))"
    unfolding option.case ri_rc_b_fresh_test_receive[OF xnot] by blast
  from raw obtain Q R m Y where pre: "ri_red_star k G T P Q" and cases_at: "(G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_rc_b_fresh_test m names) = RITrue \<and>
      ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V) \<or>
     (m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and>
      ri_nverdict (G(m := Some K)) (ri_rc_b_fresh_test m names) = RITrue \<and>
      ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y)) V)" by (elim exE conjE)
  from cases_at show ?thesis
  proof (elim disjE)
    assume public_branch: "G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_rc_b_fresh_test m names) = RITrue \<and>
      ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V"
    from public_branch have dm: "G m = Some K" and truth: "ri_nverdict G (ri_rc_b_fresh_test m names) = RITrue" by blast+
    have mem: "m \<in> set names" using enum dm by simp
    have nm: "m \<notin> set names" by (rule ri_rc_b_fresh_test_verdict[THEN iffD1], fact truth)
    show ?thesis by (rule FalseE, rule notE[OF nm mem])
  next
    assume private_branch: "m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and>
      ri_nverdict (G(m := Some K)) (ri_rc_b_fresh_test m names) = RITrue \<and>
      ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y)) V"
    show ?thesis using private_branch pre by blast
  qed
qed

end
