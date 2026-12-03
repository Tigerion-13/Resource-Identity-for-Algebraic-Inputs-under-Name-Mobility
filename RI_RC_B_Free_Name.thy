theory RI_RC_B_Free_Name
  imports RI_RC_B_Name_Reflection
begin

lemma ri_rc_b_free_name_success:
  fixes G :: "'d::fs ri_nctx"
  assumes initial: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_rc_b_name_observer a x K (ri_name_eq_atom x v) (t h) b None)) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and rows: "\<forall>i\<in>set (h # hs). G (t i) = Some RINameKind \<and> G (c i) \<noteq> None"
    and af: "a \<notin> t ` set (h # hs)" and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and va: "G v = Some K" and gm: "G (c h) = Some RINameKind"
    and run: "ri_rc_b_record_path k G T Start rs V" and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>Q R Y. ri_red_star k G T P Q \<and> ri_lts k G T Q (RIANOut a v) R \<and>
    ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (ri_pack_outputs c t hs) Y) V"
proof -
  have vx: "v \<noteq> x" using va xf by auto
  have guard: "ri_ncond_wf (G(x := Some K)) (ri_name_eq_atom x v)" using va vx by auto
  have lock: "G (t h) = Some RINameKind" using rows by simp
  have trigger: "\<forall>s. None = Some s \<longrightarrow> G s = Some RINameKind \<and> s \<notin> ri_proc_names P" by simp
  have hf: "h \<notin> set hs" using dist by simp
  from ri_rc_b_name_reflect[where j=h, OF initial fresh rows af inj dist xf bf bx lock gm guard trigger hf run absent]
  have raw: "\<exists>Q R m Y. ri_red_star k G T P Q \<and>
    ((G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_name_eq_atom m v) = RITrue \<and>
      ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (ri_pack_outputs c t hs) Y) V) \<or>
     (m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and>
      ri_nverdict (G(m := Some K)) (ri_name_eq_atom m v) = RITrue \<and>
      ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (ri_pack_outputs c t hs) Y)) V))"
    unfolding option.case ri_rc_b_name_eq_receive[OF vx] by blast
  from raw obtain Q R m Y where pre: "ri_red_star k G T P Q" and cases_at: "(G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_name_eq_atom m v) = RITrue \<and>
      ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (ri_pack_outputs c t hs) Y) V) \<or>
     (m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and> ri_nverdict (G(m := Some K)) (ri_name_eq_atom m v) = RITrue \<and>
      ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (ri_pack_outputs c t hs) Y)) V)" by (elim exE conjE)
  from cases_at show ?thesis
  proof (elim disjE)
    assume public_branch: "G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_name_eq_atom m v) = RITrue \<and> ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (ri_pack_outputs c t hs) Y) V"
    from public_branch have truth: "ri_nverdict G (ri_name_eq_atom m v) = RITrue" and out: "ri_lts k G T Q (RIANOut a m) R" and post: "ri_red_star k G T R Y" and sc: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) Y) V" by blast+
    have eq: "m = v" by (rule ri_rc_b_name_guard_exact[THEN iffD1], fact truth)
    show ?thesis by (rule exI[where x=Q], rule exI[where x=R], rule exI[where x=Y], rule conjI, fact pre, rule conjI, fact out[unfolded eq], rule conjI, fact post, fact sc)
  next
    assume private_branch: "m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and> ri_nverdict (G(m := Some K)) (ri_name_eq_atom m v) = RITrue \<and> ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (ri_pack_outputs c t hs) Y)) V"
    from private_branch have mf: "m \<notin> dom G" and truth: "ri_nverdict (G(m := Some K)) (ri_name_eq_atom m v) = RITrue" by blast+
    have eq: "m = v" by (rule ri_rc_b_name_guard_exact[THEN iffD1], fact truth)
    have vd: "v \<in> dom G" by (rule domI, fact va)
    show ?thesis by (rule FalseE, rule notE[OF mf], fact vd[folded eq])
  qed
qed

end
