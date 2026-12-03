theory RI_Demand_World_Lifting
  imports RI_Demand_Residual_World RI_Semantic_NB_Transport
begin

lemma ri_iso_demand_right_inverse:
  assumes iso: "ri_world_iso G H J L f g" and e: "ri_sem_demand_ok J L T e"
  shows "ri_iso_demand f g (ri_iso_demand (inv_into (dom G) f) (inv_into (dom H) g) e) = e"
proof (rule ext)
  fix z :: ri_vvar
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  show "ri_iso_demand f g (ri_iso_demand ?f ?g e) z = e z"
  proof (cases "e z")
    case None
    show ?thesis unfolding ri_iso_demand_def None by simp
  next
    case (Some v)
    have vr: "v \<in> ri_refs J L" by (rule ri_sem_demand_ref, fact e, fact Some)
    have im: "v \<in> ri_iso_ref f g ` ri_refs G H" by (fact vr[unfolded ri_iso_ref_image[OF iso, symmetric]])
    from im obtain u where ur: "u \<in> ri_refs G H" and veq: "v = ri_iso_ref f g u" by (elim imageE)
    have inv: "ri_iso_ref ?f ?g v = u" unfolding veq by (rule ri_iso_ref_inverse, fact iso, fact ur)
    have rev: "ri_iso_ref f g u = v" by (fact veq[symmetric])
    show ?thesis unfolding ri_iso_demand_def Some by (simp add: inv rev)
  qed
qed

lemma ri_demand_res_world_surjective:
  assumes iso: "ri_world_iso G H J L f g" and d: "D \<in> ri_demand_res_carrier J L T"
  shows "\<exists>C. ri_demand_res_world G H T J L f g C D"
proof -
  from d obtain e U where e: "ri_sem_demand_ok J L T e"
    and u: "U \<in> ri_config_carrier J L (ri_sem_demand_target J L T e)"
    and deq: "D = ri_demand_res_class J L T e U"
    unfolding ri_demand_res_carrier_def mem_Collect_eq by (elim exE conjE)
  let ?d = "ri_iso_demand (inv_into (dom G) f) (inv_into (dom H) g) e"
  have inv_iso: "ri_world_iso J L G H (inv_into (dom G) f) (inv_into (dom H) g)"
    by (rule ri_world_iso_inverse, fact iso)
  have dc: "ri_sem_demand_ok G H T ?d" by (rule ri_iso_demand_ok, fact inv_iso, fact e)
  have dt: "ri_sem_demand_target G H T ?d = ri_sem_demand_target J L T e"
    by (rule ri_iso_demand_target, fact inv_iso, fact e)
  have ex: "\<exists>X. ri_world_action G H (ri_sem_demand_target G H T ?d) J L f g X U"
    unfolding dt by (rule ri_world_action_surjective, fact iso, fact u)
  from ex obtain X where a: "ri_world_action G H (ri_sem_demand_target G H T ?d) J L f g X U" by (elim exE)
  have move: "ri_demand_res_world G H T J L f g (ri_demand_res_class G H T ?d X)
      (ri_demand_res_class J L T (ri_iso_demand f g ?d) U)"
    by (rule ri_demand_res_worldI, fact dc, fact a)
  have eq: "ri_iso_demand f g ?d = e" by (rule ri_iso_demand_right_inverse, fact iso, fact e)
  show ?thesis unfolding deq by (rule exI[where x="ri_demand_res_class G H T ?d X"], fact move[unfolded eq])
qed

text \<open>Actual A-Demand transition transport through the dependent quotient.
Fixed-index A-NB transport supplies the original LTS witness; alpha
saturation and uniqueness fix the required residual endpoint.\<close>
lemma ri_demand_res_step_world_forward:
  assumes src: "ri_world_action G H T J L f g X U"
    and st: "ri_demand_res_step k G H T X C"
  shows "\<exists>D. ri_demand_res_step k J L T U D \<and> ri_demand_res_world G H T J L f g C D"
proof -
  from st obtain d Y where st0: "ri_sem_demand_class_step k G H T X d Y"
    and c: "C = ri_demand_res_class G H T d Y" unfolding ri_demand_res_step_def by (elim exE conjE)
  have d: "ri_sem_demand_ok G H T d" by (fact st0[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have nb: "ri_nb_class_step k G H T X (RISNDemand d) Y"
    by (rule ri_nb_class_demand_agrees[THEN iffD2], fact st0)
  have ex: "\<exists>V. ri_nb_class_step k J L T U (ri_nb_move f g (RISNDemand d)) V \<and>
      ri_world_action G H (ri_nb_target G H T (RISNDemand d)) J L f g Y V"
    by (rule ri_nb_class_step_world, fact src, fact nb)
  from ex obtain V where st1: "ri_nb_class_step k J L T U (ri_nb_move f g (RISNDemand d)) V"
    and a0: "ri_world_action G H (ri_nb_target G H T (RISNDemand d)) J L f g Y V" by (elim exE conjE)
  have a: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g Y V"
    by (fact a0[unfolded ri_nb_target.simps])
  have st2: "ri_sem_demand_class_step k J L T U (ri_iso_demand f g d) V"
    by (rule ri_nb_class_demand_agrees[THEN iffD1], fact st1[unfolded ri_nb_move.simps])
  let ?D = "ri_demand_res_class J L T (ri_iso_demand f g d) V"
  have step_res: "ri_demand_res_step k J L T U ?D"
    unfolding ri_demand_res_step_def by (rule exI[where x="ri_iso_demand f g d"], rule exI[where x=V], rule conjI, fact st2, rule refl)
  have move: "ri_demand_res_world G H T J L f g C ?D"
    unfolding c by (rule ri_demand_res_worldI, fact d, fact a)
  show ?thesis by (rule exI[where x="?D"], rule conjI, fact step_res, fact move)
qed

lemma ri_demand_res_step_world_iff:
  assumes src: "ri_world_action G H T J L f g X U"
    and tgt: "ri_demand_res_world G H T J L f g C D"
  shows "ri_demand_res_step k G H T X C \<longleftrightarrow> ri_demand_res_step k J L T U D"
proof (rule iffI)
  assume st: "ri_demand_res_step k G H T X C"
  have ex: "\<exists>E. ri_demand_res_step k J L T U E \<and> ri_demand_res_world G H T J L f g C E"
    by (rule ri_demand_res_step_world_forward, fact src, fact st)
  from ex obtain E where e: "ri_demand_res_step k J L T U E"
    and act: "ri_demand_res_world G H T J L f g C E" by (elim exE conjE)
  have eq: "E = D" by (rule ri_demand_res_world_unique, fact act, fact tgt)
  show "ri_demand_res_step k J L T U D" by (fact e[unfolded eq])
next
  assume st: "ri_demand_res_step k J L T U D"
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  have src_inv: "ri_world_action J L T G H ?f ?g U X" by (rule ri_world_action_inverse, fact src)
  have tgt_inv: "ri_demand_res_world J L T G H ?f ?g D C" by (rule ri_demand_res_world_inverse, fact tgt)
  have ex: "\<exists>E. ri_demand_res_step k G H T X E \<and> ri_demand_res_world J L T G H ?f ?g D E"
    by (rule ri_demand_res_step_world_forward, fact src_inv, fact st)
  from ex obtain E where e: "ri_demand_res_step k G H T X E"
    and act: "ri_demand_res_world J L T G H ?f ?g D E" by (elim exE conjE)
  have eq: "E = C" by (rule ri_demand_res_world_unique, fact act, fact tgt_inv)
  show "ri_demand_res_step k G H T X C" by (fact e[unfolded eq])
qed

end
