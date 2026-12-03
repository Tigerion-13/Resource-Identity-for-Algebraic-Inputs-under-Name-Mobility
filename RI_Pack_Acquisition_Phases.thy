theory RI_Pack_Acquisition_Phases
  imports RI_Pack_Acquisition_Selection
begin

lemma ri_pack_pending_slot_left:
  assumes red: "ri_red_cert k G T (RIPPar F (RIPNIn a b K Body)) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and slot: "(tag,i) \<in> set (ri_primitive_slots p)" and ne: "tag \<noteq> RITagNIn"
  shows "\<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
proof -
  have pos: "ri_record_prefix_origin r tag i \<in> ri_prefix_positions tag (RIPPar F (RIPNIn a b K Body))"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact slot)
  have empty: "ri_prefix_positions tag (RIPNIn a b K Body) = {}"
    using ne by (simp add: ri_prefix_positions_nin)
  from ri_cpar_slot_side[OF red leaf slot] show ?thesis
  proof (elim disjE)
    assume ex: "\<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
    show ?thesis by (fact ex)
  next
    assume ex: "\<exists>j. ri_record_prefix_origin r tag i = RIBRight # j"
    from ex obtain j where at: "ri_record_prefix_origin r tag i = RIBRight # j" by (elim exE)
    have False
      using pos unfolding at ri_prefix_positions_par empty ri_path_prefix_def
      by auto
    then show ?thesis by (rule FalseE)
  qed
qed

lemma ri_pack_pending_record_cases:
  assumes red: "ri_red_cert k G T (RIPPar F (RIPNIn a b K Body)) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
  shows "(\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j) \<or>
    (\<exists>u m n D A B i j. p = RIBPNCom u m n D A B \<and>
      ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j)"
proof (cases "\<exists>u m n D A B. p = RIBPNCom u m n D A B")
  case False
  have every: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
  proof (intro ballI)
    fix z assume mem: "z \<in> set (ri_primitive_slots p)"
    obtain tag i where z: "z = (tag,i)" by (cases z) auto
    have slot: "(tag,i) \<in> set (ri_primitive_slots p)" by (fact mem[unfolded z])
    have ne: "tag \<noteq> RITagNIn" using False slot by (cases p) auto
    have ex: "\<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
      by (rule ri_pack_pending_slot_left, fact red, fact leaf, fact slot, fact ne)
    show "(case z of (tag,i) \<Rightarrow> \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j)" using ex unfolding z by simp
  qed
  show ?thesis by (rule disjI1, fact every)
next
  case True
  from True obtain u m n D A B where pe: "p = RIBPNCom u m n D A B" by (elim exE)
  have os: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots p)" unfolding pe by simp
  have ins: "(RITagNIn,[RIBRight]) \<in> set (ri_primitive_slots p)" unfolding pe by simp
  have ne: "RITagNOut \<noteq> RITagNIn" by simp
  from ri_pack_pending_slot_left[OF red leaf os ne] obtain i where send: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    by (elim exE)
  from ri_cpar_slot_side[OF red leaf ins] show ?thesis
  proof (elim disjE exE)
    fix j assume rc: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
    have every: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
      unfolding pe using send rc by simp
    show ?thesis by (rule disjI1, fact every)
  next
    fix j assume rc: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    show ?thesis by (rule disjI2, rule exI[where x=u], rule exI[where x=m], rule exI[where x=n],
      rule exI[where x=D], rule exI[where x=A], rule exI[where x=B], rule exI[where x=i], rule exI[where x=j],
      rule conjI, fact pe, rule conjI, fact send, fact rc)
  qed
qed

lemma ri_pack_pending_internal:
  assumes red: "ri_red_cert k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and left: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
  shows "\<exists>A. ri_red k G T P A \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) Z) V"
proof -
  from ri_cpar_swap_record[OF red leaf] obtain r0 where r0: "ri_red_cert k G T (RIPPar Z (RIPPar (ri_pack_outputs c t hs) P)) V r0"
    and le: "ri_red_leaf r0 = ri_red_leaf r"
    and origins: "\<forall>t i j. (t,i) \<in> set (ri_primitive_slots p) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin r0 t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin r0 t i = RIBLeft # j)" by (elim exE conjE)
  have l0: "ri_red_leaf r0 = (J,U,L,W,p)" by (rule trans, fact le, fact leaf)
  have right: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r0 tag i = RIBRight # j"
  proof (intro ballI)
    fix z assume mem: "z \<in> set (ri_primitive_slots p)"
    obtain tag i where eq: "z = (tag,i)" by (cases z) auto
    have slot: "(tag,i) \<in> set (ri_primitive_slots p)" by (fact mem[unfolded eq])
    from left slot obtain j where old: "ri_record_prefix_origin r tag i = RIBLeft # j" by auto
    have new: "ri_record_prefix_origin r0 tag i = RIBRight # j" using origins slot old by blast
    show "(case z of (tag,i) \<Rightarrow> \<exists>j. ri_record_prefix_origin r0 tag i = RIBRight # j)" unfolding eq using new by auto
  qed
  from ri_cpar_actual_internal_right[OF r0 l0 right] obtain C B where ctx: "ri_act_wf G T C J U"
    and body: "ri_red k G T (RIPPar (ri_pack_outputs c t hs) P) B"
    and post: "ri_sc G T (RIPPar Z B) V" by (elim exE conjE)
  from ri_pack_outputs_red_reflect[OF body fresh] obtain A where step_at: "ri_red k G T P A"
    and terminal: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) A) B" by (elim exE conjE)
  have zw: "ri_proc_wf G T Z" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_source, fact post)
  have first: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) Z) (RIPPar Z (RIPPar (ri_pack_outputs c t hs) A))"
    by (rule ri_sc_par_comm_wf, rule ri_sc_source, fact terminal, fact zw)
  have middle: "ri_sc G T (RIPPar Z (RIPPar (ri_pack_outputs c t hs) A)) (RIPPar Z B)"
    by (rule ri_sc_par_right, fact zw, fact terminal)
  have last: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) Z) V"
    by (rule ri_sc.SCTrans, fact first, rule ri_sc.SCTrans, fact middle, fact post)
  show ?thesis by (rule exI[where x=A], rule conjI, fact step_at, fact last)
qed

text \<open>Exhaustive one-step reflection while a single handle reader is
  pending. The acquisition alternative retains the actual input LTS
  residual and its receive graph, not a guessed observer derivative.\<close>
theorem ri_pack_pending_step:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) (RIPNIn (t h) b K Body)) V"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}" and inj: "inj_on t (set hs)" and hm: "h \<in> set hs" and dist: "distinct hs"
  shows "(\<exists>A. ri_red k G T P A \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) V) \<or>
    (\<exists>n X Y. ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V)"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Z = "RIPNIn (t h) b K Body"
  have tf: "t h \<notin> ri_proc_names P" using fresh hm by blast
  from ri_red_cert_iff[THEN iffD1, OF red] obtain r where cert: "ri_red_cert k G T (RIPPar (RIPPar ?F P) ?Z) V r" by (elim exE)
  from ri_red_cert_normalize[OF cert] obtain J U L W p d q where leaf: "ri_red_leaf r = (J,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by blast
  from ri_pack_pending_record_cases[OF cert leaf] show ?thesis
  proof (elim disjE)
    assume left: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
    show ?thesis by (rule disjI1, rule ri_pack_pending_internal, fact cert, fact leaf, fact left, fact fresh)
  next
    assume cross: "\<exists>u m n D A B i j. p = RIBPNCom u m n D A B \<and>
      ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    from cross obtain u m n D A B i j where pe: "p = RIBPNCom u m n D A B"
      and send: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
      and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j" by (elim exE conjE)
    have lf: "ri_red_leaf r = (J,U,L,W,RIBPNCom u m n D A B)" by (fact leaf[unfolded pe])
    from ri_pack_pending_cross_actual[OF cert lf send recv tf inj hm dist] obtain X Y where
      st: "ri_lts k G T ?Z (RIANIn (t h) n K) X"
      and graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y"
      and sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V" by blast
    show ?thesis by (rule disjI2, rule exI[where x=n], rule exI[where x=X], rule exI[where x=Y],
        rule conjI, fact st, rule conjI, fact graph, fact sc)
  qed
qed

text \<open>First acquisition along an arbitrary finite opened path. Before
  that edge all steps are reflected to the original body. A suffix is
  deliberately retained, since it can contain genuine body steps.\<close>
theorem ri_pack_pending_star_cases:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) (RIPNIn (t h) b K Body))"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}" and inj: "inj_on t (set hs)" and hm: "h \<in> set hs" and dist: "distinct hs"
    and path: "ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) (RIPNIn (t h) b K Body)) V"
  shows "(\<exists>A. ri_red_star k G T P A \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) V) \<or>
    (\<exists>A n X Y B. ri_red_star k G T P A \<and>
      ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) B \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) A) Y) B \<and>
      ri_red_star k G T B V)"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule disjI1, rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, rule ri_sc.SCRef, fact wf)
next
  case (step W V)
  from step.IH show ?case
  proof (elim disjE)
    assume pending: "\<exists>A. ri_red_star k G T P A \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) W"
    from pending obtain A where run: "ri_red_star k G T P A" and sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) W" by (elim exE conjE)
    have edge: "ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) V"
      by (rule ri_red.RedCong, fact sc, fact step.hyps(2), rule ri_sc.SCRef, rule ri_red_subject, fact step.hyps(2))
    have names: "ri_proc_names A \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact run)
    have af: "t ` set hs \<inter> ri_proc_names A = {}" using names fresh by blast
    have step_cases:
      "(\<exists>A0. ri_red k G T A A0 \<and>
        ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A0) (RIPNIn (t h) b K Body)) V) \<or>
       (\<exists>n X Y. ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
        ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
        ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) A) Y) V)"
      by (rule ri_pack_pending_step[where k=k and G=G and T=T and c=c and t=t
            and hs=hs and P=A and h=h and b=b and K=K and Body=Body and V=V],
          fact edge, fact af, fact inj, fact hm, fact dist)
    from step_cases show ?thesis
    proof (elim disjE)
      assume ex: "\<exists>A0. ri_red k G T A A0 \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A0) (RIPNIn (t h) b K Body)) V"
      from ex obtain A0 where e: "ri_red k G T A A0" and t0: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A0) (RIPNIn (t h) b K Body)) V" by (elim exE conjE)
      have path0: "ri_red_star k G T P A0" by (rule rtranclp.rtrancl_into_rtrancl, fact run, fact e)
      show ?thesis by (rule disjI1, rule exI[where x=A0], rule conjI, fact path0, fact t0)
    next
      assume ex: "\<exists>n X Y. ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
        ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
        ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) A) Y) V"
      from ex obtain n X Y where e: "ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X"
        and g: "ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y"
        and term_at: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) A) Y) V" by (elim exE conjE)
      show ?thesis by (rule disjI2, rule exI[where x=A], rule exI[where x=n], rule exI[where x=X], rule exI[where x=Y], rule exI[where x=V],
        rule conjI, fact run, rule conjI, fact e, rule conjI, fact g, rule conjI, fact edge, rule conjI, fact term_at, rule rtranclp.rtrancl_refl)
    qed
  next
    assume acquired: "\<exists>A n X Y B. ri_red_star k G T P A \<and>
      ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) B \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) A) Y) B \<and> ri_red_star k G T B W"
    from acquired obtain A n X Y B where run: "ri_red_star k G T P A"
      and e: "ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X"
      and g: "ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y"
      and acquire_at: "ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) B"
      and term_at: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) A) Y) B"
      and suffix: "ri_red_star k G T B W" by (elim exE conjE)
    have suffix0: "ri_red_star k G T B V" by (rule rtranclp.rtrancl_into_rtrancl, fact suffix, fact step.hyps(2))
    show ?thesis by (rule disjI2, rule exI[where x=A], rule exI[where x=n], rule exI[where x=X], rule exI[where x=Y], rule exI[where x=B],
      rule conjI, fact run, rule conjI, fact e, rule conjI, fact g, rule conjI, fact acquire_at, rule conjI, fact term_at, fact suffix0)
  qed
qed

end
