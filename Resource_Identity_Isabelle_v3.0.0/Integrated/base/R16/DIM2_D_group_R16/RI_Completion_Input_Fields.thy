theory RI_Completion_Input_Fields
  imports RI_Pack_Restoring_Plan
    RI_Pack_Actual_Discharge
begin

section \<open>Plan Total\<close>

(* Source theory: RI_RC_B_Plan_Total (v1.1.0). Original body follows. *)

text \<open>Abstract a declared coordinate into a fresh input binder.  The
  inverse is the original (possibly noninjective) receive graph; no inverse
  of an arbitrary name substitution is postulated.\<close>
lemma ri_rc_b_abstract_name:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T A" and decl: "G a = Some K"
    and bf: "b \<notin> dom G"
  obtains B where
    "ri_proc_subst (G(b := Some K)) T G T (id(b := a)) RI_X B A"
    "ri_proc_names B - {b} \<subseteq> ri_proc_names A - {a}"
proof -
  let ?J = "G(b := Some K)"
  let ?p = "(atom a \<rightleftharpoons> atom b)"
  note fin = ri_proc_wf_finite[OF wf]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact fg)
  have af: "a \<in> dom G" by (rule domI, fact decl)
  have ab: "a \<noteq> b" using af bf by blast
  have typed: "ri_typed_map G ?J (id(a := b))"
    unfolding ri_typed_map_def
  proof (intro conjI)
    show "finite (dom G)" by (fact fg)
    show "finite (dom ?J)" by (fact fj)
    show "\<forall>x L. G x = Some L \<longrightarrow> ?J ((id(a := b)) x) = Some L"
      using decl bf ab by auto
  qed
  have pair: "ri_subst_pair G T ?J T (id(a := b)) RI_X"
    unfolding ri_subst_pair_def by (rule conjI, fact typed, rule ri_typed_vsubst_id, fact ft)
  from ri_proc_subst_total_typed[OF wf pair] obtain B where
    graph: "ri_proc_subst G T ?J T (id(a := b)) RI_X A B"
    and bw: "ri_proc_wf ?J T B" by (elim exE conjE)
  have pa: "?p \<bullet> a = b" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have pb: "?p \<bullet> b = a" by (rule swap_at_base_simps(2), rule sort_of_atom_eq)
  have agree: "ri_maps_agree G T (id(a := b)) RI_X (\<lambda>x. ?p \<bullet> x) (\<lambda>x. RI_X (?p \<bullet> x))"
  unfolding ri_maps_agree_def
  proof (rule conjI)
    show "\<forall>x\<in>dom G. (id(a := b)) x = ?p \<bullet> x"
    proof (rule ballI)
      fix x assume mem: "x \<in> dom G"
      show "(id(a := b)) x = ?p \<bullet> x"
      proof (cases "x = a")
        case True show ?thesis unfolding True fun_upd_same pa by (rule refl)
      next
        case False
        have ne: "atom a \<noteq> atom x" "atom b \<noteq> atom x" using False mem bf by auto+
        have fixed: "?p \<bullet> x = x" by (rule ri_swap_fix_atom, fact ne(1), fact ne(2))
        show ?thesis using False by (simp only: fun_upd_apply if_False id_apply fixed)
      qed
    qed
  next
    show "\<forall>x\<in>dom T. RI_X x = RI_X (?p \<bullet> x)"
    proof (rule ballI)
      fix x :: ri_vvar assume "x \<in> dom T"
      have px: "?p \<bullet> x = x" by (rule ri_name_only_var, rule ri_name_only_swap)
      show "RI_X x = RI_X (?p \<bullet> x)" unfolding px by (rule refl)
    qed
  qed
  have eq: "B = ?p \<bullet> A" by (rule ri_proc_subst_perm_result, fact graph, fact agree)
  from ri_proc_name_receive[where G=G and T=T and a=b and b=a and K=K and P=B, OF bw fg bf decl] obtain C where
    recv_graph: "ri_proc_subst ?J T G T (id(b := a)) RI_X B C" by (elim exE conjE)
  have comp: "ri_proc_subst G T G T ((id(b := a)) \<circ> (id(a := b))) (ri_vmap_comp RI_X RI_X) A C"
    by (rule ri_proc_subst_comp[OF graph recv_graph])
  have ag: "ri_maps_agree G T ((id(b := a)) \<circ> (id(a := b))) (ri_vmap_comp RI_X RI_X) id RI_X"
    unfolding ri_maps_agree_def
  proof (rule conjI)
    show "\<forall>x\<in>dom G. ((id(b := a)) \<circ> (id(a := b))) x = id x"
    proof (rule ballI)
      fix x assume mem: "x \<in> dom G"
      have xb: "x \<noteq> b" using mem bf by blast
      show "((id(b := a)) \<circ> (id(a := b))) x = id x"
        using xb ab by (cases "x = a") (simp_all add: comp_def fun_upd_apply)
    qed
  next
    show "\<forall>x\<in>dom T. ri_vmap_comp RI_X RI_X x = RI_X x"
      by (simp add: ri_vmap_comp_left_id)
  qed
  have ident: "ri_proc_subst G T G T id RI_X A C" by (rule ri_proc_subst_agree, fact comp, fact ag)
  have ca: "C = A" by (rule ri_proc_subst_id_result, fact ident)
  have back_at: "ri_proc_subst ?J T G T (id(b := a)) RI_X B A" by (fact recv_graph[unfolded ca])
  have names: "ri_proc_names B - {b} \<subseteq> ri_proc_names A - {a}"
  proof (rule subsetI)
    fix x assume mem: "x \<in> ri_proc_names B - {b}"
    have xb: "x \<noteq> b" using mem by simp
    have nx0: "x \<in> ri_proc_names B" using mem by (rule DiffD1)
    have nx: "x \<in> ri_proc_names (?p \<bullet> A)" by (fact nx0[unfolded eq])
    have bfree: "b \<notin> ri_proc_names A" using ri_proc_wf_names[OF wf] bf by blast
    have moved_b: "?p \<bullet> b \<notin> ri_proc_names (?p \<bullet> A)"
      by (rule ri_sc_name_fresh_perm[OF bfree])
    have ax: "a \<notin> ri_proc_names (?p \<bullet> A)"
      by (fact moved_b[unfolded pb])
    have xa: "x \<noteq> a" using nx ax by blast
    have ne: "atom a \<noteq> atom x" "atom b \<noteq> atom x" using xa xb by auto+
    have fixed: "?p \<bullet> x = x" by (rule ri_swap_fix_atom, fact ne(1), fact ne(2))
    have old: "x \<in> ri_proc_names A"
    proof (rule ccontr)
      assume absent: "x \<notin> ri_proc_names A"
      have moved_x: "?p \<bullet> x \<notin> ri_proc_names (?p \<bullet> A)"
        by (rule ri_sc_name_fresh_perm[OF absent])
      have new: "x \<notin> ri_proc_names (?p \<bullet> A)"
        by (fact moved_x[unfolded fixed])
      from nx new show False by contradiction
    qed
    show "x \<in> ri_proc_names A - {a}" using old xa by simp
  qed
  show thesis by (rule that, fact back_at, fact names)
qed

lemma ri_rc_b_prepend_reader:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T A" and gm: "G (c h) = Some K"
    and tm: "G (t h) = Some RINameKind"
  obtains Z where "ri_pack_acquire_plan G T c t [h] Z A"
    "ri_proc_wf G T Z"
    "ri_proc_names Z \<subseteq> (ri_proc_names A - {c h}) \<union> {t h}"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  from ri_subst_fresh_decl[OF fg] obtain b where bf: "b \<notin> dom G" by (elim exE)
  from ri_rc_b_abstract_name[OF wf gm bf] obtain B where
    graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X B A"
    and names: "ri_proc_names B - {b} \<subseteq> ri_proc_names A - {c h}" .
  let ?Z = "RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) B)"
  let ?J = "G(b := Some K)"
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact fg)
  have tb: "t h \<noteq> b" using tm bf by auto
  have tj: "?J (t h) = Some RINameKind" using tm tb by simp
  have bj: "?J b = Some K" by simp
  have out: "ri_proc_wf ?J T (RIPNOut (t h) b)" by (rule ri_proc_wf.WFNOut, fact fj, fact ft, fact tj, fact bj)
  have bw: "ri_proc_wf ?J T B" by (rule ri_proc_subst_source, fact graph)
  have zw: "ri_proc_wf G T ?Z" by (rule ri_proc_wf.WFNIn, fact fg, fact ft, fact tm, fact bf, rule ri_colour_par_wf, fact out, fact bw)
  have plan: "ri_pack_acquire_plan G T c t [h] ?Z A"
    by (rule ri_pack_acquire_plan.Take, fact gm, fact bf, fact graph, rule ri_pack_acquire_plan.Done, fact wf)
  have zn: "ri_proc_names ?Z \<subseteq> (ri_proc_names A - {c h}) \<union> {t h}"
    unfolding ri_names_nin ri_names_par ri_names_nout using names by blast
  show thesis by (rule that, fact plan, fact zw, fact zn)
qed

text \<open>Build the observer backwards from the exact requested continuation.
  Every acquisition has a concrete typed receive graph. Its free chart
  coordinates are eliminated, not made public.\<close>
theorem ri_rc_b_acquisition_plan_total:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T A"
    and rows: "\<forall>h\<in>set rs. G (t h) = Some RINameKind \<and> G (c h) \<noteq> None"
    and dis: "c ` set rs \<inter> t ` set rs = {}"
  shows "\<exists>Z. ri_pack_acquire_plan G T c t rs Z A \<and> ri_proc_wf G T Z \<and>
    ri_proc_names Z \<subseteq> (ri_proc_names A - c ` set rs) \<union> t ` set rs"
  using rows dis
proof (induction rs)
  case Nil
  show ?case using wf by (auto intro: ri_pack_acquire_plan.Done)
next
  case (Cons h rs)
  have tail_rows: "\<forall>j\<in>set rs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None" using Cons.prems(1) by simp
  have tail_dis: "c ` set rs \<inter> t ` set rs = {}" using Cons.prems(2) by auto
  from Cons.IH[OF tail_rows tail_dis] obtain B where tail: "ri_pack_acquire_plan G T c t rs B A"
    and bw: "ri_proc_wf G T B" and bn: "ri_proc_names B \<subseteq> (ri_proc_names A - c ` set rs) \<union> t ` set rs" by (elim exE conjE)
  have tm: "G (t h) = Some RINameKind" using Cons.prems(1) by simp
  obtain K where gm: "G (c h) = Some K" using Cons.prems(1) by (cases "G (c h)") auto
  from ri_rc_b_prepend_reader[where G=G and T=T and A=B and c=c and t=t and h=h and K=K, OF bw gm tm] obtain Z where one: "ri_pack_acquire_plan G T c t [h] Z B"
    and zw: "ri_proc_wf G T Z" and zn: "ri_proc_names Z \<subseteq> (ri_proc_names B - {c h}) \<union> {t h}" .
  from ri_pack_plan_cons[where G=G and T=T and c=c and t=t and r=h and rs="[]" and Z=Z and A=B, OF one] obtain L b Body C where row: "G (c h) = Some L" and bf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some L)) T G T (id(b := c h)) RI_X Body C"
    and empty_plan: "ri_pack_acquire_plan G T c t [] C B"
    and ze: "Z = RIPNIn (t h) b L (RIPPar (RIPNOut (t h) b) Body)" .
  have cb: "C = B" by (rule ri_pack_plan_empty, fact empty_plan)
  have full: "ri_pack_acquire_plan G T c t (h # rs) Z A" unfolding ze
    by (rule ri_pack_acquire_plan.Take, fact row, fact bf, fact graph[unfolded cb], fact tail)
  have bound: "ri_proc_names Z \<subseteq> (ri_proc_names A - c ` set (h # rs)) \<union> t ` set (h # rs)"
    using bn zn by auto
  show ?case by (rule exI[where x=Z], rule conjI, fact full, rule conjI, fact zw, fact bound)
qed

text \<open>Concrete public typability before acquisition.  In particular the
  observer can be inserted into an EWBC context before the private chart
  coordinates have been received.\<close>
theorem ri_rc_b_public_plan_total:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and aw: "ri_proc_wf (ri_pack_open_env (ri_pack_env G H t) H c hs) T A"
  shows "\<exists>Z. ri_pack_acquire_plan (ri_pack_open_env (ri_pack_env G H t) H c hs) T c t hs Z A \<and>
     ri_proc_wf (ri_pack_env G H t) T Z \<and>
     ri_proc_names Z \<inter> c ` set hs = {}"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  note lay = ri_pack_open_layout[OF cp tok dist sets]
  have tr: "t ` set hs \<subseteq> dom ?J" unfolding ri_pack_env_dom sets by blast
  have dis: "c ` set hs \<inter> t ` set hs = {}" using lay(4) tr by blast
  from ri_rc_b_acquisition_plan_total[OF aw lay(8) dis] obtain Z where
    plan: "ri_pack_acquire_plan ?L T c t hs Z A" and zw: "ri_proc_wf ?L T Z"
    and bound: "ri_proc_names Z \<subseteq> (ri_proc_names A - c ` set hs) \<union> t ` set hs" by (elim exE conjE)
  have zn: "ri_proc_names Z \<inter> c ` set hs = {}" using bound dis by blast
  have ext: "ri_ctx_extends ?J ?L" unfolding ri_ctx_extends_def
  proof (intro allI impI)
    fix a K assume row: "?J a = Some K"
    have mem: "a \<in> dom ?J" by (rule domI, fact row)
    have outside: "a \<notin> c ` set hs" using mem lay(4) by blast
    show "?L a = Some K" by (rule trans, rule ri_pack_open_outside, fact outside, fact row)
  qed
  have sub: "ri_proc_names Z \<subseteq> dom ?J"
  proof (rule subsetI)
    fix a assume mem: "a \<in> ri_proc_names Z"
    have outside: "a \<notin> c ` set hs" using mem zn by blast
    have at: "a \<in> dom ?L" by (rule subsetD[OF ri_proc_wf_names[OF zw] mem])
    have eq: "?L a = ?J a" by (rule ri_pack_open_outside, fact outside)
    from at obtain L where lookup: "?L a = Some L" unfolding dom_def by blast
    have lookup_public: "?J a = Some L" by (fact lookup[unfolded eq])
    show "a \<in> dom ?J" by (rule domI, fact lookup_public)
  qed
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have pub: "ri_proc_wf ?J T Z" by (rule ri_proc_wf_strengthen, fact zw, fact ext, fact tex, fact sub, rule ri_proc_wf_vars, fact zw)
  show ?thesis by (rule exI[where x=Z], rule conjI, fact plan, rule conjI, fact pub, fact zn)
qed


section \<open>Lock Reflection\<close>

(* Source theory: RI_RC_B_Lock_Reflection (v1.1.0). Original body follows. *)

text \<open>A public lock is a real provider at the head of a proof-level
  packet. The handle index used to name this provider need not be a
  handle of the semantic world. The old Pack and its world are unchanged.\<close>
lemma ri_rc_b_packet_head_barb:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)"
  shows "ri_barb G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) (t h)"
proof -
  let ?TailPacket = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?L = "RIPNOut (t h) (c h) :: 'd ri_proc"
  note outer = ri_completion_wf_par_components[OF wf]
  note mid = ri_completion_wf_par_components[OF outer[THEN conjunct1]]
  have packet: "ri_proc_wf G T (RIPPar ?L ?TailPacket)"
    by (fact mid[THEN conjunct1, unfolded ri_pack_outputs.simps])
  note parts = ri_completion_wf_par_components[OF packet]
  have out: "ri_output_on (t h) ?L" unfolding ri_output_on_def by blast
  have barb: "ri_barb G T ?L (t h)" by (rule ri_barb_output, fact parts[THEN conjunct1], fact out)
  have fp: "ri_barb G T (RIPPar ?L ?TailPacket) (t h)" by (rule ri_barb_par_right, fact barb, fact parts[THEN conjunct2])
  have body: "ri_barb G T (RIPPar (ri_pack_outputs c t (h # hs)) P) (t h)"
    unfolding ri_pack_outputs.simps by (rule ri_barb_par_right, fact fp, fact mid[THEN conjunct2])
  show ?thesis by (rule ri_barb_par_right, fact body, fact outer[THEN conjunct2])
qed

lemma ri_rc_b_pending_lock_barb:
  assumes sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) V"
  shows "ri_barb G T V (t h)"
  by (rule ri_barb_sc, fact sc, rule ri_rc_b_packet_head_barb, rule ri_sc_source, fact sc)

text \<open>These lemmas use the free-name invariant, not nominal support
  equality, so value-variable cancellation in SC is harmless.\<close>
lemma ri_rc_b_no_weak_barb:
  assumes fresh: "a \<notin> ri_proc_names P"
  shows "\<not> ri_weak_barb k G T P a"
proof
  assume b: "ri_weak_barb k G T P a"
  from b obtain Q where path: "ri_red_star k G T P Q" and hit: "ri_barb G T Q a" by (rule ri_weak_barbE)
  have sub: "ri_proc_names Q \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact path)
  have nm: "a \<in> ri_proc_names Q" by (rule ri_barb_free, fact hit)
  from sub nm fresh show False by blast
qed

lemma ri_rc_b_ewbc_no_barb:
  assumes ew: "ri_ewbc k G T U V" and fresh: "a \<notin> ri_proc_names U"
  shows "\<not> ri_barb G T V a"
proof
  assume b: "ri_barb G T V a"
  have weak: "ri_weak_barb k G T V a" by (rule ri_barb_weak, fact b)
  have old: "ri_weak_barb k G T U a" by (rule ri_weak_equiv_weak_barb_iff[OF ew, THEN iffD2], fact weak)
  show False using ri_rc_b_no_weak_barb[OF fresh] old by contradiction
qed

text \<open>Transport a real finite suffix from an SC presentation. The
  zero-length case is represented by terminal SC, not by a fabricated
  reduction. The nonzero case uses the original first edge via RedCong.\<close>
lemma ri_rc_b_star_from_sc:
  assumes pre: "ri_sc G T A S" and path: "ri_red_star k G T S V"
  shows "\<exists>W. ri_red_star k G T A W \<and> ri_sc G T W V"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x=A], rule conjI, rule rtranclp.rtrancl_refl, fact pre)
next
  case (step X Y)
  from step.IH obtain W where run: "ri_red_star k G T A W" and sc: "ri_sc G T W X" by (elim exE conjE)
  have edge: "ri_red k G T W Y"
    by (rule ri_red.RedCong, fact sc, fact step.hyps(2), rule ri_sc.SCRef, rule ri_red_subject, fact step.hyps(2))
  have run': "ri_red_star k G T A Y" by (rule rtranclp.rtrancl_into_rtrancl, fact run, fact edge)
  show ?case by (rule exI[where x=Y], rule conjI, fact run', rule ri_sc.SCRef, rule ri_red_subject, fact edge)
qed

text \<open>The first half of Locked HI: the Pending alternative of the
  actual restoring trace is impossible at a lock-free endpoint. No new
  successful execution is chosen.\<close>
lemma ri_rc_b_trace_released:
  assumes tr: "ri_pack_acquisition_trace k G T c t (h # hs) P rs Z A V"
    and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>P' W. ri_red_star k G T P P' \<and>
    rtranclp (ri_pack_acquire_next G T c t) (rs,Z) ([],A) \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P') A) W \<and>
    ri_red_star k G T W V"
proof -
  from tr[unfolded ri_pack_acquisition_trace_def] show ?thesis
  proof (elim disjE)
    assume pending: "\<exists>P' rem Z'. rem \<noteq> [] \<and> set rem \<subseteq> set (h # hs) \<and>
      ri_red_star k G T P P' \<and> rtranclp (ri_pack_acquire_next G T c t) (rs,Z) (rem,Z') \<and>
      ri_pack_acquire_plan G T c t rem Z' A \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P') Z') V"
    from pending obtain P' rem Z' where sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P') Z') V" by blast
    have hit: "ri_barb G T V (t h)" by (rule ri_rc_b_pending_lock_barb, fact sc)
    from hit absent show ?thesis by contradiction
  next
    assume released: "\<exists>P' W. ri_red_star k G T P P' \<and>
      rtranclp (ri_pack_acquire_next G T c t) (rs,Z) ([],A) \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P') A) W \<and> ri_red_star k G T W V"
    show ?thesis by (fact released)
  qed
qed

text \<open>One actual finite restoring path followed by one selected lock
  reception. Keep the actual receiver residual and graph, the original
  gate edge, and its suffix. The old packet is never removed. The gate
  continuation is compared by the exact receive theorem, not by choosing
  a different successful gate reduction.\<close>
theorem ri_rc_b_locked_open_reflect:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes plan: "ri_pack_acquire_plan G T c t rs Z (RIPNIn (t h) b K Body)"
    and pw: "ri_proc_wf G T P"
    and wf: "ri_proc_wf G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)"
    and rows: "\<forall>j\<in>set (h # hs). G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and sub: "set rs \<subseteq> set hs"
    and gm: "G (c h) = Some K" and bf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body A"
    and path: "ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) V"
    and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>P' P'' W E n X Y B C.
      ri_red_star k G T P P' \<and>
      rtranclp (ri_pack_acquire_next G T c t) (rs,Z) ([],RIPNIn (t h) b K Body) \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P') (RIPNIn (t h) b K Body)) W \<and>
      ri_red_star k G T W V \<and>
      ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P') (RIPNIn (t h) b K Body)) E \<and>
      ri_sc G T E V \<and>
      ri_red_star k G T P' P'' \<and>
      ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P'') (RIPNIn (t h) b K Body)) B \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P'') A) B \<and>
      ri_red_star k G T B E \<and>
      ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P'') A) C \<and>
      ri_sc G T C V"
proof -
  let ?FullPacket = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?OldPacket = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b K Body"
  have sub0: "set rs \<subseteq> set (h # hs)" using sub by auto
  have tr: "ri_pack_acquisition_trace k G T c t (h # hs) P rs Z ?Gate V"
    by (rule ri_pack_restoring_plan_reflect, fact plan, fact pw, fact wf, fact rows, fact fresh,
        fact inj, fact dist, fact sub0, fact path)
  from ri_rc_b_trace_released[where k=k and G=G and T=T and c=c and t=t and h=h and hs=hs and P=P and rs=rs and Z=Z and A="?Gate" and V=V, OF tr absent] obtain P' W where run: "ri_red_star k G T P P'"
    and phases: "rtranclp (ri_pack_acquire_next G T c t) (rs,Z) ([],?Gate)"
    and pre: "ri_sc G T (RIPPar (RIPPar ?FullPacket P') ?Gate) W"
    and suffix: "ri_red_star k G T W V" by (elim exE conjE)
  from ri_rc_b_star_from_sc[OF pre suffix] obtain E where
    erun: "ri_red_star k G T (RIPPar (RIPPar ?FullPacket P') ?Gate) E" and ev: "ri_sc G T E V" by (elim exE conjE)
  have pnames: "ri_proc_names P' \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact run)
  have pf: "t ` set (h # hs) \<inter> ri_proc_names P' = {}" using pnames fresh by blast
  have ewf: "ri_proc_wf G T (RIPPar (RIPPar ?FullPacket P') ?Gate)" by (rule ri_sc_source, fact pre)
  have hm: "h \<in> set (h # hs)" by simp
  have noE: "\<not> ri_barb G T E (t h)" using absent ev by (blast intro: ri_barb_sc)
  from ri_pack_pending_star_cases[where G=G and T=T and k=k and c=c and t=t and hs="h # hs" and P=P' and h=h and b=b and K=K and Body=Body and V=E, OF ewf pf inj hm dist erun] show ?thesis
  proof (elim disjE)
    assume pend: "\<exists>U. ri_red_star k G T P' U \<and> ri_sc G T (RIPPar (RIPPar ?FullPacket U) ?Gate) E"
    from pend obtain U where sc: "ri_sc G T (RIPPar (RIPPar ?FullPacket U) ?Gate) E" by (elim exE conjE)
    have hit: "ri_barb G T E (t h)" by (rule ri_rc_b_pending_lock_barb, fact sc)
    from hit noE show ?thesis by contradiction
  next
    assume gate_consumed: "\<exists>P'' n X Y B. ri_red_star k G T P' P'' \<and>
      ri_lts k G T ?Gate (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_red k G T (RIPPar (RIPPar ?FullPacket P'') ?Gate) B \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h (h # hs))) P'') Y) B \<and>
      ri_red_star k G T B E"
    have rm: "remove1 h (h # hs) = hs" by simp
    from gate_consumed[unfolded rm] obtain P'' n X Y B where body: "ri_red_star k G T P' P''"
      and st: "ri_lts k G T ?Gate (RIANIn (t h) n K) X"
      and actual: "ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y"
      and edge: "ri_red k G T (RIPPar (RIPPar ?FullPacket P'') ?Gate) B"
      and post: "ri_sc G T (RIPPar (RIPPar ?OldPacket P'') Y) B"
      and tail: "ri_red_star k G T B E" by (elim exE conjE)
    have recv: "ri_sc G T Y A" by (rule ri_isolated_nin_receive_exact, fact st, fact bf, fact gm, fact graph, fact actual)
    note parts = ri_completion_wf_par_components[OF ri_sc_source[OF post]]
    have first: "ri_sc G T (RIPPar (RIPPar ?OldPacket P'') A) (RIPPar (RIPPar ?OldPacket P'') Y)"
      by (rule ri_sc_par_right, fact parts[THEN conjunct1], rule ri_sc.SCSym, fact recv)
    have gate_terminal_sc: "ri_sc G T (RIPPar (RIPPar ?OldPacket P'') A) B" by (rule ri_sc.SCTrans, fact first, fact post)
    from ri_rc_b_star_from_sc[OF gate_terminal_sc tail] obtain C where crun: "ri_red_star k G T (RIPPar (RIPPar ?OldPacket P'') A) C"
      and ce: "ri_sc G T C E" by (elim exE conjE)
    have cv: "ri_sc G T C V" by (rule ri_sc.SCTrans, fact ce, fact ev)
    show ?thesis by (rule exI[where x=P'], rule exI[where x=P''], rule exI[where x=W], rule exI[where x=E],
        rule exI[where x=n], rule exI[where x=X], rule exI[where x=Y], rule exI[where x=B], rule exI[where x=C],
        rule conjI, fact run, rule conjI, fact phases, rule conjI, fact pre, rule conjI, fact suffix,
        rule conjI, fact erun, rule conjI, fact ev, rule conjI, fact body, rule conjI, fact st,
        rule conjI, fact actual, rule conjI, fact edge, rule conjI, fact gate_terminal_sc, rule conjI, fact tail,
        rule conjI, fact crun, fact cv)
  qed
qed


section \<open>Lock Repack\<close>

(* Source theory: RI_RC_B_Lock_Repack (v1.1.0). Original body follows. *)

lemma ri_rc_b_inert_packet_star:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPPar (ri_pack_outputs c t hs) P)"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    and path: "ri_red_star k G T (RIPPar (ri_pack_outputs c t hs) P) V"
  shows "\<exists>Q. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (ri_pack_outputs c t hs) Q) V"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, rule ri_sc.SCRef, fact wf)
next
  case (step X Y)
  from step.IH obtain Q where run: "ri_red_star k G T P Q"
    and pre: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) Q) X" by (elim exE conjE)
  have names: "ri_proc_names Q \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact run)
  have qf: "t ` set hs \<inter> ri_proc_names Q = {}" using names fresh by blast
  have edge: "ri_red k G T (RIPPar (ri_pack_outputs c t hs) Q) Y"
    by (rule ri_red.RedCong, fact pre, fact step.hyps(2), rule ri_sc.SCRef, rule ri_red_subject, fact step.hyps(2))
  from ri_pack_outputs_red_reflect[OF edge qf] obtain R where body: "ri_red k G T Q R"
    and post: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) R) Y" by (elim exE conjE)
  show ?case by (rule exI[where x=R], rule conjI, rule rtranclp.rtrancl_into_rtrancl, fact run, fact body, fact post)
qed

text \<open>After the selected lock edge, only the old packet is present.
  Reflect the remaining arbitrary suffix through that packet, and put all
  pre-lock body steps before the same supplied continuation. This is a
  projection of the same run to a legal challenge path, not a second
  execution used in place of the EWBC-selected endpoint.\<close>
theorem ri_rc_b_locked_open_repack:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes plan: "ri_pack_acquire_plan G T c t rs Z (RIPNIn (t h) b K Body)"
    and pw: "ri_proc_wf G T P"
    and wf: "ri_proc_wf G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)"
    and rows: "\<forall>j\<in>set (h # hs). G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and sub: "set rs \<subseteq> set hs"
    and gm: "G (c h) = Some K" and bf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body A"
    and path: "ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) V"
    and absent: "\<not> ri_barb G T V (t h)"
    and af: "t ` set hs \<inter> ri_proc_names A = {}"
  shows "\<exists>Q. ri_red_star k G T (RIPPar A P) Q \<and> ri_sc G T (RIPPar (ri_pack_outputs c t hs) Q) V"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  note cert = ri_rc_b_locked_open_reflect[OF plan pw wf rows fresh inj dist sub gm bf graph path absent]
  from cert obtain P' P'' C where run: "ri_red_star k G T P P'"
    and body: "ri_red_star k G T P' P''"
    and suffix: "ri_red_star k G T (RIPPar (RIPPar ?F P'') A) C"
    and cv: "ri_sc G T C V" by blast
  have prefix: "ri_red_star k G T P P''" by (rule rtranclp_trans, fact run, fact body)
  have pnames: "ri_proc_names P'' \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact prefix)
  have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
  have qw: "ri_proc_wf G T P''" by (rule ri_red_star_subject, fact pw, fact prefix)
  note fin = ri_proc_wf_finite[OF pw]
  have rows0: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None" using rows by simp
  have fw: "ri_proc_wf G T ?F" by (rule ri_pack_outputs_wf, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact rows0)
  have start: "ri_proc_wf G T (RIPPar ?F (RIPPar A P''))" by (rule ri_colour_par_wf, fact fw, rule ri_colour_par_wf, fact aw, fact qw)
  have sc: "ri_sc G T (RIPPar ?F (RIPPar A P'')) (RIPPar (RIPPar ?F P'') A)"
    by (rule ri_sc.SCTrans, rule ri_sc_par_right, fact fw, rule ri_sc_par_comm_wf, fact aw, fact qw,
        rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact fw, fact qw, fact aw)
  from ri_rc_b_star_from_sc[OF sc suffix] obtain D where drun: "ri_red_star k G T (RIPPar ?F (RIPPar A P'')) D"
    and dc: "ri_sc G T D C" by (elim exE conjE)
  have tf: "t ` set hs \<inter> ri_proc_names (RIPPar A P'') = {}"
    unfolding ri_names_par using af fresh pnames by auto
  from ri_rc_b_inert_packet_star[OF start tf drun] obtain Q where tail: "ri_red_star k G T (RIPPar A P'') Q"
    and qd: "ri_sc G T (RIPPar ?F Q) D" by (elim exE conjE)
  have pre: "ri_red_star k G T (RIPPar A P) (RIPPar A P'')"
    by (rule ri_cpar_red_star_right, fact aw, fact prefix)
  have full: "ri_red_star k G T (RIPPar A P) Q" by (rule rtranclp_trans, fact pre, fact tail)
  have post: "ri_sc G T (RIPPar ?F Q) V" by (rule ri_sc.SCTrans, fact qd, rule ri_sc.SCTrans, fact dc, fact cv)
  show ?thesis by (rule exI[where x=Q], rule conjI, fact full, fact post)
qed

text \<open>The visible lock survives every original chart restriction.
  The auxiliary index h is not included in this list of private owners.\<close>
lemma ri_rc_b_restrict_barb:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and pub: "a \<in> dom J" and hit: "ri_barb (ri_pack_open_env J H c hs) T P a"
  shows "ri_barb J T (ri_pack_restrict H c hs P) a"
  using fj dist inj dis decl pub hit
proof (induction hs arbitrary: J)
  case Nil
  show ?case using Nil.prems(7) by simp
next
  case (Cons h hs)
  obtain K where hk: "H h = Some K" using Cons.prems(5) by (cases "H h") auto
  let ?J = "J(c h := Some K)"
  have nf: "c h \<notin> dom J" using Cons.prems(4) by auto
  have dt: "distinct hs" and ht: "h \<notin> set hs" using Cons.prems(2) by simp_all
  have it: "inj_on c (set hs)" using Cons.prems(3) unfolding inj_on_def by auto
  have nf_tail: "c h \<notin> c ` set hs" using Cons.prems(3) ht unfolding inj_on_def by auto
  have dis_tail: "c ` set hs \<inter> dom ?J = {}" using Cons.prems(4) nf_tail by auto
  have decl_tail: "\<forall>j\<in>set hs. H j \<noteq> None" using Cons.prems(5) by simp
  have big: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have ap: "a \<in> dom ?J" using Cons.prems(6) unfolding ri_scope_dom_update by simp
  have in_hit: "ri_barb (ri_pack_open_env ?J H c hs) T P a" by (fact Cons.prems(7)[unfolded ri_pack_open_env.simps hk])
  have inner: "ri_barb ?J T (ri_pack_restrict H c hs P) a"
    by (rule Cons.IH, fact big, fact dt, fact it, fact dis_tail, fact decl_tail, fact ap, fact in_hit)
  have out: "ri_barb J T (RIPNew (c h) K (ri_pack_restrict H c hs P)) a"
    by (rule ri_barb_under_new, fact inner, fact Cons.prems(6), fact nf, fact Cons.prems(1), fact ft)
  have kind: "the (H h) = K" using hk by simp
  show ?case unfolding ri_pack_restrict.simps kind by (fact out)
qed

text \<open>Outer reflection keeps the actual outer EWBC endpoint. Only
  the old handles are privately closed. The public lock is excluded by
  the source endpoint's free-name invariant and EWBC's barb condition.\<close>
theorem ri_rc_b_locked_outer_repack:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes le: "L = ri_pack_open_env J H c hs"
    and fj: "finite (dom J)" and ft: "finite (dom T)"
    and dc: "distinct hs" and ic: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>j\<in>set hs. H j \<noteq> None"
    and pub: "t h \<in> dom J"
    and plan: "ri_pack_acquire_plan L T c t rs Z (RIPNIn (t h) b K Body)"
    and pw: "ri_proc_wf L T P"
    and wf: "ri_proc_wf L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)"
    and rows: "\<forall>j\<in>set (h # hs). L (t j) = Some RINameKind \<and> L (c j) \<noteq> None"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and sub: "set rs \<subseteq> set hs"
    and gm: "L (c h) = Some K" and bf: "b \<notin> dom L"
    and graph: "ri_proc_subst (L(b := Some K)) T L T (id(b := c h)) RI_X Body A"
    and pre: "ri_sc J T (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)) S"
    and path: "ri_red_star k J T S V"
    and ew: "ri_ewbc k J T U V" and uf: "t h \<notin> ri_proc_names U"
    and af: "t ` set hs \<inter> ri_proc_names A = {}"
  shows "\<exists>Q. ri_red_star k L T (RIPPar A P) Q \<and>
    ri_sc J T (ri_pack_process H c t hs Q) V \<and>
    ri_ewbc k J T U (ri_pack_process H c t hs Q)"
proof -
  from ri_pack_restrict_star_reflect_from_sc[OF fj ft dc ic dis decl pre path] obtain W where
    run0: "ri_red_star k (ri_pack_open_env J H c hs) T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) W"
    and post: "ri_sc J T (ri_pack_restrict H c hs W) V" by (elim exE conjE)
  have run: "ri_red_star k L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) W"
    unfolding le by (fact run0)
  have absent: "\<not> ri_barb J T V (t h)" by (rule ri_rc_b_ewbc_no_barb, fact ew, fact uf)
  have noW: "\<not> ri_barb L T W (t h)"
  proof
    assume hit: "ri_barb L T W (t h)"
    have closed: "ri_barb J T (ri_pack_restrict H c hs W) (t h)"
      by (rule ri_rc_b_restrict_barb, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact pub, fact hit[unfolded le])
    have bad: "ri_barb J T V (t h)" by (rule ri_barb_sc, fact post, fact closed)
    from bad absent show False by contradiction
  qed
  from ri_rc_b_locked_open_repack[OF plan pw wf rows fresh inj dist sub gm bf graph run noW af] obtain Q where
    body: "ri_red_star k L T (RIPPar A P) Q" and sc: "ri_sc L T (RIPPar (ri_pack_outputs c t hs) Q) W" by (elim exE conjE)
  have lift: "ri_sc J T (ri_pack_process H c t hs Q) (ri_pack_restrict H c hs W)" unfolding ri_pack_process_def
    by (rule ri_pack_restrict_sc, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact sc[unfolded le])
  have terminal: "ri_sc J T (ri_pack_process H c t hs Q) V" by (rule ri_sc.SCTrans, fact lift, fact post)
  have related: "ri_ewbc k J T U (ri_pack_process H c t hs Q)"
    by (rule ri_weak_equiv_trans, fact ew, rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact terminal)
  show ?thesis by (rule exI[where x=Q], rule conjI, fact body, rule conjI, fact terminal, fact related)
qed


section \<open>Lock Replay\<close>

(* Source theory: RI_RC_B_Lock_Replay (v1.1.0). Original body follows. *)

lemma ri_rc_b_gate_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pw: "ri_proc_wf G T P"
    and rows: "\<forall>j\<in>set (h # hs). G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and gm: "G (c h) = Some K" and bf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body A"
  shows "ri_red k G T
    (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (RIPNIn (t h) b K Body))
    (RIPPar (ri_pack_outputs c t hs) (RIPPar A P))"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?L = "RIPNOut (t h) (c h) :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b K Body"
  have ch: "G (t h) = Some RINameKind" using rows by simp
  have local_edge: "ri_red k G T (RIPPar ?L ?Gate) A"
    by (rule ri_red.Prim, rule ri_prim.NCom, fact ch, fact gm, fact bf, fact graph)
  note parts = ri_completion_wf_par_components[OF ri_red_source[OF local_edge]]
  note fin = ri_proc_wf_finite[OF pw]
  have tail_rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None" using rows by simp
  have fw: "ri_proc_wf G T ?F" by (rule ri_pack_outputs_wf, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact tail_rows)
  have fp: "ri_proc_wf G T (RIPPar ?F P)" by (rule ri_colour_par_wf, fact fw, fact pw)
  have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
  have pre: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) ?Gate) (RIPPar (RIPPar ?L ?Gate) (RIPPar ?F P))"
    unfolding ri_pack_outputs.simps by (rule ri_pack_acquire_shuffle, fact parts[THEN conjunct1], fact fw, fact pw, fact parts[THEN conjunct2])
  have edge: "ri_red k G T (RIPPar (RIPPar ?L ?Gate) (RIPPar ?F P)) (RIPPar A (RIPPar ?F P))"
    by (rule ri_red.ActLeft, fact local_edge, fact fp)
  have post: "ri_sc G T (RIPPar A (RIPPar ?F P)) (RIPPar ?F (RIPPar A P))"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact aw, fact fw, fact pw,
        rule ri_sc.SCTrans, rule ri_sc_par_left, rule ri_sc_par_comm_wf, fact aw, fact fw, fact pw,
        rule ri_sc_par_assoc_wf, fact fw, fact aw, fact pw)
  show ?thesis by (rule ri_red.RedCong, fact pre, fact edge, fact post)
qed

lemma ri_rc_b_restrict_star_forward:
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and path: "ri_red_star k (ri_pack_open_env J H c hs) T P Q"
  shows "ri_red_star k J T (ri_pack_restrict H c hs P) (ri_pack_restrict H c hs Q)"
  using path
proof (induction rule: rtranclp_induct)
  case base show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step A B)
  have edge: "ri_red k J T (ri_pack_restrict H c hs A) (ri_pack_restrict H c hs B)"
    by (rule ri_pack_restrict_red_forward, fact fj, fact ft, fact dist, fact inj, fact dis, fact decl, fact step.hyps(2))
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, fact step.IH, fact edge)
qed

text \<open>Source success is a constructive replay. Even if there are no
  acquisitions, the final lock reception is a genuine reduction, so an
  initial SC presentation can be transported into that edge.\<close>
theorem ri_rc_b_locked_source_replay:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes le: "L = ri_pack_open_env J H c hs"
    and fj: "finite (dom J)" and ft: "finite (dom T)"
    and dc: "distinct hs" and ic: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>j\<in>set hs. H j \<noteq> None"
    and plan: "ri_pack_acquire_plan L T c t rs Z (RIPNIn (t h) b K Body)"
    and pw: "ri_proc_wf L T P"
    and rows: "\<forall>j\<in>set (h # hs). L (t j) = Some RINameKind \<and> L (c j) \<noteq> None"
    and sub: "set rs \<subseteq> set hs"
    and gm: "L (c h) = Some K" and bf: "b \<notin> dom L"
    and graph: "ri_proc_subst (L(b := Some K)) T L T (id(b := c h)) RI_X Body A"
    and pre: "ri_sc J T S (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z))"
  shows "ri_red_star k J T S (ri_pack_process H c t hs (RIPPar A P))"
proof -
  let ?F = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b K Body"
  let ?Start = "ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) Z)"
  let ?End = "ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) ?Gate)"
  have sub0: "set rs \<subseteq> set (h # hs)" using sub by auto
  have acq: "ri_red_star k L T (RIPPar (RIPPar ?F P) Z) (RIPPar (RIPPar ?F P) ?Gate)"
    by (rule ri_pack_acquire_plan_run, fact plan, fact pw, fact rows, fact sub0)
  have opened_edge: "ri_red k L T (RIPPar (RIPPar ?F P) ?Gate) (RIPPar (ri_pack_outputs c t hs) (RIPPar A P))"
    by (rule ri_rc_b_gate_forward, fact pw, fact rows, fact gm, fact bf, fact graph)
  have run: "ri_red_star k J T ?Start ?End"
    by (rule ri_rc_b_restrict_star_forward, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact acq[unfolded le])
  have edge: "ri_red k J T ?End (ri_pack_process H c t hs (RIPPar A P))" unfolding ri_pack_process_def
    by (rule ri_pack_restrict_red_forward, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact opened_edge[unfolded le])
  from ri_rc_b_star_from_sc[OF pre run] obtain W where wrun: "ri_red_star k J T S W"
    and sc: "ri_sc J T W ?End" by (elim exE conjE)
  have final_edge: "ri_red k J T W (ri_pack_process H c t hs (RIPPar A P))"
    by (rule ri_red.RedCong, fact sc, fact edge, rule ri_sc.SCRef, rule ri_red_subject, fact edge)
  show ?thesis by (rule rtranclp.rtrancl_into_rtrancl, fact wrun, fact final_edge)
qed

text \<open>Discharge a fresh public lock from the terminal EWBC edge by
  an exact restriction context and vacuous restriction SC. This does
  not assume EWBC strengthening or administrative contraction.\<close>
lemma ri_rc_b_ewbc_drop_lock:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ew: "ri_ewbc k (J(l := Some K)) T P Q"
    and pw: "ri_proc_wf J T P" and qw: "ri_proc_wf J T Q"
    and lf: "l \<notin> dom J"
  shows "ri_ewbc k J T P Q"
proof -
  note fin = ri_proc_wf_finite[OF pw]
  have closed: "ri_ewbc k J T (RIPNew l K P) (RIPNew l K Q)"
    by (rule ri_pack_ewbc_public_new, fact ew, fact lf, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  have lp: "ri_sc J T (RIPNew l K P) P" by (rule ri_sc_vacuous_new, fact pw, fact lf)
  have rq: "ri_sc J T (RIPNew l K Q) Q" by (rule ri_sc_vacuous_new, fact qw, fact lf)
  show ?thesis by (rule ri_pack_ewbc_sc_replace, fact closed, fact lp, fact rq)
qed


section \<open>Supplied Matching\<close>

(* Source theory: RI_RC_B_Supplied_Matching (v1.1.0). Original body follows. *)

lemma ri_rc_b_off_index_outputs:
  assumes fresh: "h \<notin> set hs"
  shows "ri_pack_outputs (c(h := l)) (t(h := l)) hs = (ri_pack_outputs c t hs :: 'd::fs ri_proc)"
  using fresh by (induction hs) auto

lemma ri_rc_b_off_index_restrict:
  assumes fresh: "h \<notin> set hs"
  shows "ri_pack_restrict H (c(h := l)) hs P = ri_pack_restrict H c hs P"
  using fresh by (induction hs) auto

lemma ri_rc_b_off_index_open:
  assumes fresh: "h \<notin> set hs"
  shows "ri_pack_open_env J H (c(h := l)) hs = ri_pack_open_env J H c hs"
  using fresh by (induction hs arbitrary: J) auto

lemma ri_rc_b_off_index_process:
  assumes fresh: "h \<notin> set hs"
  shows "ri_pack_process H (c(h := l)) (t(h := l)) hs P = ri_pack_process H c t hs P"
  unfolding ri_pack_process_def ri_rc_b_off_index_outputs[OF fresh] ri_rc_b_off_index_restrict[OF fresh] by (rule refl)

lemma ri_rc_b_open_ext:
  assumes dis: "c ` set hs \<inter> dom J = {}"
  shows "ri_ctx_extends J (ri_pack_open_env J H c hs)"
  unfolding ri_ctx_extends_def
proof (intro allI impI)
  fix a K assume row: "J a = Some K"
  have mem: "a \<in> dom J" by (rule domI, fact row)
  have outside: "a \<notin> c ` set hs" using mem dis by blast
  show "ri_pack_open_env J H c hs a = Some K" by (rule trans, rule ri_pack_open_outside, fact outside, fact row)
qed

lemma ri_rc_b_public_plan_layout:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes le: "L = ri_pack_open_env J H c hs"
    and aw: "ri_proc_wf L T A"
    and rows: "\<forall>j\<in>set hs. L (t j) = Some RINameKind \<and> L (c j) \<noteq> None"
    and dis: "c ` set hs \<inter> dom J = {}"
    and tr: "t ` set hs \<subseteq> dom J"
  shows "\<exists>Z. ri_pack_acquire_plan L T c t hs Z A \<and> ri_proc_wf J T Z \<and> ri_proc_wf L T Z"
proof -
  have sep: "c ` set hs \<inter> t ` set hs = {}" using dis tr by blast
  from ri_rc_b_acquisition_plan_total[OF aw rows sep] obtain Z where plan: "ri_pack_acquire_plan L T c t hs Z A"
    and zw: "ri_proc_wf L T Z" and bound: "ri_proc_names Z \<subseteq> (ri_proc_names A - c ` set hs) \<union> t ` set hs" by (elim exE conjE)
  have ext: "ri_ctx_extends J L" unfolding le by (rule ri_rc_b_open_ext, fact dis)
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have zn: "ri_proc_names Z \<inter> c ` set hs = {}" using bound sep by blast
  have sub: "ri_proc_names Z \<subseteq> dom J"
  proof (rule subsetI)
    fix a assume mem: "a \<in> ri_proc_names Z"
    have absent: "a \<notin> c ` set hs" using mem zn by blast
    have eq: "L a = J a" unfolding le by (rule ri_pack_open_outside, fact absent)
    have at: "a \<in> dom L" by (rule subsetD[OF ri_proc_wf_names[OF zw] mem])
    from at obtain K where lookup: "L a = Some K" unfolding dom_def by blast
    have lookup_public: "J a = Some K" by (fact lookup[unfolded eq])
    show "a \<in> dom J" by (rule domI, fact lookup_public)
  qed
  have pub: "ri_proc_wf J T Z" by (rule ri_proc_wf_strengthen, fact zw, fact ext, fact tex, fact sub, rule ri_proc_wf_vars, fact zw)
  show ?thesis by (rule exI[where x=Z], rule conjI, fact plan, rule conjI, fact pub, fact zw)
qed

lemma ri_rc_b_outer_observer_sc:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes le: "L = ri_pack_open_env J H c hs"
    and fj: "finite (dom J)" and ft: "finite (dom T)"
    and dc: "distinct hs" and ic: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>j\<in>set hs. H j \<noteq> None"
    and zw: "ri_proc_wf J T Z" and lw: "ri_proc_wf J T (RIPNOut (t h) (c h))"
    and pw: "ri_proc_wf L T P" and fw: "ri_proc_wf L T (ri_pack_outputs c t hs)"
  shows "ri_sc J T (RIPPar Z (RIPPar (RIPNOut (t h) (c h)) (ri_pack_process H c t hs P)))
     (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z))"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?O = "RIPNOut (t h) (c h) :: 'd ri_proc"
  let ?W = "RIPPar ?F P"
  let ?R = "ri_pack_restrict H c hs"
  have ext: "ri_ctx_extends J L" unfolding le by (rule ri_rc_b_open_ext, fact dis)
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have fl: "finite (dom L)" by (rule ri_proc_wf_finite[THEN conjunct1], fact pw)
  have zo: "ri_proc_wf L T Z" by (rule ri_proc_wf_weaken, fact zw, fact fl, fact ft, fact ext, fact tex)
  have lo: "ri_proc_wf L T ?O" by (rule ri_proc_wf_weaken, fact lw, fact fl, fact ft, fact ext, fact tex)
  have ww: "ri_proc_wf L T ?W" by (rule ri_colour_par_wf, fact fw, fact pw)
  have ow: "ri_proc_wf L T (RIPPar ?O ?W)" by (rule ri_colour_par_wf, fact lo, fact ww)
  have first: "ri_sc J T (RIPPar ?O (?R ?W)) (?R (RIPPar ?O ?W))"
    by (rule ri_pack_restrict_public_par, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact lw, fact ww[unfolded le])
  have second: "ri_sc J T (RIPPar Z (?R (RIPPar ?O ?W))) (?R (RIPPar Z (RIPPar ?O ?W)))"
    by (rule ri_pack_restrict_public_par, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact zw, fact ow[unfolded le])
  have shuffle: "ri_sc L T (RIPPar Z (RIPPar ?O ?W)) (RIPPar (RIPPar (RIPPar ?O ?F) P) Z)"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact zo, fact ow,
        rule ri_sc_par_left, rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact lo, fact fw, fact pw, fact zo)
  have third: "ri_sc J T (?R (RIPPar Z (RIPPar ?O ?W))) (?R (RIPPar (RIPPar (RIPPar ?O ?F) P) Z))"
    by (rule ri_pack_restrict_sc, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact shuffle[unfolded le])
  show ?thesis unfolding ri_pack_process_def ri_pack_outputs.simps
    by (rule ri_sc.SCTrans, rule ri_sc_par_right, fact zw, fact first, rule ri_sc.SCTrans, fact second, fact third)
qed

text \<open>General supplied challenge matching. The provider continuation may
  use arbitrary chart coordinates; it is not required to be public. The
  auxiliary packet index is outside the actual handle enumeration. The
  lock is introduced in a fresh public extension and removed only after
  the two terminal Packs have been recovered.\<close>
theorem ri_rc_b_supplied_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and aw: "ri_proc_wf (ri_chart_env G H c) T A"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar A P)) X"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar A Q)) Z \<and> ri_pack_candidate k G H T X Z"
proof -
  let ?E = "ri_chart_env G H c"
  from ri_pack_trigger_exists[OF cp, where Q=Q] obtain t where tok: "ri_pack_trigger_ok G H c P Q t" by (elim exE)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  from ri_pack_handle_enum[OF fh] obtain hs where dc: "distinct hs" and sets: "set hs = dom H" by (elim exE conjE)
  let ?J = "ri_pack_env G H t"
  let ?OldOpen = "ri_pack_open_env ?J H c hs"
  let ?Pack = "ri_pack_process H c t hs"
  note lay = ri_pack_open_layout[OF cp tok dc sets]
  have tc: "ri_chart_ok ?E H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  have ew: "ri_ewbc k ?J T (?Pack P) (?Pack Q)"
    by (rule ri_pack_candidate_at, fact rel, fact cp, fact cq, rule refl, rule refl, fact tok, fact dc, fact sets)
  from ri_subst_fresh_decl[OF lay(6)] obtain l where lf: "l \<notin> dom ?OldOpen" by (elim exE)
  from ri_subst_fresh_decl[OF fh] obtain h where hf0: "h \<notin> dom H" by (elim exE)
  have hf: "h \<notin> set hs" unfolding sets by (fact hf0)
  let ?c = "c(h := l)"
  let ?t = "t(h := l)"
  let ?PublicLock = "?J(l := Some RINameKind)"
  let ?L = "ri_pack_open_env ?PublicLock H ?c hs"
  let ?O = "RIPNOut l l :: 'd ri_proc"
  let ?F = "ri_pack_outputs ?c ?t hs :: 'd ri_proc"
  let ?PackAux = "ri_pack_process H ?c ?t hs"
  have oldc: "\<And>j. j \<in> set hs \<Longrightarrow> ?c j = c j" using hf by auto
  have oldt: "\<And>j. j \<in> set hs \<Longrightarrow> ?t j = t j" using hf by auto
  have ci: "?c ` set hs = c ` set hs" by (rule image_cong, rule refl, rule oldc, assumption)
  have ti: "?t ` set hs = t ` set hs" by (rule image_cong, rule refl, rule oldt, assumption)
  have clo: "l \<notin> c ` set hs" using lf lay(8) by (auto simp: dom_def)
  have tlo: "l \<notin> t ` set hs" using lf lay(8) by (auto simp: dom_def)
  have jext: "ri_ctx_extends ?J ?OldOpen"
    by (rule ri_rc_b_open_ext[where J="?J" and H=H and c=c and hs=hs], fact lay(4))
  have lj: "l \<notin> dom ?J" using jext lf unfolding ri_ctx_extends_def dom_def by blast
  have le: "l \<notin> dom ?E" using lay(7) lf unfolding ri_ctx_extends_def dom_def by blast
  have off_open: "?L = ri_pack_open_env ?PublicLock H c hs"
    by (rule ri_rc_b_off_index_open[where h=h and hs=hs and c=c and l=l and J="?PublicLock" and H=H], fact hf)
  have update_open: "ri_pack_open_env ?PublicLock H c hs = ?OldOpen(l := Some RINameKind)"
    by (rule ri_pack_open_update_outside[where n=l and c=c and hs=hs and J="?J" and H=H and K=RINameKind], fact clo)
  have lenv: "?L = ?OldOpen(l := Some RINameKind)" by (rule trans[OF off_open update_open])
  have pack_eq: "\<And>R. ?PackAux R = ?Pack R" by (rule ri_rc_b_off_index_process, fact hf)
  have fj: "finite (dom ?PublicLock)" by (rule ri_ctx_update_finite, fact lay(1))
  have fl: "finite (dom ?L)" unfolding lenv by (rule ri_ctx_update_finite, fact lay(6))
  have ft: "finite (dom T)" by (fact lay(2))
  have ic: "inj_on ?c (set hs)" using lay(3) oldc unfolding inj_on_def by metis
  have dis: "?c ` set hs \<inter> dom ?PublicLock = {}" unfolding ci ri_scope_dom_update using clo lay(4) by blast
  have pub: "?t h \<in> dom ?PublicLock" by simp
  have old_trigger_dom: "t ` set hs \<subseteq> dom ?J"
    unfolding ri_pack_env_dom sets by blast
  have public_lock_ext: "ri_ctx_extends ?J ?PublicLock"
    by (rule ri_ctx_fresh_extend, fact lj)
  have public_lock_dom: "dom ?J \<subseteq> dom ?PublicLock"
    by (rule ri_ctx_extension_domain, fact public_lock_ext)
  have old_trigger_big: "t ` set hs \<subseteq> dom ?PublicLock"
    by (rule subset_trans, fact old_trigger_dom, fact public_lock_dom)
  have tsub: "?t ` set hs \<subseteq> dom ?PublicLock"
    unfolding ti by (fact old_trigger_big)
  have rows0: "\<forall>j\<in>set hs. ?L (?t j) = Some RINameKind \<and> ?L (?c j) \<noteq> None"
  proof (rule ballI)
    fix j assume jm: "j \<in> set hs"
    have tj: "?t j = t j" by (rule oldt, fact jm)
    have cj: "?c j = c j" by (rule oldc, fact jm)
    have tl: "t j \<noteq> l" using jm tlo by blast
    have cl: "c j \<noteq> l" using jm clo by blast
    have row: "?OldOpen (t j) = Some RINameKind \<and> ?OldOpen (c j) \<noteq> None"
      by (rule bspec[OF lay(8) jm])
    show "?L (?t j) = Some RINameKind \<and> ?L (?c j) \<noteq> None"
      unfolding lenv tj cj using row tl cl by (simp add: fun_upd_apply)
  qed
  have gm: "?L (?c h) = Some RINameKind" unfolding lenv by simp
  have ch: "?L (?t h) = Some RINameKind" unfolding lenv by simp
  have rows: "\<forall>j\<in>set (h # hs). ?L (?t j) = Some RINameKind \<and> ?L (?c j) \<noteq> None"
    using rows0 gm ch by simp
  have it: "inj_on ?t (set (h # hs))"
    using tok hf tlo unfolding ri_pack_trigger_ok_def sets[symmetric] inj_on_def by auto
  have dt: "distinct (h # hs)" using dc hf by simp
  have ee: "ri_ctx_extends ?E ?L" using lay(7) lf unfolding lenv ri_ctx_extends_def dom_def by auto
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have pl: "ri_proc_wf ?L T P" by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cp, fact fl, fact ft, fact ee, fact tex)
  have ql: "ri_proc_wf ?L T Q" by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cq, fact fl, fact ft, fact ee, fact tex)
  have al: "ri_proc_wf ?L T A" by (rule ri_proc_wf_weaken, fact aw, fact fl, fact ft, fact ee, fact tex)
  from ri_subst_fresh_decl[OF fl] obtain b where bf: "b \<notin> dom ?L" by (elim exE)
  from ri_rc_b_abstract_name[OF al gm bf] obtain Body where
    graph: "ri_proc_subst (?L(b := Some RINameKind)) T ?L T (id(b := ?c h)) RI_X Body A" .
  let ?Gate = "RIPNIn (?t h) b RINameKind Body"
  have gw: "ri_proc_wf ?L T ?Gate" by (rule ri_proc_wf.WFNIn, fact fl, fact ft, fact ch, fact bf, rule ri_proc_subst_source, fact graph)
  from ri_rc_b_public_plan_layout[where J="?PublicLock" and H=H and c="?c" and hs=hs and L="?L" and t="?t", OF refl gw rows0 dis tsub]
  obtain Z where plan: "ri_pack_acquire_plan ?L T ?c ?t hs Z ?Gate" and zj: "ri_proc_wf ?PublicLock T Z"
    and zl: "ri_proc_wf ?L T Z" by (elim exE conjE)
  have lw: "ri_proc_wf ?PublicLock T ?O" by (rule ri_proc_wf.WFNOut, fact fj, fact ft, rule fun_upd_same, rule fun_upd_same)
  have lw': "ri_proc_wf ?PublicLock T (RIPNOut (?t h) (?c h))" by (simp only: fun_upd_same lw)
  have fw: "ri_proc_wf ?L T ?F" by (rule ri_pack_outputs_wf, fact fl, fact ft, fact rows0)
  have ffull: "ri_proc_wf ?L T (ri_pack_outputs ?c ?t (h # hs))" by (rule ri_pack_outputs_wf, fact fl, fact ft, fact rows)
  have wq: "ri_proc_wf ?L T (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) Q) Z)"
    by (rule ri_colour_par_wf, rule ri_colour_par_wf, fact ffull, fact ql, fact zl)
  have pre_p: "ri_sc ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P)))
    (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) P) Z))"
  proof -
    note s = ri_rc_b_outer_observer_sc[where L="?L", OF refl fj ft dc ic dis lay(5) zj lw' pl fw]
    show ?thesis using s by (simp only: fun_upd_same pack_eq)
  qed
  have pre_q: "ri_sc ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack Q)))
    (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) Q) Z))"
  proof -
    note s = ri_rc_b_outer_observer_sc[where L="?L", OF refl fj ft dc ic dis lay(5) zj lw' ql fw]
    show ?thesis using s by (simp only: fun_upd_same pack_eq)
  qed
  have ew1: "ri_ewbc k ?PublicLock T (?Pack P) (?Pack Q)"
    by (rule ri_ewbc_public_extension, fact ew, fact fj, rule ri_ctx_fresh_extend, fact lj)
  have start: "ri_ewbc k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) (RIPPar Z (RIPPar ?O (?Pack Q)))"
    by (rule ri_pack_ewbc_public_par, rule ri_pack_ewbc_public_par, fact ew1, fact lw, fact zj)
  have replay: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) (?Pack (RIPPar A P))"
  proof -
    have r: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) (?PackAux (RIPPar A P))"
      by (rule ri_rc_b_locked_source_replay[where L="?L" and h=h and rs=hs and K=RINameKind],
          rule refl, fact fj, fact ft, fact dc, fact ic, fact dis, fact lay(5), fact plan, fact pl, fact rows,
          rule subset_refl, fact gm, fact bf, fact graph, fact pre_p)
    show ?thesis by (fact r[unfolded pack_eq])
  qed
  have ca: "ri_config_rep G H T c A" by (rule ri_causal_rep_from_wf, fact cp, fact aw)
  have cap: "ri_config_rep G H T c (RIPPar A P)" by (rule ri_cpar_rep, fact ca, fact cp)
  have caq: "ri_config_rep G H T c (RIPPar A Q)" by (rule ri_cpar_rep, fact ca, fact cq)
  from ri_sem_tau_rep[OF cap, THEN iffD1, OF attack] obtain P1 where body_attack: "ri_red k ?E T (RIPPar A P) P1"
    and xx: "X = ri_config_class G H T c P1" by (elim exE conjE)
  have cp1: "ri_config_rep G H T c P1" by (rule ri_cpar_red_rep, fact cap, fact body_attack)
  have tok_a: "ri_pack_trigger_ok G H c (RIPPar A P) (RIPPar A Q) t" by (rule ri_pack_trigger_chart[OF cap caq, THEN iffD2], fact tc)
  have body_packed: "ri_red k ?J T (?Pack (RIPPar A P)) (?Pack P1)"
    by (rule ri_pack_tau_forward, fact cap, fact tok_a, fact dc, fact sets, fact body_attack)
  have edge: "ri_red k ?PublicLock T (?Pack (RIPPar A P)) (?Pack P1)"
    by (rule ri_red_weaken, fact body_packed, fact fj, fact ft, rule ri_ctx_fresh_extend, fact lj, fact tex)
  have source: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) (?Pack P1)"
    by (rule rtranclp.rtrancl_into_rtrancl, fact replay, fact edge)
  from ri_weak_equiv_star[OF start source] obtain V where defend: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack Q))) V"
    and end_ew: "ri_ewbc k ?PublicLock T (?Pack P1) V" by (elim exE conjE)
  have tok_p1: "ri_pack_trigger_ok G H c P1 P1 t" by (rule ri_pack_trigger_chart[OF cp1 cp1, THEN iffD2], fact tc)
  have p1w: "ri_proc_wf ?J T (?Pack P1)" by (rule ri_pack_process_wf, fact cp1, fact tok_p1, fact dc, fact sets)
  have uf0: "l \<notin> ri_proc_names (?Pack P1)" using ri_proc_wf_names[OF p1w] lj by blast
  have uf: "?t h \<notin> ri_proc_names (?Pack P1)" unfolding fun_upd_same by (fact uf0)
  have tn: "t ` set hs \<inter> dom ?E = {}" using tc unfolding ri_chart_ok_def sets by blast
  have qnames: "ri_proc_names Q \<subseteq> dom ?E" by (rule ri_proc_wf_names, rule ri_config_rep_proc, fact cq)
  have anames: "ri_proc_names A \<subseteq> dom ?E" by (rule ri_proc_wf_names, fact aw)
  have full_triggers: "?t ` set (h # hs) = insert l (t ` set hs)"
    by (simp only: list.set image_insert fun_upd_same ti)
  have qfresh: "?t ` set (h # hs) \<inter> ri_proc_names Q = {}"
    unfolding full_triggers using tn le qnames by blast
  have af: "?t ` set hs \<inter> ri_proc_names A = {}" unfolding ti using tn anames by blast
  have pre: "ri_sc ?PublicLock T (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) Q) Z))
    (RIPPar Z (RIPPar ?O (?Pack Q)))" by (rule ri_sc.SCSym, fact pre_q)
  have reflected: "\<exists>Q1. ri_red_star k ?L T (RIPPar A Q) Q1 \<and>
    ri_sc ?PublicLock T (?PackAux Q1) V \<and> ri_ewbc k ?PublicLock T (?Pack P1) (?PackAux Q1)"
    by (rule ri_rc_b_locked_outer_repack[where L="?L" and h=h and rs=hs and K=RINameKind],
        rule refl, fact fj, fact ft, fact dc, fact ic, fact dis, fact lay(5), fact pub,
        fact plan, fact ql, fact wq, fact rows, fact qfresh, fact it, fact dt, rule subset_refl,
        fact gm, fact bf, fact graph, fact pre, fact defend, fact end_ew, fact uf, fact af)
  from reflected obtain Q1 where run: "ri_red_star k ?L T (RIPPar A Q) Q1"
    and end1: "ri_ewbc k ?PublicLock T (?Pack P1) (?Pack Q1)" unfolding pack_eq by (elim exE conjE)
  have ns: "ri_proc_names (RIPPar A Q) \<subseteq> dom ?E" unfolding ri_names_par using anames qnames by blast
  have raw: "ri_red_star k ?E T (RIPPar A Q) Q1" by (rule ri_red_star_strengthen_names, fact run, fact ee, fact ns)
  have cq1: "ri_config_rep G H T c Q1" by (rule ri_cpar_star_rep, fact caq, fact raw)
  have tok1: "ri_pack_trigger_ok G H c P1 Q1 t" by (rule ri_pack_trigger_chart[OF cp1 cq1, THEN iffD2], fact tc)
  have tok_q1: "ri_pack_trigger_ok G H c Q1 Q1 t" by (rule ri_pack_trigger_chart[OF cq1 cq1, THEN iffD2], fact tc)
  have q1w: "ri_proc_wf ?J T (?Pack Q1)" by (rule ri_pack_process_wf, fact cq1, fact tok_q1, fact dc, fact sets)
  have final: "ri_ewbc k ?J T (?Pack P1) (?Pack Q1)" by (rule ri_rc_b_ewbc_drop_lock, fact end1, fact p1w, fact q1w, fact lj)
  let ?Z = "ri_config_class G H T c Q1"
  have sem: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar A Q)) ?Z"
    by (rule ri_sem_tau_star_rep[OF caq, THEN iffD2], rule exI[where x=Q1], rule conjI, fact raw, rule refl)
  have pack: "ri_pack_candidate k G H T X ?Z" unfolding ri_pack_candidate_def
    by (rule exI[where x=c], rule exI[where x=P1], rule exI[where x=Q1], rule exI[where x=t], rule exI[where x=hs],
        rule conjI, fact cp1, rule conjI, fact cq1, rule conjI, fact xx, rule conjI, rule refl,
        rule conjI, fact tok1, rule conjI, fact dc, rule conjI, fact sets, fact final)
  show ?thesis by (rule exI[where x="?Z"], rule conjI, fact sem, fact pack)
qed


section \<open>Input Fields\<close>

(* Source theory: RI_RC_B_Input_Fields (v1.1.0). Original body follows. *)

lemma ri_rc_b_known_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c P) u K C"
    and decl: "ri_ref_kind G H w = Some K"
  shows "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and>
    ri_known_challenge G H T u w K (ri_config_class G H T c Q) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_pack_candidate k G H T A Z"
proof -
  let ?S = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c w) :: 'd ri_proc"
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have packet: "ri_config_rep G H T c (RIPPar ?S P)"
    by (rule ri_known_challenge_rep_wf, fact cp, fact chan, fact decl)
  have sw: "ri_proc_wf (ri_chart_env G H c) T ?S"
    by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_config_rep_proc, fact packet)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  from ri_known_receive_res_exists_unique[OF cc decl] obtain A where recv_at: "ri_known_receive_res G H T K w C A" by blast
  have chp0: "ri_known_challenge G H T u w K (ri_config_class G H T c P)
    (ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) P))"
    by (rule ri_known_challengeI, fact cp, fact chan, fact decl)
  have chq0: "ri_known_challenge G H T u w K (ri_config_class G H T c Q)
    (ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) Q))"
    by (rule ri_known_challengeI, fact cq, fact chan, fact decl)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S P)) A"
    by (rule ri_known_challenge_completion, fact step_at, fact recv_at, fact chp0)
  from ri_rc_b_supplied_match[OF rel cp cq sw attack] obtain Z where
    run_at: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S Q)) Z"
    and rr: "ri_pack_candidate k G H T A Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=A], rule exI[where x="ri_config_class G H T c (RIPPar ?S Q)"], rule exI[where x=Z],
    rule conjI, fact recv_at, rule conjI, fact chq0, rule conjI, fact run_at, fact rr)
qed

theorem ri_rc_b_demand_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and step_at: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d A"
    and pay: "ri_sem_supply_ok G H T d v"
  shows "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
    ri_demand_challenge G H T d v (ri_config_class G H T c Q) C \<and>
    ri_sem_tau_star k G H T C Z \<and> ri_pack_candidate k G H T B Z"
proof -
  have dem: "ri_sem_demand_ok G H T d" by (fact step_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have fd: "finite (dom d)" by (fact dem[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  from ri_sem_provider_enum[OF fd] obtain zs where dist: "distinct zs" and enum_at: "set zs = dom d" by (elim exE conjE)
  let ?S = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  note fin = ri_world_finite_parts[OF world_at]
  have cs: "ri_config_rep G H T c ?S"
    by (rule ri_sem_provider_rep, fact world_at, rule ri_config_rep_chart, fact cp, fact dem, fact pay, fact enum_at)
  have sw: "ri_proc_wf (ri_chart_env G H c) T ?S" by (rule ri_config_rep_proc, fact cs)
  from ri_sem_demand_class_step_rep[OF cp dem, THEN iffD1, OF step_at] obtain W where
    raw: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) W"
    and aeq: "A = ri_config_class G H (ri_sem_demand_target G H T d) c W" by (elim exE conjE)
  have cw: "ri_config_rep G H (ri_sem_demand_target G H T d) c W" by (rule ri_sem_demand_endpoint, fact cp, fact dem, fact raw)
  have ac: "A \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)" unfolding aeq by (rule ri_config_class_member, fact cw)
  from ri_sem_discharge_total[OF world_at dem pay ac] obtain B where dis: "ri_sem_discharge G H T d v A B" by (elim exE)
  have chp: "ri_demand_challenge G H T d v (ri_config_class G H T c P) (ri_config_class G H T c (RIPPar ?S P))"
    by (rule ri_demand_challengeI, fact cp, fact dem, fact pay, fact dist, fact enum_at)
  have chq: "ri_demand_challenge G H T d v (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?S Q))"
    by (rule ri_demand_challengeI, fact cq, fact dem, fact pay, fact dist, fact enum_at)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S P)) B"
    by (rule ri_demand_challenge_completion, fact step_at, fact dis, fact chp)
  from ri_rc_b_supplied_match[OF rel cp cq sw attack] obtain Z where
    run_at: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S Q)) Z" and rr: "ri_pack_candidate k G H T B Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=B], rule exI[where x="ri_config_class G H T c (RIPPar ?S Q)"], rule exI[where x=Z],
    rule conjI, fact dis, rule conjI, fact chq, rule conjI, fact run_at, fact rr)
qed

theorem ri_rc_b_fresh_match_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c (P)) u K C"
    and df: "d \<notin> dom G"
  shows "\<exists>A B Z. ri_fresh_receive G H T K C A \<and>
    ri_fresh_challenge G H T u d K (ri_config_class G H T c (Q)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_pack_candidate k G H T A Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?a = "ri_realize_ref c u"
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have um: "u \<in> ri_refs G H" by (fact step_at[unfolded ri_nin_res_step_def, THEN conjunct1])
  from ri_nin_res_step_rep[OF cp um, THEN iffD1, OF step_at] obtain n X where
    raw: "ri_lts k ?E T P (RIANIn ?a n K) X"
    and ce: "C = ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c X)" by (elim exE conjE)
  have cx: "ri_config_rep (G(n := Some K)) H T c X" by (rule ri_nin_raw_open_at(1), fact cp, fact raw)
  have nf: "n \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact cp, fact raw)
  have open_at: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c X)"
    unfolding ce by (rule ri_nin_raw_open_at(3), fact cp, fact raw)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  have aux: "\<exists>e. e \<notin> {} \<and> e \<notin> dom ?E \<and> e \<noteq> n \<and> ri_lts k (?E(e := Some K)) T P (RIANIn ?a n K) X"
    by (rule ri_lts_nin_auxiliary_name, fact raw, simp)
  from aux obtain e where ef: "e \<notin> dom ?E" and en: "e \<noteq> n" by (elim exE conjE)
  let ?J = "G(e := Some K)"
  let ?D = "?E(e := Some K)"
  let ?S = "RIPNOut ?a e :: 'd ri_proc"
  have efg: "e \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact ef)
  have env: "ri_chart_env ?J H c = ?D" by (rule ri_chart_public_single_env, fact ef)
  from ri_fresh_receive_subst[OF cx nf ef] obtain W where
    graph: "ri_proc_subst (?E(n := Some K)) T ?D T (id(n := e)) RI_X X W"
    and cw: "ri_config_rep ?J H T c W"
    and closed_eq: "ri_config_class G H T c (RIPNew n K X) = ri_config_class G H T c (RIPNew e K W)"
    by (elim exE conjE)
  have ne: "n \<noteq> e" by (rule not_sym, fact en)
  have raw_big: "ri_lts k ?D T P (RIANIn ?a n K) X"
    by (rule ri_causal_fresh_input_graph_open(1), fact raw, fact ef, fact ne, fact graph)
  have graph_big: "ri_proc_subst (?D(n := Some K)) T ?D T (id(n := e)) RI_X X W"
    by (rule ri_causal_fresh_input_graph_open(2), fact raw, fact ef, fact ne, fact graph)
  have decl: "?D e = Some K" by simp
  have red: "ri_red k ?D T (RIPPar ?S P) W"
    by (rule ri_lts_nin_full_red, fact raw_big, fact decl, fact graph_big)
  have cpj: "ri_config_rep ?J H T c P" by (rule ri_causal_public_open_rep(1), fact cp, fact ef)
  have cqj: "ri_config_rep ?J H T c Q" by (rule ri_causal_public_open_rep(1), fact cq, fact ef)
  have px: "ri_public_extension G H T ?J (ri_config_class G H T c P) (ri_config_class ?J H T c P)"
    by (rule ri_causal_public_open_rep(2), fact cp, fact ef)
  have qx: "ri_public_extension G H T ?J (ri_config_class G H T c Q) (ri_config_class ?J H T c Q)"
    by (rule ri_causal_public_open_rep(2), fact cq, fact ef)
  have mon: "ri_nwss_mon_at (ri_pack_candidate k) G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_pack_candidate_mon, fact rel)
  have relj: "ri_pack_candidate k ?J H T (ri_config_class ?J H T c P) (ri_config_class ?J H T c Q)"
    using mon px qx unfolding ri_nwss_mon_at_def by blast
  have cs: "ri_config_rep ?J H T c ?S"
    by (rule ri_causal_rep_from_wf, fact cpj, unfold env, rule ri_completion_wf_par_components[THEN conjunct1], rule ri_red_source, fact red)
  have srcp: "ri_config_rep ?J H T c (RIPPar ?S P)" by (rule ri_cpar_rep, fact cs, fact cpj)
  have srcq: "ri_config_rep ?J H T c (RIPPar ?S Q)" by (rule ri_cpar_rep, fact cs, fact cqj)
  have red_sem: "ri_red k (ri_chart_env ?J H c) T (RIPPar ?S P) W" unfolding env by (fact red)
  have attack: "ri_sem_tau k ?J H T (ri_config_class ?J H T c (RIPPar ?S P)) (ri_config_class ?J H T c W)"
    by (rule ri_sem_tau_rep[THEN iffD2], fact srcp, rule exI[where x=W], rule conjI, fact red_sem, rule refl)
  have sw: "ri_proc_wf (ri_chart_env ?J H c) T ?S" by (rule ri_config_rep_proc, fact cs)
  from ri_rc_b_supplied_match[OF relj cpj cqj sw attack] obtain Z0 where
    run: "ri_sem_tau_star k ?J H T (ri_config_class ?J H T c (RIPPar ?S Q)) Z0"
    and end_rel: "ri_pack_candidate k ?J H T (ri_config_class ?J H T c W) Z0" by (elim exE conjE)
  from ri_causal_name_close_star[OF srcq ef run] obtain Z where
    closed_run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPNew e K (RIPPar ?S Q))) Z"
    and close_z: "ri_name_close_at G H T e K Z0 Z" by (elim exE conjE)
  have close_w: "ri_name_close_at G H T e K (ri_config_class ?J H T c W) (ri_config_class G H T c (RIPNew e K W))"
    by (rule ri_name_close_atI, fact efg, fact cw)
  have final_rel: "ri_pack_candidate k G H T (ri_config_class G H T c (RIPNew e K W)) Z"
    by (rule ri_pack_candidate_public_close, fact end_rel, fact close_w, fact close_z)
  have close_x: "ri_name_close_at G H T n K (ri_config_class (G(n := Some K)) H T c X) (ri_config_class G H T c (RIPNew n K X))"
    by (rule ri_name_close_atI, fact nf, fact cx)
  have recv_n: "ri_fresh_receive G H T K C (ri_config_class G H T c (RIPNew n K X))" unfolding ri_fresh_receive_def
    by (rule conjI, fact cc, rule exI[where x=n], rule exI[where x="ri_config_class (G(n := Some K)) H T c X"], rule conjI, fact open_at, fact close_x)
  have recv_e: "ri_fresh_receive G H T K C (ri_config_class G H T c (RIPNew e K W))" by (fact recv_n[unfolded closed_eq])
  have ch_e: "ri_fresh_challenge G H T u e K (ri_config_class G H T c Q) (ri_config_class G H T c (RIPNew e K (RIPPar ?S Q)))"
    by (rule ri_fresh_challengeI, fact cq, fact chan, fact ef)
  have car_q: "ri_config_class G H T c Q \<in> ri_config_carrier G H T" by (rule ri_config_class_member, fact cq)
  from ri_fresh_challenge_exists_unique[OF car_q chan df] obtain B where
    ch_d: "ri_fresh_challenge G H T u d K (ri_config_class G H T c Q) B" by blast
  have be: "B = ri_config_class G H T c (RIPNew e K (RIPPar ?S Q))"
    by (rule ri_fresh_challenge_index_equal, fact car_q, fact ch_d, fact ch_e)
  have run_d: "ri_sem_tau_star k G H T B Z" unfolding be by (fact closed_run)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPNew e K W)"], rule exI[where x=B], rule exI[where x=Z],
    rule conjI, fact recv_e, rule conjI, fact ch_d, rule conjI, fact run_d, fact final_rel)
qed


theorem ri_pack_candidate_nin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_nin_at k (ri_pack_candidate k) G H T X Y"
proof -
  from rel obtain c P Q where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    unfolding ri_pack_candidate_def by blast
  have rel_at: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (fact rel[unfolded xx yy])
  show ?thesis unfolding ri_nwss_nin_at_def
  proof (intro allI impI conjI)
    fix u K C w
    assume step_at: "ri_nin_res_step k G H T X u K C" and decl: "ri_ref_kind G H w = Some K"
    show "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K Y B \<and>
      ri_sem_tau_star k G H T B Z \<and> ri_pack_candidate k G H T A Z"
      unfolding yy by (rule ri_rc_b_known_match, fact rel_at, fact cp, fact cq, fact step_at[unfolded xx], fact decl)
  next
    fix u K C d
    assume step_at: "ri_nin_res_step k G H T X u K C" and df: "d \<notin> dom G"
    show "\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K Y B \<and>
      ri_sem_tau_star k G H T B Z \<and> ri_pack_candidate k G H T A Z"
      unfolding yy by (rule ri_rc_b_fresh_match_rep, fact cp, fact cq, fact rel_at, fact step_at[unfolded xx], fact df)
  qed
qed

theorem ri_pack_candidate_vin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_vin_at k (ri_pack_candidate k) G H T X Y"
proof -
  from rel obtain c P Q where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    unfolding ri_pack_candidate_def by blast
  have rel_at: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)" by (fact rel[unfolded xx yy])
  show ?thesis unfolding ri_nwss_vin_at_def
  proof (intro allI impI)
    fix d A v
    assume step_at: "ri_sem_demand_class_step k G H T X d A" and pay: "ri_sem_supply_ok G H T d v"
    show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and> ri_demand_challenge G H T d v Y C \<and>
      ri_sem_tau_star k G H T C Z \<and> ri_pack_candidate k G H T B Z"
      unfolding yy by (rule ri_rc_b_demand_match, fact rel_at, fact cp, fact cq, fact step_at[unfolded xx], fact pay)
  qed
qed

end
