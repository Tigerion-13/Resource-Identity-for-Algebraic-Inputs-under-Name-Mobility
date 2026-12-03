theory RI_Pack_Acquisition_Selection
  imports RI_Pack_Input_Subject
begin

text \<open>The two ports of a trigger are read at the same occurrence.
  In particular a payload cannot be taken from a different trigger.\<close>
lemma ri_pack_output_pair:
  assumes sub: "ri_nport_public (ri_pack_outputs c t hs :: 'd::fs ri_proc) i False a"
    and obj: "ri_nport_public (ri_pack_outputs c t hs :: 'd ri_proc) i True m"
  shows "\<exists>h\<in>set hs. a = t h \<and> m = c h"
  using sub obj
proof (induction hs arbitrary: i)
  case Nil show ?case using Nil.prems by (simp add: ri_nport_public_nonout)
next
  case (Cons h hs)
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Head = "RIPNOut (t h) (c h) :: 'd ri_proc"
  have s: "ri_nport_public (RIPPar ?Head ?F) i False a"
    by (fact Cons.prems(1)[unfolded ri_pack_outputs.simps])
  have o: "ri_nport_public (RIPPar ?Head ?F) i True m"
    by (fact Cons.prems(2)[unfolded ri_pack_outputs.simps])
  from ri_nport_par_cases[OF s] show ?case
  proof (elim disjE exE conjE)
    fix j assume ix: "i = RIBLeft # j" and hsub: "ri_nport_public ?Head j False a"
    have hobj: "ri_nport_public ?Head j True m" using o unfolding ix by simp
    have aa: "a = t h" and mm: "m = c h" using hsub hobj by simp_all
    show ?thesis using aa mm by auto
  next
    fix j assume ix: "i = RIBRight # j" and ssub: "ri_nport_public ?F j False a"
    have sobj: "ri_nport_public ?F j True m" using o unfolding ix by simp
    from Cons.IH[OF ssub sobj] obtain r where hm: "r \<in> set hs" and a: "a = t r" and m: "m = c r" by (elim bexE conjE)
    show ?thesis using hm a m by auto
  qed
qed

lemma ri_pack_output_no_private:
  assumes port: "ri_nport_public (ri_pack_outputs c t hs :: 'd::fs ri_proc) i False a"
  shows "\<not> ri_leaf_shared (ri_pack_outputs c t hs :: 'd ri_proc) i i"
  using port
proof (induction hs arbitrary: i)
  case Nil show ?case using Nil.prems by (simp add: ri_nport_public_nonout)
next
  case (Cons h hs)
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Head = "RIPNOut (t h) (c h) :: 'd ri_proc"
  have s: "ri_nport_public (RIPPar ?Head ?F) i False a"
    by (fact Cons.prems[unfolded ri_pack_outputs.simps])
  from ri_nport_par_cases[OF s] show ?case
  proof (elim disjE exE conjE)
    fix j assume ix: "i = RIBLeft # j" and port: "ri_nport_public ?Head j False a"
    have no: "\<not> ri_leaf_shared ?Head j j" by (rule ri_leaf_shared_root, simp)
    show ?thesis unfolding ri_pack_outputs.simps ix by (simp only: ri_leaf_shared_left, fact no)
  next
    fix j assume ix: "i = RIBRight # j" and port: "ri_nport_public ?F j False a"
    have no: "\<not> ri_leaf_shared ?F j j" by (rule Cons.IH, fact port)
    show ?thesis unfolding ri_pack_outputs.simps ix by (simp only: ri_leaf_shared_right, fact no)
  qed
qed

text \<open>Cutting the prescribed trigger occurrence removes precisely its
  list entry (up to the original typed parallel unit). This is not
  cancellation from parallel structural equivalence.\<close>
lemma ri_pack_output_selected_cut:
  fixes G :: "'d::fs ri_nctx"
  assumes wf: "ri_proc_wf G T (ri_pack_outputs c t hs)"
    and dist: "distinct hs" and inj: "inj_on t (set hs)"
    and hm: "h \<in> set hs"
    and port: "ri_nport_public (ri_pack_outputs c t hs :: 'd ri_proc) i False (t h)"
  shows "\<exists>F0. ri_all_cut G T (ri_pack_outputs c t hs) i F0 \<and>
    ri_sc G T F0 (ri_pack_outputs c t (remove1 h hs))"
  using wf dist inj hm port
proof (induction hs arbitrary: i)
  case Nil show ?case using Nil.prems(4) by simp
next
  case (Cons r hs)
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Head = "RIPNOut (t r) (c r) :: 'd ri_proc"
  note parts = ri_completion_wf_par_components[OF Cons.prems(1)[unfolded ri_pack_outputs.simps]]
  have ow: "ri_proc_wf G T ?Head" by (fact parts[THEN conjunct1])
  have fw: "ri_proc_wf G T ?F" by (fact parts[THEN conjunct2])
  have s: "ri_nport_public (RIPPar ?Head ?F) i False (t h)"
    by (fact Cons.prems(5)[unfolded ri_pack_outputs.simps])
  from ri_nport_par_cases[OF s] show ?case
  proof (elim disjE exE conjE)
    fix j assume ix: "i = RIBLeft # j" and p: "ri_nport_public ?Head j False (t h)"
    have jj: "j = []" and eq: "t h = t r" using p by simp_all
    have rm: "r \<in> set (r # hs)" by simp
    have hr: "h = r" by (rule inj_onD, fact Cons.prems(3), fact eq, fact Cons.prems(4), fact rm)
    have c0: "ri_all_cut G T ?Head [] RIPZero" by (rule ri_all_cut_root, fact ow, simp)
    have cut: "ri_all_cut G T (RIPPar ?Head ?F) (RIBLeft # []) (RIPPar RIPZero ?F)"
      by (rule ri_all_cut_left, fact c0, fact fw)
    have zw: "ri_proc_wf G T (RIPZero :: 'd ri_proc)" by (rule ri_all_cut_typed, fact c0)
    have sc: "ri_sc G T (RIPPar RIPZero ?F) ?F"
      by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact zw, fact fw, rule ri_sc_par_unit, fact fw)
    have cfull: "ri_all_cut G T (ri_pack_outputs c t (r # hs)) i (RIPPar RIPZero ?F)"
      unfolding ri_pack_outputs.simps ix jj by (fact cut)
    have eqtail: "remove1 h (r # hs) = hs" using hr by simp
    show ?thesis unfolding eqtail by (rule exI[where x="RIPPar RIPZero ?F"], rule conjI, fact cfull, fact sc)
  next
    fix j assume ix: "i = RIBRight # j" and p: "ri_nport_public ?F j False (t h)"
    have mem: "t h \<in> t ` set hs" by (rule ri_pack_outputs_subject, fact p)
    from mem obtain q where qm: "q \<in> set hs" and eq0: "t h = t q" by (elim imageE)
    have eq: "t q = t h" by (rule eq0[symmetric])
    have qbig: "q \<in> set (r # hs)" using qm by simp
    have qh: "q = h" by (rule inj_onD, fact Cons.prems(3), fact eq, fact qbig, fact Cons.prems(4))
    have ht: "h \<in> set hs" by (fact qm[unfolded qh])
    have dt: "distinct hs" and nr: "r \<notin> set hs" using Cons.prems(2) by simp_all
    have ne: "r \<noteq> h" using nr ht by auto
    have it: "inj_on t (set hs)" using Cons.prems(3) unfolding inj_on_def by auto
    from Cons.IH[OF fw dt it ht p] obtain F0 where cut: "ri_all_cut G T ?F j F0"
      and sc: "ri_sc G T F0 (ri_pack_outputs c t (remove1 h hs))" by (elim exE conjE)
    have full: "ri_all_cut G T (ri_pack_outputs c t (r # hs)) i (RIPPar ?Head F0)"
      unfolding ri_pack_outputs.simps ix by (rule ri_all_cut_right, fact cut, fact ow)
    have tail: "remove1 h (r # hs) = r # remove1 h hs" using ne by simp
    have terminal: "ri_sc G T (RIPPar ?Head F0) (ri_pack_outputs c t (remove1 h (r # hs)))"
      unfolding tail ri_pack_outputs.simps by (rule ri_sc_par_right, fact ow, fact sc)
    show ?thesis by (rule exI[where x="RIPPar ?Head F0"], rule conjI, fact full, fact terminal)
  qed
qed

text \<open>Actual crossing communication into a pending observer. The
  prescribed trigger is recovered from the original pre-SC route, not
  selected by a fresh exposure of a similar output.\<close>
lemma ri_pack_pending_cross_selection:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) (RIPNIn (t h) b K Body)) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n D A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and fresh: "t h \<notin> ri_proc_names P" and inj: "inj_on t (set hs)" and hm: "h \<in> set hs"
  shows "a = t h \<and> m = c h \<and> D = K \<and> G m = Some K \<and>
    (\<exists>l. i = RIBLeft # l \<and> ri_nport_public (ri_pack_outputs c t hs :: 'd ri_proc) l False a)"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Z = "RIPNIn (t h) b K Body"
  let ?C = "ri_red_path r"
  let ?s = "ri_active_address ?C @ [RIBLeft]"
  let ?d = "ri_active_address ?C @ [RIBRight]"
  from ri_cpar_ncom_boundary[OF red leaf sender recv] obtain d0 q M where
    le: "L = RIPPar (RIPNOut a m) (RIPNIn a n D A)"
    and af: "a \<notin> ri_boundary_binders ?C"
    and route: "ri_all_sc_route G T (RIPPar (RIPPar ?F P) ?Z) (ri_act_plug ?C L) d0 M"
    and sp: "(RIBLeft # i,?s) \<in> M" and rp: "(RIBRight # j,?d) \<in> M"
    and post_route: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    and out: "ri_nport_public (RIPPar ?F P) i False a"
    and obj: "if m \<in> ri_boundary_binders ?C then m \<notin> dom G \<and> J m = Some D
      else G m = Some D \<and> ri_nport_public (RIPPar ?F P) i True m \<and>
        \<not> ri_leaf_shared (ri_act_plug ?C L) ?s ?s" by (elim exE conjE)
  have loc: "ri_nin_port L [RIBRight] D a" unfolding le by simp
  have dest: "ri_nin_port (ri_act_plug ?C L) ?d D a"
    by (rule ri_nin_port_plug_iff[THEN iffD2], rule conjI, fact loc, fact af)
  have source_at: "ri_nin_port (RIPPar (RIPPar ?F P) ?Z) (RIBRight # j) D a"
    by (rule ri_sc_nin_port[OF route rp, THEN iffD2], fact dest)
  have ap: "a = t h" and dk: "D = K" using source_at by simp_all
  have left: "\<exists>l. i = RIBLeft # l \<and> ri_nport_public ?F l False a"
  proof -
    from ri_nport_par_cases[OF out] show ?thesis
    proof (elim disjE exE conjE)
      fix l assume ix: "i = RIBLeft # l" and p: "ri_nport_public ?F l False a"
      show ?thesis by (rule exI[where x=l], rule conjI, fact ix, fact p)
    next
      fix l assume ix: "i = RIBRight # l" and p: "ri_nport_public P l False a"
      have bad: "t h \<in> ri_proc_names P" by (rule ri_nport_public_names, fact p[unfolded ap])
      show ?thesis by (rule FalseE, rule notE[OF fresh bad])
    qed
  qed
  from left obtain l where ix: "i = RIBLeft # l" and sub: "ri_nport_public ?F l False a" by (elim exE conjE)
  have no: "\<not> ri_leaf_shared ?F l l" by (rule ri_pack_output_no_private, fact sub)
  have no_source: "\<not> ri_leaf_shared (RIPPar (RIPPar ?F P) ?Z) (RIBLeft # i) (RIBLeft # i)"
    unfolding ix by (simp only: ri_leaf_shared_left, fact no)
  have mf: "m \<notin> ri_boundary_binders ?C"
  proof
    assume hit: "m \<in> ri_boundary_binders ?C"
    have root: "ri_leaf_public L [RIBLeft] m" unfolding le by (simp add: ri_leaf_public_root ri_names_nout)
    have sh: "ri_leaf_shared (ri_act_plug ?C L) ?s ?s" by (rule ri_leaf_bind_pair, fact root, fact root, fact hit)
    have sh0: "ri_leaf_shared (RIPPar (RIPPar ?F P) ?Z) (RIBLeft # i) (RIBLeft # i)"
      by (rule ri_sc_leaf_shared[OF route sp sp, THEN iffD2], fact sh)
    show False by (rule notE[OF no_source sh0])
  qed
  have both: "G m = Some D \<and> ri_nport_public (RIPPar ?F P) i True m \<and> \<not> ri_leaf_shared (ri_act_plug ?C L) ?s ?s"
    using obj mf by simp
  have pay: "ri_nport_public ?F l True m" using both unfolding ix by simp
  from ri_pack_output_pair[OF sub pay] obtain z where zm: "z \<in> set hs" and tz: "a = t z" and cz: "m = c z" by (elim bexE conjE)
  have eq: "t z = t h" by (rule trans, rule tz[symmetric], fact ap)
  have zh: "z = h" by (rule inj_onD, fact inj, fact eq, fact zm, fact hm)
  have mm: "m = c h" by (fact cz[unfolded zh])
  have gm: "G m = Some K" by (fact both[THEN conjunct1, unfolded dk])
  show ?thesis by (rule conjI, fact ap, rule conjI, fact mm, rule conjI, fact dk, rule conjI, fact gm, fact left)
qed

text \<open>Retain the actual receiver residual and substitution graph.
  The sender cut is proved equal to the specific trigger cut. The input
  binder of the LTS residual need not be the printed pending binder.\<close>
theorem ri_pack_pending_cross_actual:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) (RIPNIn (t h) b K Body)) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n D A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and fresh: "t h \<notin> ri_proc_names P" and inj: "inj_on t (set hs)" and hm: "h \<in> set hs" and dist: "distinct hs"
  shows "a = t h \<and> m = c h \<and> D = K \<and>
    (\<exists>X Y. ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V)"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Z = "RIPNIn (t h) b K Body"
  note selection = ri_pack_pending_cross_selection[OF red leaf sender recv fresh inj hm]
  have aa: "a = t h" and mm: "m = c h" and dk: "D = K" and gm: "G m = Some K" using selection by blast+
  from selection obtain l where ix: "i = RIBLeft # l" and port: "ri_nport_public ?F l False a" by blast
  have mem: "m \<in> dom G" by (rule domI, fact gm)
  from ri_cpar_public_ncom_input[OF red leaf sender recv mem] obtain S X Y where
    cut: "ri_all_cut G T (RIPPar ?F P) i S"
    and st: "ri_lts k G T ?Z (RIANIn a n D) X"
    and graph: "ri_proc_subst (G(n := Some D)) T G T (id(n := m)) RI_X X Y"
    and post: "ri_sc G T (RIPPar S Y) V" by (elim exE conjE)
  note parts = ri_completion_wf_par_components[OF ri_all_cut_source[OF cut]]
  from ri_pack_output_selected_cut[OF parts[THEN conjunct1] dist inj hm port[unfolded aa]] obtain F0 where
    fc: "ri_all_cut G T ?F l F0" and fs: "ri_sc G T F0 (ri_pack_outputs c t (remove1 h hs))" by (elim exE conjE)
  have cut0: "ri_all_cut G T (RIPPar ?F P) i (RIPPar F0 P)"
    unfolding ix by (rule ri_all_cut_left, fact fc, fact parts[THEN conjunct2])
  have ss: "S = RIPPar F0 P" by (rule ri_all_cut_unique, fact cut, fact cut0)
  have left_at: "ri_sc G T (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) S"
    unfolding ss by (rule ri_sc_par_left, rule ri_sc.SCSym, fact fs, fact parts[THEN conjunct2])
  have terminal: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V"
    by (rule ri_sc.SCTrans, rule ri_sc_par_left, fact left_at, rule ri_proc_subst_target, fact graph, fact post)
  have package: "ri_lts k G T ?Z (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V"
    by (rule conjI, fact st[unfolded aa dk], rule conjI, fact graph[unfolded dk mm], fact terminal)
  show ?thesis by (rule conjI, fact aa, rule conjI, fact mm, rule conjI, fact dk, rule exI[where x=X], rule exI[where x=Y], fact package)
qed

end
