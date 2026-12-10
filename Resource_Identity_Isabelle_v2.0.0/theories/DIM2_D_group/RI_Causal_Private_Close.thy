theory RI_Causal_Private_Close
  imports RI_Causal_Private_Tau_Coverage
begin

section \<open>Causal Open Projection\<close>

(* Source theory: RI_Causal_Open_Projection (v1.1.0). Original body follows. *)

text \<open>Auxiliary name and context facts for opening one selected owner.
The coordinate is fixed; no arbitrary owner or alpha representative is
chosen after the colour partition has been established.\<close>
lemma ri_causal_open_absent:
  assumes "m \<notin> ri_boundary_binders C"
  shows "ri_open_selected_frame m C = C"
  using assms
proof (induction C)
  case Nil show ?case by simp
next
  case (Cons f C)
  show ?case using Cons.IH Cons.prems by (cases f) auto
qed

lemma ri_causal_open_binders:
  assumes ctx: "ri_act_wf G T C J U"
  shows "ri_boundary_binders (ri_open_selected_frame m C) = ri_boundary_binders C - {m}"
  using ctx
proof (induction rule: ri_act_wf.induct)
  case AHole show ?case by simp
next
  case ALeft show ?case using ALeft.IH by simp
next
  case ARight show ?case using ARight.IH by simp
next
  case (ANew G T n K C J U)
  have dis: "dom (G(n := Some K)) \<inter> ri_boundary_binders C = {}"
    by (rule ri_prefix_context_binders_disjoint, fact ANew.hyps(4))
  have no: "n \<notin> ri_boundary_binders C" using dis unfolding ri_scope_dom_update by auto
  show ?case using ANew.IH no by (cases "m = n") auto
qed

lemma ri_causal_open_wf_total:
  assumes ctx: "ri_act_wf G T C J U" and d: "J m = Some K"
  shows "ri_act_wf (G(m := Some K)) T (ri_open_selected_frame m C) J U"
proof (cases "m \<in> ri_boundary_binders C")
  case True
  show ?thesis by (rule ri_causal_open_selected_wf, fact ctx, fact True, fact d)
next
  case False
  have eq: "J m = G m" by (rule ri_boundary_context_decl, fact ctx, fact False)
  have gm: "G m = Some K" using d eq by simp
  have env: "G(m := Some K) = G" by (rule ext, simp add: fun_upd_apply gm)
  show ?thesis unfolding env ri_causal_open_absent[OF False] by (fact ctx)
qed

lemma ri_causal_open_update_wf:
  assumes w: "ri_proc_wf G T P" and compatible: "G m = None \<or> G m = Some K"
  shows "ri_proc_wf (G(m := Some K)) T P"
  using compatible
proof (rule disjE)
  assume h: "G m = None"
  have nf: "m \<notin> dom G" using h unfolding dom_def by simp
  show ?thesis by (rule ri_owner_weaken_one, fact w, fact nf)
next
  assume h: "G m = Some K"
  have env: "G(m := Some K) = G" by (rule ext, simp add: fun_upd_apply h)
  show ?thesis unfolding env by (fact w)
qed

lemma ri_causal_open_update_sc:
  assumes sc: "ri_sc G T P Q" and compatible: "G m = None \<or> G m = Some K"
  shows "ri_sc (G(m := Some K)) T P Q"
  using compatible
proof (rule disjE)
  assume h: "G m = None"
  have nf: "m \<notin> dom G" using h unfolding dom_def by simp
  note fin = ri_proc_wf_finite[OF ri_sc_source[OF sc]]
  show ?thesis by (rule ri_sc_weaken, fact sc, rule ri_ctx_update_finite,
      fact fin[THEN conjunct1], fact fin[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf,
      simp add: ri_ctx_extends_def)
next
  assume h: "G m = Some K"
  have env: "G(m := Some K) = G" by (rule ext, simp add: fun_upd_apply h)
  show ?thesis unfolding env by (fact sc)
qed

lemma ri_causal_open_compatible:
  assumes ctx: "ri_act_wf G T C J U" and d: "J m = Some K"
  shows "G m = None \<or> G m = Some K"
proof (cases "G m")
  case None show ?thesis by (rule disjI1, fact None)
next
  case (Some L)
  have decl: "J m = Some L"
    by (rule ri_ctx_extends_at, rule ri_act_name_extension, fact ctx, fact Some)
  have g: "G m = Some K" using Some decl d by simp
  show ?thesis by (rule disjI2, fact g)
qed

lemma ri_causal_plug_names_grow:
  assumes sub: "ri_proc_names W \<subseteq> ri_proc_names B \<union> {m}"
  shows "ri_proc_names (ri_act_plug C W) \<subseteq> ri_proc_names (ri_act_plug C B) \<union> {m}"
proof (induction C)
  case Nil show ?case using sub by simp
next
  case (Cons f C)
  show ?case using Cons.IH by (cases f) (auto simp: ri_names_par ri_names_new)
qed

lemma ri_causal_open_names:
  assumes sub: "ri_proc_names W \<subseteq> ri_proc_names B \<union> {m}"
  shows "ri_proc_names (ri_act_plug (ri_open_selected_frame m C) W)
    \<subseteq> ri_proc_names (ri_act_plug C B) \<union> {m}"
proof (induction C)
  case Nil show ?case using sub by simp
next
  case (Cons f C)
  show ?case
  proof (cases f)
    case RIAParL
    show ?thesis using Cons.IH unfolding RIAParL by (auto simp: ri_names_par)
  next
    case RIAParR
    show ?thesis using Cons.IH unfolding RIAParR by (auto simp: ri_names_par)
  next
    case (RIANew n K)
    show ?thesis
    proof (cases "m = n")
      case True
      have mono: "ri_proc_names (ri_act_plug C W) \<subseteq> ri_proc_names (ri_act_plug C B) \<union> {m}"
        by (rule ri_causal_plug_names_grow, fact sub)
      show ?thesis using mono unfolding RIANew True by (auto simp: ri_names_new)
    next
      case False
      show ?thesis using Cons.IH False unfolding RIANew by (auto simp: ri_names_new)
    qed
  qed
qed

lemma ri_causal_colour_root_keep:
  assumes w: "ri_proc_wf G T P" and root: "[] \<in> ri_all_positions P"
  shows "ri_colour_fact G T P [[]] [] P RIPZero"
proof -
  have z: "ri_proc_wf G T RIPZero" by (rule ri_colour_zero_wf, fact w)
  have self: "ri_all_cuts G T P [] P" by (rule ri_all_cuts.BCNil, fact w)
  have erase: "ri_all_cuts G T P [[]] RIPZero"
    by (rule ri_all_cuts.BCCons, rule ri_all_cut_root, fact w, fact root, rule ri_all_cuts.BCNil, fact z)
  have sc: "ri_sc G T P (RIPPar P RIPZero)" by (rule ri_sc.SCSym, rule ri_sc_par_unit, fact w)
  show ?thesis unfolding ri_colour_fact_def using self erase sc
    by (simp add: ri_leaf_public_root[OF root] ri_names_zero)
qed

lemma ri_causal_colour_root_erase:
  assumes w: "ri_proc_wf G T P" and root: "[] \<in> ri_all_positions P"
  shows "ri_colour_fact G T P [] [[]] RIPZero P"
proof -
  have z: "ri_proc_wf G T RIPZero" by (rule ri_colour_zero_wf, fact w)
  have self: "ri_all_cuts G T P [] P" by (rule ri_all_cuts.BCNil, fact w)
  have erase: "ri_all_cuts G T P [[]] RIPZero"
    by (rule ri_all_cuts.BCCons, rule ri_all_cut_root, fact w, fact root, rule ri_all_cuts.BCNil, fact z)
  have sc: "ri_sc G T P (RIPPar RIPZero P)" by (rule ri_colour_left_unit, fact w)
  show ?thesis unfolding ri_colour_fact_def using self erase sc
    by (simp add: ri_leaf_public_root[OF root] ri_names_zero)
qed

lemma ri_causal_colour_two_root:
  assumes ok: "ri_colour_ok (RIPPar Sender I) xs ys"
    and ol: "[] \<in> ri_all_positions Sender" and ir: "[] \<in> ri_all_positions I"
    and lx: "[RIBLeft] \<in> set xs" and ry: "[RIBRight] \<in> set ys"
    and ow: "ri_proc_wf G T Sender" and iw: "ri_proc_wf G T I"
  shows "ri_colour_fact G T (RIPPar Sender I) xs ys (RIPPar Sender RIPZero) (RIPPar RIPZero I)"
proof -
  have sets: "set xs \<union> set ys = {[RIBLeft],[RIBRight]}"
    using ok unfolding ri_colour_ok_def ri_all_positions_par ri_all_positions_root[OF ol] ri_all_positions_root[OF ir] ri_path_prefix_def by auto
  have dx: "distinct xs" and dy: "distinct ys" and dis: "set xs \<inter> set ys = {}"
    using ok unfolding ri_colour_ok_def by blast+
  have sx: "set xs \<subseteq> {[RIBLeft]}" using sets dis ry by blast
  have sy: "set ys \<subseteq> {[RIBRight]}" using sets dis lx by blast
  have x: "xs = [[RIBLeft]]" using ri_colour_singleton_list[OF dx sx] lx by auto
  have y: "ys = [[RIBRight]]" using ri_colour_singleton_list[OF dy sy] ry by auto
  have lx0: "ri_colour_paths RIBLeft xs = [[]]" unfolding x by simp
  have ly0: "ri_colour_paths RIBLeft ys = []" unfolding y by simp
  have rx0: "ri_colour_paths RIBRight xs = []" unfolding x by simp
  have ry0: "ri_colour_paths RIBRight ys = [[]]" unfolding y by simp
  have f1: "ri_colour_fact G T Sender (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) Sender RIPZero"
    unfolding lx0 ly0 by (rule ri_causal_colour_root_keep, fact ow, fact ol)
  have f2: "ri_colour_fact G T I (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) RIPZero I"
    unfolding rx0 ry0 by (rule ri_causal_colour_root_erase, fact iw, fact ir)
  show ?thesis by (rule ri_colour_par_fact, fact ok, fact f1, fact f2)
qed


section \<open>Causal Private Factor\<close>

(* Source theory: RI_Causal_Private_Factor (v1.1.0). Original body follows. *)

text \<open>Keep both closed projections, including all restriction frames.
Only the chosen coordinate m is opened in the lower square. The two
holes can then vary independently, with name growth permitted at m only.
All other owners retain the original separation.\<close>
definition ri_private_factor where
  "ri_private_factor G T C J U Sender I m K xs ys D E \<longleftrightarrow>
    ri_act_wf G T D J U \<and> ri_act_wf G T E J U \<and>
    ri_boundary_binders D = ri_boundary_binders C \<and>
    ri_boundary_binders E = ri_boundary_binders C \<and>
    ri_colour_fact G T (ri_act_plug C (RIPPar Sender I)) xs ys
      (ri_act_plug D (RIPPar Sender RIPZero)) (ri_act_plug E (RIPPar RIPZero I)) \<and>
    (m \<in> ri_boundary_binders C \<longrightarrow>
      m \<notin> ri_proc_names (ri_act_plug (ri_open_selected_frame m E) (RIPPar RIPZero I))) \<and>
    (\<forall>A B. ri_proc_wf J U A \<longrightarrow> ri_proc_wf J U B \<longrightarrow>
      ri_proc_names A \<subseteq> ri_proc_names Sender \<union> {m} \<longrightarrow>
      ri_proc_names B \<subseteq> ri_proc_names I \<union> {m} \<longrightarrow>
      ri_sc (G(m := Some K)) T (ri_act_plug (ri_open_selected_frame m C) (RIPPar A B))
        (RIPPar (ri_act_plug (ri_open_selected_frame m D) (RIPPar A RIPZero))
          (ri_act_plug (ri_open_selected_frame m E) (RIPPar RIPZero B))))"

lemma ri_causal_private_factor_base:
  assumes ok: "ri_colour_ok (RIPPar Sender I) xs ys"
    and ol: "[] \<in> ri_all_positions Sender" and ir: "[] \<in> ri_all_positions I"
    and lx: "[RIBLeft] \<in> set xs" and ry: "[RIBRight] \<in> set ys"
    and ow: "ri_proc_wf G T Sender" and iw: "ri_proc_wf G T I" and decl: "G m = Some K"
  shows "ri_private_factor G T [] G T Sender I m K xs ys [] []"
proof -
  note fin = ri_proc_wf_finite[OF ow]
  have c: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  have f: "ri_colour_fact G T (RIPPar Sender I) xs ys (RIPPar Sender RIPZero) (RIPPar RIPZero I)"
    by (rule ri_causal_colour_two_root, fact ok, fact ol, fact ir, fact lx, fact ry, fact ow, fact iw)
  have env: "G(m := Some K) = G" by (rule ext, simp add: fun_upd_apply decl)
  have unif: "\<forall>A B. ri_proc_wf G T A \<longrightarrow> ri_proc_wf G T B \<longrightarrow>
    ri_proc_names A \<subseteq> ri_proc_names Sender \<union> {m} \<longrightarrow>
    ri_proc_names B \<subseteq> ri_proc_names I \<union> {m} \<longrightarrow>
    ri_sc (G(m := Some K)) T (RIPPar A B) (RIPPar (RIPPar A RIPZero) (RIPPar RIPZero B))"
  proof (intro allI impI)
    fix A B assume a: "ri_proc_wf G T A" and b: "ri_proc_wf G T B"
      and an: "ri_proc_names A \<subseteq> ri_proc_names Sender \<union> {m}"
      and bn: "ri_proc_names B \<subseteq> ri_proc_names I \<union> {m}"
    show "ri_sc (G(m := Some K)) T (RIPPar A B) (RIPPar (RIPPar A RIPZero) (RIPPar RIPZero B))"
      unfolding env by (rule ri_sc.SCPar, rule ri_sc.SCSym, rule ri_sc_par_unit, fact a, rule ri_colour_left_unit, fact b)
  qed
  show ?thesis unfolding ri_private_factor_def using c f unif by simp
qed

lemma ri_causal_private_factor_L:
  assumes ok: "ri_colour_ok (ri_act_plug (RIAParL Q # C) (RIPPar Sender I)) xs ys"
    and c: "ri_act_wf G T C J U" and decl: "J m = Some K"
    and q: "ri_proc_wf G T Q"
    and f: "ri_private_factor G T C J U Sender I m K (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) D E"
    and sibling: "ri_colour_fact G T Q (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) S V"
  shows "ri_private_factor G T (RIAParL Q # C) J U Sender I m K xs ys (RIAParL S # D) (RIAParL V # E)"
proof -
  note fc = f[unfolded ri_private_factor_def]
  note dc = fc[THEN conjunct1]
  note ec = fc[THEN conjunct2, THEN conjunct1]
  note db = fc[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note eb = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note cf = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note no = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note sf = sibling[unfolded ri_colour_fact_def]
  have sw: "ri_proc_wf G T S" by (rule ri_all_cuts_typed, fact sf[THEN conjunct1])
  have vw: "ri_proc_wf G T V" by (rule ri_all_cuts_typed, fact sf[THEN conjunct2, THEN conjunct1])
  have sd: "ri_act_wf G T (RIAParL S # D) J U"
    by (rule ri_act_wf.ALeft, fact dc, fact sw)
  have ve: "ri_act_wf G T (RIAParL V # E) J U"
    by (rule ri_act_wf.ALeft, fact ec, fact vw)
  have db': "ri_boundary_binders (RIAParL S # D) = ri_boundary_binders (RIAParL Q # C)"
    by (simp only: ri_boundary_binders.simps db)
  have eb': "ri_boundary_binders (RIAParL V # E) = ri_boundary_binders (RIAParL Q # C)"
    by (simp only: ri_boundary_binders.simps eb)
  have closed_factor: "ri_colour_fact G T (ri_act_plug (RIAParL Q # C) (RIPPar Sender I)) xs ys
      (ri_act_plug (RIAParL S # D) (RIPPar Sender RIPZero)) (ri_act_plug (RIAParL V # E) (RIPPar RIPZero I))"
    by (simp only: ri_act_plug.simps, rule ri_colour_par_fact, fact ok[unfolded ri_act_plug.simps], fact cf, fact sibling)
  have no': "m \<in> ri_boundary_binders (RIAParL Q # C) \<longrightarrow>
      m \<notin> ri_proc_names (ri_act_plug (ri_open_selected_frame m (RIAParL V # E)) (RIPPar RIPZero I))"
  proof (rule impI)
    assume hit: "m \<in> ri_boundary_binders (RIAParL Q # C)"
    have hit0: "m \<in> ri_boundary_binders C" by (fact hit[unfolded ri_boundary_binders.simps])
    have dis: "dom G \<inter> ri_boundary_binders C = {}" by (rule ri_prefix_context_binders_disjoint, fact c)
    have nf: "m \<notin> dom G" using dis hit0 by blast
    have vn: "m \<notin> ri_proc_names V" using ri_proc_wf_names[OF vw] nf by blast
    have en: "m \<notin> ri_proc_names (ri_act_plug (ri_open_selected_frame m E) (RIPPar RIPZero I))"
      by (rule mp, fact no, fact hit0)
    show "m \<notin> ri_proc_names (ri_act_plug (ri_open_selected_frame m (RIAParL V # E)) (RIPPar RIPZero I))"
      unfolding ri_open_selected_frame.simps ri_act_plug.simps ri_names_par using vn en by simp
  qed
  let ?G = "G(m := Some K)"
  have compatible: "G m = None \<or> G m = Some K" by (rule ri_causal_open_compatible, fact c, fact decl)
  have ss: "ri_sc ?G T Q (RIPPar S V)"
    by (rule ri_causal_open_update_sc, fact sf[THEN conjunct2, THEN conjunct2, THEN conjunct1], fact compatible)
  note sv = ri_completion_wf_par_components[OF ri_sc_target[OF ss]]
  have unif: "\<forall>A B. ri_proc_wf J U A \<longrightarrow> ri_proc_wf J U B \<longrightarrow>
    ri_proc_names A \<subseteq> ri_proc_names Sender \<union> {m} \<longrightarrow>
    ri_proc_names B \<subseteq> ri_proc_names I \<union> {m} \<longrightarrow>
    ri_sc ?G T (ri_act_plug (ri_open_selected_frame m (RIAParL Q # C)) (RIPPar A B))
      (RIPPar (ri_act_plug (ri_open_selected_frame m (RIAParL S # D)) (RIPPar A RIPZero))
        (ri_act_plug (ri_open_selected_frame m (RIAParL V # E)) (RIPPar RIPZero B)))"
  proof (intro allI impI)
    fix A B assume aw: "ri_proc_wf J U A" and bw: "ri_proc_wf J U B"
      and an: "ri_proc_names A \<subseteq> ri_proc_names Sender \<union> {m}" and bn: "ri_proc_names B \<subseteq> ri_proc_names I \<union> {m}"
    let ?L = "ri_act_plug (ri_open_selected_frame m D) (RIPPar A RIPZero)"
    let ?R = "ri_act_plug (ri_open_selected_frame m E) (RIPPar RIPZero B)"
    let ?X = "ri_act_plug (ri_open_selected_frame m C) (RIPPar A B)"
    have inner: "ri_sc ?G T ?X (RIPPar ?L ?R)"
      by (rule mp, rule mp, rule mp, rule mp, rule uniform[THEN spec, THEN spec], fact aw, fact bw, fact an, fact bn)
    note lr = ri_completion_wf_par_components[OF ri_sc_target[OF inner]]
    have first: "ri_sc ?G T (RIPPar ?X Q) (RIPPar (RIPPar ?L ?R) (RIPPar S V))"
      by (rule ri_sc.SCPar, fact inner, fact ss)
    have second: "ri_sc ?G T (RIPPar (RIPPar ?L ?R) (RIPPar S V))
      (RIPPar (RIPPar ?L S) (RIPPar ?R V))"
      by (rule ri_colour_par_shuffle, fact lr[THEN conjunct1], fact lr[THEN conjunct2], fact sv[THEN conjunct1], fact sv[THEN conjunct2])
    show "ri_sc ?G T (ri_act_plug (ri_open_selected_frame m (RIAParL Q # C)) (RIPPar A B))
      (RIPPar (ri_act_plug (ri_open_selected_frame m (RIAParL S # D)) (RIPPar A RIPZero))
        (ri_act_plug (ri_open_selected_frame m (RIAParL V # E)) (RIPPar RIPZero B)))"
      unfolding ri_open_selected_frame.simps ri_act_plug.simps by (rule ri_sc.SCTrans, fact first, fact second)
  qed
  show ?thesis unfolding ri_private_factor_def
    by (rule conjI, fact sd, rule conjI, fact ve, rule conjI, fact db', rule conjI, fact eb', rule conjI, fact closed_factor,
      rule conjI, fact no', fact unif)
qed

lemma ri_causal_private_factor_R:
  assumes ok: "ri_colour_ok (ri_act_plug (RIAParR Q # C) (RIPPar Sender I)) xs ys"
    and c: "ri_act_wf G T C J U" and decl: "J m = Some K"
    and q: "ri_proc_wf G T Q"
    and f: "ri_private_factor G T C J U Sender I m K (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) D E"
    and sibling: "ri_colour_fact G T Q (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) S V"
  shows "ri_private_factor G T (RIAParR Q # C) J U Sender I m K xs ys (RIAParR S # D) (RIAParR V # E)"
proof -
  note fc = f[unfolded ri_private_factor_def]
  note dc = fc[THEN conjunct1]
  note ec = fc[THEN conjunct2, THEN conjunct1]
  note db = fc[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note eb = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note cf = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note no = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note sf = sibling[unfolded ri_colour_fact_def]
  have sw: "ri_proc_wf G T S" by (rule ri_all_cuts_typed, fact sf[THEN conjunct1])
  have vw: "ri_proc_wf G T V" by (rule ri_all_cuts_typed, fact sf[THEN conjunct2, THEN conjunct1])
  have sd: "ri_act_wf G T (RIAParR S # D) J U"
    by (rule ri_act_wf.ARight, fact sw, fact dc)
  have ve: "ri_act_wf G T (RIAParR V # E) J U"
    by (rule ri_act_wf.ARight, fact vw, fact ec)
  have db': "ri_boundary_binders (RIAParR S # D) = ri_boundary_binders (RIAParR Q # C)"
    by (simp only: ri_boundary_binders.simps db)
  have eb': "ri_boundary_binders (RIAParR V # E) = ri_boundary_binders (RIAParR Q # C)"
    by (simp only: ri_boundary_binders.simps eb)
  have closed_factor: "ri_colour_fact G T (ri_act_plug (RIAParR Q # C) (RIPPar Sender I)) xs ys
      (ri_act_plug (RIAParR S # D) (RIPPar Sender RIPZero)) (ri_act_plug (RIAParR V # E) (RIPPar RIPZero I))"
    by (simp only: ri_act_plug.simps, rule ri_colour_par_fact, fact ok[unfolded ri_act_plug.simps], fact sibling, fact cf)
  have no': "m \<in> ri_boundary_binders (RIAParR Q # C) \<longrightarrow>
      m \<notin> ri_proc_names (ri_act_plug (ri_open_selected_frame m (RIAParR V # E)) (RIPPar RIPZero I))"
  proof (rule impI)
    assume hit: "m \<in> ri_boundary_binders (RIAParR Q # C)"
    have hit0: "m \<in> ri_boundary_binders C" by (fact hit[unfolded ri_boundary_binders.simps])
    have dis: "dom G \<inter> ri_boundary_binders C = {}" by (rule ri_prefix_context_binders_disjoint, fact c)
    have nf: "m \<notin> dom G" using dis hit0 by blast
    have vn: "m \<notin> ri_proc_names V" using ri_proc_wf_names[OF vw] nf by blast
    have en: "m \<notin> ri_proc_names (ri_act_plug (ri_open_selected_frame m E) (RIPPar RIPZero I))"
      by (rule mp, fact no, fact hit0)
    show "m \<notin> ri_proc_names (ri_act_plug (ri_open_selected_frame m (RIAParR V # E)) (RIPPar RIPZero I))"
      unfolding ri_open_selected_frame.simps ri_act_plug.simps ri_names_par using vn en by simp
  qed
  let ?G = "G(m := Some K)"
  have compatible: "G m = None \<or> G m = Some K" by (rule ri_causal_open_compatible, fact c, fact decl)
  have ss: "ri_sc ?G T Q (RIPPar S V)"
    by (rule ri_causal_open_update_sc, fact sf[THEN conjunct2, THEN conjunct2, THEN conjunct1], fact compatible)
  note sv = ri_completion_wf_par_components[OF ri_sc_target[OF ss]]
  have unif: "\<forall>A B. ri_proc_wf J U A \<longrightarrow> ri_proc_wf J U B \<longrightarrow>
    ri_proc_names A \<subseteq> ri_proc_names Sender \<union> {m} \<longrightarrow>
    ri_proc_names B \<subseteq> ri_proc_names I \<union> {m} \<longrightarrow>
    ri_sc ?G T (ri_act_plug (ri_open_selected_frame m (RIAParR Q # C)) (RIPPar A B))
      (RIPPar (ri_act_plug (ri_open_selected_frame m (RIAParR S # D)) (RIPPar A RIPZero))
        (ri_act_plug (ri_open_selected_frame m (RIAParR V # E)) (RIPPar RIPZero B)))"
  proof (intro allI impI)
    fix A B assume aw: "ri_proc_wf J U A" and bw: "ri_proc_wf J U B"
      and an: "ri_proc_names A \<subseteq> ri_proc_names Sender \<union> {m}" and bn: "ri_proc_names B \<subseteq> ri_proc_names I \<union> {m}"
    let ?L = "ri_act_plug (ri_open_selected_frame m D) (RIPPar A RIPZero)"
    let ?R = "ri_act_plug (ri_open_selected_frame m E) (RIPPar RIPZero B)"
    let ?X = "ri_act_plug (ri_open_selected_frame m C) (RIPPar A B)"
    have inner: "ri_sc ?G T ?X (RIPPar ?L ?R)"
      by (rule mp, rule mp, rule mp, rule mp, rule uniform[THEN spec, THEN spec], fact aw, fact bw, fact an, fact bn)
    note lr = ri_completion_wf_par_components[OF ri_sc_target[OF inner]]
    have first: "ri_sc ?G T (RIPPar Q ?X) (RIPPar (RIPPar S V) (RIPPar ?L ?R))"
      by (rule ri_sc.SCPar, fact ss, fact inner)
    have second: "ri_sc ?G T (RIPPar (RIPPar S V) (RIPPar ?L ?R))
      (RIPPar (RIPPar S ?L) (RIPPar V ?R))"
      by (rule ri_colour_par_shuffle, fact sv[THEN conjunct1], fact sv[THEN conjunct2], fact lr[THEN conjunct1], fact lr[THEN conjunct2])
    show "ri_sc ?G T (ri_act_plug (ri_open_selected_frame m (RIAParR Q # C)) (RIPPar A B))
      (RIPPar (ri_act_plug (ri_open_selected_frame m (RIAParR S # D)) (RIPPar A RIPZero))
        (ri_act_plug (ri_open_selected_frame m (RIAParR V # E)) (RIPPar RIPZero B)))"
      unfolding ri_open_selected_frame.simps ri_act_plug.simps by (rule ri_sc.SCTrans, fact first, fact second)
  qed
  show ?thesis unfolding ri_private_factor_def
    by (rule conjI, fact sd, rule conjI, fact ve, rule conjI, fact db', rule conjI, fact eb', rule conjI, fact closed_factor,
      rule conjI, fact no', fact unif)
qed

lemma ri_causal_private_factor_New:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and c: "ri_act_wf (G(n := Some L)) T C J U" and decl: "J m = Some K"
    and live: "m \<in> ri_proc_names Sender"
    and ok: "ri_colour_ok (ri_act_plug (RIANew n L # C) (RIPPar Sender I)) xs ys"
    and f: "ri_private_factor (G(n := Some L)) T C J U Sender I m K
      (ri_colour_paths RIBBody xs) (ri_colour_paths RIBBody ys) D E"
  shows "ri_private_factor G T (RIANew n L # C) J U Sender I m K xs ys (RIANew n L # D) (RIANew n L # E)"
proof -
  let ?H = "G(n := Some L)"
  let ?G = "G(m := Some K)"
  note fc = f[unfolded ri_private_factor_def]
  note dc = fc[THEN conjunct1]
  note ec = fc[THEN conjunct2, THEN conjunct1]
  note db = fc[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note eb = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note cf = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note no = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note cf0 = cf[unfolded ri_colour_fact_def]
  let ?S = "ri_act_plug D (RIPPar Sender RIPZero)"
  let ?V = "ri_act_plug E (RIPPar RIPZero I)"
  have sep: "n \<notin> ri_proc_names ?S \<or> n \<notin> ri_proc_names ?V"
    by (rule ri_colour_new_separation, fact ok[unfolded ri_act_plug.simps],
      fact cf0[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1],
      fact cf0[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2])
  have sd: "ri_act_wf G T (RIANew n L # D) J U"
    by (rule ri_act_wf.ANew, fact fg, fact ft, fact fr, fact dc)
  have ve: "ri_act_wf G T (RIANew n L # E) J U"
    by (rule ri_act_wf.ANew, fact fg, fact ft, fact fr, fact ec)
  have db': "ri_boundary_binders (RIANew n L # D) = ri_boundary_binders (RIANew n L # C)"
    by (simp only: ri_boundary_binders.simps db)
  have eb': "ri_boundary_binders (RIANew n L # E) = ri_boundary_binders (RIANew n L # C)"
    by (simp only: ri_boundary_binders.simps eb)
  have closed_factor: "ri_colour_fact G T (ri_act_plug (RIANew n L # C) (RIPPar Sender I)) xs ys
    (ri_act_plug (RIANew n L # D) (RIPPar Sender RIPZero)) (ri_act_plug (RIANew n L # E) (RIPPar RIPZero I))"
    by (simp only: ri_act_plug.simps, rule ri_colour_new_fact, fact fg, fact ft, fact fr,
      fact ok[unfolded ri_act_plug.simps], fact cf)
  have no': "m \<in> ri_boundary_binders (RIANew n L # C) \<longrightarrow>
      m \<notin> ri_proc_names (ri_act_plug (ri_open_selected_frame m (RIANew n L # E)) (RIPPar RIPZero I))"
  proof (rule impI)
    assume hit: "m \<in> ri_boundary_binders (RIANew n L # C)"
    show "m \<notin> ri_proc_names (ri_act_plug (ri_open_selected_frame m (RIANew n L # E)) (RIPPar RIPZero I))"
    proof (cases "m = n")
      case True
      have dis: "dom ?H \<inter> ri_boundary_binders D = {}" by (rule ri_prefix_context_binders_disjoint, fact dc)
      have absent: "m \<notin> ri_boundary_binders D" using dis True unfolding ri_scope_dom_update by auto
      have in_hole: "m \<in> ri_proc_names (RIPPar Sender RIPZero)" unfolding ri_names_par by (rule UnI1, fact live)
      have used: "m \<in> ri_proc_names ?S" by (rule ri_causal_plug_live, fact in_hole, fact absent)
      have unused: "n \<notin> ri_proc_names ?V" using sep used True by blast
      show ?thesis using unused True by simp
    next
      case False
      have hit0: "m \<in> ri_boundary_binders C" using hit False by simp
      have unused: "m \<notin> ri_proc_names (ri_act_plug (ri_open_selected_frame m E) (RIPPar RIPZero I))"
        by (rule mp, fact no, fact hit0)
      show ?thesis using unused False by (simp add: ri_names_new)
    qed
  qed
  have unif: "\<forall>A B. ri_proc_wf J U A \<longrightarrow> ri_proc_wf J U B \<longrightarrow>
    ri_proc_names A \<subseteq> ri_proc_names Sender \<union> {m} \<longrightarrow>
    ri_proc_names B \<subseteq> ri_proc_names I \<union> {m} \<longrightarrow>
    ri_sc ?G T (ri_act_plug (ri_open_selected_frame m (RIANew n L # C)) (RIPPar A B))
      (RIPPar (ri_act_plug (ri_open_selected_frame m (RIANew n L # D)) (RIPPar A RIPZero))
        (ri_act_plug (ri_open_selected_frame m (RIANew n L # E)) (RIPPar RIPZero B)))"
  proof (intro allI impI)
    fix A B assume aw: "ri_proc_wf J U A" and bw: "ri_proc_wf J U B"
      and an: "ri_proc_names A \<subseteq> ri_proc_names Sender \<union> {m}" and bn: "ri_proc_names B \<subseteq> ri_proc_names I \<union> {m}"
    let ?P = "ri_act_plug (ri_open_selected_frame m D) (RIPPar A RIPZero)"
    let ?Q = "ri_act_plug (ri_open_selected_frame m E) (RIPPar RIPZero B)"
    let ?X = "ri_act_plug (ri_open_selected_frame m C) (RIPPar A B)"
    have inner: "ri_sc (?H(m := Some K)) T ?X (RIPPar ?P ?Q)"
      by (rule mp, rule mp, rule mp, rule mp, rule uniform[THEN spec, THEN spec], fact aw, fact bw, fact an, fact bn)
    show "ri_sc ?G T (ri_act_plug (ri_open_selected_frame m (RIANew n L # C)) (RIPPar A B))
      (RIPPar (ri_act_plug (ri_open_selected_frame m (RIANew n L # D)) (RIPPar A RIPZero))
        (ri_act_plug (ri_open_selected_frame m (RIANew n L # E)) (RIPPar RIPZero B)))"
    proof (cases "m = n")
      case True
      have h: "?H n = Some L" by simp
      have j: "J n = Some L" by (rule ri_ctx_extends_at, rule ri_act_name_extension, fact c, fact h)
      have kl: "K = L" using j decl True by simp
      have dC: "m \<notin> ri_boundary_binders C" using ri_prefix_context_binders_disjoint[OF c] True unfolding ri_scope_dom_update by auto
      have dD: "m \<notin> ri_boundary_binders D" using dC db by simp
      have dE: "m \<notin> ri_boundary_binders E" using dC eb by simp
      have env: "?H(m := Some K) = ?G" by (rule ext, simp add: True kl fun_upd_apply)
      have hC: "ri_open_selected_frame m (RIANew n L # C) = C" using True by simp
      have hD: "ri_open_selected_frame m (RIANew n L # D) = D" using True by simp
      have hE: "ri_open_selected_frame m (RIANew n L # E) = E" using True by simp
      show ?thesis unfolding hC hD hE by (fact inner[unfolded env ri_causal_open_absent[OF dC] ri_causal_open_absent[OF dD] ri_causal_open_absent[OF dE]])
    next
      case False
      have nm: "n \<noteq> m" using False by simp
      have env: "?H(m := Some K) = ?G(n := Some L)" by (rule ri_sc_update_comm, fact nm)
      have ng: "n \<notin> dom ?G" using fr nm unfolding ri_scope_dom_update by auto
      have fg': "finite (dom ?G)" by (rule ri_ctx_update_finite, fact fg)
      have left_sub: "ri_proc_names (RIPPar A RIPZero) \<subseteq> ri_proc_names (RIPPar Sender RIPZero) \<union> {m}"
        using an by (simp add: ri_names_par ri_names_zero)
      have right_sub: "ri_proc_names (RIPPar RIPZero B) \<subseteq> ri_proc_names (RIPPar RIPZero I) \<union> {m}"
        using bn by (simp add: ri_names_par ri_names_zero)
      have pn: "ri_proc_names ?P \<subseteq> ri_proc_names ?S \<union> {m}" by (rule ri_causal_open_names, fact left_sub)
      have qn: "ri_proc_names ?Q \<subseteq> ri_proc_names ?V \<union> {m}" by (rule ri_causal_open_names, fact right_sub)
      have sep': "n \<notin> ri_proc_names ?P \<or> n \<notin> ri_proc_names ?Q" using sep pn qn nm by blast
      note parts = ri_completion_wf_par_components[OF ri_sc_target[OF inner[unfolded env]]]
      have first: "ri_sc ?G T (RIPNew n L ?X) (RIPNew n L (RIPPar ?P ?Q))"
        by (rule ri_sc.SCNew, fact fg', fact ft, fact ng, fact inner[unfolded env])
      have second: "ri_sc ?G T (RIPNew n L (RIPPar ?P ?Q)) (RIPPar (RIPNew n L ?P) (RIPNew n L ?Q))"
        by (rule ri_colour_new_split, fact fg', fact ft, fact ng, fact parts[THEN conjunct1], fact parts[THEN conjunct2], fact sep')
      have hC: "ri_open_selected_frame m (RIANew n L # C) = RIANew n L # ri_open_selected_frame m C" using False by simp
      have hD: "ri_open_selected_frame m (RIANew n L # D) = RIANew n L # ri_open_selected_frame m D" using False by simp
      have hE: "ri_open_selected_frame m (RIANew n L # E) = RIANew n L # ri_open_selected_frame m E" using False by simp
      show ?thesis unfolding hC hD hE ri_act_plug.simps by (rule ri_sc.SCTrans, fact first, fact second)
    qed
  qed
  show ?thesis unfolding ri_private_factor_def
    by (rule conjI, fact sd, rule conjI, fact ve, rule conjI, fact db', rule conjI, fact eb', rule conjI, fact closed_factor,
      rule conjI, fact no', fact unif)
qed

text \<open>The actual two-colour partition fixes the sender and receiver
positions. The two projected contexts are chosen once, BEFORE either
replacement. In particular the selected owner is opened in both the
actual context and its literal projections, not via a new SC search.\<close>
theorem ri_causal_private_factor:
  assumes ctx: "ri_act_wf G T C J U" and ow: "ri_proc_wf J U Sender" and iw: "ri_proc_wf J U I"
    and ol: "[] \<in> ri_all_positions Sender" and ir: "[] \<in> ri_all_positions I"
    and live: "m \<in> ri_proc_names Sender" and decl: "J m = Some K"
    and ok: "ri_colour_ok (ri_act_plug C (RIPPar Sender I)) xs ys"
    and lx: "ri_active_address C @ [RIBLeft] \<in> set xs"
    and ry: "ri_active_address C @ [RIBRight] \<in> set ys"
  shows "\<exists>D E. ri_private_factor G T C J U Sender I m K xs ys D E"
  using ctx ow iw decl ok lx ry
proof (induction arbitrary: xs ys rule: ri_act_wf.induct)
  case (AHole G T)
  have f: "ri_private_factor G T [] G T Sender I m K xs ys [] []"
    by (rule ri_causal_private_factor_base, fact AHole.prems(4)[unfolded ri_act_plug.simps], fact ol, fact ir,
      use AHole.prems(5) in simp, use AHole.prems(6) in simp, fact AHole.prems(1), fact AHole.prems(2), fact AHole.prems(3))
  show ?case by (rule exI[where x="[]"], rule exI[where x="[]"], fact f)
next
  case (ALeft G T C J U Q)
  have ok: "ri_colour_ok (RIPPar (ri_act_plug C (RIPPar Sender I)) Q) xs ys"
    by (fact ALeft.prems(4)[unfolded ri_act_plug.simps])
  have hok: "ri_colour_ok (ri_act_plug C (RIPPar Sender I)) (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys)"
    by (rule ri_colour_par_ok(1), fact ok)
  have sok: "ri_colour_ok Q (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys)"
    by (rule ri_colour_par_ok(2), fact ok)
  have lx0: "ri_active_address C @ [RIBLeft] \<in> set (ri_colour_paths RIBLeft xs)"
    using ALeft.prems(5) unfolding ri_colour_paths_set ri_active_address.simps by simp
  have ry0: "ri_active_address C @ [RIBRight] \<in> set (ri_colour_paths RIBLeft ys)"
    using ALeft.prems(6) unfolding ri_colour_paths_set ri_active_address.simps by simp
  from ALeft.IH[OF ALeft.prems(1,2,3) hok lx0 ry0] obtain D E where f:
    "ri_private_factor G T C J U Sender I m K (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) D E" by (elim exE)
  from ri_colour_factor[OF ALeft.hyps(2) sok] obtain S V where sibling:
    "ri_colour_fact G T Q (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) S V" by (elim exE)
  have factor_at: "ri_private_factor G T (RIAParL Q # C) J U Sender I m K xs ys (RIAParL S # D) (RIAParL V # E)"
    by (rule ri_causal_private_factor_L, fact ALeft.prems(4), fact ALeft.hyps(1), fact ALeft.prems(3), fact ALeft.hyps(2), fact f, fact sibling)
  show ?case by (rule exI[where x="RIAParL S # D"], rule exI[where x="RIAParL V # E"], fact factor_at)
next
  case (ARight G T Q C J U)
  have ok: "ri_colour_ok (RIPPar Q (ri_act_plug C (RIPPar Sender I))) xs ys"
    by (fact ARight.prems(4)[unfolded ri_act_plug.simps])
  have hok: "ri_colour_ok (ri_act_plug C (RIPPar Sender I)) (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys)"
    by (rule ri_colour_par_ok(2), fact ok)
  have sok: "ri_colour_ok Q (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys)"
    by (rule ri_colour_par_ok(1), fact ok)
  have lx0: "ri_active_address C @ [RIBLeft] \<in> set (ri_colour_paths RIBRight xs)"
    using ARight.prems(5) unfolding ri_colour_paths_set ri_active_address.simps by simp
  have ry0: "ri_active_address C @ [RIBRight] \<in> set (ri_colour_paths RIBRight ys)"
    using ARight.prems(6) unfolding ri_colour_paths_set ri_active_address.simps by simp
  from ARight.IH[OF ARight.prems(1,2,3) hok lx0 ry0] obtain D E where f:
    "ri_private_factor G T C J U Sender I m K (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) D E" by (elim exE)
  from ri_colour_factor[OF ARight.hyps(1) sok] obtain S V where sibling:
    "ri_colour_fact G T Q (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) S V" by (elim exE)
  have factor_at: "ri_private_factor G T (RIAParR Q # C) J U Sender I m K xs ys (RIAParR S # D) (RIAParR V # E)"
    by (rule ri_causal_private_factor_R, fact ARight.prems(4), fact ARight.hyps(2), fact ARight.prems(3), fact ARight.hyps(1), fact f, fact sibling)
  show ?case by (rule exI[where x="RIAParR S # D"], rule exI[where x="RIAParR V # E"], fact factor_at)
next
  case (ANew G T n L C J U)
  have ok: "ri_colour_ok (RIPNew n L (ri_act_plug C (RIPPar Sender I))) xs ys"
    by (fact ANew.prems(4)[unfolded ri_act_plug.simps])
  have hok: "ri_colour_ok (ri_act_plug C (RIPPar Sender I)) (ri_colour_paths RIBBody xs) (ri_colour_paths RIBBody ys)"
    by (rule ri_colour_new_ok, fact ok)
  have lx0: "ri_active_address C @ [RIBLeft] \<in> set (ri_colour_paths RIBBody xs)"
    using ANew.prems(5) unfolding ri_colour_paths_set ri_active_address.simps by simp
  have ry0: "ri_active_address C @ [RIBRight] \<in> set (ri_colour_paths RIBBody ys)"
    using ANew.prems(6) unfolding ri_colour_paths_set ri_active_address.simps by simp
  from ANew.IH[OF ANew.prems(1,2,3) hok lx0 ry0] obtain D E where f:
    "ri_private_factor (G(n := Some L)) T C J U Sender I m K (ri_colour_paths RIBBody xs) (ri_colour_paths RIBBody ys) D E" by (elim exE)
  have factor_at: "ri_private_factor G T (RIANew n L # C) J U Sender I m K xs ys (RIANew n L # D) (RIANew n L # E)"
    by (rule ri_causal_private_factor_New, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), fact ANew.hyps(4),
      fact ANew.prems(3), fact live, fact ANew.prems(4), fact f)
  show ?case by (rule exI[where x="RIANew n L # D"], rule exI[where x="RIANew n L # E"], fact factor_at)
qed


section \<open>Causal Private Projection Route\<close>

(* Source theory: RI_Causal_Private_Projection_Route (v1.1.0). Original body follows. *)

lemma ri_causal_colour_left_erase:
  assumes route: "ri_all_sc_route G T (RIPPar F P) X c M"
    and dx: "distinct xs" and sx: "set xs = ri_colour_side RIBLeft M"
    and cut: "ri_all_cuts G T X xs R"
  shows "ri_sc G T P R"
proof -
  note w = ri_completion_wf_par_components[OF ri_sc_source[OF ri_all_sc_route_forget[OF route]]]
  let ?S = "ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P)) \<union>
    ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions F))"
  have comm: "ri_all_sc_route G T (RIPPar P F) (RIPPar F P) (RIBCParComm G T P F) ?S"
    by (rule ri_all_sc_route.SCParComm, rule ri_colour_par_wf, fact w[THEN conjunct2], fact w[THEN conjunct1],
        rule ri_colour_par_wf, fact w[THEN conjunct1], fact w[THEN conjunct2])
  have swapped: "ri_all_sc_route G T (RIPPar P F) X (RIBCTrans (RIBCParComm G T P F) c) (ri_route_comp ?S M)"
    by (rule ri_all_sc_route.SCTrans, fact comm, fact route)
  have shape: "\<And>i j. (RIBRight # i,j) \<in> ?S \<Longrightarrow> j = RIBLeft # i"
    unfolding ri_route_prefix_def ri_route_id_def by auto
  have swap_at: "\<And>i. i \<in> ri_all_positions F \<Longrightarrow> (RIBRight # i,RIBLeft # i) \<in> ?S"
  proof -
    fix i assume i: "i \<in> ri_all_positions F"
    have ii: "(i,i) \<in> ri_route_id (ri_all_positions F)" using i unfolding ri_route_id_def by blast
    show "(RIBRight # i,RIBLeft # i) \<in> ?S"
      by (rule UnI2, unfold ri_route_prefix_def, rule image_eqI[where x="(i,i)"], simp, fact ii)
  qed
  have side: "ri_colour_side RIBRight (ri_route_comp ?S M) = ri_colour_side RIBLeft M"
  proof (rule equalityI)
    show "ri_colour_side RIBRight (ri_route_comp ?S M) \<subseteq> ri_colour_side RIBLeft M"
      using shape unfolding ri_colour_side_def ri_route_comp_def by blast
    show "ri_colour_side RIBLeft M \<subseteq> ri_colour_side RIBRight (ri_route_comp ?S M)"
    proof (rule subsetI)
      fix j assume j: "j \<in> ri_colour_side RIBLeft M"
      from j obtain i where ij: "(RIBLeft # i,j) \<in> M" unfolding ri_colour_side_def by blast
      note dom_eq = ri_route_bij_parts(1)[OF ri_all_sc_route_bij[OF route]]
      have dm: "RIBLeft # i \<in> Domain M" by (rule DomainI, fact ij)
      have at: "i \<in> ri_all_positions F" using dm unfolding dom_eq ri_all_positions_par ri_path_prefix_def by auto
      have sw: "(RIBRight # i,RIBLeft # i) \<in> ?S" by (rule swap_at, fact at)
      have pair: "(RIBRight # i,j) \<in> ri_route_comp ?S M" unfolding ri_route_comp_def using sw ij by blast
      show "j \<in> ri_colour_side RIBRight (ri_route_comp ?S M)" unfolding ri_colour_side_def using pair by blast
    qed
  qed
  have s: "set xs = ri_colour_side RIBRight (ri_route_comp ?S M)" unfolding side by (fact sx)
  show ?thesis by (rule ri_colour_right_erase, fact swapped, fact dx, fact s, fact cut)
qed

text \<open>Unlike live-owner transport, this extraction also permits an
owner that is vacuous in one projection or in the terminal continuation.
The frame being removed is fixed by the actual typed path.\<close>
lemma ri_causal_open_extract_any:
  assumes ctx: "ri_act_wf G T C J U" and bound: "m \<in> ri_boundary_binders C"
    and decl: "J m = Some K" and bw: "ri_proc_wf J U B"
  shows "ri_owner_extract G T m K (ri_act_plug C B) (ri_act_plug (ri_open_selected_frame m C) B)"
  using ctx bound decl bw
proof (induction rule: ri_act_wf.induct)
  case AHole show ?case using AHole.prems(1) by simp
next
  case ALeft
  show ?case unfolding ri_act_plug.simps ri_open_selected_frame.simps
    by (rule ri_owner_extract.OELeft, rule ALeft.IH, fact ALeft.prems(1)[unfolded ri_boundary_binders.simps],
        fact ALeft.prems(2), fact ALeft.prems(3), fact ALeft.hyps(2))
next
  case ARight
  show ?case unfolding ri_act_plug.simps ri_open_selected_frame.simps
    by (rule ri_owner_extract.OERight, fact ARight.hyps(1), rule ARight.IH,
        fact ARight.prems(1)[unfolded ri_boundary_binders.simps], fact ARight.prems(2), fact ARight.prems(3))
next
  case (ANew G T n L C J U)
  show ?case
  proof (cases "m = n")
    case True
    have decl: "J n = Some L"
      by (rule ri_ctx_extends_at, rule ri_act_name_extension, fact ANew.hyps(4), simp)
    have kl: "K = L" using decl ANew.prems(2) True by simp
    have w: "ri_proc_wf (G(n := Some L)) T (ri_act_plug C B)"
      by (rule ri_act_plug_wf, fact ANew.hyps(4), fact ANew.prems(3))
    have opened_n: "ri_open_selected_frame n (RIANew n L # C) = C" by simp
    have extracted: "ri_owner_extract G T n L (RIPNew n L (ri_act_plug C B)) (ri_act_plug C B)"
      by (rule ri_owner_extract.OEHere, fact ANew.hyps(3), fact w)
    show ?thesis
      by (simp only: True kl opened_n ri_act_plug.simps, rule extracted)
  next
    case False
    have b: "m \<in> ri_boundary_binders C" using ANew.prems(1) False by simp
    have op: "ri_open_selected_frame m (RIANew n L # C) = RIANew n L # ri_open_selected_frame m C" using False by simp
    show ?thesis unfolding op ri_act_plug.simps
      by (rule ri_owner_extract.OENew, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3),
        rule ANew.IH, fact b, fact ANew.prems(2), fact ANew.prems(3))
  qed
qed


section \<open>Causal Private Context Drop\<close>

(* Source theory: RI_Causal_Private_Context_Drop (v1.1.0). Original body follows. *)

lemma ri_causal_remove_name_wf:
  assumes w: "ri_proc_wf G T P" and d: "G m = Some K" and unused: "m \<notin> ri_proc_names P"
  shows "ri_proc_wf (G(m := None)) T P"
proof -
  have eq: "(G(m := None))(m := Some K) = G" by (rule ext, simp add: fun_upd_apply d)
  have nf: "m \<notin> dom (G(m := None))" by simp
  have big: "ri_proc_wf ((G(m := None))(m := Some K)) T P" unfolding eq by (fact w)
  show ?thesis by (rule ri_proc_wf_drop_name, fact big, fact nf, fact unused)
qed

text \<open>A private coordinate is absent from the ENTIRE surviving
receiver projection before communication. Remove it from the typing
of that very context, not from a newly chosen presentation.\<close>
lemma ri_causal_ctx_drop_name:
  assumes ctx: "ri_act_wf G T C J U" and decl: "G m = Some K"
    and unused: "m \<notin> ri_proc_names (ri_act_plug C B)"
  shows "ri_act_wf (G(m := None)) T C (J(m := None)) U"
  using ctx decl unused
proof (induction rule: ri_act_wf.induct)
  case (AHole G T)
  have fin: "finite (dom (G(m := None)))" using AHole.hyps(1) by simp
  show ?case by (rule ri_act_wf.AHole, fact fin, fact AHole.hyps(2))
next
  case (ALeft G T C J U Q)
  have no: "m \<notin> ri_proc_names (ri_act_plug C B)" and nq: "m \<notin> ri_proc_names Q"
    using ALeft.prems(2) by (simp_all add: ri_names_par)
  have w: "ri_proc_wf (G(m := None)) T Q"
    by (rule ri_causal_remove_name_wf, fact ALeft.hyps(2), fact ALeft.prems(1), fact nq)
  show ?case by (rule ri_act_wf.ALeft, rule ALeft.IH, fact ALeft.prems(1), fact no, fact w)
next
  case (ARight G T Q C J U)
  have no: "m \<notin> ri_proc_names (ri_act_plug C B)" and nq: "m \<notin> ri_proc_names Q"
    using ARight.prems(2) by (simp_all add: ri_names_par)
  have w: "ri_proc_wf (G(m := None)) T Q"
    by (rule ri_causal_remove_name_wf, fact ARight.hyps(1), fact ARight.prems(1), fact nq)
  show ?case by (rule ri_act_wf.ARight, fact w, rule ARight.IH, fact ARight.prems(1), fact no)
next
  case (ANew G T n L C J U)
  have nm: "n \<noteq> m" using ANew.prems(1) ANew.hyps(3) by auto
  have dm: "(G(n := Some L)) m = Some K" using nm ANew.prems(1) by simp
  have no: "m \<notin> ri_proc_names (ri_act_plug C B)" using ANew.prems(2) nm by (simp add: ri_names_new)
  have inner: "ri_act_wf ((G(n := Some L))(m := None)) T C (J(m := None)) U"
    by (rule ANew.IH, fact dm, fact no)
  have env: "(G(n := Some L))(m := None) = (G(m := None))(n := Some L)" by (rule ri_sc_update_comm, fact nm)
  have fin: "finite (dom (G(m := None)))" using ANew.hyps(1) by simp
  have nf: "n \<notin> dom (G(m := None))" using ANew.hyps(3) nm by simp
  show ?case by (rule ri_act_wf.ANew, fact fin, fact ANew.hyps(2), fact nf, fact inner[unfolded env])
qed

lemma ri_causal_fresh_graph_restrict:
  assumes nf: "n \<notin> dom G" and mf: "m \<notin> dom G" and ne: "n \<noteq> m"
    and graph: "ri_proc_subst ((G(m := Some K))(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y"
    and src: "ri_proc_wf (G(n := Some K)) T X"
  shows "ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y"
proof -
  note fin = ri_proc_wf_finite[OF src]
  have fg: "finite (dom G)" using fin[THEN conjunct1] unfolding ri_scope_dom_update by simp
  have pair_at: "ri_subst_pair (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X"
    by (rule ri_subst_pair_name_lift, rule ri_subst_pair_id, fact fg, fact fin[THEN conjunct2], fact nf, fact mf)
  have fresh: "m \<notin> dom (G(n := Some K))" using mf ne unfolding ri_scope_dom_update by auto
  have eq: "(G(n := Some K))(m := Some K) = (G(m := Some K))(n := Some K)"
    by (rule ri_sc_update_comm, fact ne)
  have ext_at: "ri_ctx_extends (G(n := Some K)) ((G(m := Some K))(n := Some K))"
    unfolding eq[symmetric] by (rule ri_ctx_fresh_extend, fact fresh)
  show ?thesis by (rule ri_proc_subst_context_restriction, fact graph, fact src, fact pair_at, fact ext_at,
      simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_maps_agree_def)
qed


section \<open>Causal Private NCom\<close>

(* Source theory: RI_Causal_Private_NCom (v1.1.0). Original body follows. *)

text \<open>The two projections are cut out of the actual closed SC
certificate. The same contexts, with only the selected owner opened,
then realize the original primitive and terminal. In particular there
is no choice of another live owner or another receiver.\<close>
theorem ri_cpar_private_ncom_factor:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and mf: "m \<notin> dom G"
  shows "\<exists>D E c M xs ys. G a = Some RINameKind \<and> J m = Some K \<and> n \<notin> dom J \<and>
    ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B \<and>
    ri_act_wf G T (ri_red_path r) J U \<and> m \<in> ri_boundary_binders (ri_red_path r) \<and>
    ri_all_sc_route G T (RIPPar F P) (ri_act_plug (ri_red_path r) L) c M \<and>
    set xs = ri_colour_side RIBLeft M \<and> set ys = ri_colour_side RIBRight M \<and>
    ri_private_factor G T (ri_red_path r) J U (RIPNOut a m) (RIPNIn a n K A) m K xs ys D E \<and>
    ri_sc G T F (ri_act_plug D (RIPPar (RIPNOut a m) RIPZero)) \<and>
    ri_sc G T P (ri_act_plug E (RIPPar RIPZero (RIPNIn a n K A))) \<and>
    ri_sc G T (RIPNew m K (ri_act_plug (ri_open_selected_frame m (ri_red_path r)) B)) V"
proof -
  let ?C = "ri_red_path r"
  let ?Sender = "RIPNOut a m :: 'd ri_proc"
  let ?I = "RIPNIn a n K A"
  from ri_cpar_ncom_boundary[OF red leaf sender receiver] obtain c q M where
    ctx: "ri_act_wf G T ?C J U" and prim: "ri_prim_cert k J U L W (RIBPNCom a m n K A B)"
    and le: "L = RIPPar ?Sender ?I" and we: "W = B"
    and graph: "ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B"
    and nf: "n \<notin> dom J" and ga: "G a = Some RINameKind"
    and absent: "a \<notin> ri_boundary_binders ?C"
    and route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c M"
    and lp: "(RIBLeft # i,ri_active_address ?C @ [RIBLeft]) \<in> M"
    and rp: "(RIBRight # j,ri_active_address ?C @ [RIBRight]) \<in> M"
    and post: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    and ca: "ri_nport_public F i False a"
    and payload: "if m \<in> ri_boundary_binders ?C then m \<notin> dom G \<and> J m = Some K
     else G m = Some K \<and> ri_nport_public F i True m \<and>
       \<not> ri_leaf_shared (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) (ri_active_address ?C @ [RIBLeft])"
    by (elim exE conjE)
  have bound: "m \<in> ri_boundary_binders ?C" and jm: "J m = Some K" using mf payload by (auto split: if_splits)
  note pw = ri_prim_typed[OF ri_prim_cert_forget[OF prim]]
  note parts = ri_completion_wf_par_components[OF pw[THEN conjunct1, unfolded le]]
  note ow = parts[THEN conjunct1]
  note iw = parts[THEN conjunct2]
  have bw: "ri_proc_wf J U B" by (fact pw[THEN conjunct2, unfolded we])
  have finite_pos: "finite (ri_all_positions (ri_act_plug ?C L))"
    by (rule ri_all_positions_finite, rule ri_sc_target, rule ri_all_sc_route_forget, fact route)
  have xl: "ri_colour_side RIBLeft M \<subseteq> ri_all_positions (ri_act_plug ?C L)"
    using ri_colour_side_partition(2)[OF route] by blast
  have yr: "ri_colour_side RIBRight M \<subseteq> ri_all_positions (ri_act_plug ?C L)"
    using ri_colour_side_partition(2)[OF route] by blast
  have fl: "finite (ri_colour_side RIBLeft M)" by (rule finite_subset, fact xl, fact finite_pos)
  have fr: "finite (ri_colour_side RIBRight M)" by (rule finite_subset, fact yr, fact finite_pos)
  from ri_all_finite_list[OF fl] obtain xs where dx: "distinct xs" and sx: "set xs = ri_colour_side RIBLeft M" by (elim exE conjE)
  from ri_all_finite_list[OF fr] obtain ys where dy: "distinct ys" and sy: "set ys = ri_colour_side RIBRight M" by (elim exE conjE)
  have ok: "ri_colour_ok (ri_act_plug ?C (RIPPar ?Sender ?I)) xs ys"
    by (rule ri_colour_routed_ok, fact route[unfolded le], fact dx, fact dy, fact sx, fact sy)
  have lx: "ri_active_address ?C @ [RIBLeft] \<in> set xs" unfolding sx ri_colour_side_def using lp by blast
  have ry: "ri_active_address ?C @ [RIBRight] \<in> set ys" unfolding sy ri_colour_side_def using rp by blast
  have ol: "[] \<in> ri_all_positions ?Sender" by simp
  have ir: "[] \<in> ri_all_positions ?I" by simp
  have live: "m \<in> ri_proc_names ?Sender" by (simp add: ri_names_nout)
  from ri_causal_private_factor[OF ctx ow iw ol ir live jm ok lx ry] obtain D E where f:
    "ri_private_factor G T ?C J U ?Sender ?I m K xs ys D E" by (elim exE)
  note fc = f[unfolded ri_private_factor_def]
  note cf = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, unfolded ri_colour_fact_def]
  have fsc: "ri_sc G T F (ri_act_plug D (RIPPar ?Sender RIPZero))"
    by (rule ri_colour_right_erase, fact route[unfolded le], fact dy, fact sy, fact cf[THEN conjunct1])
  have psc: "ri_sc G T P (ri_act_plug E (RIPPar RIPZero ?I))"
    by (rule ri_causal_colour_left_erase, fact route[unfolded le], fact dx, fact sx, fact cf[THEN conjunct2, THEN conjunct1])
  have ex: "ri_owner_extract G T m K (ri_act_plug ?C B) (ri_act_plug (ri_open_selected_frame m ?C) B)"
    by (rule ri_causal_open_extract_any, fact ctx, fact bound, fact jm, fact bw)
  have close_at: "ri_sc G T (RIPNew m K (ri_act_plug (ri_open_selected_frame m ?C) B)) (ri_act_plug ?C B)"
    by (rule ri_sc.SCSym, rule ri_owner_extract_reclose, fact ex)
  have postB: "ri_sc G T (ri_act_plug ?C B) V" by (rule ri_sc_route_forget, fact post[unfolded we])
  have seal_at: "ri_sc G T (RIPNew m K (ri_act_plug (ri_open_selected_frame m ?C) B)) V"
    by (rule ri_sc.SCTrans, fact close_at, fact postB)
  show ?thesis by (rule exI[where x=D], rule exI[where x=E], rule exI[where x=c], rule exI[where x=M], rule exI[where x=xs], rule exI[where x=ys],
      rule conjI, fact ga, rule conjI, fact jm, rule conjI, fact nf, rule conjI, fact graph, rule conjI, fact ctx, rule conjI, fact bound,
      rule conjI, fact route, rule conjI, fact sx, rule conjI, fact sy, rule conjI, fact f, rule conjI, fact fsc, rule conjI, fact psc, fact seal_at)
qed

text \<open>Raw private crossing decomposition. The fresh receive graph
uses the original actual continuation. Its domain is the input world,
not the already opened sender world. The same m is resealed at V.\<close>
theorem ri_cpar_private_ncom_raw:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and mf: "m \<notin> dom G"
  shows "\<exists>S X Y. G a = Some RINameKind \<and> n \<notin> dom G \<and> n \<noteq> m \<and>
    ri_lts k G T F (RIABOut a m K) S \<and>
    ri_lts k G T P (RIANIn a n K) X \<and>
    ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y \<and>
    ri_sc G T (RIPNew m K (RIPPar S Y)) V"
proof -
  let ?C = "ri_red_path r"
  let ?Sender = "RIPNOut a m :: 'd ri_proc"
  let ?I = "RIPNIn a n K A"
  let ?G = "G(m := Some K)"
  from ri_cpar_private_ncom_factor[OF red leaf sender receiver mf] obtain D E c M xs ys where
    ga: "G a = Some RINameKind" and jm: "J m = Some K" and nf: "n \<notin> dom J"
    and graph: "ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B"
    and ctx: "ri_act_wf G T ?C J U" and bound: "m \<in> ri_boundary_binders ?C"
    and route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c M"
    and sx: "set xs = ri_colour_side RIBLeft M" and sy: "set ys = ri_colour_side RIBRight M"
    and f: "ri_private_factor G T ?C J U ?Sender ?I m K xs ys D E"
    and fsc: "ri_sc G T F (ri_act_plug D (RIPPar ?Sender RIPZero))"
    and psc: "ri_sc G T P (ri_act_plug E (RIPPar RIPZero ?I))"
    and seal_at: "ri_sc G T (RIPNew m K (ri_act_plug (ri_open_selected_frame m ?C) B)) V" by (elim exE conjE)
  note fc = f[unfolded ri_private_factor_def]
  note dc = fc[THEN conjunct1]
  note ec = fc[THEN conjunct2, THEN conjunct1]
  note db = fc[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note eb = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  let ?D = "ri_open_selected_frame m D"
  let ?E = "ri_open_selected_frame m E"
  let ?S = "ri_act_plug ?D RIPZero"
  let ?X = "ri_act_plug ?E A"
  let ?Y = "ri_act_plug ?E B"
  have prim: "ri_prim_cert k J U L W (RIBPNCom a m n K A B)"
    using ri_red_cert_joint_normalize_fixed_leaf[OF red leaf] by blast
  note data = ri_prim_cert_ncom_data[OF prim]
  have le: "L = RIPPar ?Sender ?I" by (fact data[THEN conjunct1])
  have we: "W = B" using data by blast
  note pw = ri_prim_typed[OF ri_prim_cert_forget[OF prim]]
  note parts = ri_completion_wf_par_components[OF pw[THEN conjunct1, unfolded le]]
  note ow = parts[THEN conjunct1]
  note iw = parts[THEN conjunct2]
  have aw: "ri_proc_wf (J(n := Some K)) U A" by (rule ri_proc_subst_source, fact graph)
  have bw: "ri_proc_wf J U B" by (fact pw[THEN conjunct2, unfolded we])
  have zw: "ri_proc_wf J U RIPZero" by (rule ri_colour_zero_wf, fact ow)
  have od: "ri_act_wf ?G T ?D J U" by (rule ri_causal_open_wf_total, fact dc, fact jm)
  have oe: "ri_act_wf ?G T ?E J U" by (rule ri_causal_open_wf_total, fact ec, fact jm)
  have oc: "ri_act_wf ?G T (ri_open_selected_frame m ?C) J U" by (rule ri_causal_open_wf_total, fact ctx, fact jm)
  have nfg: "n \<notin> dom G" using nf ri_prefix_context_dom[OF ctx] by blast
  have nm: "n \<noteq> m" using nf jm by auto
  have am: "a \<noteq> m" using ga mf by auto
  have ab: "a \<notin> ri_boundary_binders D" using db ri_prefix_context_binders_disjoint[OF ctx] ga by auto
  have ad: "a \<notin> ri_boundary_binders ?D" unfolding ri_causal_open_binders[OF dc] using ab by simp
  have md: "m \<notin> ri_boundary_binders ?D" unfolding ri_causal_open_binders[OF dc] by simp
  have dbound: "m \<in> ri_boundary_binders D" using db bound by simp
  have ebound: "m \<in> ri_boundary_binders E" using eb bound by simp
  have extractF: "ri_owner_extract G T m K (ri_act_plug D (RIPPar ?Sender RIPZero)) (ri_act_plug ?D (RIPPar ?Sender RIPZero))"
    by (rule ri_causal_open_extract_any, fact dc, fact dbound, fact jm, rule ri_colour_par_wf, fact ow, fact zw)
  have expose0: "ri_sc ?G T (ri_act_plug ?D (RIPPar ?Sender RIPZero)) (ri_act_plug ?D ?Sender)"
    by (rule ri_act_plug_sc, fact od, rule ri_sc_par_unit, fact ow)
  have expose1: "ri_sc ?G T (ri_act_plug ?D ?Sender) (RIPPar ?Sender ?S)"
    by (rule ri_causal_nout_context_expose, fact od, fact ow, fact ad, fact md)
  have expose: "ri_sc ?G T (ri_act_plug ?D (RIPPar ?Sender RIPZero)) (RIPPar ?Sender ?S)"
    by (rule ri_sc.SCTrans, fact expose0, fact expose1)
  have nout: "ri_lts k ?G T (ri_act_plug ?D (RIPPar ?Sender RIPZero)) (RIANOut a m) ?S"
    by (rule ri_nout_exposure_lts, fact expose)
  have bout0: "ri_lts k G T (ri_act_plug D (RIPPar ?Sender RIPZero)) (RIABOut a m K) ?S"
    by (rule ri_owner_extract_bout, fact extractF, fact ga, fact nout)
  have bout: "ri_lts k G T F (RIABOut a m K) ?S" by (rule ri_lts_source_sc, fact fsc, fact bout0)
  have no: "m \<notin> ri_proc_names (ri_act_plug ?E (RIPPar RIPZero ?I))"
    by (rule mp, fact fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1], fact bound)
  have iw0: "ri_proc_wf J U (RIPPar RIPZero ?I)" by (rule ri_colour_par_wf, fact zw, fact iw)
  have extractP: "ri_owner_extract G T m K (ri_act_plug E (RIPPar RIPZero ?I)) (ri_act_plug ?E (RIPPar RIPZero ?I))"
    by (rule ri_causal_open_extract_any, fact ec, fact ebound, fact jm, fact iw0)
  have small: "ri_proc_wf G T (ri_act_plug ?E (RIPPar RIPZero ?I))"
    by (rule ri_proc_wf_drop_name, rule ri_owner_extract_target, fact extractP, fact mf, fact no)
  have pre0: "ri_sc G T P (ri_act_plug ?E (RIPPar RIPZero ?I))"
    by (rule ri_sc.SCTrans, fact psc, rule ri_sc.SCTrans, rule ri_owner_extract_reclose, fact extractP,
      rule ri_sc_vacuous_new, fact small, fact mf)
  have pre_big: "ri_sc ?G T (ri_act_plug ?E (RIPPar RIPZero ?I)) (ri_act_plug ?E ?I)"
    by (rule ri_act_plug_sc, fact oe, rule ri_sc.SCSym, rule ri_colour_left_unit, fact iw)
  have pre_small: "ri_sc G T (ri_act_plug ?E (RIPPar RIPZero ?I)) (ri_act_plug ?E ?I)"
    by (rule ri_sc_strengthen_names, fact pre_big, rule ri_ctx_fresh_extend, fact mf, rule ri_proc_wf_names, fact small)
  have pre: "ri_sc G T P (ri_act_plug ?E ?I)" by (rule ri_sc.SCTrans, fact pre0, fact pre_small)
  have noI: "m \<notin> ri_proc_names ?I"
  proof
    assume hit: "m \<in> ri_proc_names ?I"
    have b: "m \<in> ri_proc_names (RIPPar RIPZero ?I)" unfolding ri_names_par by (rule UnI2, fact hit)
    have mb: "m \<notin> ri_boundary_binders ?E" unfolding ri_causal_open_binders[OF ec] by simp
    have bad: "m \<in> ri_proc_names (ri_act_plug ?E (RIPPar RIPZero ?I))" by (rule ri_causal_plug_live, fact b, fact mb)
    show False by (rule notE[OF no bad])
  qed
  have noA: "m \<notin> ri_proc_names A" using noI nm unfolding ri_names_nin by auto
  have none: "G m = None" using mf unfolding dom_def by simp
  have env0: "?G(m := None) = G" by (rule ext, simp add: fun_upd_apply none)
  have gm: "?G m = Some K" by simp
  have ctx_small: "ri_act_wf G T ?E (J(m := None)) U"
    by (rule ri_causal_ctx_drop_name[OF oe gm no, unfolded env0])
  have ja: "(J(n := Some K)) m = Some K" using jm nm by simp
  have a0: "ri_proc_wf ((J(n := Some K))(m := None)) U A"
    by (rule ri_causal_remove_name_wf, fact aw, fact ja, fact noA)
  have envA: "(J(n := Some K))(m := None) = (J(m := None))(n := Some K)"
    by (rule ri_sc_update_comm, fact nm)
  have nf_small: "n \<notin> dom (J(m := None))" using nf nm by simp
  have nin0: "ri_lts k G T (ri_act_plug ?E ?I) (RIANIn a n K) ?X"
    by (rule ri_causal_nin_context, fact ctx_small, fact nf_small, fact ga, fact a0[unfolded envA])
  have nin: "ri_lts k G T P (RIANIn a n K) ?X"
    by (rule ri_nin_rebuild_cong, fact pre, fact nin0, rule ri_sc.SCRef,
        fact ri_lts_subject[OF nin0, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have graph_big: "ri_proc_subst (?G(n := Some K)) T ?G T (id(n := m)) RI_X ?X ?Y"
    by (rule ri_causal_receive_context, fact oe, fact nf, fact gm, fact graph)
  have graph_small: "ri_proc_subst (G(n := Some K)) T ?G T (id(n := m)) RI_X ?X ?Y"
    by (rule ri_causal_fresh_graph_restrict, fact nfg, fact mf, fact nm, fact graph_big,
        fact ri_lts_subject[OF nin, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have ns: "ri_proc_names B \<subseteq> ri_proc_names L"
    by (rule ri_causal_prim_names_subset[OF ri_prim_cert_forget[OF prim], unfolded we])
  have sub: "ri_proc_names B \<subseteq> ri_proc_names ?I \<union> {m}"
    using ns unfolding le ri_names_par ri_names_nout ri_names_nin by blast
  have zsub: "ri_proc_names (RIPZero :: 'd ri_proc) \<subseteq> ri_proc_names ?Sender \<union> {m}" by (simp add: ri_names_zero)
  have split: "ri_sc ?G T (ri_act_plug (ri_open_selected_frame m ?C) (RIPPar RIPZero B))
    (RIPPar (ri_act_plug ?D (RIPPar RIPZero RIPZero)) (ri_act_plug ?E (RIPPar RIPZero B)))"
    by (rule mp, rule mp, rule mp, rule mp, rule uniform[THEN spec, THEN spec], fact zw, fact bw, fact zsub, fact sub)
  have start: "ri_sc ?G T (ri_act_plug (ri_open_selected_frame m ?C) B) (ri_act_plug (ri_open_selected_frame m ?C) (RIPPar RIPZero B))"
    by (rule ri_act_plug_sc, fact oc, rule ri_colour_left_unit, fact bw)
  have left_unit: "ri_sc ?G T (ri_act_plug ?D (RIPPar RIPZero RIPZero)) ?S"
    by (rule ri_act_plug_sc, fact od, rule ri_sc_par_unit, fact zw)
  have right_unit: "ri_sc ?G T (ri_act_plug ?E (RIPPar RIPZero B)) ?Y"
    by (rule ri_act_plug_sc, fact oe, rule ri_sc.SCSym, rule ri_colour_left_unit, fact bw)
  have opened: "ri_sc ?G T (ri_act_plug (ri_open_selected_frame m ?C) B) (RIPPar ?S ?Y)"
    by (rule ri_sc.SCTrans, fact start, rule ri_sc.SCTrans, fact split, rule ri_sc.SCPar, fact left_unit, fact right_unit)
  note fin = ri_proc_wf_finite[OF ri_sc_source[OF fsc]]
  have close_at: "ri_sc G T (RIPNew m K (RIPPar ?S ?Y)) (RIPNew m K (ri_act_plug (ri_open_selected_frame m ?C) B))"
    by (rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf, rule ri_sc.SCSym, fact opened)
  have terminal: "ri_sc G T (RIPNew m K (RIPPar ?S ?Y)) V"
    by (rule ri_sc.SCTrans, fact close_at, fact seal_at)
  show ?thesis by (rule exI[where x="?S"], rule exI[where x="?X"], rule exI[where x="?Y"],
      rule conjI, fact ga, rule conjI, fact nfg, rule conjI, fact nm, rule conjI, fact bout, rule conjI, fact nin,
      rule conjI, fact graph_small, fact terminal)
qed

text \<open>The opposite direction uses the SAME primitive leaf and the
explicit parallel-commutation transport of its two selected slots.\<close>
theorem ri_cpar_private_ncom_raw_swapped:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
    and mf: "m \<notin> dom G"
  shows "\<exists>S X Y. G a = Some RINameKind \<and> n \<notin> dom G \<and> n \<noteq> m \<and>
    ri_lts k G T P (RIABOut a m K) S \<and>
    ri_lts k G T F (RIANIn a n K) X \<and>
    ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y \<and>
    ri_sc G T (RIPNew m K (RIPPar S Y)) V"
proof -
  from ri_cpar_swap_record[OF red leaf] obtain r' where
    swapped: "ri_red_cert k G T (RIPPar P F) V r'"
    and eq: "ri_red_leaf r' = ri_red_leaf r"
    and sides: "\<forall>t l h. (t,l) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B)) \<longrightarrow>
      (ri_record_prefix_origin r t l = RIBLeft # h \<longrightarrow> ri_record_prefix_origin r' t l = RIBRight # h) \<and>
      (ri_record_prefix_origin r t l = RIBRight # h \<longrightarrow> ri_record_prefix_origin r' t l = RIBLeft # h)" by (elim exE conjE)
  have leaf': "ri_red_leaf r' = (J,U,L,W,RIBPNCom a m n K A B)" unfolding eq by (fact leaf)
  have os: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have ins: "(RITagNIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have send': "ri_record_prefix_origin r' RITagNOut [RIBLeft] = RIBLeft # i" using sides os sender by blast
  have recv': "ri_record_prefix_origin r' RITagNIn [RIBRight] = RIBRight # j" using sides ins receiver by blast
  show ?thesis by (rule ri_cpar_private_ncom_raw, fact swapped, fact leaf', fact send', fact recv', fact mf)
qed


section \<open>Causal Private Close\<close>

(* Source theory: RI_Causal_Private_Close (v1.1.0). Original body follows. *)

text \<open>A shared private owner is closed only AFTER common parallel
composition in its opened world. This is a constructor result for the
causal family, not an assertion that the family already is NWSS.\<close>
lemma ri_causal_common_close:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel_at: "ri_causal R (G(n := Some K)) H T X Y"
    and cx: "ri_name_close_at G H T n K X U" and cy: "ri_name_close_at G H T n K Y V"
  shows "ri_causal R G H T U V"
proof -
  have xc: "X \<in> ri_config_carrier (G(n := Some K)) H T"
    by (rule conjunct1, rule ri_causal_carriers, fact rel_at)
  have wf: "ri_world_wf (G(n := Some K)) H T" by (rule ri_config_carrier_world, fact xc)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), fact wf)
  have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
  obtain h :: ri_handle where ah: "atom h \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
  have hf: "h \<notin> dom H" using ah by auto
  from ri_close_prom_seal_reverse[OF cx hf] obtain A where px: "ri_promotion G H T n h K X A"
    and sx: "ri_handle_seal G H T h K A U" by (elim exE conjE)
  from ri_close_prom_seal_reverse[OF cy hf] obtain B where py: "ri_promotion G H T n h K Y B"
    and sy: "ri_handle_seal G H T h K B V" by (elim exE conjE)
  have middle: "ri_causal R G (H(h := Some K)) T A B"
    by (rule ri_causal.CProm, fact rel_at, fact px, fact py)
  show ?thesis by (rule ri_causal.CSeal, fact middle, fact sx, fact sy)
qed

lemma ri_causal_common_par_close:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and cq: "ri_config_rep (G(n := Some K)) H T c Q"
    and cf: "ri_config_rep (G(n := Some K)) H T c F"
    and rel_at: "ri_causal R (G(n := Some K)) H T
      (ri_config_class (G(n := Some K)) H T c P) (ri_config_class (G(n := Some K)) H T c Q)"
  shows "ri_causal R G H T (ri_config_class G H T c (RIPNew n K (RIPPar F P)))
    (ri_config_class G H T c (RIPNew n K (RIPPar F Q)))"
proof -
  have par_at: "ri_causal R (G(n := Some K)) H T
    (ri_config_class (G(n := Some K)) H T c (RIPPar F P))
    (ri_config_class (G(n := Some K)) H T c (RIPPar F Q))"
    by (rule ri_causal.CPar, fact rel_at, fact cp, fact cq, fact cf)
  have cx: "ri_name_close_at G H T n K
    (ri_config_class (G(n := Some K)) H T c (RIPPar F P))
    (ri_config_class G H T c (RIPNew n K (RIPPar F P)))"
    by (rule ri_name_close_atI, fact nf, rule ri_cpar_rep, fact cf, fact cp)
  have cy: "ri_name_close_at G H T n K
    (ri_config_class (G(n := Some K)) H T c (RIPPar F Q))
    (ri_config_class G H T c (RIPNew n K (RIPPar F Q)))"
    by (rule ri_name_close_atI, fact nf, rule ri_cpar_rep, fact cf, fact cq)
  show ?thesis by (rule ri_causal_common_close, fact par_at, fact cx, fact cy)
qed

end
