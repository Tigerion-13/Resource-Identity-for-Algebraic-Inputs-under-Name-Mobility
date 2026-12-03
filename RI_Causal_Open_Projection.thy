theory RI_Causal_Open_Projection
  imports RI_Causal_Private_Tau_Coverage
begin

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

end
