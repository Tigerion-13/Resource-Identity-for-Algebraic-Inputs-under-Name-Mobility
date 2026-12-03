theory RI_Causal_Private_Factor
  imports RI_Causal_Open_Projection
begin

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

end
