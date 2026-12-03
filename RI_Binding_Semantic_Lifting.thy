theory RI_Binding_Semantic_Lifting
  imports RI_Name_Residual RI_Handle_Residual
begin

text \<open>Changing the bound handle does not change the concrete derivative.
Both extended charts designate the very same emitted name.\<close>
lemma ri_handle_res_rename_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes a: "a \<notin> dom H" and b: "b \<notin> dom H"
    and cp: "ri_config_rep G (H(a := Some K)) T (c(a := m)) Q"
    and d: "ri_chart_ok G (H(b := Some K)) (c(b := m))"
  shows "ri_handle_res_alpha G H T K a (ri_config_class G (H(a := Some K)) T (c(a := m)) Q)
    b (ri_config_class G (H(b := Some K)) T (c(b := m)) Q)"
proof -
  have iso: "ri_world_iso G (H(a := Some K)) G (H(b := Some K)) id (ri_single_move a b)"
    by (rule ri_handle_res_iso, fact a, fact b)
  have r: "ri_iso_realizes G (H(a := Some K)) id (ri_single_move a b) (c(a := m)) (c(b := m)) 0"
  proof (unfold ri_iso_realizes_def, rule conjI)
    show "ri_name_only_perm 0" by (rule ri_name_only_zero)
    show "\<forall>u\<in>ri_refs G (H(a := Some K)). 0 \<bullet> ri_realize_ref (c(a := m)) u =
      ri_realize_ref (c(b := m)) (ri_iso_ref id (ri_single_move a b) u)"
    proof (rule ballI)
      fix u assume u: "u \<in> ri_refs G (H(a := Some K))"
      show "0 \<bullet> ri_realize_ref (c(a := m)) u = ri_realize_ref (c(b := m)) (ri_iso_ref id (ri_single_move a b) u)"
      proof (cases u)
        case (RIPublic n)
        show ?thesis unfolding RIPublic by (simp only: permute_zero ri_realize_ref.simps ri_iso_ref.simps id_apply)
      next
        case (RIHandle h)
        have h: "h \<in> insert a (dom H)" using u unfolding RIHandle ri_refs_def ri_scope_dom_update by auto
        show ?thesis
        proof (cases "h = a")
          case True
          show ?thesis unfolding RIHandle True
            by (simp only: permute_zero ri_realize_ref.simps ri_iso_ref.simps ri_single_move_at fun_upd_same)
        next
          case False
          have hm: "h \<in> dom H" using h False by auto
          have hb: "h \<noteq> b" using hm b by auto
          show ?thesis unfolding RIHandle
            by (simp add: permute_zero ri_single_move_def False hb)
        qed
      qed
    qed
  qed
  have act: "ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b)
    (ri_config_class G (H(a := Some K)) T (c(a := m)) Q)
    (ri_config_class G (H(b := Some K)) T (c(b := m)) (0 \<bullet> Q))"
    by (rule ri_world_action_intro, fact iso, fact cp, fact d, fact r)
  show ?thesis unfolding ri_handle_res_alpha_def
    by (rule conjI, fact a, rule conjI, fact b, fact act[unfolded permute_zero])
qed

lemma ri_bout_class_alpha:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_bout_class_step k G H T X u K a Y"
    and al: "ri_handle_res_alpha G H T K a Y b Z"
  shows "ri_bout_class_step k G H T X u K b Z"
proof -
  from st obtain c P m Q where cp: "ri_config_rep G H T c P" and u: "u \<in> ri_refs G H"
    and a: "a \<notin> dom H" and X: "X = ri_config_class G H T c P"
    and raw: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
    and Y: "Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q"
    unfolding ri_bout_class_step_def by (elim conjE exE)
  have b: "b \<notin> dom H" by (rule ri_handle_res_alpha_parts(2), fact al)
  have qa: "ri_config_rep G (H(a := Some K)) T (c(a := m)) Q"
    by (rule ri_bout_endpoint, fact cp, fact a, fact raw)
  have qb: "ri_config_rep G (H(b := Some K)) T (c(b := m)) Q"
    by (rule ri_bout_endpoint, fact cp, fact b, fact raw)
  have al2: "ri_handle_res_alpha G H T K a Y b (ri_config_class G (H(b := Some K)) T (c(b := m)) Q)"
    unfolding Y by (rule ri_handle_res_rename_rep, fact a, fact b, fact qa, rule ri_config_rep_chart, fact qb)
  have Z: "Z = ri_config_class G (H(b := Some K)) T (c(b := m)) Q"
    by (rule ri_handle_res_alpha_unique, fact al, fact al2)
  show ?thesis unfolding X Z ri_bout_class_step_def
    by (rule conjI, fact u, rule conjI, fact b, rule exI[where x=c], rule exI[where x=P],
        rule exI[where x=m], rule exI[where x=Q], rule conjI, fact cp, rule conjI, rule refl,
        rule conjI, fact raw, rule refl)
qed

definition ri_bout_res_step :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_handle_res_class_type \<Rightarrow> bool" where
  "ri_bout_res_step k G H T X u K C \<longleftrightarrow>
    (\<exists>a Y. ri_bout_class_step k G H T X u K a Y \<and> C = ri_handle_res_class G H T K a Y)"

lemma ri_bout_res_step_open:
  assumes st: "ri_bout_res_step k G H T X u K C"
    and op: "ri_handle_res_open G H T K C b Z"
  shows "ri_bout_class_step k G H T X u K b Z"
proof -
  from st obtain a Y where raw: "ri_bout_class_step k G H T X u K a Y"
    and C: "C = ri_handle_res_class G H T K a Y" unfolding ri_bout_res_step_def by (elim exE conjE)
  have al: "ri_handle_res_alpha G H T K a Y b Z" by (fact op[unfolded C ri_handle_res_open_rep])
  show ?thesis by (rule ri_bout_class_alpha, fact raw, fact al)
qed

lemma ri_bout_res_step_target:
  assumes st: "ri_bout_res_step k G H T X u K C"
  shows "C \<in> ri_handle_res_carrier G H T K"
proof -
  from st obtain a Y where raw: "ri_bout_class_step k G H T X u K a Y"
    and C: "C = ri_handle_res_class G H T K a Y" unfolding ri_bout_res_step_def by (elim exE conjE)
  have a: "a \<notin> dom H" by (fact raw[unfolded ri_bout_class_step_def, THEN conjunct2, THEN conjunct1])
  have y: "Y \<in> ri_config_carrier G (H(a := Some K)) T" by (rule ri_bout_class_target, fact raw)
  show ?thesis unfolding ri_handle_res_carrier_def mem_Collect_eq
    by (rule exI[where x=a], rule exI[where x=Y], rule conjI, fact a, rule conjI, fact y, fact C)
qed


lemma ri_bout_res_step_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and u: "u \<in> ri_refs G H" and b: "b \<notin> dom H"
  shows "ri_bout_res_step k G H T (ri_config_class G H T c P) u K C \<longleftrightarrow>
    (\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
      C = ri_handle_res_class G H T K b (ri_config_class G (H(b := Some K)) T (c(b := m)) Q))"
proof (rule iffI)
  assume st: "ri_bout_res_step k G H T (ri_config_class G H T c P) u K C"
  from st obtain a Y where raw: "ri_bout_class_step k G H T (ri_config_class G H T c P) u K a Y"
    and C: "C = ri_handle_res_class G H T K a Y" unfolding ri_bout_res_step_def by (elim conjE exE)
  have a: "a \<notin> dom H" by (fact raw[unfolded ri_bout_class_step_def, THEN conjunct2, THEN conjunct1])
  have y: "Y \<in> ri_config_carrier G (H(a := Some K)) T" by (rule ri_bout_class_target, fact raw)
  have ex: "\<exists>Z. ri_handle_res_alpha G H T K a Y b Z"
    by (rule ri_handle_res_alpha_total, fact a, fact b, fact y)
  from ex obtain Z where al: "ri_handle_res_alpha G H T K a Y b Z" by (elim exE)
  have st2: "ri_bout_class_step k G H T (ri_config_class G H T c P) u K b Z"
    by (rule ri_bout_class_alpha, fact raw, fact al)
  have raw2: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
      Z = ri_config_class G (H(b := Some K)) T (c(b := m)) Q"
    by (rule ri_bout_class_step_rep[THEN iffD1], fact cp, fact u, fact b, fact st2)
  from raw2 obtain m Q where step: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
    and Z: "Z = ri_config_class G (H(b := Some K)) T (c(b := m)) Q" by (elim exE conjE)
  have eq: "ri_handle_res_class G H T K a Y = ri_handle_res_class G H T K b Z"
    by (rule ri_handle_res_class_eq[THEN iffD2], fact a, fact y, fact b, rule ri_handle_res_alpha_target, fact al, fact al)
  show "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
      C = ri_handle_res_class G H T K b (ri_config_class G (H(b := Some K)) T (c(b := m)) Q)"
    by (rule exI[where x=m], rule exI[where x=Q], rule conjI, fact step, rule trans, fact C, fact eq[unfolded Z])
next
  assume ex: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
      C = ri_handle_res_class G H T K b (ri_config_class G (H(b := Some K)) T (c(b := m)) Q)"
  from ex obtain m Q where step: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
    and C: "C = ri_handle_res_class G H T K b (ri_config_class G (H(b := Some K)) T (c(b := m)) Q)" by (elim exE conjE)
  let ?Y = "ri_config_class G (H(b := Some K)) T (c(b := m)) Q"
  have st: "ri_bout_class_step k G H T (ri_config_class G H T c P) u K b ?Y"
    unfolding ri_bout_class_step_def
    by (rule conjI, fact u, rule conjI, fact b, rule exI[where x=c], rule exI[where x=P],
        rule exI[where x=m], rule exI[where x=Q], rule conjI, fact cp, rule conjI, rule refl, rule conjI, fact step, rule refl)
  show "ri_bout_res_step k G H T (ri_config_class G H T c P) u K C" unfolding ri_bout_res_step_def
    by (rule exI[where x=b], rule exI[where x="?Y"], rule conjI, fact st, fact C)
qed

text \<open>Name input changes the public world. The same source refresh
extends to the new public coordinate, rather than allocating a handle.\<close>
lemma ri_nin_refresh_realizes:
  assumes r: "ri_chart_refresh G H T c d p" and m: "m \<notin> dom G"
  shows "ri_iso_realizes (G(m := Some K)) H (ri_single_move m (p \<bullet> m)) id c d p"
proof (unfold ri_iso_realizes_def, rule conjI)
  show "ri_name_only_perm p" by (fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  show "\<forall>u\<in>ri_refs (G(m := Some K)) H. p \<bullet> ri_realize_ref c u =
    ri_realize_ref d (ri_iso_ref (ri_single_move m (p \<bullet> m)) id u)"
  proof (rule ballI)
    fix u assume u: "u \<in> ri_refs (G(m := Some K)) H"
    show "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref (ri_single_move m (p \<bullet> m)) id u)"
    proof (cases u)
      case (RIPublic n)
      have n: "n \<in> insert m (dom G)" using u unfolding RIPublic ri_refs_def ri_scope_dom_update by auto
      show ?thesis
      proof (cases "n = m")
        case True
        show ?thesis unfolding RIPublic True by (simp only: ri_realize_ref.simps ri_iso_ref.simps ri_single_move_at)
      next
        case False
        have ng: "n \<in> dom G" using n False by auto
        have ref: "RIPublic n \<in> ri_refs G H" unfolding ri_refs_def by (rule UnI1, rule imageI, fact ng)
        have eq: "p \<bullet> ri_realize_ref c (RIPublic n) = ri_realize_ref d (RIPublic n)"
          by (rule ri_chart_refresh_ref, fact r, fact ref)
        show ?thesis unfolding RIPublic ri_iso_ref.simps ri_single_move_other[OF False] by (fact eq)
      qed
    next
      case (RIHandle h)
      have hm: "h \<in> dom H" using u unfolding RIHandle ri_refs_def by auto
      have ref: "RIHandle h \<in> ri_refs G H" unfolding ri_refs_def by (rule UnI2, rule imageI, fact hm)
      have eq: "p \<bullet> ri_realize_ref c (RIHandle h) = ri_realize_ref d (RIHandle h)"
        by (rule ri_chart_refresh_ref, fact r, fact ref)
      show ?thesis unfolding RIHandle ri_iso_ref.simps id_apply by (fact eq)
    qed
  qed
qed

lemma ri_nin_orbit_step:
  fixes G :: "'d::fs ri_nctx"
  assumes orb: "ri_config_orbit G H T c P d R" and u: "u \<in> ri_refs G H"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q"
  shows "\<exists>n S. ri_lts k (ri_chart_env G H d) T R (RIANIn (ri_realize_ref d u) n K) S \<and>
    ri_name_res_alpha G H T K m (ri_config_class (G(m := Some K)) H T c Q)
      n (ri_config_class (G(n := Some K)) H T d S)"
proof -
  from orb obtain p where cp: "ri_config_rep G H T c P" and dr: "ri_config_rep G H T d R"
    and r: "ri_chart_refresh G H T c d p" and sc: "ri_sc (ri_chart_env G H d) T (p \<bullet> P) R"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have d: "ri_chart_ok G H d" by (rule ri_config_rep_chart, fact dr)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d"
    by (rule ri_chart_refresh_env, fact r, fact c, fact d)
  have vals: "p \<bullet> T = T"
    by (rule ri_base_contexts_fixed(2), fact r[unfolded ri_chart_refresh_def, THEN conjunct1])
  have ref: "p \<bullet> ri_realize_ref c u = ri_realize_ref d u" by (rule ri_chart_refresh_ref, fact r, fact u)
  let ?E = "ri_chart_env G H d"
  let ?n = "p \<bullet> m"
  let ?l = "(RIANIn (ri_realize_ref d u) ?n K :: 'd ri_action)"
  have moved0: "ri_lts k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P)
    (ri_action_move p (RIANIn (ri_realize_ref c u) m K)) (p \<bullet> Q)" by (rule ri_lts_move_forward, fact step)
  have moved: "ri_lts k ?E T (p \<bullet> P) ?l (p \<bullet> Q)"
    by (fact moved0[unfolded env vals ri_action_move.simps ref])
  have body: "ri_proc_wf (ri_action_nctx ?E ?l) (ri_action_vctx ?E T ?l) (p \<bullet> Q)" by (rule ri_lts_subject, fact moved)
  have post: "ri_sc (ri_action_nctx ?E ?l) (ri_action_vctx ?E T ?l) (p \<bullet> Q) (p \<bullet> Q)" by (rule ri_sc.SCRef, fact body)
  have form: "ri_lts_ok ?E T R ?l (p \<bullet> Q)" unfolding ri_lts_ok_def
    by (rule conjI, rule ri_config_rep_proc, fact dr, rule conjI, rule ri_lts_label, fact moved, fact body)
  have st: "ri_lts k ?E T R ?l (p \<bullet> Q)"
    by (rule ri_lts.LCong, rule ri_sc.SCSym, fact sc, fact moved, fact post, fact form)
  have label: "ri_action_wf (ri_chart_env G H c) T (RIANIn (ri_realize_ref c u) m K)" by (rule ri_lts_label, fact step)
  have fresh: "m \<notin> dom (ri_chart_env G H c)" by (fact label[unfolded ri_action_wf.simps, THEN conjunct2])
  have m: "m \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact c, fact fresh)
  have label2: "ri_action_wf ?E T ?l" by (rule ri_lts_label, fact st)
  have fresh2: "?n \<notin> dom ?E" by (fact label2[unfolded ri_action_wf.simps, THEN conjunct2])
  have n: "?n \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact d, fact fresh2)
  have cq: "ri_config_rep (G(m := Some K)) H T c Q" by (rule ri_nin_endpoint, fact cp, fact step)
  have ds: "ri_config_rep (G(?n := Some K)) H T d (p \<bullet> Q)" by (rule ri_nin_endpoint, fact dr, fact st)
  have act: "ri_world_action (G(m := Some K)) H T (G(?n := Some K)) H (ri_single_move m ?n) id
    (ri_config_class (G(m := Some K)) H T c Q) (ri_config_class (G(?n := Some K)) H T d (p \<bullet> Q))"
    by (rule ri_world_action_intro, rule ri_name_res_iso, fact m, fact n, fact cq,
        rule ri_config_rep_chart, fact ds, rule ri_nin_refresh_realizes, fact r, fact m)
  have al: "ri_name_res_alpha G H T K m (ri_config_class (G(m := Some K)) H T c Q)
    ?n (ri_config_class (G(?n := Some K)) H T d (p \<bullet> Q))"
    unfolding ri_name_res_alpha_def by (rule conjI, fact m, rule conjI, fact n, fact act)
  show ?thesis by (rule exI[where x="?n"], rule exI[where x="p \<bullet> Q"], rule conjI, fact st, fact al)
qed

definition ri_nin_res_step :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_name_res_class_type \<Rightarrow> bool" where
  "ri_nin_res_step k G H T X u K C \<longleftrightarrow> u \<in> ri_refs G H \<and>
    (\<exists>c P m Q. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P \<and>
      ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q \<and>
      C = ri_name_res_class G H T K m (ri_config_class (G(m := Some K)) H T c Q))"

lemma ri_nin_res_step_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and u: "u \<in> ri_refs G H"
  shows "ri_nin_res_step k G H T (ri_config_class G H T c P) u K C \<longleftrightarrow>
    (\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q \<and>
      C = ri_name_res_class G H T K m (ri_config_class (G(m := Some K)) H T c Q))"
proof (rule iffI)
  assume st: "ri_nin_res_step k G H T (ri_config_class G H T c P) u K C"
  from st obtain d R n S where dr: "ri_config_rep G H T d R"
    and eq: "ri_config_class G H T c P = ri_config_class G H T d R"
    and raw: "ri_lts k (ri_chart_env G H d) T R (RIANIn (ri_realize_ref d u) n K) S"
    and C: "C = ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T d S)"
    unfolding ri_nin_res_step_def by (elim conjE exE)
  have orb: "ri_config_orbit G H T d R c P"
    by (rule ri_config_class_eq[THEN iffD1], fact dr, fact cp, fact eq[symmetric])
  have ex: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q \<and>
    ri_name_res_alpha G H T K n (ri_config_class (G(n := Some K)) H T d S) m (ri_config_class (G(m := Some K)) H T c Q)"
    by (rule ri_nin_orbit_step, fact orb, fact u, fact raw)
  from ex obtain m Q where raw2: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q"
    and al: "ri_name_res_alpha G H T K n (ri_config_class (G(n := Some K)) H T d S) m (ri_config_class (G(m := Some K)) H T c Q)"
    by (elim exE conjE)
  have eq2: "ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T d S) =
    ri_name_res_class G H T K m (ri_config_class (G(m := Some K)) H T c Q)"
    by (rule ri_name_res_class_eq[THEN iffD2], rule ri_name_res_alpha_parts(1), fact al,
        rule ri_name_res_alpha_source, fact al, rule ri_name_res_alpha_parts(2), fact al, rule ri_name_res_alpha_target, fact al, fact al)
  show "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q \<and>
    C = ri_name_res_class G H T K m (ri_config_class (G(m := Some K)) H T c Q)"
    by (rule exI[where x=m], rule exI[where x=Q], rule conjI, fact raw2, rule trans, fact C, fact eq2)
next
  assume ex: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q \<and>
    C = ri_name_res_class G H T K m (ri_config_class (G(m := Some K)) H T c Q)"
  from ex obtain m Q where raw: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q"
    and C: "C = ri_name_res_class G H T K m (ri_config_class (G(m := Some K)) H T c Q)" by (elim exE conjE)
  show "ri_nin_res_step k G H T (ri_config_class G H T c P) u K C" unfolding ri_nin_res_step_def
    by (rule conjI, fact u, rule exI[where x=c], rule exI[where x=P], rule exI[where x=m], rule exI[where x=Q],
        rule conjI, fact cp, rule conjI, rule refl, rule conjI, fact raw, fact C)
qed

lemma ri_nin_res_step_target:
  assumes st: "ri_nin_res_step k G H T X u K C"
  shows "C \<in> ri_name_res_carrier G H T K"
proof -
  from st obtain c P m Q where cp: "ri_config_rep G H T c P"
    and raw: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q"
    and C: "C = ri_name_res_class G H T K m (ri_config_class (G(m := Some K)) H T c Q)"
    unfolding ri_nin_res_step_def by (elim exE conjE)
  have label: "ri_action_wf (ri_chart_env G H c) T (RIANIn (ri_realize_ref c u) m K)" by (rule ri_lts_label, fact raw)
  have fresh: "m \<notin> dom (ri_chart_env G H c)" by (fact label[unfolded ri_action_wf.simps, THEN conjunct2])
  have m: "m \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact fresh)
  have q: "ri_config_rep (G(m := Some K)) H T c Q" by (rule ri_nin_endpoint, fact cp, fact raw)
  show ?thesis unfolding ri_name_res_carrier_def mem_Collect_eq
    by (rule exI[where x=m], rule exI[where x="ri_config_class (G(m := Some K)) H T c Q"], rule conjI, fact m,
        rule conjI, rule ri_config_class_member, fact q, fact C)
qed

end
