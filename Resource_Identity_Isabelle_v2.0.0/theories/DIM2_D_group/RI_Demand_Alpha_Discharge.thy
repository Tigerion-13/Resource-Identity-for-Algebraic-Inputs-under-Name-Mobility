theory RI_Demand_Alpha_Discharge
  imports RI_Name_Residual
    RI_Handle_Residual
begin

section \<open>Binding Semantic Lifting\<close>

(* Source theory: RI_Binding_Semantic_Lifting (v1.1.0). Original body follows. *)

text \<open>Changing the bound handle does not change the concrete derivative.
Both extended charts designate the very same emitted name.\<close>
lemma ri_handle_res_rename_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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

definition ri_bout_res_step :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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

definition ri_nin_res_step :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_name_res_class_type \<Rightarrow> bool" where
  "ri_nin_res_step k G H T X u K C \<longleftrightarrow> u \<in> ri_refs G H \<and>
    (\<exists>c P m Q. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P \<and>
      ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q \<and>
      C = ri_name_res_class G H T K m (ri_config_class (G(m := Some K)) H T c Q))"

lemma ri_nin_res_step_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Demand Binder Alignment\<close>

(* Source theory: RI_Demand_Binder_Alignment (v1.1.0). Original body follows. *)

text \<open>Finite value-variable alignment, including overlapping binder
sets. Only value atoms are swapped; all names and handles remain fixed.\<close>
definition ri_value_only_perm :: "perm \<Rightarrow> bool" where
  "ri_value_only_perm p \<longleftrightarrow>
    (\<forall>a::ri_name. p \<bullet> a = a) \<and> (\<forall>h::ri_handle. p \<bullet> h = h)"

lemma ri_value_only_zero: "ri_value_only_perm 0"
  unfolding ri_value_only_perm_def by (simp add: permute_zero)

lemma ri_value_only_plus:
  assumes p: "ri_value_only_perm p" and q: "ri_value_only_perm q"
  shows "ri_value_only_perm (q + p)"
  using p q unfolding ri_value_only_perm_def permute_plus by auto

lemma ri_value_only_swap:
  fixes a b :: ri_vvar
  shows "ri_value_only_perm (atom a \<rightleftharpoons> atom b)"
proof (unfold ri_value_only_perm_def, rule conjI)
  show "\<forall>x::ri_name. (atom a \<rightleftharpoons> atom b) \<bullet> x = x"
  proof (rule allI)
    fix x :: ri_name
    have fr: "atom a \<sharp> x" "atom b \<sharp> x" by (simp_all add: fresh_def supp_at_base)
    show "(atom a \<rightleftharpoons> atom b) \<bullet> x = x"
      by (rule swap_fresh_fresh, fact fr(1), fact fr(2))
  qed
  show "\<forall>h::ri_handle. (atom a \<rightleftharpoons> atom b) \<bullet> h = h"
  proof (rule allI)
    fix h :: ri_handle
    have fr: "atom a \<sharp> h" "atom b \<sharp> h" by (simp_all add: fresh_def supp_at_base)
    show "(atom a \<rightleftharpoons> atom b) \<bullet> h = h"
      by (rule swap_fresh_fresh, fact fr(1), fact fr(2))
  qed
qed

lemma ri_value_swap_base_fixes:
  fixes a b :: ri_vvar
  assumes a: "a \<notin> dom T" and b: "b \<notin> dom T"
  shows "ri_base_fixes (atom a \<rightleftharpoons> atom b) G T"
proof (unfold ri_base_fixes_def, rule conjI)
  show "\<forall>x\<in>dom G. (atom a \<rightleftharpoons> atom b) \<bullet> x = x"
  proof (rule ballI)
    fix x :: ri_name assume "x \<in> dom G"
    show "(atom a \<rightleftharpoons> atom b) \<bullet> x = x"
      by (rule spec[where x=x], fact ri_value_only_swap[of a b, unfolded ri_value_only_perm_def, THEN conjunct1])
  qed
  show "\<forall>x\<in>dom T. (atom a \<rightleftharpoons> atom b) \<bullet> x = x"
  proof (rule ballI)
    fix x :: ri_vvar assume x: "x \<in> dom T"
    have ax: "a \<noteq> x" using a x by auto
    have bx: "b \<noteq> x" using b x by auto
    have na: "atom a \<noteq> atom x" using ax by simp
    have nb: "atom b \<noteq> atom x" using bx by simp
    show "(atom a \<rightleftharpoons> atom b) \<bullet> x = x"
      by (rule ri_swap_fix_atom, fact na, fact nb)
  qed
qed

lemma ri_binder_align_finite:
  fixes c d :: "'a \<Rightarrow> ri_vvar"
  assumes fin: "finite A" and ic: "inj_on c A" and idd: "inj_on d A"
    and fc: "c ` A \<inter> dom T = {}" and fd: "d ` A \<inter> dom T = {}"
  shows "\<exists>p. ri_base_fixes p G T \<and> (\<forall>h\<in>A. p \<bullet> c h = d h) \<and> ri_value_only_perm p"
  using fin ic idd fc fd
proof (induction A rule: finite_induct)
  case empty
  show ?case by (rule exI[where x=0]) (simp add: ri_base_fixes_zero ri_value_only_zero)
next
  case (insert h A)
  have ic: "inj_on c A"
  proof (rule inj_onI)
    fix j l :: 'a
    assume j: "j \<in> A" and l: "l \<in> A" and eq: "c j = c l"
    have ji: "j \<in> insert h A" by (rule insertI2, rule j)
    have li: "l \<in> insert h A" by (rule insertI2, rule l)
    show "j = l"
      by (rule inj_onD, rule insert.prems(1), rule eq, rule ji, rule li)
  qed
  have idd: "inj_on d A"
  proof (rule inj_onI)
    fix j l :: 'a
    assume j: "j \<in> A" and l: "l \<in> A" and eq: "d j = d l"
    have ji: "j \<in> insert h A" by (rule insertI2, rule j)
    have li: "l \<in> insert h A" by (rule insertI2, rule l)
    show "j = l"
      by (rule inj_onD, rule insert.prems(2), rule eq, rule ji, rule li)
  qed
  have fc: "c ` A \<inter> dom T = {}" using insert.prems(3) by auto
  have fd: "d ` A \<inter> dom T = {}" using insert.prems(4) by auto
  have ex: "\<exists>p. ri_base_fixes p G T \<and> (\<forall>j\<in>A. p \<bullet> c j = d j) \<and> ri_value_only_perm p"
    by (rule insert.IH, rule ic, rule idd, rule fc, rule fd)
  from ex obtain p where base: "ri_base_fixes p G T" and aligned: "\<forall>j\<in>A. p \<bullet> c j = d j"
    and only_values: "ri_value_only_perm p"
    by (elim exE conjE)
  let ?a = "p \<bullet> c h"
  let ?b = "d h"
  let ?s = "(atom ?a \<rightleftharpoons> atom ?b)"
  have cfr: "c h \<notin> dom T" using insert.prems(3) by auto
  have bfr: "?b \<notin> dom T" using insert.prems(4) by auto
  have afr: "?a \<notin> dom T"
  proof (rule notI)
    assume mem: "?a \<in> dom T"
    have pp: "p \<bullet> ?a = ?a" by (rule bspec, fact base[unfolded ri_base_fixes_def, THEN conjunct2], rule mem)
    have eq: "?a = c h" by (rule ri_boundary_perm_eq[THEN iffD1], rule pp)
    have bad: "c h \<in> dom T" by (fact mem[unfolded eq])
    show False using cfr bad by contradiction
  qed
  have sf: "ri_base_fixes ?s G T" by (rule ri_value_swap_base_fixes, fact afr, fact bfr)
  have base': "ri_base_fixes (?s + p) G T" by (rule ri_base_fixes_plus, rule sf, rule base)
  have mapped: "(?s + p) \<bullet> c h = d h"
    unfolding permute_plus by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have all: "\<forall>j\<in>insert h A. (?s + p) \<bullet> c j = d j"
  proof (rule ballI)
    fix j assume j: "j \<in> insert h A"
    show "(?s + p) \<bullet> c j = d j"
    proof (cases "j = h")
      case True show ?thesis unfolding True by (rule mapped)
    next
      case False
      have jA: "j \<in> A" using j False by simp
      have at: "p \<bullet> c j = d j" by (rule bspec, rule aligned, rule jA)
      have cne: "c j \<noteq> c h"
      proof (rule notI)
        assume eq: "c j = c h"
        have "j = h" by (rule inj_onD, rule insert.prems(1), rule eq, rule j, simp)
        with False show False by contradiction
      qed
      have dne: "d j \<noteq> d h"
      proof (rule notI)
        assume eq: "d j = d h"
        have "j = h" by (rule inj_onD, rule insert.prems(2), rule eq, rule j, simp)
        with False show False by contradiction
      qed
      have ane: "d j \<noteq> ?a"
        unfolding at[symmetric] ri_boundary_perm_eq by (fact cne)
      have fresh_a: "atom ?a \<sharp> d j" using ane by (auto simp: fresh_def supp_at_base)
      have fresh_b: "atom ?b \<sharp> d j" using dne by (auto simp: fresh_def supp_at_base)
      have fixed: "?s \<bullet> d j = d j" by (rule swap_fresh_fresh, rule fresh_a, rule fresh_b)
      show ?thesis by (simp only: permute_plus at fixed)
    qed
  qed
  show ?case by (rule exI[where x="?s + p"], rule conjI, rule base', rule conjI, rule all,
        rule ri_value_only_plus, rule only_values, rule ri_value_only_swap)
qed


section \<open>Demand Joint Transport\<close>

(* Source theory: RI_Demand_Joint_Transport (v1.1.0). Original body follows. *)

text \<open>A witness moves chart representatives and value binders jointly.
The reference correspondence is pointwise, so equal kinds or payloads
never license a change of subject. The point equation includes undeclared
binders, making inversion and composition exact.\<close>
definition ri_demand_joint_move :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_chart \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> ri_sem_demand \<Rightarrow> perm \<Rightarrow> bool" where
  "ri_demand_joint_move G H T c d b e p \<longleftrightarrow>
    p \<bullet> ri_chart_env G H c = ri_chart_env G H b \<and>
    (\<forall>x\<in>dom T. p \<bullet> x = x) \<and>
    (\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u) \<and>
    (\<forall>z. e (p \<bullet> z) = d z)"

lemma ri_demand_joint_parts:
  assumes m: "ri_demand_joint_move G H T c d b e p"
  shows "p \<bullet> ri_chart_env G H c = ri_chart_env G H b"
    and "\<forall>x\<in>dom T. p \<bullet> x = x"
    and "\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u"
    and "\<forall>z. e (p \<bullet> z) = d z"
proof -
  show "p \<bullet> ri_chart_env G H c = ri_chart_env G H b" by (fact m[unfolded ri_demand_joint_move_def, THEN conjunct1])
  show "\<forall>x\<in>dom T. p \<bullet> x = x" by (fact m[unfolded ri_demand_joint_move_def, THEN conjunct2, THEN conjunct1])
  show "\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u" by (fact m[unfolded ri_demand_joint_move_def, THEN conjunct2, THEN conjunct2, THEN conjunct1])
  show "\<forall>z. e (p \<bullet> z) = d z" by (fact m[unfolded ri_demand_joint_move_def, THEN conjunct2, THEN conjunct2, THEN conjunct2])
qed

lemma ri_demand_joint_base_values:
  assumes m: "ri_demand_joint_move G H T c d b e p"
  shows "p \<bullet> T = T"
  by (rule ri_boundary_ctx_fixed, rule ri_demand_joint_parts(2), fact m)

lemma ri_demand_joint_zero:
  "ri_demand_joint_move G H T c d c d 0"
  unfolding ri_demand_joint_move_def by (simp add: permute_zero)

lemma ri_demand_joint_inverse:
  assumes m: "ri_demand_joint_move G H T c d b e p"
  shows "ri_demand_joint_move G H T b e c d (-p)"
proof -
  note env = ri_demand_joint_parts(1)[OF m]
  have env_inv: "(-p) \<bullet> ri_chart_env G H b = ri_chart_env G H c"
    unfolding env[symmetric] by (rule permute_minus_cancel)
  have vars: "\<forall>x\<in>dom T. (-p) \<bullet> x = x"
  proof (rule ballI)
    fix x :: ri_vvar assume x: "x \<in> dom T"
    have eq: "p \<bullet> x = x" by (rule bspec, rule ri_demand_joint_parts(2), fact m, fact x)
    show "(-p) \<bullet> x = x" by (rule ri_boundary_inverse_fixed, fact eq)
  qed
  have refs: "\<forall>u\<in>ri_refs G H. (-p) \<bullet> ri_realize_ref b u = ri_realize_ref c u"
  proof (rule ballI)
    fix u :: ri_reference assume u: "u \<in> ri_refs G H"
    have eq: "p \<bullet> ri_realize_ref c u = ri_realize_ref b u" by (rule bspec, rule ri_demand_joint_parts(3), fact m, fact u)
    show "(-p) \<bullet> ri_realize_ref b u = ri_realize_ref c u" unfolding eq[symmetric] by (rule permute_minus_cancel)
  qed
  have rows: "\<forall>z. d ((-p) \<bullet> z) = e z"
  proof (rule allI)
    fix z :: ri_vvar
    have eq: "e (p \<bullet> ((-p) \<bullet> z)) = d ((-p) \<bullet> z)"
      by (rule spec, rule ri_demand_joint_parts(4), fact m)
    have coord: "p \<bullet> ((-p) \<bullet> z) = z" by simp
    show "d ((-p) \<bullet> z) = e z" by (rule sym, fact eq[unfolded coord])
  qed
  show ?thesis unfolding ri_demand_joint_move_def by (rule conjI, fact env_inv, rule conjI, fact vars, rule conjI, fact refs, fact rows)
qed

lemma ri_demand_joint_plus:
  assumes m: "ri_demand_joint_move G H T c d b e p" and n: "ri_demand_joint_move G H T b e a f q"
  shows "ri_demand_joint_move G H T c d a f (q + p)"
proof -
  note p = ri_demand_joint_parts[OF m]
  note q = ri_demand_joint_parts[OF n]
  have env: "(q + p) \<bullet> ri_chart_env G H c = ri_chart_env G H a"
    by (simp only: permute_plus p(1) q(1))
  have vars: "\<forall>x\<in>dom T. (q + p) \<bullet> x = x"
  proof (rule ballI)
    fix x :: ri_vvar assume x: "x \<in> dom T"
    have px: "p \<bullet> x = x" by (rule bspec, fact p(2), fact x)
    have qx: "q \<bullet> x = x" by (rule bspec, fact q(2), fact x)
    show "(q + p) \<bullet> x = x" by (simp only: permute_plus px qx)
  qed
  have refs: "\<forall>u\<in>ri_refs G H. (q + p) \<bullet> ri_realize_ref c u = ri_realize_ref a u"
  proof (rule ballI)
    fix u :: ri_reference assume u: "u \<in> ri_refs G H"
    have pu: "p \<bullet> ri_realize_ref c u = ri_realize_ref b u" by (rule bspec, fact p(3), fact u)
    have qu: "q \<bullet> ri_realize_ref b u = ri_realize_ref a u" by (rule bspec, fact q(3), fact u)
    show "(q + p) \<bullet> ri_realize_ref c u = ri_realize_ref a u" by (simp only: permute_plus pu qu)
  qed
  have rows: "\<forall>z. f ((q + p) \<bullet> z) = d z"
  proof (rule allI)
    fix z :: ri_vvar
    have pz: "e (p \<bullet> z) = d z" by (rule spec, fact p(4))
    have qz: "f (q \<bullet> (p \<bullet> z)) = e (p \<bullet> z)" by (rule spec, fact q(4))
    show "f ((q + p) \<bullet> z) = d z" by (simp only: permute_plus qz pz)
  qed
  show ?thesis unfolding ri_demand_joint_move_def by (rule conjI, fact env, rule conjI, fact vars, rule conjI, fact refs, fact rows)
qed

lemma ri_demand_joint_chart_refresh:
  fixes G :: "'d ri_nctx" and U :: "'d ri_vctx"
  assumes r: "ri_chart_refresh G H T c b p" and c: "ri_chart_ok G H c" and b: "ri_chart_ok G H b"
  shows "ri_demand_joint_move G H U c d b d p"
proof -
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H b" by (rule ri_chart_refresh_env, fact r, fact c, fact b)
  have vars: "\<forall>x\<in>dom U. p \<bullet> x = x"
  proof (rule ballI)
    fix x :: ri_vvar
    assume x_dom: "x \<in> dom U"
    show "p \<bullet> x = x"
      by (rule ri_chart_refresh_value_fixed[OF r])
  qed
  have refs: "\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u"
  proof (rule ballI)
    fix u :: ri_reference
    assume u_ref: "u \<in> ri_refs G H"
    show "p \<bullet> ri_realize_ref c u = ri_realize_ref b u"
      by (rule ri_chart_refresh_ref[OF r], fact u_ref)
  qed
  have rows: "\<forall>z. d (p \<bullet> z) = d z"
  proof (rule allI)
    fix z :: ri_vvar
    have eq: "p \<bullet> z = z" by (rule ri_chart_refresh_value_fixed, fact r)
    show "d (p \<bullet> z) = d z" unfolding eq by (rule refl)
  qed
  show ?thesis unfolding ri_demand_joint_move_def by (rule conjI, fact env, rule conjI, fact vars, rule conjI, fact refs, fact rows)
qed

lemma ri_demand_joint_realize:
  assumes m: "ri_demand_joint_move G H T c d b e p" and ok: "ri_sem_demand_ok G H T d"
  shows "ri_demand_move p (ri_realize_demand c d) = ri_realize_demand b e"
proof (rule ri_boundary_perm_ext[where p=p])
  fix z :: ri_vvar
  have row: "e (p \<bullet> z) = d z" by (rule spec, rule ri_demand_joint_parts(4), fact m)
  show "ri_demand_move p (ri_realize_demand c d) (p \<bullet> z) = ri_realize_demand b e (p \<bullet> z)"
  proof (cases "d z")
    case None
    show ?thesis unfolding ri_demand_move_at ri_realize_demand_def row None by simp
  next
    case (Some u)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact Some)
    have eq: "p \<bullet> ri_realize_ref c u = ri_realize_ref b u" by (rule bspec, rule ri_demand_joint_parts(3), fact m, fact mem)
    show ?thesis unfolding ri_demand_move_at ri_realize_demand_def row Some by (simp add: eq)
  qed
qed

lemma ri_demand_joint_target:
  assumes m: "ri_demand_joint_move G H T c d b e p" and c: "ri_chart_ok G H c" and b: "ri_chart_ok G H b"
    and d: "ri_sem_demand_ok G H T d" and e: "ri_sem_demand_ok G H T e"
  shows "p \<bullet> ri_sem_demand_target G H T d = ri_sem_demand_target G H T e"
proof -
  have eq: "ri_demand_target (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (ri_demand_move p (ri_realize_demand c d)) = p \<bullet> ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d)"
    by (rule ri_demand_target_move)
  have rc: "ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d) = ri_sem_demand_target G H T d" by (rule ri_sem_demand_target_realize, fact c, fact d)
  have rb: "ri_demand_target (ri_chart_env G H b) T (ri_realize_demand b e) = ri_sem_demand_target G H T e" by (rule ri_sem_demand_target_realize, fact b, fact e)
  show ?thesis by (fact eq[symmetric, unfolded ri_demand_joint_parts(1)[OF m] ri_demand_joint_base_values[OF m] ri_demand_joint_realize[OF m d] rc rb])
qed

lemma ri_demand_joint_bijection:
  assumes m: "ri_demand_joint_move G H T c d b e p"
  shows "bij_betw (\<lambda>z::ri_vvar. p \<bullet> z) (dom d) (dom e)"
proof -
  have row: "\<And>z. e (p \<bullet> z) = d z"
  proof -
    fix z :: ri_vvar
    show "e (p \<bullet> z) = d z" by (rule spec, rule ri_demand_joint_parts(4), fact m)
  qed
  have im: "(\<lambda>z::ri_vvar. p \<bullet> z) ` dom d = dom e"
  proof (rule set_eqI)
    fix y :: ri_vvar
    let ?z = "(-p) \<bullet> y"
    have eq: "p \<bullet> ?z = y" by simp
    have mem: "(p \<bullet> ?z \<in> (\<lambda>z::ri_vvar. p \<bullet> z) ` dom d) \<longleftrightarrow> ?z \<in> dom d" by (rule ri_boundary_perm_mem)
    have row_at: "e (p \<bullet> ?z) = d ?z" by (rule row)
    have de: "(?z \<in> dom d) = (p \<bullet> ?z \<in> dom e)"
      by (simp only: dom_def mem_Collect_eq row_at)
    have both: "(p \<bullet> ?z \<in> (\<lambda>z::ri_vvar. p \<bullet> z) ` dom d) = (p \<bullet> ?z \<in> dom e)"
      by (rule trans, fact mem, fact de)
    show "(y \<in> (\<lambda>z::ri_vvar. p \<bullet> z) ` dom d) = (y \<in> dom e)"
      by (fact both[unfolded eq])
  qed
  have inj: "inj_on (\<lambda>z::ri_vvar. p \<bullet> z) (dom d)"
    by (rule inj_onI, simp only: ri_boundary_perm_eq)
  show ?thesis unfolding bij_betw_def by (rule conjI, fact inj, fact im)
qed

text \<open>Every prescribed subject-preserving binder bijection is realized.
The finite alignment lemma does not require disjoint binder ranges.\<close>
lemma ri_demand_joint_prescribed:
  fixes r :: "ri_vvar \<Rightarrow> ri_vvar"
  assumes d: "ri_sem_demand_ok G H T d" and e: "ri_sem_demand_ok G H T e"
    and bij: "bij_betw r (dom d) (dom e)"
    and rows: "\<And>z. z \<in> dom d \<Longrightarrow> e (r z) = d z"
  shows "\<exists>p. ri_demand_joint_move G H T c d c e p \<and> ri_value_only_perm p \<and> (\<forall>z\<in>dom d. p \<bullet> z = r z)"
proof -
  have fin: "finite (dom d)" by (fact d[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  have inj_id: "inj_on id (dom d)" by (rule inj_onI, simp)
  have inj_r: "inj_on r (dom d)" by (fact bij[unfolded bij_betw_def, THEN conjunct1])
  have im: "r ` dom d = dom e" by (fact bij[unfolded bij_betw_def, THEN conjunct2])
  have raw_dis: "dom d \<inter> dom T = {}" by (fact d[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have idim: "id ` dom d = dom d"
    by (rule set_eqI, simp add: id_def)
  have dis: "id ` dom d \<inter> dom T = {}" unfolding idim by (fact raw_dis)
  have dis_r: "r ` dom d \<inter> dom T = {}" unfolding im by (fact e[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have ex: "\<exists>p. ri_base_fixes p G T \<and> (\<forall>z\<in>dom d. p \<bullet> id z = r z) \<and> ri_value_only_perm p"
    by (rule ri_binder_align_finite, fact fin, fact inj_id, fact inj_r, fact dis, fact dis_r)
  from ex obtain p where fixed: "ri_base_fixes p G T" and at_id: "\<forall>z\<in>dom d. p \<bullet> id z = r z" and value_only: "ri_value_only_perm p"
    by (elim exE conjE)
  have at: "\<forall>z\<in>dom d. p \<bullet> z = r z" by (fact at_id[unfolded id_apply])
  have names: "\<forall>a::ri_name. p \<bullet> a = a" by (fact value_only[unfolded ri_value_only_perm_def, THEN conjunct1])
  have fixed_names: "\<forall>a\<in>dom (ri_chart_env G H c). p \<bullet> a = a"
  proof (rule ballI)
    fix a :: ri_name
    assume a_dom: "a \<in> dom (ri_chart_env G H c)"
    show "p \<bullet> a = a"
      by (rule spec[where x=a], fact names)
  qed
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H c"
    by (rule ri_boundary_ctx_fixed, fact fixed_names)
  have refs: "\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref c u"
  proof (rule ballI)
    fix u :: ri_reference
    assume u_ref: "u \<in> ri_refs G H"
    show "p \<bullet> ri_realize_ref c u = ri_realize_ref c u"
      by (rule spec[where x="ri_realize_ref c u"], fact names)
  qed
  have im_p: "(\<lambda>z::ri_vvar. p \<bullet> z) ` dom d = dom e"
  proof -
    have eq: "(\<lambda>z::ri_vvar. p \<bullet> z) ` dom d = r ` dom d"
    proof (rule image_cong, rule refl)
      fix z :: ri_vvar
      assume z_dom: "z \<in> dom d"
      show "p \<bullet> z = r z"
        by (rule bspec, fact at, fact z_dom)
    qed
    show ?thesis by (rule trans, fact eq, fact im)
  qed
  have every: "\<forall>z. e (p \<bullet> z) = d z"
  proof (rule allI)
    fix z :: ri_vvar
    show "e (p \<bullet> z) = d z"
    proof (cases "z \<in> dom d")
      case True
      have eq: "p \<bullet> z = r z" by (rule bspec, fact at, fact True)
      show ?thesis unfolding eq by (rule rows, fact True)
    next
      case False
      have absent: "p \<bullet> z \<notin> dom e" unfolding im_p[symmetric] ri_boundary_perm_mem by (fact False)
      have a: "d z = None" using False unfolding dom_def by (cases "d z") auto
      have b: "e (p \<bullet> z) = None" using absent unfolding dom_def by (cases "e (p \<bullet> z)") auto
      show ?thesis unfolding a b by (rule refl)
    qed
  qed
  have m: "ri_demand_joint_move G H T c d c e p" unfolding ri_demand_joint_move_def
    by (rule conjI, fact env, rule conjI, fact fixed[unfolded ri_base_fixes_def, THEN conjunct2], rule conjI, fact refs, fact every)
  show ?thesis by (rule exI[where x=p], rule conjI, fact m, rule conjI, fact value_only, fact at)
qed


section \<open>Demand Residual\<close>

(* Source theory: RI_Demand_Residual (v1.1.0). Original body follows. *)

text \<open>Joint demand/derivative orbit. A witness is not just an
isomorphism of the labels: it also transports the actual derivative.
The outer quotient below is on pairs (semantic demand, configuration
class), exactly the dependent carrier of FV157.\<close>
definition ri_dres_rep :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_dres_rep G H T d c P \<longleftrightarrow> ri_sem_demand_ok G H T d \<and>
    ri_config_rep G H (ri_sem_demand_target G H T d) c P"

definition ri_dres_orbit :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_dres_orbit G H T d c P e b Q \<longleftrightarrow>
    ri_dres_rep G H T d c P \<and> ri_dres_rep G H T e b Q \<and>
    (\<exists>p. ri_demand_joint_move G H T c d b e p \<and>
      ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T e) (p \<bullet> P) Q)"

lemma ri_dres_rep_parts:
  assumes h: "ri_dres_rep G H T d c P"
  shows "ri_sem_demand_ok G H T d" and "ri_config_rep G H (ri_sem_demand_target G H T d) c P"
proof -
  show "ri_sem_demand_ok G H T d" by (fact h[unfolded ri_dres_rep_def, THEN conjunct1])
  show "ri_config_rep G H (ri_sem_demand_target G H T d) c P" by (fact h[unfolded ri_dres_rep_def, THEN conjunct2])
qed

lemma ri_dres_orbit_parts:
  assumes h: "ri_dres_orbit G H T d c P e b Q"
  shows "ri_dres_rep G H T d c P" and "ri_dres_rep G H T e b Q"
proof -
  show "ri_dres_rep G H T d c P" by (fact h[unfolded ri_dres_orbit_def, THEN conjunct1])
  show "ri_dres_rep G H T e b Q" by (fact h[unfolded ri_dres_orbit_def, THEN conjunct2, THEN conjunct1])
qed

lemma ri_dres_orbitI:
  assumes a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e b Q"
    and m: "ri_demand_joint_move G H T c d b e p"
    and sc: "ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
  shows "ri_dres_orbit G H T d c P e b Q"
  unfolding ri_dres_orbit_def by (rule conjI, fact a, rule conjI, fact b, rule exI[where x=p], rule conjI, fact m, fact sc)

lemma ri_dres_orbit_refl:
  assumes h: "ri_dres_rep G H T d c P"
  shows "ri_dres_orbit G H T d c P d c P"
proof -
  have sc: "ri_sc (ri_chart_env G H c) (ri_sem_demand_target G H T d) (0 \<bullet> P) P"
    unfolding permute_zero by (rule ri_sc.SCRef, rule ri_config_rep_proc, rule ri_dres_rep_parts(2), fact h)
  show ?thesis by (rule ri_dres_orbitI, fact h, fact h, rule ri_demand_joint_zero, fact sc)
qed

lemma ri_dres_orbit_transport_sc:
  assumes a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e b Q"
    and m: "ri_demand_joint_move G H T c d b e p"
    and sc: "ri_sc (ri_chart_env G H c) (ri_sem_demand_target G H T d) A B"
  shows "ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T e) (p \<bullet> A) (p \<bullet> B)"
proof -
  have tar: "p \<bullet> ri_sem_demand_target G H T d = ri_sem_demand_target G H T e"
    by (rule ri_demand_joint_target, fact m, rule ri_config_rep_chart, rule ri_dres_rep_parts(2), fact a,
        rule ri_config_rep_chart, rule ri_dres_rep_parts(2), fact b, rule ri_dres_rep_parts(1), fact a, rule ri_dres_rep_parts(1), fact b)
  have moved: "ri_sc (p \<bullet> ri_chart_env G H c) (p \<bullet> ri_sem_demand_target G H T d) (p \<bullet> A) (p \<bullet> B)"
    by (rule ri_sc_perm_forward, fact sc)
  show ?thesis by (fact moved[unfolded ri_demand_joint_parts(1)[OF m] tar])
qed

lemma ri_dres_orbit_sym:
  assumes h: "ri_dres_orbit G H T d c P e b Q"
  shows "ri_dres_orbit G H T e b Q d c P"
proof -
  from h obtain p where a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e b Q"
    and m: "ri_demand_joint_move G H T c d b e p" and sc: "ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
    unfolding ri_dres_orbit_def by (elim conjE exE)
  have mi: "ri_demand_joint_move G H T b e c d (-p)" by (rule ri_demand_joint_inverse, fact m)
  have s: "ri_sc (ri_chart_env G H c) (ri_sem_demand_target G H T d) ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> Q)"
    by (rule ri_dres_orbit_transport_sc, fact b, fact a, fact mi, fact sc)
  have ss: "ri_sc (ri_chart_env G H c) (ri_sem_demand_target G H T d) ((-p) \<bullet> Q) P"
    by (rule ri_sc.SCSym, fact s[unfolded permute_minus_cancel])
  show ?thesis by (rule ri_dres_orbitI, fact b, fact a, fact mi, fact ss)
qed

lemma ri_dres_orbit_trans:
  assumes h: "ri_dres_orbit G H T d c P e b Q" and j: "ri_dres_orbit G H T e b Q f a R"
  shows "ri_dres_orbit G H T d c P f a R"
proof -
  from h obtain p where cp: "ri_dres_rep G H T d c P" and bq: "ri_dres_rep G H T e b Q"
    and m: "ri_demand_joint_move G H T c d b e p" and sc: "ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
    unfolding ri_dres_orbit_def by (elim conjE exE)
  from j obtain q where ar: "ri_dres_rep G H T f a R"
    and n: "ri_demand_joint_move G H T b e a f q" and ss: "ri_sc (ri_chart_env G H a) (ri_sem_demand_target G H T f) (q \<bullet> Q) R"
    unfolding ri_dres_orbit_def by (elim conjE exE)
  have mn: "ri_demand_joint_move G H T c d a f (q + p)" by (rule ri_demand_joint_plus, fact m, fact n)
  have s: "ri_sc (ri_chart_env G H a) (ri_sem_demand_target G H T f) (q \<bullet> (p \<bullet> P)) (q \<bullet> Q)"
    by (rule ri_dres_orbit_transport_sc, fact bq, fact ar, fact n, fact sc)
  have comp: "ri_sc (ri_chart_env G H a) (ri_sem_demand_target G H T f) ((q + p) \<bullet> P) R"
    unfolding permute_plus by (rule ri_sc.SCTrans, fact s, fact ss)
  show ?thesis by (rule ri_dres_orbitI, fact cp, fact ar, fact mn, fact comp)
qed

lemma ri_dres_orbit_config:
  assumes ok: "ri_sem_demand_ok G H T d"
    and orb: "ri_config_orbit G H (ri_sem_demand_target G H T d) c P b Q"
  shows "ri_dres_orbit G H T d c P d b Q"
proof -
  from orb obtain p where cp: "ri_config_rep G H (ri_sem_demand_target G H T d) c P"
    and bq: "ri_config_rep G H (ri_sem_demand_target G H T d) b Q"
    and r: "ri_chart_refresh G H (ri_sem_demand_target G H T d) c b p"
    and sc: "ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T d) (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have a: "ri_dres_rep G H T d c P" unfolding ri_dres_rep_def by (rule conjI, fact ok, fact cp)
  have b: "ri_dres_rep G H T d b Q" unfolding ri_dres_rep_def by (rule conjI, fact ok, fact bq)
  have m: "ri_demand_joint_move G H T c d b d p" by (rule ri_demand_joint_chart_refresh, fact r,
      rule ri_config_rep_chart, fact cp, rule ri_config_rep_chart, fact bq)
  show ?thesis by (rule ri_dres_orbitI, fact a, fact b, fact m, fact sc)
qed

lemma ri_dres_orbit_rebase:
  assumes h: "ri_dres_orbit G H T d c P e b Q"
    and l: "ri_config_orbit G H (ri_sem_demand_target G H T d) a A c P"
    and r: "ri_config_orbit G H (ri_sem_demand_target G H T e) b Q j B"
  shows "ri_dres_orbit G H T d a A e j B"
proof -
  have ll: "ri_dres_orbit G H T d a A d c P"
    by (rule ri_dres_orbit_config, rule ri_dres_rep_parts(1), rule ri_dres_orbit_parts(1), fact h, fact l)
  have rr: "ri_dres_orbit G H T e b Q e j B"
    by (rule ri_dres_orbit_config, rule ri_dres_rep_parts(1), rule ri_dres_orbit_parts(2), fact h, fact r)
  show ?thesis by (rule ri_dres_orbit_trans, rule ri_dres_orbit_trans, fact ll, fact h, fact rr)
qed

text \<open>Dependent pair quotient. Existing configuration equivalence
is absorbed, but binder permutations preserving subjects can identify
more pairs even at a fixed demand. No uniqueness of such a permutation
is asserted.\<close>
definition ri_demand_res_alpha :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> 'd ri_conf_class \<Rightarrow> ri_sem_demand \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_demand_res_alpha G H T d X e Y \<longleftrightarrow>
    (\<exists>c P b Q. ri_dres_orbit G H T d c P e b Q \<and>
      X = ri_config_class G H (ri_sem_demand_target G H T d) c P \<and>
      Y = ri_config_class G H (ri_sem_demand_target G H T e) b Q)"

lemma ri_demand_res_alpha_rep:
  assumes a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e j Q"
  shows "ri_demand_res_alpha G H T d (ri_config_class G H (ri_sem_demand_target G H T d) c P)
      e (ri_config_class G H (ri_sem_demand_target G H T e) j Q) \<longleftrightarrow> ri_dres_orbit G H T d c P e j Q"
proof (rule iffI)
  assume h: "ri_demand_res_alpha G H T d (ri_config_class G H (ri_sem_demand_target G H T d) c P) e (ri_config_class G H (ri_sem_demand_target G H T e) j Q)"
  from h obtain c' P' j' Q' where orb: "ri_dres_orbit G H T d c' P' e j' Q'"
    and l: "ri_config_class G H (ri_sem_demand_target G H T d) c P = ri_config_class G H (ri_sem_demand_target G H T d) c' P'"
    and r: "ri_config_class G H (ri_sem_demand_target G H T e) j Q = ri_config_class G H (ri_sem_demand_target G H T e) j' Q'"
    unfolding ri_demand_res_alpha_def by (elim exE conjE)
  have ll: "ri_config_orbit G H (ri_sem_demand_target G H T d) c P c' P'"
    by (rule ri_config_class_eq[THEN iffD1], rule ri_dres_rep_parts(2), fact a, rule ri_dres_rep_parts(2), rule ri_dres_orbit_parts(1), fact orb, fact l)
  have rr: "ri_config_orbit G H (ri_sem_demand_target G H T e) j' Q' j Q"
    by (rule ri_config_class_eq[THEN iffD1], rule ri_dres_rep_parts(2), rule ri_dres_orbit_parts(2), fact orb,
        rule ri_dres_rep_parts(2), fact b, fact r[symmetric])
  show "ri_dres_orbit G H T d c P e j Q" by (rule ri_dres_orbit_rebase, fact orb, fact ll, fact rr)
next
  assume h: "ri_dres_orbit G H T d c P e j Q"
  show "ri_demand_res_alpha G H T d (ri_config_class G H (ri_sem_demand_target G H T d) c P) e (ri_config_class G H (ri_sem_demand_target G H T e) j Q)"
    unfolding ri_demand_res_alpha_def by (rule exI[where x=c], rule exI[where x=P], rule exI[where x=j], rule exI[where x=Q], rule conjI, fact h, simp)
qed

lemma ri_demand_res_alpha_refl:
  assumes d: "ri_sem_demand_ok G H T d" and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
  shows "ri_demand_res_alpha G H T d X d X"
proof -
  from x obtain c P where cp: "ri_config_rep G H (ri_sem_demand_target G H T d) c P"
    and eq: "X = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have h: "ri_dres_rep G H T d c P" unfolding ri_dres_rep_def by (rule conjI, fact d, fact cp)
  show ?thesis unfolding eq by (rule ri_demand_res_alpha_rep[THEN iffD2], fact h, fact h, rule ri_dres_orbit_refl, fact h)
qed

lemma ri_demand_res_alpha_sym:
  assumes h: "ri_demand_res_alpha G H T d X e Y"
  shows "ri_demand_res_alpha G H T e Y d X"
proof -
  from h obtain c P b Q where orb: "ri_dres_orbit G H T d c P e b Q"
    and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T e) b Q"
    unfolding ri_demand_res_alpha_def by (elim exE conjE)
  show ?thesis unfolding x y by (rule ri_demand_res_alpha_rep[THEN iffD2], rule ri_dres_orbit_parts(2), fact orb,
      rule ri_dres_orbit_parts(1), fact orb, rule ri_dres_orbit_sym, fact orb)
qed

lemma ri_demand_res_alpha_trans:
  assumes h: "ri_demand_res_alpha G H T d X e Y" and j: "ri_demand_res_alpha G H T e Y f Z"
  shows "ri_demand_res_alpha G H T d X f Z"
proof -
  from h obtain c P b Q where orb: "ri_dres_orbit G H T d c P e b Q"
    and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T e) b Q"
    unfolding ri_demand_res_alpha_def by (elim exE conjE)
  from j obtain b' Q' a R where orb': "ri_dres_orbit G H T e b' Q' f a R"
    and y': "Y = ri_config_class G H (ri_sem_demand_target G H T e) b' Q'"
    and z: "Z = ri_config_class G H (ri_sem_demand_target G H T f) a R"
    unfolding ri_demand_res_alpha_def by (elim exE conjE)
  have eq: "ri_config_class G H (ri_sem_demand_target G H T e) b Q = ri_config_class G H (ri_sem_demand_target G H T e) b' Q'"
    by (rule trans, fact y[symmetric], fact y')
  have mid: "ri_config_orbit G H (ri_sem_demand_target G H T e) b Q b' Q'"
    by (rule ri_config_class_eq[THEN iffD1], rule ri_dres_rep_parts(2), rule ri_dres_orbit_parts(2), fact orb,
        rule ri_dres_rep_parts(2), rule ri_dres_orbit_parts(1), fact orb', fact eq)
  have m: "ri_dres_orbit G H T e b Q e b' Q'"
    by (rule ri_dres_orbit_config, rule ri_dres_rep_parts(1), rule ri_dres_orbit_parts(2), fact orb, fact mid)
  have comp: "ri_dres_orbit G H T d c P f a R"
    by (rule ri_dres_orbit_trans, rule ri_dres_orbit_trans, fact orb, fact m, fact orb')
  show ?thesis unfolding x z by (rule ri_demand_res_alpha_rep[THEN iffD2], rule ri_dres_orbit_parts(1), fact comp,
      rule ri_dres_orbit_parts(2), fact comp, fact comp)
qed

type_synonym 'd ri_demand_res_class_type = "(ri_sem_demand \<times> 'd ri_conf_class) set"

definition ri_demand_res_class :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_demand_res_class_type" where
  "ri_demand_res_class G H T d X = {(e,Y). ri_demand_res_alpha G H T d X e Y}"

definition ri_demand_res_carrier :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_demand_res_class_type set" where
  "ri_demand_res_carrier G H T = {C. \<exists>d X. ri_sem_demand_ok G H T d \<and>
    X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d) \<and> C = ri_demand_res_class G H T d X}"

lemma ri_demand_res_class_eq:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes d: "ri_sem_demand_ok G H T d" and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    and e: "ri_sem_demand_ok G H T e" and y: "Y \<in> ri_config_carrier G H (ri_sem_demand_target G H T e)"
  shows "ri_demand_res_class G H T d X = ri_demand_res_class G H T e Y \<longleftrightarrow> ri_demand_res_alpha G H T d X e Y"
proof (rule iffI)
  assume eq: "ri_demand_res_class G H T d X = ri_demand_res_class G H T e Y"
  have yy: "ri_demand_res_alpha G H T e Y e Y" by (rule ri_demand_res_alpha_refl, fact e, fact y)
  have mem: "(e,Y) \<in> ri_demand_res_class G H T e Y" unfolding ri_demand_res_class_def by (simp only: mem_Collect_eq split_conv yy)
  have mem2: "(e,Y) \<in> ri_demand_res_class G H T d X" unfolding eq by (fact mem)
  show "ri_demand_res_alpha G H T d X e Y" by (fact mem2[unfolded ri_demand_res_class_def mem_Collect_eq split_conv])
next
  assume xy: "ri_demand_res_alpha G H T d X e Y"
  show "ri_demand_res_class G H T d X = ri_demand_res_class G H T e Y"
  proof (rule set_eqI)
    fix z :: "ri_sem_demand \<times> 'd ri_conf_class"
    obtain f Z where z: "z = (f,Z)" by (cases z) auto
    have eq: "ri_demand_res_alpha G H T d X f Z \<longleftrightarrow> ri_demand_res_alpha G H T e Y f Z"
    proof (rule iffI)
      assume xz: "ri_demand_res_alpha G H T d X f Z"
      show "ri_demand_res_alpha G H T e Y f Z" by (rule ri_demand_res_alpha_trans, rule ri_demand_res_alpha_sym, fact xy, fact xz)
    next
      assume yz: "ri_demand_res_alpha G H T e Y f Z"
      show "ri_demand_res_alpha G H T d X f Z" by (rule ri_demand_res_alpha_trans, fact xy, fact yz)
    qed
    show "(z \<in> ri_demand_res_class G H T d X) = (z \<in> ri_demand_res_class G H T e Y)"
      unfolding z ri_demand_res_class_def by (simp only: mem_Collect_eq split_conv eq)
  qed
qed


section \<open>Demand Alpha Discharge\<close>

(* Source theory: RI_Demand_Alpha_Discharge (v1.1.0). Original body follows. *)

text \<open>Assignment transport is indexed by the actual alpha witness.
In particular it is not determined by equality of residual classes alone
when several demand occurrences have the same subject.\<close>
definition ri_supply_move :: "perm \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vvar \<Rightarrow> ri_value_expression" where
  "ri_supply_move p u z = u ((-p) \<bullet> z)"

lemma ri_supply_move_at:
  "ri_supply_move p u (p \<bullet> z) = u z"
  unfolding ri_supply_move_def by (simp only: permute_minus_cancel)

lemma ri_demand_joint_dom:
  assumes m: "ri_demand_joint_move G H T c d b e p"
  shows "(\<lambda>z::ri_vvar. p \<bullet> z) ` dom d = dom e"
  by (fact ri_demand_joint_bijection[OF m, unfolded bij_betw_def, THEN conjunct2])

lemma ri_demand_joint_names_agree:
  assumes m: "ri_demand_joint_move G H T c d b e p" and r: "ri_chart_refresh G H T c b q"
    and a: "a \<in> dom (ri_chart_env G H c)"
  shows "p \<bullet> a = q \<bullet> a"
proof -
  have im: "a \<in> ri_realize_ref c ` ri_refs G H" by (fact a[unfolded ri_chart_ref_image[symmetric]])
  from im obtain u where u: "u \<in> ri_refs G H" and eq: "a = ri_realize_ref c u" by (elim imageE)
  have p: "p \<bullet> ri_realize_ref c u = ri_realize_ref b u" by (rule bspec, rule ri_demand_joint_parts(3), fact m, fact u)
  have q: "q \<bullet> ri_realize_ref c u = ri_realize_ref b u" by (rule ri_chart_refresh_ref, fact r, fact u)
  show ?thesis unfolding eq by (rule trans, fact p, fact q[symmetric])
qed

lemma ri_perm_agree_typed_proc:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T P" and names: "\<And>a. a \<in> dom G \<Longrightarrow> p \<bullet> a = q \<bullet> a"
    and vars: "\<And>x. x \<in> dom T \<Longrightarrow> p \<bullet> x = q \<bullet> x"
  shows "p \<bullet> P = q \<bullet> P"
proof -
  have f: "ri_base_fixes ((-q) + p) G T"
  proof (unfold ri_base_fixes_def, rule conjI)
    show "\<forall>a\<in>dom G. ((-q) + p) \<bullet> a = a"
    proof (rule ballI)
      fix a :: ri_name assume a: "a \<in> dom G"
      have eq: "p \<bullet> a = q \<bullet> a" by (rule names, fact a)
      show "((-q) + p) \<bullet> a = a" by (simp only: permute_plus eq permute_minus_cancel)
    qed
    show "\<forall>x\<in>dom T. ((-q) + p) \<bullet> x = x"
    proof (rule ballI)
      fix x :: ri_vvar assume x: "x \<in> dom T"
      have eq: "p \<bullet> x = q \<bullet> x" by (rule vars, fact x)
      show "((-q) + p) \<bullet> x = x" by (simp only: permute_plus eq permute_minus_cancel)
    qed
  qed
  have eq: "((-q) + p) \<bullet> P = P" by (rule ri_base_proc_fixed, fact f, fact wf)
  have eq2: "(-q) \<bullet> (p \<bullet> P) = (-q) \<bullet> (q \<bullet> P)"
    by (simp only: permute_minus_cancel eq[unfolded permute_plus])
  show ?thesis by (rule ri_boundary_perm_eq[THEN iffD1], fact eq2)
qed

lemma ri_demand_joint_base_proc:
  assumes m: "ri_demand_joint_move G H T c d b e p" and r: "ri_chart_refresh G H T c b q"
    and wf: "ri_proc_wf (ri_chart_env G H c) T P"
  shows "p \<bullet> P = q \<bullet> P"
proof (rule ri_perm_agree_typed_proc)
  show "ri_proc_wf (ri_chart_env G H c) T P" by (fact wf)
next
  fix a :: ri_name assume a: "a \<in> dom (ri_chart_env G H c)"
  show "p \<bullet> a = q \<bullet> a" by (rule ri_demand_joint_names_agree, fact m, fact r, fact a)
next
  fix x :: ri_vvar assume x: "x \<in> dom T"
  have px: "p \<bullet> x = x" by (rule bspec, rule ri_demand_joint_parts(2), fact m, fact x)
  have qx: "q \<bullet> x = x" by (rule ri_chart_refresh_value_fixed, fact r)
  show "p \<bullet> x = q \<bullet> x" by (rule trans, fact px, fact qx[symmetric])
qed

text \<open>Independent source and target permutation transport is used
here, not diagonal equivariance: the derivative is moved by p, but the
fully discharged process by the chart-only refresh q.\<close>
lemma ri_demand_joint_discharge_graph:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes m: "ri_demand_joint_move G H T c d b e p" and r: "ri_chart_refresh G H T c b q"
    and c: "ri_chart_ok G H c" and b: "ri_chart_ok G H b"
    and d: "ri_sem_demand_ok G H T d" and e: "ri_sem_demand_ok G H T e"
    and g: "ri_proc_subst (ri_chart_env G H c) (ri_sem_demand_target G H T d) (ri_chart_env G H c) T id (ri_demand_subst (dom d) u) P R"
  shows "ri_proc_subst (ri_chart_env G H b) (ri_sem_demand_target G H T e) (ri_chart_env G H b) T id (ri_demand_subst (dom e) (ri_supply_move p u)) (p \<bullet> P) (q \<bullet> R)"
proof -
  let ?C = "ri_chart_env G H c"
  let ?B = "ri_chart_env G H b"
  let ?D = "ri_sem_demand_target G H T d"
  let ?E = "ri_sem_demand_target G H T e"
  let ?s = "ri_demand_subst (dom d) u"
  let ?t = "ri_demand_subst (dom e) (ri_supply_move p u)"
  have pn: "p \<bullet> ?C = ?B" by (rule ri_demand_joint_parts(1), fact m)
  have pt: "p \<bullet> ?D = ?E" by (rule ri_demand_joint_target, fact m, fact c, fact b, fact d, fact e)
  have qn: "q \<bullet> ?C = ?B" by (rule ri_chart_refresh_env, fact r, fact c, fact b)
  have qt: "q \<bullet> T = T" by (rule ri_base_contexts_fixed(2), fact r[unfolded ri_chart_refresh_def, THEN conjunct1])
  have qonly: "ri_name_only_perm q" by (fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  have raw: "ri_proc_subst (p \<bullet> ?C) (p \<bullet> ?D) (q \<bullet> ?C) (q \<bullet> T) (ri_bimap p q id) (ri_bimap p q ?s) (p \<bullet> P) (q \<bullet> R)"
    by (rule ri_proc_subst_bimap, fact g)
  have moved: "ri_proc_subst ?B ?E ?B T (ri_bimap p q id) (ri_bimap p q ?s) (p \<bullet> P) (q \<bullet> R)"
    by (fact raw[unfolded pn pt qn qt])
  have ndom: "dom ?B = (\<lambda>a::ri_name. p \<bullet> a) ` dom ?C"
    by (fact ri_ctx_perm_dom[where p=p and C="?C", unfolded pn])
  have vdom: "dom ?E = (\<lambda>x::ri_vvar. p \<bullet> x) ` dom ?D"
    by (fact ri_ctx_perm_dom[where p=p and C="?D", unfolded pt])
  have ddom: "dom ?D = dom T \<union> dom d" by (rule ri_sem_demand_target_dom, fact c, fact d)
  have edom: "(\<lambda>x::ri_vvar. p \<bullet> x) ` dom d = dom e" by (rule ri_demand_joint_dom, fact m)
  have ag: "ri_maps_agree ?B ?E (ri_bimap p q id) (ri_bimap p q ?s) id ?t"
  proof (unfold ri_maps_agree_def, rule conjI)
    show "\<forall>a\<in>dom ?B. ri_bimap p q id a = id a"
    proof (rule ballI)
      fix a :: ri_name assume a: "a \<in> dom ?B"
      have im: "a \<in> (\<lambda>a::ri_name. p \<bullet> a) ` dom ?C" by (fact a[unfolded ndom])
      from im obtain x where x: "x \<in> dom ?C" and eq: "a = p \<bullet> x" by (elim imageE)
      have pq: "p \<bullet> x = q \<bullet> x" by (rule ri_demand_joint_names_agree, fact m, fact r, fact x)
      have eval_name: "ri_bimap p q id (p \<bullet> x) = q \<bullet> x"
        by (simp only: ri_bimap_at id_apply)
      have same_name: "q \<bullet> x = id (p \<bullet> x)"
        unfolding id_apply by (fact pq[symmetric])
      show "ri_bimap p q id a = id a"
        unfolding eq by (rule trans, fact eval_name, fact same_name)
    qed
    show "\<forall>y\<in>dom ?E. ri_bimap p q ?s y = ?t y"
    proof (rule ballI)
      fix y :: ri_vvar assume y: "y \<in> dom ?E"
      have im: "y \<in> (\<lambda>x::ri_vvar. p \<bullet> x) ` dom ?D" by (fact y[unfolded vdom])
      from im obtain x where x: "x \<in> dom ?D" and eq: "y = p \<bullet> x" by (elim imageE)
      have mem: "(p \<bullet> x \<in> dom e) \<longleftrightarrow> x \<in> dom d" unfolding edom[symmetric] by (rule ri_boundary_perm_mem)
      show "ri_bimap p q ?s y = ?t y"
      proof (cases "x \<in> dom d")
        case True
        have ee: "p \<bullet> x \<in> dom e" by (rule mem[THEN iffD2], fact True)
        have left: "ri_bimap p q ?s (p \<bullet> x) = u x"
          by (simp only: ri_bimap_at ri_demand_subst_def True if_True ri_name_only_expr[OF qonly])
        have right: "?t (p \<bullet> x) = u x"
          by (simp only: ri_demand_subst_def ee if_True ri_supply_move_at)
        show ?thesis unfolding eq by (rule trans, fact left, fact right[symmetric])
      next
        case False
        have old: "x \<in> dom T"
        proof (rule UnE[OF x[unfolded ddom]])
          assume h: "x \<in> dom T" show ?thesis by (fact h)
        next
          assume h: "x \<in> dom d"
          have bad: False using h False by contradiction
          show ?thesis by (rule FalseE, fact bad)
        qed
        have px: "p \<bullet> x = x" by (rule bspec, rule ri_demand_joint_parts(2), fact m, fact old)
        have ee: "p \<bullet> x \<notin> dom e" unfolding mem by (fact False)
        have left: "ri_bimap p q ?s (p \<bullet> x) = RI_X x"
          by (simp only: ri_bimap_at ri_demand_subst_def False if_False ri_name_only_expr[OF qonly])
        have eval_old: "?t (p \<bullet> x) = RI_X (p \<bullet> x)"
          by (simp only: ri_demand_subst_def ee if_False)
        have old_coord: "RI_X (p \<bullet> x) = RI_X x"
          by (rule arg_cong, fact px)
        have right: "?t (p \<bullet> x) = RI_X x"
          by (rule trans, fact eval_old, fact old_coord)
        show ?thesis unfolding eq by (rule trans, fact left, fact right[symmetric])
      qed
    qed
  qed
  show ?thesis by (rule ri_proc_subst_agree, fact moved, fact ag)
qed

lemma ri_demand_alpha_discharge_square:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e j Q"
    and m: "ri_demand_joint_move G H T c d j e p"
    and sc: "ri_sc (ri_chart_env G H j) (ri_sem_demand_target G H T e) (p \<bullet> P) Q"
    and g: "ri_proc_subst (ri_chart_env G H c) (ri_sem_demand_target G H T d) (ri_chart_env G H c) T id (ri_demand_subst (dom d) u) P R"
  shows "\<exists>S. ri_proc_subst (ri_chart_env G H j) (ri_sem_demand_target G H T e) (ri_chart_env G H j) T id (ri_demand_subst (dom e) (ri_supply_move p u)) Q S \<and>
    ri_config_orbit G H T c R j S"
proof -
  note cp = ri_dres_rep_parts(2)[OF a]
  note jq = ri_dres_rep_parts(2)[OF b]
  note c = ri_config_rep_chart[OF cp]
  note j = ri_config_rep_chart[OF jq]
  note world = ri_config_rep_world[OF cp]
  have fh: "finite (dom H)" by (fact world[unfolded ri_world_wf_def, THEN conjunct2, THEN conjunct1])
  have ft: "finite (dom T)" by (fact ri_proc_wf_finite[OF ri_proc_subst_target[OF g], THEN conjunct2])
  have bw: "ri_world_wf G H T" unfolding ri_world_wf_def
    by (rule conjI, fact world[unfolded ri_world_wf_def, THEN conjunct1], rule conjI, fact fh, fact ft)
  have ex: "\<exists>q. ri_chart_refresh G H T c j q" by (rule ri_chart_refresh_exists, fact fh, fact c, fact j)
  from ex obtain q where q: "ri_chart_refresh G H T c j q" by (elim exE)
  have graph: "ri_proc_subst (ri_chart_env G H j) (ri_sem_demand_target G H T e) (ri_chart_env G H j) T id (ri_demand_subst (dom e) (ri_supply_move p u)) (p \<bullet> P) (q \<bullet> R)"
    by (rule ri_demand_joint_discharge_graph, fact m, fact q, fact c, fact j, rule ri_dres_rep_parts(1), fact a, rule ri_dres_rep_parts(1), fact b, fact g)
  have ex: "\<exists>S. ri_proc_subst (ri_chart_env G H j) (ri_sem_demand_target G H T e) (ri_chart_env G H j) T id (ri_demand_subst (dom e) (ri_supply_move p u)) Q S"
    by (rule ri_proc_subst_total, rule ri_sc_target, fact sc, rule ri_proc_subst_pair, fact graph)
  from ex obtain S where s: "ri_proc_subst (ri_chart_env G H j) (ri_sem_demand_target G H T e) (ri_chart_env G H j) T id (ri_demand_subst (dom e) (ri_supply_move p u)) Q S" by (elim exE)
  have ss: "ri_sc (ri_chart_env G H j) T (q \<bullet> R) S" by (rule ri_sc_subst, fact sc, fact graph, fact s)
  have cr: "ri_config_rep G H T c R" unfolding ri_config_rep_def by (rule conjI, fact bw, rule conjI, fact c, rule ri_proc_subst_target, fact g)
  have js: "ri_config_rep G H T j S" unfolding ri_config_rep_def by (rule conjI, fact bw, rule conjI, fact j, rule ri_proc_subst_target, fact s)
  have orb: "ri_config_orbit G H T c R j S" unfolding ri_config_orbit_def
    by (rule conjI, fact cr, rule conjI, fact js, rule exI[where x=q], rule conjI, fact q, fact ss)
  show ?thesis by (rule exI[where x=S], rule conjI, fact s, fact orb)
qed

end
