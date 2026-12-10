theory RI_Supplied_Demand_World_Completion
  imports RI_Name_Residual_World
    RI_Handle_Residual_World
begin

section \<open>Binding World Lifting\<close>

(* Source theory: RI_Binding_World_Lifting (v1.1.0). Original body follows. *)

text \<open>When the very same concrete permutation is used at a binding
step, it extends the world isomorphism on the new coordinate. For a
bound output the new handle is arbitrary, and only its chart image is
prescribed.\<close>
lemma ri_binding_iso_name_extend:
  assumes r: "ri_iso_realizes G H f g c d p" and m: "m \<notin> dom G"
  shows "ri_iso_realizes (G(m := Some K)) H (f(m := p \<bullet> m)) g c d p"
proof (rule ri_iso_realizes_coordsI, rule ri_iso_realizes_only, fact r)
  fix x :: ri_name
  assume xd: "x \<in> dom (G(m := Some K))"
  show "p \<bullet> x = (f(m := p \<bullet> m)) x"
  proof (cases "x = m")
    case True
    show ?thesis unfolding True by (simp only: fun_upd_same)
  next
    case False
    have ins: "x \<in> insert m (dom G)" by (fact xd[unfolded ri_scope_dom_update])
    have xg: "x \<in> dom G" using ins False by auto
    have at: "p \<bullet> x = f x" by (rule ri_iso_realizes_name_at, fact r, fact xg)
    show ?thesis using at False by simp
  qed
next
  fix x :: ri_handle
  assume xd: "x \<in> dom H"
  show "p \<bullet> c x = d (g x)" by (rule ri_iso_realizes_handle_at, fact r, fact xd)
qed

lemma ri_binding_iso_handle_extend:
  assumes iso: "ri_world_iso G H J L f g" and r: "ri_iso_realizes G H f g c d p"
    and a: "a \<notin> dom H" and b: "b \<notin> dom L"
  shows "ri_iso_realizes G (H(a := Some K)) f (g(a := b)) (c(a := m)) (d(b := p \<bullet> m)) p"
proof (rule ri_iso_realizes_coordsI, rule ri_iso_realizes_only, fact r)
  fix x :: ri_name
  assume xd: "x \<in> dom G"
  show "p \<bullet> x = f x" by (rule ri_iso_realizes_name_at, fact r, fact xd)
next
  fix x :: ri_handle
  assume xd: "x \<in> dom (H(a := Some K))"
  show "p \<bullet> (c(a := m)) x = (d(b := p \<bullet> m)) ((g(a := b)) x)"
  proof (cases "x = a")
    case True
    show ?thesis unfolding True by (simp only: fun_upd_same)
  next
    case False
    have ins: "x \<in> insert a (dom H)" by (fact xd[unfolded ri_scope_dom_update])
    have xh: "x \<in> dom H" using ins False by auto
    have im: "g ` dom H = dom L" by (fact ri_world_iso_parts(2)[OF iso, unfolded bij_betw_def, THEN conjunct2])
    have gx_image: "g x \<in> g ` dom H" by (rule imageI, fact xh)
    have gx: "g x \<in> dom L" by (fact gx_image[unfolded im])
    have gb: "g x \<noteq> b" using gx b by auto
    have at: "p \<bullet> c x = d (g x)" by (rule ri_iso_realizes_handle_at, fact r, fact xh)
    show ?thesis using at False gb by simp
  qed
qed

lemma ri_nin_world_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes act: "ri_world_action G H T J L f g X U"
    and step: "ri_nin_res_step k G H T X u K C"
  shows "\<exists>D. ri_nin_res_step k J L T U (ri_iso_ref f g u) K D \<and>
    ri_name_res_world G H T J L f g K C D"
proof -
  from act obtain c P d p where iso: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and real: "ri_iso_realizes G H f g c d p"
    and X: "X = ri_config_class G H T c P" and U: "U = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have u: "u \<in> ri_refs G H" by (fact step[unfolded ri_nin_res_step_def, THEN conjunct1])
  have ex: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q \<and>
    C = ri_name_res_class G H T K m (ri_config_class (G(m := Some K)) H T c Q)"
    by (rule ri_nin_res_step_rep[THEN iffD1], fact cp, fact u, fact step[unfolded X])
  from ex obtain m Q where st: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) m K) Q"
    and C: "C = ri_name_res_class G H T K m (ri_config_class (G(m := Some K)) H T c Q)" by (elim exE conjE)
  let ?v = "ri_iso_ref f g u"
  let ?n = "p \<bullet> m"
  have v: "?v \<in> ri_refs J L" by (rule ri_iso_ref_mem, fact iso, fact u)
  have dp: "ri_config_rep J L T d (p \<bullet> P)" by (rule ri_iso_config_rep, fact iso, fact cp, fact d, fact real)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d" by (rule ri_iso_realizes_env, fact iso, fact real, fact c, fact d)
  have vals: "p \<bullet> T = T" by (rule ri_name_only_values, rule ri_iso_realizes_only, fact real)
  have ref: "p \<bullet> ri_realize_ref c u = ri_realize_ref d ?v" by (rule ri_iso_realizes_at, fact real, fact u)
  have moved0: "ri_lts k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P)
    (ri_action_move p (RIANIn (ri_realize_ref c u) m K)) (p \<bullet> Q)" by (rule ri_lts_move_forward, fact st)
  have moved: "ri_lts k (ri_chart_env J L d) T (p \<bullet> P) (RIANIn (ri_realize_ref d ?v) ?n K) (p \<bullet> Q)"
    by (fact moved0[unfolded env vals ri_action_move.simps ref])
  have lab: "ri_action_wf (ri_chart_env G H c) T (RIANIn (ri_realize_ref c u) m K)" by (rule ri_lts_label, fact st)
  have lab2: "ri_action_wf (ri_chart_env J L d) T (RIANIn (ri_realize_ref d ?v) ?n K)" by (rule ri_lts_label, fact moved)
  have mf: "m \<notin> dom (ri_chart_env G H c)" by (fact lab[unfolded ri_action_wf.simps, THEN conjunct2])
  have nf: "?n \<notin> dom (ri_chart_env J L d)" by (fact lab2[unfolded ri_action_wf.simps, THEN conjunct2])
  have m: "m \<notin> dom G" by (rule ri_chart_fresh_decl(1), fact c, fact mf)
  have n: "?n \<notin> dom J" by (rule ri_chart_fresh_decl(1), fact d, fact nf)
  have cq: "ri_config_rep (G(m := Some K)) H T c Q" by (rule ri_nin_endpoint, fact cp, fact st)
  have dc: "ri_chart_ok (J(?n := Some K)) L d" by (rule ri_chart_public_single, fact d, fact nf)
  have ie: "ri_world_iso (G(m := Some K)) H (J(?n := Some K)) L (f(m := ?n)) g"
    by (rule ri_world_iso_public_update, fact iso, fact m, fact n)
  have re: "ri_iso_realizes (G(m := Some K)) H (f(m := ?n)) g c d p" by (rule ri_binding_iso_name_extend, fact real, fact m)
  let ?Y = "ri_config_class (J(?n := Some K)) L T d (p \<bullet> Q)"
  let ?D = "ri_name_res_class J L T K ?n ?Y"
  have move_target: "ri_world_action (G(m := Some K)) H T (J(?n := Some K)) L (f(m := ?n)) g
    (ri_config_class (G(m := Some K)) H T c Q) ?Y"
    by (rule ri_world_action_intro, fact ie, fact cq, fact dc, fact re)
  have res: "ri_name_res_world G H T J L f g K C ?D" unfolding C
    by (rule ri_name_res_world_intro, fact iso, fact m, fact n, fact move_target)
  have step2: "ri_nin_res_step k J L T U ?v K ?D" unfolding U
    by (rule ri_nin_res_step_rep[THEN iffD2], fact dp, fact v,
        rule exI[where x="?n"], rule exI[where x="p \<bullet> Q"], rule conjI, fact moved, rule refl)
  show ?thesis by (rule exI[where x="?D"], rule conjI, fact step2, fact res)
qed

lemma ri_bout_world_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes act: "ri_world_action G H T J L f g X U"
    and step: "ri_bout_res_step k G H T X u K C"
  shows "\<exists>D. ri_bout_res_step k J L T U (ri_iso_ref f g u) K D \<and>
    ri_handle_res_world G H T J L f g K C D"
proof -
  from act obtain c P d p where iso: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and real: "ri_iso_realizes G H f g c d p"
    and X: "X = ri_config_class G H T c P" and U: "U = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  from step obtain a Y where st0: "ri_bout_class_step k G H T X u K a Y"
    and C0: "C = ri_handle_res_class G H T K a Y" unfolding ri_bout_res_step_def by (elim exE conjE)
  have u: "u \<in> ri_refs G H" by (fact st0[unfolded ri_bout_class_step_def, THEN conjunct1])
  have a: "a \<notin> dom H" by (fact st0[unfolded ri_bout_class_step_def, THEN conjunct2, THEN conjunct1])
  have ex: "\<exists>m Q. ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q \<and>
    Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q"
    by (rule ri_bout_class_step_rep[THEN iffD1], fact cp, fact u, fact a, fact st0[unfolded X])
  from ex obtain m Q where st: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
    and Y: "Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q" by (elim exE conjE)
  let ?v = "ri_iso_ref f g u"
  let ?n = "p \<bullet> m"
  have v: "?v \<in> ri_refs J L" by (rule ri_iso_ref_mem, fact iso, fact u)
  have dp: "ri_config_rep J L T d (p \<bullet> P)" by (rule ri_iso_config_rep, fact iso, fact cp, fact d, fact real)
  have dw: "ri_world_wf J L T" by (rule ri_config_rep_world, fact dp)
  have fin: "finite (atom ` dom L)" by (rule finite_imageI, rule ri_world_finite_parts(2), fact dw)
  obtain b :: ri_handle where b_at: "atom b \<notin> atom ` dom L" by (rule obtain_at_base[OF fin])
  have b: "b \<notin> dom L" using b_at by auto
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d" by (rule ri_iso_realizes_env, fact iso, fact real, fact c, fact d)
  have vals: "p \<bullet> T = T" by (rule ri_name_only_values, rule ri_iso_realizes_only, fact real)
  have ref: "p \<bullet> ri_realize_ref c u = ri_realize_ref d ?v" by (rule ri_iso_realizes_at, fact real, fact u)
  have moved0: "ri_lts k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P)
    (ri_action_move p (RIABOut (ri_realize_ref c u) m K)) (p \<bullet> Q)" by (rule ri_lts_move_forward, fact st)
  have moved: "ri_lts k (ri_chart_env J L d) T (p \<bullet> P) (RIABOut (ri_realize_ref d ?v) ?n K) (p \<bullet> Q)"
    by (fact moved0[unfolded env vals ri_action_move.simps ref])
  have lab2: "ri_action_wf (ri_chart_env J L d) T (RIABOut (ri_realize_ref d ?v) ?n K)" by (rule ri_lts_label, fact moved)
  have nf: "?n \<notin> dom (ri_chart_env J L d)" by (fact lab2[unfolded ri_action_wf.simps, THEN conjunct2])
  have cq: "ri_config_rep G (H(a := Some K)) T (c(a := m)) Q" by (rule ri_bout_endpoint, fact cp, fact a, fact st)
  have dc: "ri_chart_ok J (L(b := Some K)) (d(b := ?n))" by (rule ri_chart_handle_single, fact d, fact b, fact nf)
  have ie: "ri_world_iso G (H(a := Some K)) J (L(b := Some K)) f (g(a := b))"
    by (rule ri_world_iso_handle_update, fact iso, fact a, fact b)
  have re: "ri_iso_realizes G (H(a := Some K)) f (g(a := b)) (c(a := m)) (d(b := ?n)) p"
    by (rule ri_binding_iso_handle_extend, fact iso, fact real, fact a, fact b)
  let ?Z = "ri_config_class J (L(b := Some K)) T (d(b := ?n)) (p \<bullet> Q)"
  let ?D = "ri_handle_res_class J L T K b ?Z"
  have move_target: "ri_world_action G (H(a := Some K)) T J (L(b := Some K)) f (g(a := b)) Y ?Z" unfolding Y
    by (rule ri_world_action_intro, fact ie, fact cq, fact dc, fact re)
  have res: "ri_handle_res_world G H T J L f g K C ?D" unfolding C0
    by (rule ri_handle_res_world_intro, fact iso, fact a, fact b, fact move_target)
  have step2: "ri_bout_res_step k J L T U ?v K ?D" unfolding U
    by (rule ri_bout_res_step_rep[THEN iffD2], fact dp, fact v, fact b,
        rule exI[where x="?n"], rule exI[where x="p \<bullet> Q"], rule conjI, fact moved, rule refl)
  show ?thesis by (rule exI[where x="?D"], rule conjI, fact step2, fact res)
qed


lemma ri_nin_world_iff:
  assumes u: "u \<in> ri_refs G H" and src: "ri_world_action G H T J L f g X U"
    and tgt: "ri_name_res_world G H T J L f g K C D"
  shows "ri_nin_res_step k G H T X u K C \<longleftrightarrow> ri_nin_res_step k J L T U (ri_iso_ref f g u) K D"
proof (rule iffI)
  assume st: "ri_nin_res_step k G H T X u K C"
  have ex: "\<exists>E. ri_nin_res_step k J L T U (ri_iso_ref f g u) K E \<and> ri_name_res_world G H T J L f g K C E"
    by (rule ri_nin_world_forward, fact src, fact st)
  from ex obtain E where step2: "ri_nin_res_step k J L T U (ri_iso_ref f g u) K E"
    and trans_res: "ri_name_res_world G H T J L f g K C E" by (elim exE conjE)
  have eq: "E = D" by (rule ri_name_res_world_unique, fact trans_res, fact tgt)
  show "ri_nin_res_step k J L T U (ri_iso_ref f g u) K D" by (fact step2[unfolded eq])
next
  assume st: "ri_nin_res_step k J L T U (ri_iso_ref f g u) K D"
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  have iso: "ri_world_iso G H J L f g" by (fact src[unfolded ri_world_action_def, THEN conjunct1])
  have src_inv: "ri_world_action J L T G H ?f ?g U X" by (rule ri_world_action_inverse, fact src)
  have tgt_inv: "ri_name_res_world J L T G H ?f ?g K D C" by (rule ri_name_res_world_inverse, fact tgt)
  have ref_eq: "ri_iso_ref ?f ?g (ri_iso_ref f g u) = u" by (rule ri_iso_ref_inverse, fact iso, fact u)
  have ex0: "\<exists>E. ri_nin_res_step k G H T X (ri_iso_ref ?f ?g (ri_iso_ref f g u)) K E \<and>
    ri_name_res_world J L T G H ?f ?g K D E" by (rule ri_nin_world_forward, fact src_inv, fact st)
  from ex0 obtain E where step2: "ri_nin_res_step k G H T X (ri_iso_ref ?f ?g (ri_iso_ref f g u)) K E"
    and trans_res: "ri_name_res_world J L T G H ?f ?g K D E" by (elim exE conjE)
  have eq: "E = C" by (rule ri_name_res_world_unique, fact trans_res, fact tgt_inv)
  show "ri_nin_res_step k G H T X u K C" by (fact step2[unfolded ref_eq eq])
qed


lemma ri_bout_world_iff:
  assumes u: "u \<in> ri_refs G H" and src: "ri_world_action G H T J L f g X U"
    and tgt: "ri_handle_res_world G H T J L f g K C D"
  shows "ri_bout_res_step k G H T X u K C \<longleftrightarrow> ri_bout_res_step k J L T U (ri_iso_ref f g u) K D"
proof (rule iffI)
  assume st: "ri_bout_res_step k G H T X u K C"
  have ex: "\<exists>E. ri_bout_res_step k J L T U (ri_iso_ref f g u) K E \<and> ri_handle_res_world G H T J L f g K C E"
    by (rule ri_bout_world_forward, fact src, fact st)
  from ex obtain E where step2: "ri_bout_res_step k J L T U (ri_iso_ref f g u) K E"
    and trans_res: "ri_handle_res_world G H T J L f g K C E" by (elim exE conjE)
  have eq: "E = D" by (rule ri_handle_res_world_unique, fact trans_res, fact tgt)
  show "ri_bout_res_step k J L T U (ri_iso_ref f g u) K D" by (fact step2[unfolded eq])
next
  assume st: "ri_bout_res_step k J L T U (ri_iso_ref f g u) K D"
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  have iso: "ri_world_iso G H J L f g" by (fact src[unfolded ri_world_action_def, THEN conjunct1])
  have src_inv: "ri_world_action J L T G H ?f ?g U X" by (rule ri_world_action_inverse, fact src)
  have tgt_inv: "ri_handle_res_world J L T G H ?f ?g K D C" by (rule ri_handle_res_world_inverse, fact tgt)
  have ref_eq: "ri_iso_ref ?f ?g (ri_iso_ref f g u) = u" by (rule ri_iso_ref_inverse, fact iso, fact u)
  have ex0: "\<exists>E. ri_bout_res_step k G H T X (ri_iso_ref ?f ?g (ri_iso_ref f g u)) K E \<and>
    ri_handle_res_world J L T G H ?f ?g K D E" by (rule ri_bout_world_forward, fact src_inv, fact st)
  from ex0 obtain E where step2: "ri_bout_res_step k G H T X (ri_iso_ref ?f ?g (ri_iso_ref f g u)) K E"
    and trans_res: "ri_handle_res_world J L T G H ?f ?g K D E" by (elim exE conjE)
  have eq: "E = C" by (rule ri_handle_res_world_unique, fact trans_res, fact tgt_inv)
  show "ri_bout_res_step k G H T X u K C" by (fact step2[unfolded ref_eq eq])
qed


section \<open>Demand World Alpha\<close>

(* Source theory: RI_Demand_World_Alpha (v1.1.0). Original body follows. *)

text \<open>Conjugation of the actual joint demand/derivative witness.
The world transports fix value variables; they may change all declared
name and handle coordinates. No choice of a binder bijection is discarded.\<close>
lemma ri_demand_joint_world:
  assumes iso: "ri_world_iso G H J L f g"
    and c: "ri_chart_ok G H c" and b: "ri_chart_ok G H b"
    and j: "ri_chart_ok J L j" and l: "ri_chart_ok J L l"
    and p: "ri_iso_realizes G H f g c j p"
    and q: "ri_iso_realizes G H f g b l q"
    and s: "ri_demand_joint_move G H T c d b e s"
  shows "ri_demand_joint_move J L T j (ri_iso_demand f g d)
    l (ri_iso_demand f g e) (q + (s + (-p)))"
proof -
  let ?t = "q + (s + (-p))"
  have pn: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact p)
  have qn: "ri_name_only_perm q" by (rule ri_iso_realizes_only, fact q)
  have pin: "ri_name_only_perm (-p)" by (rule ri_name_only_inverse, fact pn)
  have pe: "p \<bullet> ri_chart_env G H c = ri_chart_env J L j"
    by (rule ri_iso_realizes_env, fact iso, fact p, fact c, fact j)
  have qe: "q \<bullet> ri_chart_env G H b = ri_chart_env J L l"
    by (rule ri_iso_realizes_env, fact iso, fact q, fact b, fact l)
  have pi: "(-p) \<bullet> ri_chart_env J L j = ri_chart_env G H c"
    unfolding pe[symmetric] by (rule permute_minus_cancel)
  note parts = ri_demand_joint_parts[OF s]
  have env: "?t \<bullet> ri_chart_env J L j = ri_chart_env J L l"
    by (simp only: permute_plus pi parts(1) qe)
  have coord: "\<And>z::ri_vvar. ?t \<bullet> z = s \<bullet> z"
  proof -
    fix z :: ri_vvar
    have a: "(-p) \<bullet> z = z" by (rule ri_name_only_var, fact pin)
    have b: "q \<bullet> (s \<bullet> z) = s \<bullet> z" by (rule ri_name_only_var, fact qn)
    show "?t \<bullet> z = s \<bullet> z" by (simp only: permute_plus a b)
  qed
  have vars: "\<forall>x\<in>dom T. ?t \<bullet> x = x"
  proof (rule ballI)
    fix x :: ri_vvar assume xd: "x \<in> dom T"
    show "?t \<bullet> x = x" unfolding coord
      by (rule bspec, fact parts(2), fact xd)
  qed
  have refs: "\<forall>v\<in>ri_refs J L. ?t \<bullet> ri_realize_ref j v = ri_realize_ref l v"
  proof (rule ballI)
    fix v :: ri_reference assume v: "v \<in> ri_refs J L"
    have im: "v \<in> ri_iso_ref f g ` ri_refs G H"
      by (fact v[unfolded ri_iso_ref_image[OF iso, symmetric]])
    from im obtain u where u: "u \<in> ri_refs G H" and veq: "v = ri_iso_ref f g u" by (elim imageE)
    have pu: "p \<bullet> ri_realize_ref c u = ri_realize_ref j v"
      unfolding veq by (rule ri_iso_realizes_at, fact p, fact u)
    have inv: "(-p) \<bullet> ri_realize_ref j v = ri_realize_ref c u"
      unfolding pu[symmetric] by (rule permute_minus_cancel)
    have su: "s \<bullet> ri_realize_ref c u = ri_realize_ref b u"
      by (rule bspec, fact parts(3), fact u)
    have qu: "q \<bullet> ri_realize_ref b u = ri_realize_ref l v"
      unfolding veq by (rule ri_iso_realizes_at, fact q, fact u)
    show "?t \<bullet> ri_realize_ref j v = ri_realize_ref l v"
      by (simp only: permute_plus inv su qu)
  qed
  have rows: "\<forall>z. ri_iso_demand f g e (?t \<bullet> z) = ri_iso_demand f g d z"
  proof (rule allI)
    fix z :: ri_vvar
    have row: "e (s \<bullet> z) = d z" by (rule spec, fact parts(4))
    show "ri_iso_demand f g e (?t \<bullet> z) = ri_iso_demand f g d z"
      unfolding coord ri_iso_demand_def row by (rule refl)
  qed
  show ?thesis unfolding ri_demand_joint_move_def
    by (rule conjI, fact env, rule conjI, fact vars, rule conjI, fact refs, fact rows)
qed

lemma ri_dres_orbit_world:
  assumes iso: "ri_world_iso G H J L f g"
    and orb: "ri_dres_orbit G H T d c P e b Q"
    and j: "ri_chart_ok J L j" and l: "ri_chart_ok J L l"
    and p: "ri_iso_realizes G H f g c j p" and q: "ri_iso_realizes G H f g b l q"
  shows "ri_dres_orbit J L T (ri_iso_demand f g d) j (p \<bullet> P)
    (ri_iso_demand f g e) l (q \<bullet> Q)"
proof -
  from orb obtain s where a: "ri_dres_rep G H T d c P" and b: "ri_dres_rep G H T e b Q"
    and s: "ri_demand_joint_move G H T c d b e s"
    and sc: "ri_sc (ri_chart_env G H b) (ri_sem_demand_target G H T e) (s \<bullet> P) Q"
    unfolding ri_dres_orbit_def by (elim conjE exE)
  note d = ri_dres_rep_parts(1)[OF a]
  note e = ri_dres_rep_parts(1)[OF b]
  note cp = ri_dres_rep_parts(2)[OF a]
  note bq = ri_dres_rep_parts(2)[OF b]
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have bc: "ri_chart_ok G H b" by (rule ri_config_rep_chart, fact bq)
  have dt: "ri_sem_demand_target J L T (ri_iso_demand f g d) = ri_sem_demand_target G H T d"
    by (rule ri_iso_demand_target, fact iso, fact d)
  have et: "ri_sem_demand_target J L T (ri_iso_demand f g e) = ri_sem_demand_target G H T e"
    by (rule ri_iso_demand_target, fact iso, fact e)
  have aa: "ri_dres_rep J L T (ri_iso_demand f g d) j (p \<bullet> P)"
    unfolding ri_dres_rep_def dt by (rule conjI, rule ri_iso_demand_ok, fact iso, fact d,
      rule ri_iso_config_rep, fact iso, fact cp, fact j, fact p)
  have bb: "ri_dres_rep J L T (ri_iso_demand f g e) l (q \<bullet> Q)"
    unfolding ri_dres_rep_def et by (rule conjI, rule ri_iso_demand_ok, fact iso, fact e,
      rule ri_iso_config_rep, fact iso, fact bq, fact l, fact q)
  let ?t = "q + (s + (-p))"
  have move: "ri_demand_joint_move J L T j (ri_iso_demand f g d) l (ri_iso_demand f g e) ?t"
    by (rule ri_demand_joint_world, fact iso, fact c, fact bc, fact j, fact l, fact p, fact q, fact s)
  have env: "q \<bullet> ri_chart_env G H b = ri_chart_env J L l"
    by (rule ri_iso_realizes_env, fact iso, fact q, fact bc, fact l)
  have vals: "q \<bullet> ri_sem_demand_target G H T e = ri_sem_demand_target G H T e"
    by (rule ri_name_only_values, rule ri_iso_realizes_only, fact q)
  have moved: "ri_sc (q \<bullet> ri_chart_env G H b) (q \<bullet> ri_sem_demand_target G H T e)
      (q \<bullet> (s \<bullet> P)) (q \<bullet> Q)" by (rule ri_sc_perm_forward, fact sc)
  have post: "ri_sc (ri_chart_env J L l) (ri_sem_demand_target J L T (ri_iso_demand f g e))
      (?t \<bullet> (p \<bullet> P)) (q \<bullet> Q)"
    unfolding et permute_plus permute_minus_cancel by (fact moved[unfolded env vals])
  show ?thesis by (rule ri_dres_orbitI, fact aa, fact bb, fact move, fact post)
qed

lemma ri_demand_res_alpha_world:
  assumes alpha: "ri_demand_res_alpha G H T d X e Y"
    and ax: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    and ay: "ri_world_action G H (ri_sem_demand_target G H T e) J L f g Y V"
  shows "ri_demand_res_alpha J L T (ri_iso_demand f g d) U (ri_iso_demand f g e) V"
proof -
  from ax obtain c P j p where iso: "ri_world_iso G H J L f g"
    and cp: "ri_config_rep G H (ri_sem_demand_target G H T d) c P"
    and j: "ri_chart_ok J L j" and p: "ri_iso_realizes G H f g c j p"
    and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) c P"
    and u: "U = ri_config_class J L (ri_sem_demand_target G H T d) j (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  from ay obtain b Q l q where bq: "ri_config_rep G H (ri_sem_demand_target G H T e) b Q"
    and l: "ri_chart_ok J L l" and q: "ri_iso_realizes G H f g b l q"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T e) b Q"
    and v: "V = ri_config_class J L (ri_sem_demand_target G H T e) l (q \<bullet> Q)"
    unfolding ri_world_action_def by (elim conjE exE)
  from alpha obtain a A b' B where orb0: "ri_dres_orbit G H T d a A e b' B"
    unfolding ri_demand_res_alpha_def by (elim exE conjE)
  have d: "ri_sem_demand_ok G H T d" by (rule ri_dres_rep_parts(1), rule ri_dres_orbit_parts(1), fact orb0)
  have e: "ri_sem_demand_ok G H T e" by (rule ri_dres_rep_parts(1), rule ri_dres_orbit_parts(2), fact orb0)
  have aa: "ri_dres_rep G H T d c P" unfolding ri_dres_rep_def by (rule conjI, fact d, fact cp)
  have bb: "ri_dres_rep G H T e b Q" unfolding ri_dres_rep_def by (rule conjI, fact e, fact bq)
  have orb: "ri_dres_orbit G H T d c P e b Q"
    by (rule ri_demand_res_alpha_rep[THEN iffD1], fact aa, fact bb, fact alpha[unfolded x y])
  have moved: "ri_dres_orbit J L T (ri_iso_demand f g d) j (p \<bullet> P) (ri_iso_demand f g e) l (q \<bullet> Q)"
    by (rule ri_dres_orbit_world, fact iso, fact orb, fact j, fact l, fact p, fact q)
  have dt: "ri_sem_demand_target J L T (ri_iso_demand f g d) = ri_sem_demand_target G H T d"
    by (rule ri_iso_demand_target, fact iso, fact d)
  have et: "ri_sem_demand_target J L T (ri_iso_demand f g e) = ri_sem_demand_target G H T e"
    by (rule ri_iso_demand_target, fact iso, fact e)
  have a': "ri_demand_res_alpha J L T (ri_iso_demand f g d)
    (ri_config_class J L (ri_sem_demand_target J L T (ri_iso_demand f g d)) j (p \<bullet> P))
    (ri_iso_demand f g e) (ri_config_class J L (ri_sem_demand_target J L T (ri_iso_demand f g e)) l (q \<bullet> Q))"
    by (rule ri_demand_res_alpha_rep[THEN iffD2], rule ri_dres_orbit_parts(1), fact moved,
        rule ri_dres_orbit_parts(2), fact moved, fact moved)
  show ?thesis unfolding u v by (fact a'[unfolded dt et])
qed


section \<open>Demand Residual World\<close>

(* Source theory: RI_Demand_Residual_World (v1.1.0). Original body follows. *)

lemma ri_demand_res_carrier_intro:
  assumes d: "ri_sem_demand_ok G H T d"
    and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
  shows "ri_demand_res_class G H T d X \<in> ri_demand_res_carrier G H T"
  unfolding ri_demand_res_carrier_def mem_Collect_eq
  by (rule exI[where x=d], rule exI[where x=X], rule conjI, fact d, rule conjI, fact x, rule refl)

lemma ri_demand_res_member_parts:
  assumes c: "C \<in> ri_demand_res_carrier G H T" and m: "(d,X) \<in> C"
  shows "ri_sem_demand_ok G H T d"
    and "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    and "C = ri_demand_res_class G H T d X"
proof -
  from c obtain e Y where e: "ri_sem_demand_ok G H T e"
    and y: "Y \<in> ri_config_carrier G H (ri_sem_demand_target G H T e)"
    and eq: "C = ri_demand_res_class G H T e Y"
    unfolding ri_demand_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have alpha: "ri_demand_res_alpha G H T e Y d X"
    by (fact m[unfolded eq ri_demand_res_class_def mem_Collect_eq split_conv])
  from alpha obtain a A b B where orb: "ri_dres_orbit G H T e a A d b B"
    and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) b B"
    unfolding ri_demand_res_alpha_def by (elim exE conjE)
  have rep: "ri_dres_rep G H T d b B" by (rule ri_dres_orbit_parts(2), fact orb)
  show d: "ri_sem_demand_ok G H T d" by (rule ri_dres_rep_parts(1), fact rep)
  show X: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    unfolding x by (rule ri_config_class_member, rule ri_dres_rep_parts(2), fact rep)
  show "C = ri_demand_res_class G H T d X" unfolding eq
    by (rule ri_demand_res_class_eq[THEN iffD2], fact e, fact y, fact d, fact X, fact alpha)
qed

lemma ri_demand_res_class_self:
  assumes d: "ri_sem_demand_ok G H T d" and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
  shows "(d,X) \<in> ri_demand_res_class G H T d X"
proof -
  have a: "ri_demand_res_alpha G H T d X d X" by (rule ri_demand_res_alpha_refl, fact d, fact x)
  show ?thesis unfolding ri_demand_res_class_def by (simp only: mem_Collect_eq split_conv a)
qed

text \<open>Transport is a graph on the dependent quotient, not a choice of
binder matching. The value environment in the configuration action is
that of the source demand (literally equal to the transported one).\<close>
definition ri_demand_res_world :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow>
  (ri_handle \<Rightarrow> ri_handle) \<Rightarrow> 'd ri_demand_res_class_type \<Rightarrow> 'd ri_demand_res_class_type \<Rightarrow> bool" where
  "ri_demand_res_world G H T J L f g C D \<longleftrightarrow>
    (\<exists>d X U. ri_sem_demand_ok G H T d \<and>
      ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U \<and>
      C = ri_demand_res_class G H T d X \<and>
      D = ri_demand_res_class J L T (ri_iso_demand f g d) U)"

lemma ri_demand_res_worldI:
  assumes d: "ri_sem_demand_ok G H T d"
    and act: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
  shows "ri_demand_res_world G H T J L f g (ri_demand_res_class G H T d X)
    (ri_demand_res_class J L T (ri_iso_demand f g d) U)"
  unfolding ri_demand_res_world_def
  by (rule exI[where x=d], rule exI[where x=X], rule exI[where x=U], rule conjI, fact d,
      rule conjI, fact act, rule conjI, rule refl, rule refl)

lemma ri_demand_res_world_carriers:
  assumes act: "ri_demand_res_world G H T J L f g C D"
  shows "C \<in> ri_demand_res_carrier G H T" and "D \<in> ri_demand_res_carrier J L T"
proof -
  from act obtain d X U where d: "ri_sem_demand_ok G H T d"
    and a: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    and c: "C = ri_demand_res_class G H T d X"
    and e: "D = ri_demand_res_class J L T (ri_iso_demand f g d) U"
    unfolding ri_demand_res_world_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" by (fact a[unfolded ri_world_action_def, THEN conjunct1])
  have dt: "ri_sem_demand_target J L T (ri_iso_demand f g d) = ri_sem_demand_target G H T d"
    by (rule ri_iso_demand_target, fact iso, fact d)
  show "C \<in> ri_demand_res_carrier G H T" unfolding c
    by (rule ri_demand_res_carrier_intro, fact d, rule ri_world_action_source, fact a)
  have u: "U \<in> ri_config_carrier J L (ri_sem_demand_target J L T (ri_iso_demand f g d))"
    unfolding dt by (rule ri_world_action_target, fact a)
  show "D \<in> ri_demand_res_carrier J L T" unfolding e
    by (rule ri_demand_res_carrier_intro, rule ri_iso_demand_ok, fact iso, fact d, fact u)
qed

lemma ri_demand_res_world_total:
  assumes iso: "ri_world_iso G H J L f g" and c: "C \<in> ri_demand_res_carrier G H T"
  shows "\<exists>D. ri_demand_res_world G H T J L f g C D"
proof -
  from c obtain d X where d: "ri_sem_demand_ok G H T d"
    and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    and eq: "C = ri_demand_res_class G H T d X"
    unfolding ri_demand_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ex: "\<exists>U. ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    by (rule ri_world_action_total, fact iso, fact x)
  from ex obtain U where a: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U" by (elim exE)
  show ?thesis unfolding eq by (rule exI[where x="ri_demand_res_class J L T (ri_iso_demand f g d) U"],
      rule ri_demand_res_worldI, fact d, fact a)
qed

lemma ri_demand_res_world_unique:
  assumes a: "ri_demand_res_world G H T J L f g C D" and b: "ri_demand_res_world G H T J L f g C E"
  shows "D = E"
proof -
  from a obtain d X U where d: "ri_sem_demand_ok G H T d"
    and ax: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    and c: "C = ri_demand_res_class G H T d X" and deq: "D = ri_demand_res_class J L T (ri_iso_demand f g d) U"
    unfolding ri_demand_res_world_def by (elim exE conjE)
  from b obtain e Y V where e: "ri_sem_demand_ok G H T e"
    and ay: "ri_world_action G H (ri_sem_demand_target G H T e) J L f g Y V"
    and c': "C = ri_demand_res_class G H T e Y" and eeq: "E = ri_demand_res_class J L T (ri_iso_demand f g e) V"
    unfolding ri_demand_res_world_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" by (fact ax[unfolded ri_world_action_def, THEN conjunct1])
  have eq: "ri_demand_res_class G H T d X = ri_demand_res_class G H T e Y"
    by (rule trans, fact c[symmetric], fact c')
  have alpha: "ri_demand_res_alpha G H T d X e Y"
    by (rule ri_demand_res_class_eq[THEN iffD1], fact d, rule ri_world_action_source, fact ax,
        fact e, rule ri_world_action_source, fact ay, fact eq)
  have moved: "ri_demand_res_alpha J L T (ri_iso_demand f g d) U (ri_iso_demand f g e) V"
    by (rule ri_demand_res_alpha_world, fact alpha, fact ax, fact ay)
  have dt: "ri_sem_demand_target J L T (ri_iso_demand f g d) = ri_sem_demand_target G H T d"
    by (rule ri_iso_demand_target, fact iso, fact d)
  have et: "ri_sem_demand_target J L T (ri_iso_demand f g e) = ri_sem_demand_target G H T e"
    by (rule ri_iso_demand_target, fact iso, fact e)
  have u: "U \<in> ri_config_carrier J L (ri_sem_demand_target J L T (ri_iso_demand f g d))"
    unfolding dt by (rule ri_world_action_target, fact ax)
  have v: "V \<in> ri_config_carrier J L (ri_sem_demand_target J L T (ri_iso_demand f g e))"
    unfolding et by (rule ri_world_action_target, fact ay)
  show ?thesis unfolding deq eeq
    by (rule ri_demand_res_class_eq[THEN iffD2], rule ri_iso_demand_ok, fact iso, fact d, fact u,
        rule ri_iso_demand_ok, fact iso, fact e, fact v, fact moved)
qed

lemma ri_demand_res_world_exists_unique:
  assumes iso: "ri_world_iso G H J L f g" and c: "C \<in> ri_demand_res_carrier G H T"
  shows "\<exists>!D. ri_demand_res_world G H T J L f g C D"
proof -
  from ri_demand_res_world_total[OF iso c] obtain D where d: "ri_demand_res_world G H T J L f g C D" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=D], fact d)
    fix E assume e: "ri_demand_res_world G H T J L f g C E"
    show "E = D" by (rule ri_demand_res_world_unique, fact e, fact d)
  qed
qed

lemma ri_demand_res_world_member:
  assumes act: "ri_demand_res_world G H T J L f g C D" and mem: "(d,X) \<in> C"
  shows "\<exists>U. ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U \<and>
    (ri_iso_demand f g d,U) \<in> D"
proof -
  from act obtain e Y V where a0: "ri_world_action G H (ri_sem_demand_target G H T e) J L f g Y V"
    unfolding ri_demand_res_world_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" by (fact a0[unfolded ri_world_action_def, THEN conjunct1])
  have c: "C \<in> ri_demand_res_carrier G H T" by (rule ri_demand_res_world_carriers(1), fact act)
  note parts = ri_demand_res_member_parts[OF c mem]
  have ex: "\<exists>U. ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    by (rule ri_world_action_total, fact iso, fact parts(2))
  from ex obtain U where a: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U" by (elim exE)
  have moved: "ri_demand_res_world G H T J L f g C (ri_demand_res_class J L T (ri_iso_demand f g d) U)"
    unfolding parts(3) by (rule ri_demand_res_worldI, fact parts(1), fact a)
  have eq: "D = ri_demand_res_class J L T (ri_iso_demand f g d) U"
    by (rule ri_demand_res_world_unique, fact act, fact moved)
  have dt: "ri_sem_demand_target J L T (ri_iso_demand f g d) = ri_sem_demand_target G H T d"
    by (rule ri_iso_demand_target, fact iso, fact parts(1))
  have u: "U \<in> ri_config_carrier J L (ri_sem_demand_target J L T (ri_iso_demand f g d))"
    unfolding dt by (rule ri_world_action_target, fact a)
  have m: "(ri_iso_demand f g d,U) \<in> D" unfolding eq
    by (rule ri_demand_res_class_self, rule ri_iso_demand_ok, fact iso, fact parts(1), fact u)
  show ?thesis by (rule exI[where x=U], rule conjI, fact a, fact m)
qed

lemma ri_demand_res_world_inverse:
  assumes act: "ri_demand_res_world G H T J L f g C D"
  shows "ri_demand_res_world J L T G H (inv_into (dom G) f) (inv_into (dom H) g) D C"
proof -
  from act obtain d X U where d: "ri_sem_demand_ok G H T d"
    and a: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    and c: "C = ri_demand_res_class G H T d X"
    and e: "D = ri_demand_res_class J L T (ri_iso_demand f g d) U"
    unfolding ri_demand_res_world_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" by (fact a[unfolded ri_world_action_def, THEN conjunct1])
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  have dt: "ri_sem_demand_target J L T (ri_iso_demand f g d) = ri_sem_demand_target G H T d"
    by (rule ri_iso_demand_target, fact iso, fact d)
  have rev_act: "ri_world_action J L (ri_sem_demand_target J L T (ri_iso_demand f g d)) G H ?f ?g U X"
    unfolding dt by (rule ri_world_action_inverse, fact a)
  have inv: "ri_iso_demand ?f ?g (ri_iso_demand f g d) = d"
    by (rule ri_iso_demand_inverse, fact iso, fact d)
  have rev_res: "ri_demand_res_world J L T G H ?f ?g (ri_demand_res_class J L T (ri_iso_demand f g d) U)
    (ri_demand_res_class G H T (ri_iso_demand ?f ?g (ri_iso_demand f g d)) X)"
    by (rule ri_demand_res_worldI, rule ri_iso_demand_ok, fact iso, fact d, fact rev_act)
  show ?thesis unfolding c e by (fact rev_res[unfolded inv])
qed

lemma ri_demand_res_world_injective:
  assumes a: "ri_demand_res_world G H T J L f g C D" and b: "ri_demand_res_world G H T J L f g E D"
  shows "C = E"
proof -
  have ac: "ri_demand_res_world J L T G H (inv_into (dom G) f) (inv_into (dom H) g) D C"
    by (rule ri_demand_res_world_inverse, fact a)
  have ae: "ri_demand_res_world J L T G H (inv_into (dom G) f) (inv_into (dom H) g) D E"
    by (rule ri_demand_res_world_inverse, fact b)
  show ?thesis by (rule ri_demand_res_world_unique, fact ac, fact ae)
qed


section \<open>Demand World Lifting\<close>

(* Source theory: RI_Demand_World_Lifting (v1.1.0). Original body follows. *)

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


section \<open>Demand World Discharge\<close>

(* Source theory: RI_Demand_World_Discharge (v1.1.0). Original body follows. *)

text \<open>World isomorphisms do not rename value binders or their supplied
expressions. The concrete substitution graph, not merely its endpoint
well-formedness, is transported by the actual realizing permutation.\<close>
lemma ri_iso_supply_ok:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_sem_demand_ok G H T d"
    and pay: "ri_sem_supply_ok G H T d v"
  shows "ri_sem_supply_ok J L T (ri_iso_demand f g d) v"
proof (unfold ri_sem_supply_ok_def, intro allI impI)
  fix z :: ri_vvar and u :: ri_reference
  assume row: "ri_iso_demand f g d z = Some u"
  obtain w where dw: "d z = Some w" and u: "u = ri_iso_ref f g w"
    using row unfolding ri_iso_demand_def by (cases "d z") auto
  have mem: "w \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact dw)
  have kind: "ri_ref_kind J L (ri_iso_ref f g w) = ri_ref_kind G H w"
    by (rule ri_iso_ref_kind, fact iso, fact mem)
  have ex: "\<exists>D. ri_ref_kind G H w = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
    by (rule ri_sem_supply_row, fact pay, fact dw)
  show "\<exists>D. ri_ref_kind J L u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
    unfolding u kind by (fact ex)
qed

lemma ri_iso_supply_ok_iff:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_sem_demand_ok G H T d"
  shows "ri_sem_supply_ok J L T (ri_iso_demand f g d) v \<longleftrightarrow> ri_sem_supply_ok G H T d v"
proof (rule iffI)
  assume pay: "ri_sem_supply_ok J L T (ri_iso_demand f g d) v"
  have inv: "ri_world_iso J L G H (inv_into (dom G) f) (inv_into (dom H) g)"
    by (rule ri_world_iso_inverse, fact iso)
  have moved: "ri_sem_demand_ok J L T (ri_iso_demand f g d)" by (rule ri_iso_demand_ok, fact iso, fact ok)
  have back_eq: "ri_iso_demand (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_demand f g d) = d"
    by (rule ri_iso_demand_inverse, fact iso, fact ok)
  have result: "ri_sem_supply_ok G H T (ri_iso_demand (inv_into (dom G) f) (inv_into (dom H) g) (ri_iso_demand f g d)) v"
    by (rule ri_iso_supply_ok, fact inv, fact moved, fact pay)
  show "ri_sem_supply_ok G H T d v" by (fact result[unfolded back_eq])
next
  assume pay: "ri_sem_supply_ok G H T d v"
  show "ri_sem_supply_ok J L T (ri_iso_demand f g d) v"
    by (rule ri_iso_supply_ok, fact iso, fact ok, fact pay)
qed

lemma ri_demand_world_bimap_id:
  "ri_bimap p p (id :: ri_name \<Rightarrow> ri_name) = id"
  unfolding ri_bimap_def id_apply by (rule ext, simp)

lemma ri_demand_world_bimap_supply:
  assumes p: "ri_name_only_perm p"
  shows "ri_bimap p p (v :: ri_supply) = v"
proof (rule ext)
  fix z :: ri_vvar
  have inv: "ri_name_only_perm (-p)" by (rule ri_name_only_inverse, fact p)
  have z: "(-p) \<bullet> z = z" by (rule ri_name_only_var, fact inv)
  show "ri_bimap p p v z = v z" unfolding ri_bimap_def z
    by (rule ri_name_only_expr, fact p)
qed

lemma ri_demand_world_index_map:
  assumes p: "ri_name_only_perm p"
  shows "(\<lambda>z::ri_vvar. p \<bullet> z) = id"
proof (rule ext)
  fix z :: ri_vvar
  show "p \<bullet> z = id z" unfolding id_apply by (rule ri_name_only_var, fact p)
qed

lemma ri_demand_world_bimap_subst:
  assumes p: "ri_name_only_perm p"
  shows "ri_bimap p p (ri_demand_subst A v) = ri_demand_subst A v"
proof -
  have idx: "(\<lambda>z::ri_vvar. p \<bullet> z) = id" by (rule ri_demand_world_index_map, fact p)
  have supply_eq: "ri_bimap p p v = v" by (rule ri_demand_world_bimap_supply, fact p)
  have im: "(\<lambda>z::ri_vvar. p \<bullet> z) ` A = A" unfolding idx by (simp add: id_def)
  show ?thesis by (simp only: ri_demand_subst_move im supply_eq)
qed

lemma ri_sem_discharge_raw_world:
  assumes iso: "ri_world_iso G H J L f g" and ok: "ri_sem_demand_ok G H T d"
    and c: "ri_chart_ok G H c" and j: "ri_chart_ok J L j"
    and p: "ri_iso_realizes G H f g c j p"
    and graph: "ri_sem_discharge_raw G H T d v c P R"
  shows "ri_sem_discharge_raw J L T (ri_iso_demand f g d) v j (p \<bullet> P) (p \<bullet> R)"
proof -
  let ?C = "ri_chart_env G H c"
  let ?D = "ri_sem_demand_target G H T d"
  let ?s = "ri_demand_subst (dom d) v"
  have only_names: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact p)
  have env: "p \<bullet> ?C = ri_chart_env J L j" by (rule ri_iso_realizes_env, fact iso, fact p, fact c, fact j)
  have vals: "p \<bullet> T = T" by (rule ri_name_only_values, fact only_names)
  have ext_vals: "p \<bullet> ?D = ?D" by (rule ri_name_only_values, fact only_names)
  have tgt: "ri_sem_demand_target J L T (ri_iso_demand f g d) = ?D" by (rule ri_iso_demand_target, fact iso, fact ok)
  have sm: "ri_bimap p p ?s = ?s" by (rule ri_demand_world_bimap_subst, fact only_names)
  have raw: "ri_proc_subst (p \<bullet> ?C) (p \<bullet> ?D) (p \<bullet> ?C) (p \<bullet> T)
      (ri_bimap p p id) (ri_bimap p p ?s) (p \<bullet> P) (p \<bullet> R)"
    by (rule ri_proc_subst_bimap, fact graph[unfolded ri_sem_discharge_raw_def])
  show ?thesis unfolding ri_sem_discharge_raw_def tgt ri_iso_demand_dom
    by (fact raw[unfolded env ext_vals vals ri_demand_world_bimap_id sm])
qed

text \<open>Both output edges are constructed. The realizing permutation
of the input world action is reused for the actual discharge result.\<close>
lemma ri_sem_discharge_world_forward:
  assumes graph: "ri_sem_discharge G H T d v X Y"
    and act: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
  shows "\<exists>V. ri_sem_discharge J L T (ri_iso_demand f g d) v U V \<and>
      ri_world_action G H T J L f g Y V"
proof -
  from graph obtain a P R where world: "ri_world_wf G H T" and pay: "ri_sem_supply_ok G H T d v"
    and rep: "ri_dres_rep G H T d a P"
    and witness_graph: "ri_sem_discharge_raw G H T d v a P R"
    unfolding ri_sem_discharge_def by (elim conjE exE)
  have ok: "ri_sem_demand_ok G H T d" by (rule ri_dres_rep_parts(1), fact rep)
  from act obtain c Q j p where iso: "ri_world_iso G H J L f g"
    and cp: "ri_config_rep G H (ri_sem_demand_target G H T d) c Q"
    and j: "ri_chart_ok J L j" and p: "ri_iso_realizes G H f g c j p"
    and x: "X = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    and u: "U = ri_config_class J L (ri_sem_demand_target G H T d) j (p \<bullet> Q)"
    unfolding ri_world_action_def by (elim conjE exE)
  have cq: "ri_dres_rep G H T d c Q" unfolding ri_dres_rep_def by (rule conjI, fact ok, fact cp)
  have ex: "\<exists>S. ri_sem_discharge_raw G H T d v c Q S \<and> Y = ri_config_class G H T c S"
    by (rule ri_sem_discharge_rep, fact graph, fact cq, fact x)
  from ex obtain S where raw: "ri_sem_discharge_raw G H T d v c Q S" and y: "Y = ri_config_class G H T c S" by (elim exE conjE)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have out_rep: "ri_config_rep G H T c S" by (rule ri_sem_discharge_raw_endpoint, fact world, fact cq, fact raw)
  let ?e = "ri_iso_demand f g d"
  have tgt: "ri_sem_demand_target J L T ?e = ri_sem_demand_target G H T d" by (rule ri_iso_demand_target, fact iso, fact ok)
  have moved_ok: "ri_sem_demand_ok J L T ?e" by (rule ri_iso_demand_ok, fact iso, fact ok)
  have moved_pay: "ri_sem_supply_ok J L T ?e v" by (rule ri_iso_supply_ok, fact iso, fact ok, fact pay)
  have moved_world: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact world)
  have moved_rep: "ri_config_rep J L (ri_sem_demand_target J L T ?e) j (p \<bullet> Q)"
    unfolding tgt by (rule ri_iso_config_rep, fact iso, fact cp, fact j, fact p)
  have dr: "ri_dres_rep J L T ?e j (p \<bullet> Q)" unfolding ri_dres_rep_def by (rule conjI, fact moved_ok, fact moved_rep)
  have moved_raw: "ri_sem_discharge_raw J L T ?e v j (p \<bullet> Q) (p \<bullet> S)"
    by (rule ri_sem_discharge_raw_world, fact iso, fact ok, fact c, fact j, fact p, fact raw)
  let ?V = "ri_config_class J L T j (p \<bullet> S)"
  have dis: "ri_sem_discharge J L T ?e v U ?V" unfolding u tgt[symmetric]
    by (rule ri_sem_dischargeI, fact moved_world, fact moved_pay, fact dr, fact moved_raw)
  have wa: "ri_world_action G H T J L f g Y ?V" unfolding y
    by (rule ri_world_action_intro, fact iso, fact out_rep, fact j, fact p)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact dis, fact wa)
qed

lemma ri_sem_discharge_world_naturality:
  assumes graph: "ri_sem_discharge G H T d v X Y"
    and act: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    and out: "ri_world_action G H T J L f g Y V"
  shows "ri_sem_discharge J L T (ri_iso_demand f g d) v U V"
proof -
  from ri_sem_discharge_world_forward[OF graph act] obtain Z where dis: "ri_sem_discharge J L T (ri_iso_demand f g d) v U Z"
    and wa: "ri_world_action G H T J L f g Y Z" by (elim exE conjE)
  have eq: "Z = V" by (rule ri_world_action_unique, fact wa, fact out)
  show ?thesis by (fact dis[unfolded eq])
qed

lemma ri_sem_discharge_world_iff:
  assumes ok: "ri_sem_demand_ok G H T d"
    and act: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
    and out: "ri_world_action G H T J L f g Y V"
  shows "ri_sem_discharge G H T d v X Y \<longleftrightarrow> ri_sem_discharge J L T (ri_iso_demand f g d) v U V"
proof (rule iffI)
  assume graph: "ri_sem_discharge G H T d v X Y"
  show "ri_sem_discharge J L T (ri_iso_demand f g d) v U V"
    by (rule ri_sem_discharge_world_naturality, fact graph, fact act, fact out)
next
  assume graph: "ri_sem_discharge J L T (ri_iso_demand f g d) v U V"
  have iso: "ri_world_iso G H J L f g" using act unfolding ri_world_action_def by (rule conjunct1)
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  let ?e = "ri_iso_demand f g d"
  have tgt: "ri_sem_demand_target J L T ?e = ri_sem_demand_target G H T d" by (rule ri_iso_demand_target, fact iso, fact ok)
  have rev_act: "ri_world_action J L (ri_sem_demand_target J L T ?e) G H ?f ?g U X"
    unfolding tgt by (rule ri_world_action_inverse, fact act)
  have rev_out: "ri_world_action J L T G H ?f ?g V Y" by (rule ri_world_action_inverse, fact out)
  have moved: "ri_sem_discharge G H T (ri_iso_demand ?f ?g ?e) v X Y"
    by (rule ri_sem_discharge_world_naturality, fact graph, fact rev_act, fact rev_out)
  have eq: "ri_iso_demand ?f ?g ?e = d" by (rule ri_iso_demand_inverse, fact iso, fact ok)
  show "ri_sem_discharge G H T d v X Y" by (fact moved[unfolded eq])
qed


section \<open>Demand World Providers\<close>

(* Source theory: RI_Demand_World_Providers (v1.1.0). Original body follows. *)

text \<open>The supplied indices and their enumeration are unchanged by a
world isomorphism. The provider process is moved by the very same name
permutation realizing the world isomorphism. No multiplicities are lost.\<close>
lemma ri_sem_provider_raw_world:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes p: "ri_iso_realizes G H f g c j p" and ok: "ri_sem_demand_ok G H T d"
    and sub: "set zs \<subseteq> dom d"
  shows "(ri_demand_providers (ri_realize_demand j (ri_iso_demand f g d)) v zs :: 'd ri_proc) =
      p \<bullet> ri_demand_providers (ri_realize_demand c d) v zs"
proof -
  have names_only: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact p)
  have idx: "(\<lambda>z::ri_vvar. p \<bullet> z) = id" by (rule ri_demand_world_index_map, fact names_only)
  have enum: "map (\<lambda>z::ri_vvar. p \<bullet> z) zs = zs" unfolding idx by (simp add: id_def)
  have supply_eq: "ri_bimap p p v = v" by (rule ri_demand_world_bimap_supply, fact names_only)
  have real: "ri_demand_move p (ri_realize_demand c d) = ri_realize_demand j (ri_iso_demand f g d)"
    by (rule ri_iso_realize_demand, fact p, fact ok)
  have dom_sub: "set zs \<subseteq> dom (ri_realize_demand c d)" unfolding ri_realize_demand_dom by (fact sub)
  have raw: "(ri_demand_providers (ri_demand_move p (ri_realize_demand c d)) (ri_bimap p p v)
      (map (\<lambda>z::ri_vvar. p \<bullet> z) zs) :: 'd ri_proc) =
      p \<bullet> ri_demand_providers (ri_realize_demand c d) v zs"
    by (rule ri_demand_providers_move, fact dom_sub)
  show ?thesis by (fact raw[unfolded real supply_eq enum])
qed

lemma ri_sem_provider_world_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prov: "ri_sem_provider G H T d v X" and act: "ri_world_action G H T J L f g X U"
  shows "ri_sem_provider J L T (ri_iso_demand f g d) v U"
proof -
  from prov obtain a zs where world: "ri_world_wf G H T" and ok: "ri_sem_demand_ok G H T d"
    and pay: "ri_sem_supply_ok G H T d v" and a: "ri_chart_ok G H a"
    and distinct_zs: "distinct zs" and sets: "set zs = dom d"
    unfolding ri_sem_provider_def by (elim conjE exE)
  from act obtain c P j p where iso: "ri_world_iso G H J L f g"
    and cp: "ri_config_rep G H T c P" and j: "ri_chart_ok J L j"
    and p: "ri_iso_realizes G H f g c j p"
    unfolding ri_world_action_def by (elim conjE exE)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  let ?P = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  let ?e = "ri_iso_demand f g d"
  let ?Q = "ri_demand_providers (ri_realize_demand j ?e) v zs :: 'd ri_proc"
  have x: "X = ri_config_class G H T c ?P"
    by (rule ri_sem_provider_rep_eq, fact prov, fact c, fact distinct_zs, fact sets)
  have crep: "ri_config_rep G H T c ?P"
    by (rule ri_sem_provider_rep, fact world, fact c, fact ok, fact pay, fact sets)
  have a_act: "ri_world_action G H T J L f g X (ri_config_class J L T j (p \<bullet> ?P))"
    unfolding x by (rule ri_world_action_intro, fact iso, fact crep, fact j, fact p)
  have out_eq: "U = ri_config_class J L T j (p \<bullet> ?P)"
    by (rule ri_world_action_unique, fact act, fact a_act)
  have sub: "set zs \<subseteq> dom d" unfolding sets by (rule subset_refl)
  have raw: "?Q = p \<bullet> ?P" by (rule ri_sem_provider_raw_world, fact p, fact ok, fact sub)
  have out: "U = ri_config_class J L T j ?Q" by (fact out_eq[unfolded raw[symmetric]])
  have moved_world: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact world)
  have moved_ok: "ri_sem_demand_ok J L T ?e" by (rule ri_iso_demand_ok, fact iso, fact ok)
  have moved_pay: "ri_sem_supply_ok J L T ?e v" by (rule ri_iso_supply_ok, fact iso, fact ok, fact pay)
  have moved_sets: "set zs = dom ?e" unfolding ri_iso_demand_dom by (fact sets)
  show ?thesis unfolding ri_sem_provider_def
    by (rule conjI, fact moved_world, rule conjI, fact moved_ok, rule conjI, fact moved_pay,
        rule exI[where x=j], rule exI[where x=zs], rule conjI, fact j, rule conjI, fact distinct_zs,
        rule conjI, fact moved_sets, fact out)
qed

lemma ri_sem_provider_world_iff:
  assumes ok: "ri_sem_demand_ok G H T d" and act: "ri_world_action G H T J L f g X U"
  shows "ri_sem_provider G H T d v X \<longleftrightarrow> ri_sem_provider J L T (ri_iso_demand f g d) v U"
proof (rule iffI)
  assume prov: "ri_sem_provider G H T d v X"
  show "ri_sem_provider J L T (ri_iso_demand f g d) v U"
    by (rule ri_sem_provider_world_forward, fact prov, fact act)
next
  assume prov: "ri_sem_provider J L T (ri_iso_demand f g d) v U"
  have iso: "ri_world_iso G H J L f g" using act unfolding ri_world_action_def by (rule conjunct1)
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  let ?e = "ri_iso_demand f g d"
  have rev_act: "ri_world_action J L T G H ?f ?g U X" by (rule ri_world_action_inverse, fact act)
  have moved: "ri_sem_provider G H T (ri_iso_demand ?f ?g ?e) v X"
    by (rule ri_sem_provider_world_forward, fact prov, fact rev_act)
  have eq: "ri_iso_demand ?f ?g ?e = d" by (rule ri_iso_demand_inverse, fact iso, fact ok)
  show "ri_sem_provider G H T d v X" by (fact moved[unfolded eq])
qed

text \<open>A simultaneous square with both supplied operations. A single
assignment v is retained, and both output world actions are constructed,
not postulated. This statement concerns a fixed demand representative;
alpha conversion of its binder assignment is the separate RI6b3 result.\<close>
lemma ri_supplied_demand_world_square:
  assumes discharge: "ri_sem_discharge G H T d v X Y"
    and provider: "ri_sem_provider G H T d v A"
    and act: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g X U"
  shows "\<exists>V B. ri_sem_discharge J L T (ri_iso_demand f g d) v U V \<and>
      ri_sem_provider J L T (ri_iso_demand f g d) v B \<and>
      ri_world_action G H T J L f g Y V \<and>
      ri_world_action G H T J L f g A B"
proof -
  have iso: "ri_world_iso G H J L f g" using act unfolding ri_world_action_def by (rule conjunct1)
  have ex: "\<exists>V. ri_sem_discharge J L T (ri_iso_demand f g d) v U V \<and> ri_world_action G H T J L f g Y V"
    by (rule ri_sem_discharge_world_forward, fact discharge, fact act)
  from ex obtain V where graph: "ri_sem_discharge J L T (ri_iso_demand f g d) v U V"
    and out: "ri_world_action G H T J L f g Y V" by (elim exE conjE)
  have car: "A \<in> ri_config_carrier G H T" by (rule ri_sem_provider_target, fact provider)
  have bex: "\<exists>B. ri_world_action G H T J L f g A B" by (rule ri_world_action_total, fact iso, fact car)
  from bex obtain B where ba: "ri_world_action G H T J L f g A B" by (elim exE)
  have prov: "ri_sem_provider J L T (ri_iso_demand f g d) v B" by (rule ri_sem_provider_world_forward, fact provider, fact ba)
  show ?thesis by (rule exI[where x=V], rule exI[where x=B], rule conjI, fact graph,
      rule conjI, fact prov, rule conjI, fact out, fact ba)
qed


section \<open>Supplied Demand World Completion\<close>

(* Source theory: RI_Supplied_Demand_World_Completion (v1.1.0). Original body follows. *)

text \<open>Transport the concrete completion witness, including its original
reduction. Both worlds use the same demand indices, assignment, and
actual Q,R up to the prescribed realizing permutation.\<close>
lemma ri_supplied_demand_completion_world:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes st: "ri_sem_demand_class_step k G H T X d Y"
    and discharge: "ri_sem_discharge G H T d v Y Z"
    and cp: "ri_config_rep G H T c P" and x: "X = ri_config_class G H T c P"
    and zs: "distinct zs" "set zs = dom d"
    and iso: "ri_world_iso G H J L f g" and j: "ri_chart_ok J L j"
    and p: "ri_iso_realizes G H f g c j p"
  shows "\<exists>Q R.
    ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
    Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q \<and>
    ri_sem_discharge_raw G H T d v c Q R \<and>
    ri_red k (ri_chart_env G H c) T (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P) R \<and>
    Z = ri_config_class G H T c R \<and>
    ri_lts k (ri_chart_env J L j) T (p \<bullet> P) (RIADemand (ri_realize_demand j (ri_iso_demand f g d))) (p \<bullet> Q) \<and>
    ri_sem_discharge_raw J L T (ri_iso_demand f g d) v j (p \<bullet> Q) (p \<bullet> R) \<and>
    ri_red k (ri_chart_env J L j) T (RIPPar (ri_demand_providers (ri_realize_demand j (ri_iso_demand f g d)) v zs) (p \<bullet> P)) (p \<bullet> R) \<and>
    ri_world_action G H (ri_sem_demand_target G H T d) J L f g Y
      (ri_config_class J L (ri_sem_demand_target J L T (ri_iso_demand f g d)) j (p \<bullet> Q)) \<and>
    ri_world_action G H T J L f g Z (ri_config_class J L T j (p \<bullet> R))"
proof -
  have ok: "ri_sem_demand_ok G H T d" by (fact st[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have c: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have ex: "\<exists>Q R. ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q \<and>
    Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q \<and>
    ri_sem_discharge_raw G H T d v c Q R \<and>
    ri_red k (ri_chart_env G H c) T (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P) R \<and>
    Z = ri_config_class G H T c R"
    by (rule ri_sem_demand_discharge_completion, fact st, fact discharge, fact cp, fact x, fact zs(1), fact zs(2))
  from ex obtain Q R where step: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) Q"
    and y: "Y = ri_config_class G H (ri_sem_demand_target G H T d) c Q"
    and raw: "ri_sem_discharge_raw G H T d v c Q R"
    and red: "ri_red k (ri_chart_env G H c) T (RIPPar (ri_demand_providers (ri_realize_demand c d) v zs) P) R"
    and z: "Z = ri_config_class G H T c R" by (elim exE conjE)
  let ?e = "ri_iso_demand f g d"
  let ?A = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  let ?B = "ri_demand_providers (ri_realize_demand j ?e) v zs :: 'd ri_proc"
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L j" by (rule ri_iso_realizes_env, fact iso, fact p, fact c, fact j)
  have vals: "p \<bullet> T = T" by (rule ri_name_only_values, rule ri_iso_realizes_only, fact p)
  have lbl: "ri_demand_move p (ri_realize_demand c d) = ri_realize_demand j ?e"
    by (rule ri_iso_realize_demand, fact p, fact ok)
  have step0: "ri_lts k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P)
      (ri_action_move p (RIADemand (ri_realize_demand c d))) (p \<bullet> Q)"
    by (rule ri_lts_move_forward, fact step)
  have step1: "ri_lts k (ri_chart_env J L j) T (p \<bullet> P) (RIADemand (ri_realize_demand j ?e)) (p \<bullet> Q)"
    by (fact step0[unfolded env vals ri_action_move.simps lbl])
  have graph1: "ri_sem_discharge_raw J L T ?e v j (p \<bullet> Q) (p \<bullet> R)"
    by (rule ri_sem_discharge_raw_world, fact iso, fact ok, fact c, fact j, fact p, fact raw)
  have sub: "set zs \<subseteq> dom d" unfolding zs(2) by (rule subset_refl)
  have prov: "?B = p \<bullet> ?A" by (rule ri_sem_provider_raw_world, fact p, fact ok, fact sub)
  have red0: "ri_red k (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> RIPPar ?A P) (p \<bullet> R)"
    by (rule ri_red_perm_forward, fact red)
  have red1: "ri_red k (ri_chart_env J L j) T (RIPPar ?B (p \<bullet> P)) (p \<bullet> R)"
    by (fact red0[unfolded env vals ri_proc.perm_simps prov[symmetric]])
  have cq: "ri_config_rep G H (ri_sem_demand_target G H T d) c Q" by (rule ri_sem_demand_endpoint, fact cp, fact ok, fact step)
  have dr: "ri_dres_rep G H T d c Q" unfolding ri_dres_rep_def by (rule conjI, fact ok, fact cq)
  have cr: "ri_config_rep G H T c R" by (rule ri_sem_discharge_raw_endpoint, fact world, fact dr, fact raw)
  have tgt: "ri_sem_demand_target J L T ?e = ri_sem_demand_target G H T d" by (rule ri_iso_demand_target, fact iso, fact ok)
  have aq: "ri_world_action G H (ri_sem_demand_target G H T d) J L f g Y
      (ri_config_class J L (ri_sem_demand_target J L T ?e) j (p \<bullet> Q))"
    unfolding tgt y by (rule ri_world_action_intro, fact iso, fact cq, fact j, fact p)
  have ar: "ri_world_action G H T J L f g Z (ri_config_class J L T j (p \<bullet> R))"
    unfolding z by (rule ri_world_action_intro, fact iso, fact cr, fact j, fact p)
  show ?thesis by (rule exI[where x=Q], rule exI[where x=R], rule conjI, fact step,
      rule conjI, fact y, rule conjI, fact raw, rule conjI, fact red, rule conjI, fact z,
      rule conjI, fact step1, rule conjI, fact graph1, rule conjI, fact red1, rule conjI, fact aq, fact ar)
qed

end
