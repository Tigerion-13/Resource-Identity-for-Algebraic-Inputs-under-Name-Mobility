theory RI_Binding_World_Lifting
  imports RI_Name_Residual_World RI_Handle_Residual_World
begin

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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
