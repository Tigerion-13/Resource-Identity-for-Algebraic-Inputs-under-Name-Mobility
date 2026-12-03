theory RI_Demand_World_Alpha
  imports RI_Binding_World_Lifting RI_Supplied_Demand_Alpha
begin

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

end
