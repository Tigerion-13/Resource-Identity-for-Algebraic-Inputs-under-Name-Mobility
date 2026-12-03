theory RI_World_Configuration_Action
  imports RI_World_Realization
begin

lemma ri_iso_config_rep:
  assumes i: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p"
  shows "ri_config_rep J L T d (p \<bullet> P)"
proof -
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d"
    by (rule ri_iso_realizes_env, fact i, fact p, rule ri_config_rep_chart, fact cp, fact d)
  have vals: "p \<bullet> T = T" by (rule ri_name_only_values, rule ri_iso_realizes_only, fact p)
  have wf: "ri_proc_wf (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (p \<bullet> P)"
    by (rule ri_proc_wf_perm_forward, rule ri_config_rep_proc, fact cp)
  show ?thesis unfolding ri_config_rep_def
    by (rule conjI, rule ri_world_iso_world, fact i, rule ri_config_rep_world, fact cp,
        rule conjI, fact d, fact wf[unfolded env vals])
qed

lemma ri_chart_refresh_from_refs:
  assumes names_only: "ri_name_only_perm p"
    and at: "\<And>u. u \<in> ri_refs G H \<Longrightarrow> p \<bullet> ri_realize_ref c u = ri_realize_ref d u"
  shows "ri_chart_refresh G H T c d p"
proof -
  have names: "\<forall>a\<in>dom G. p \<bullet> a = a"
  proof (rule ballI)
    fix a assume a: "a \<in> dom G"
    have m: "RIPublic a \<in> ri_refs G H" unfolding ri_refs_def by (rule UnI1, rule imageI, fact a)
    have eq: "p \<bullet> ri_realize_ref c (RIPublic a) = ri_realize_ref d (RIPublic a)" by (rule at, fact m)
    show "p \<bullet> a = a" by (fact eq[unfolded ri_realize_ref.simps])
  qed
  have vars: "\<forall>x\<in>dom T. p \<bullet> x = x"
  proof (rule ballI)
    fix x assume "x \<in> dom T"
    show "p \<bullet> x = x" by (rule spec[where x=x], fact names_only[unfolded ri_name_only_perm_def, THEN conjunct1])
  qed
  have handles: "\<forall>h\<in>dom H. p \<bullet> c h = d h"
  proof (rule ballI)
    fix h assume h: "h \<in> dom H"
    have m: "RIHandle h \<in> ri_refs G H" unfolding ri_refs_def by (rule UnI2, rule imageI, fact h)
    have eq: "p \<bullet> ri_realize_ref c (RIHandle h) = ri_realize_ref d (RIHandle h)" by (rule at, fact m)
    show "p \<bullet> c h = d h" by (fact eq[unfolded ri_realize_ref.simps])
  qed
  show ?thesis unfolding ri_chart_refresh_def ri_base_fixes_def
    by (rule conjI, rule conjI, fact names, fact vars, rule conjI, fact handles, fact names_only)
qed

text \<open>Independence of the source representative, target chart, and
both realizing permutations in one square. Conjugate the original
refresh by the two chosen realizing permutations.\<close>
lemma ri_iso_config_orbit:
  assumes i: "ri_world_iso G H J L f g" and orb: "ri_config_orbit G H T c P e Q"
    and d: "ri_chart_ok J L d" and b: "ri_chart_ok J L b"
    and p: "ri_iso_realizes G H f g c d p" and q: "ri_iso_realizes G H f g e b q"
  shows "ri_config_orbit J L T d (p \<bullet> P) b (q \<bullet> Q)"
proof -
  from orb obtain s where cp: "ri_config_rep G H T c P" and eq: "ri_config_rep G H T e Q"
    and s: "ri_chart_refresh G H T c e s" and sc: "ri_sc (ri_chart_env G H e) T (s \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have op: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact p)
  have oq: "ri_name_only_perm q" by (rule ri_iso_realizes_only, fact q)
  have os: "ri_name_only_perm s" by (fact s[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  let ?t = "q + (s + (-p))"
  have names_only: "ri_name_only_perm ?t"
    by (rule ri_name_only_plus, rule ri_name_only_plus, rule ri_name_only_inverse, fact op, fact os, fact oq)
  have refresh: "ri_chart_refresh J L T d b ?t"
  proof (rule ri_chart_refresh_from_refs, fact names_only)
    fix v assume v: "v \<in> ri_refs J L"
    have m: "v \<in> ri_iso_ref f g ` ri_refs G H" by (fact v[unfolded ri_iso_ref_image[OF i, symmetric]])
    from m obtain u where u: "u \<in> ri_refs G H" and v: "v = ri_iso_ref f g u" by (elim imageE)
    have a: "p \<bullet> ri_realize_ref c u = ri_realize_ref d v" unfolding v by (rule ri_iso_realizes_at, fact p, fact u)
    have inv: "(-p) \<bullet> ri_realize_ref d v = ri_realize_ref c u" unfolding a[symmetric] by (rule permute_minus_cancel)
    have mid: "s \<bullet> ri_realize_ref c u = ri_realize_ref e u" by (rule ri_chart_refresh_ref, fact s, fact u)
    have endp: "q \<bullet> ri_realize_ref e u = ri_realize_ref b v" unfolding v by (rule ri_iso_realizes_at, fact q, fact u)
    show "?t \<bullet> ri_realize_ref d v = ri_realize_ref b v" by (simp only: permute_plus inv mid endp)
  qed
  have env: "q \<bullet> ri_chart_env G H e = ri_chart_env J L b"
    by (rule ri_iso_realizes_env, fact i, fact q, rule ri_config_rep_chart, fact eq, fact b)
  have vals: "q \<bullet> T = T" by (rule ri_name_only_values, fact oq)
  have moved: "ri_sc (q \<bullet> ri_chart_env G H e) (q \<bullet> T) (q \<bullet> (s \<bullet> P)) (q \<bullet> Q)"
    by (rule ri_sc_perm_forward, fact sc)
  have final_sc: "ri_sc (ri_chart_env J L b) T (?t \<bullet> (p \<bullet> P)) (q \<bullet> Q)"
    unfolding permute_plus permute_minus_cancel by (fact moved[unfolded env vals])
  show ?thesis unfolding ri_config_orbit_def
    by (rule conjI, rule ri_iso_config_rep, fact i, fact cp, fact d, fact p,
        rule conjI, rule ri_iso_config_rep, fact i, fact eq, fact b, fact q,
        rule exI[where x="?t"], rule conjI, fact refresh, fact final_sc)
qed

definition ri_world_action :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow>
    'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_world_action G H T J L f g X Y \<longleftrightarrow> ri_world_iso G H J L f g \<and>
    (\<exists>c P d p. ri_config_rep G H T c P \<and> ri_chart_ok J L d \<and> ri_iso_realizes G H f g c d p \<and>
      X = ri_config_class G H T c P \<and> Y = ri_config_class J L T d (p \<bullet> P))"

lemma ri_world_action_intro:
  assumes i: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p"
  shows "ri_world_action G H T J L f g (ri_config_class G H T c P) (ri_config_class J L T d (p \<bullet> P))"
  unfolding ri_world_action_def
  by (rule conjI, fact i, rule exI[where x=c], rule exI[where x=P], rule exI[where x=d], rule exI[where x=p],
      rule conjI, fact cp, rule conjI, fact d, rule conjI, fact p, rule conjI, rule refl, rule refl)

lemma ri_world_action_total:
  assumes i: "ri_world_iso G H J L f g" and x: "X \<in> ri_config_carrier G H T"
  shows "\<exists>Y. ri_world_action G H T J L f g X Y"
proof -
  have ex: "\<exists>c P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P"
    using x unfolding ri_config_carrier_def by simp
  from ex obtain c P where cp: "ri_config_rep G H T c P" and X: "X = ri_config_class G H T c P" by (elim exE conjE)
  have w: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have j: "ri_world_wf J L T" by (rule ri_world_iso_world, fact i, fact w)
  have charts: "\<exists>d. ri_chart_ok J L d" by (rule ri_chart_exists, rule ri_world_finite_parts(1), fact j, rule ri_world_finite_parts(2), fact j)
  from charts obtain d where d: "ri_chart_ok J L d" by (elim exE)
  have perms: "\<exists>p. ri_iso_realizes G H f g c d p"
    by (rule ri_iso_realizes_exists, fact i, fact w, rule ri_config_rep_chart, fact cp, fact d)
  from perms obtain p where p: "ri_iso_realizes G H f g c d p" by (elim exE)
  show ?thesis unfolding X
    by (rule exI[where x="ri_config_class J L T d (p \<bullet> P)"], rule ri_world_action_intro, fact i, fact cp, fact d, fact p)
qed

lemma ri_world_action_unique:
  assumes y: "ri_world_action G H T J L f g X Y" and z: "ri_world_action G H T J L f g X Z"
  shows "Y = Z"
proof -
  from y obtain c P d p where i: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p"
    and X: "X = ri_config_class G H T c P" and Y: "Y = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  from z obtain e Q b q where eq: "ri_config_rep G H T e Q"
    and b: "ri_chart_ok J L b" and q: "ri_iso_realizes G H f g e b q"
    and X': "X = ri_config_class G H T e Q" and Z: "Z = ri_config_class J L T b (q \<bullet> Q)"
    unfolding ri_world_action_def by (elim conjE exE)
  have same: "ri_config_class G H T c P = ri_config_class G H T e Q" by (rule trans, fact X[symmetric], fact X')
  have orb: "ri_config_orbit G H T c P e Q" by (rule ri_config_class_eq[THEN iffD1], fact cp, fact eq, fact same)
  have moved: "ri_config_orbit J L T d (p \<bullet> P) b (q \<bullet> Q)"
    by (rule ri_iso_config_orbit, fact i, fact orb, fact d, fact b, fact p, fact q)
  have out: "ri_config_class J L T d (p \<bullet> P) = ri_config_class J L T b (q \<bullet> Q)"
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), fact moved, rule ri_config_orbit_rep(2), fact moved, fact moved)
  show ?thesis by (rule trans, fact Y, rule trans, fact out, fact Z[symmetric])
qed

lemma ri_world_action_target:
  assumes y: "ri_world_action G H T J L f g X Y"
  shows "Y \<in> ri_config_carrier J L T"
proof -
  from y obtain c P d p where i: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p" and Y: "Y = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  show ?thesis unfolding Y by (rule ri_config_class_member, rule ri_iso_config_rep, fact i, fact cp, fact d, fact p)
qed

lemma ri_world_action_exists_unique:
  assumes i: "ri_world_iso G H J L f g" and x: "X \<in> ri_config_carrier G H T"
  shows "\<exists>!Y. ri_world_action G H T J L f g X Y"
proof -
  have ex: "\<exists>Y. ri_world_action G H T J L f g X Y" by (rule ri_world_action_total, fact i, fact x)
  from ex obtain Y where y: "ri_world_action G H T J L f g X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y], fact y)
    fix Z assume z: "ri_world_action G H T J L f g X Z"
    show "Z = Y" by (rule ri_world_action_unique, fact z, fact y)
  qed
qed


lemma ri_world_action_id:
  assumes x: "X \<in> ri_config_carrier G H T"
  shows "ri_world_action G H T G H id id X X"
proof -
  have ex: "\<exists>c P. ri_config_rep G H T c P \<and> X = ri_config_class G H T c P"
    using x unfolding ri_config_carrier_def by simp
  from ex obtain c P where cp: "ri_config_rep G H T c P" and X: "X = ri_config_class G H T c P" by (elim exE conjE)
  have r: "ri_iso_realizes G H id id c c 0"
  proof (unfold ri_iso_realizes_def, rule conjI)
    show "ri_name_only_perm 0" by (rule ri_name_only_zero)
    show "\<forall>u\<in>ri_refs G H. 0 \<bullet> ri_realize_ref c u = ri_realize_ref c (ri_iso_ref id id u)"
      by (rule ballI, simp only: permute_zero ri_iso_ref_id)
  qed
  have a: "ri_world_action G H T G H id id (ri_config_class G H T c P) (ri_config_class G H T c (0 \<bullet> P))"
    by (rule ri_world_action_intro, rule ri_world_iso_id, fact cp, rule ri_config_rep_chart, fact cp, fact r)
  show ?thesis unfolding X by (fact a[unfolded permute_zero])
qed

lemma ri_world_action_comp:
  assumes y: "ri_world_action G H T J L f g X Y"
    and z: "ri_world_action J L T B C f' g' Y Z"
  shows "ri_world_action G H T B C (f' \<circ> f) (g' \<circ> g) X Z"
proof -
  from y obtain c P d p where i: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p"
    and X: "X = ri_config_class G H T c P" and Y: "Y = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  from z obtain e Q b q where j: "ri_world_iso J L B C f' g'" and eq: "ri_config_rep J L T e Q"
    and b: "ri_chart_ok B C b" and q: "ri_iso_realizes J L f' g' e b q"
    and Z: "Z = ri_config_class B C T b (q \<bullet> Q)"
    unfolding ri_world_action_def by (elim conjE exE)
  have dp: "ri_config_rep J L T d (p \<bullet> P)" by (rule ri_iso_config_rep, fact i, fact cp, fact d, fact p)
  have w: "ri_world_wf J L T" by (rule ri_config_rep_world, fact dp)
  have perms: "\<exists>r. ri_iso_realizes J L f' g' d b r"
    by (rule ri_iso_realizes_exists, fact j, fact w, fact d, fact b)
  from perms obtain r where r: "ri_iso_realizes J L f' g' d b r" by (elim exE)
  have z': "ri_world_action J L T B C f' g' Y (ri_config_class B C T b (r \<bullet> (p \<bullet> P)))"
    unfolding Y by (rule ri_world_action_intro, fact j, fact dp, fact b, fact r)
  have zz: "ri_config_class B C T b (r \<bullet> (p \<bullet> P)) = Z"
    by (rule ri_world_action_unique, fact z', fact z)
  have ij: "ri_world_iso G H B C (f' \<circ> f) (g' \<circ> g)" by (rule ri_world_iso_comp, fact i, fact j)
  have pr: "ri_iso_realizes G H (f' \<circ> f) (g' \<circ> g) c b (r+p)"
    by (rule ri_iso_realizes_comp, fact i, fact p, fact r)
  have result: "ri_world_action G H T B C (f' \<circ> f) (g' \<circ> g) X (ri_config_class B C T b ((r+p) \<bullet> P))"
    unfolding X by (rule ri_world_action_intro, fact ij, fact cp, fact b, fact pr)
  show ?thesis by (fact result[unfolded permute_plus zz])
qed


lemma ri_world_action_inverse:
  assumes y: "ri_world_action G H T J L f g X Y"
  shows "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Y X"
proof -
  from y obtain c P d p where i: "ri_world_iso G H J L f g" and cp: "ri_config_rep G H T c P"
    and d: "ri_chart_ok J L d" and p: "ri_iso_realizes G H f g c d p"
    and X: "X = ri_config_class G H T c P" and Y: "Y = ri_config_class J L T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have dp: "ri_config_rep J L T d (p \<bullet> P)" by (rule ri_iso_config_rep, fact i, fact cp, fact d, fact p)
  have inverse_iso: "ri_world_iso J L G H (inv_into (dom G) f) (inv_into (dom H) g)" by (rule ri_world_iso_inverse, fact i)
  have r: "ri_iso_realizes J L (inv_into (dom G) f) (inv_into (dom H) g) d c (-p)"
    by (rule ri_iso_realizes_inverse, fact i, fact p)
  have a: "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g)
    (ri_config_class J L T d (p \<bullet> P)) (ri_config_class G H T c ((-p) \<bullet> (p \<bullet> P)))"
    by (rule ri_world_action_intro, fact inverse_iso, fact dp, rule ri_config_rep_chart, fact cp, fact r)
  show ?thesis unfolding X Y by (fact a[unfolded permute_minus_cancel])
qed

lemma ri_world_action_injective:
  assumes a: "ri_world_action G H T J L f g X Z" and b: "ri_world_action G H T J L f g Y Z"
  shows "X = Y"
proof -
  have x: "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Z X"
    by (rule ri_world_action_inverse, fact a)
  have y: "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Z Y"
    by (rule ri_world_action_inverse, fact b)
  show ?thesis by (rule ri_world_action_unique, fact x, fact y)
qed

lemma ri_world_action_surjective:
  assumes i: "ri_world_iso G H J L f g" and y: "Y \<in> ri_config_carrier J L T"
  shows "\<exists>X. ri_world_action G H T J L f g X Y"
proof -
  have inverse_iso: "ri_world_iso J L G H (inv_into (dom G) f) (inv_into (dom H) g)" by (rule ri_world_iso_inverse, fact i)
  have ex: "\<exists>X. ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Y X"
    by (rule ri_world_action_total, fact inverse_iso, fact y)
  from ex obtain X where x: "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Y X" by (elim exE)
  have mem: "X \<in> ri_config_carrier G H T" by (rule ri_world_action_target, fact x)
  have exz: "\<exists>Z. ri_world_action G H T J L f g X Z" by (rule ri_world_action_total, fact i, fact mem)
  from exz obtain Z where z: "ri_world_action G H T J L f g X Z" by (elim exE)
  have zback: "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Z X"
    by (rule ri_world_action_inverse, fact z)
  have eq: "Z = Y" by (rule ri_world_action_injective, fact zback, fact x)
  show ?thesis by (rule exI[where x=X], fact z[unfolded eq])
qed

end
