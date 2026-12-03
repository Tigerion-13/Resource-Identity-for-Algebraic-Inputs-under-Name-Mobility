theory RI_Promotion_Charts
  imports RI_Handle_Seal_Class
begin

text \<open>FV157 promotion is a reclassification, not a sort-preserving
world isomorphism. Normalize the unused chart coordinate h to n on the
public side. Both worlds then have literally the same concrete context.\<close>
fun ri_prom_ref :: "ri_name \<Rightarrow> ri_handle \<Rightarrow> ri_reference \<Rightarrow> ri_reference" where
  "ri_prom_ref n h (RIPublic a) = (if a = n then RIHandle h else RIPublic a)"
| "ri_prom_ref n h (RIHandle j) = (if j = h then RIPublic n else RIHandle j)"

lemma ri_prom_ref_invol [simp]: "ri_prom_ref n h (ri_prom_ref n h u) = u"
  by (cases u) auto

lemma ri_prom_ref_kind:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H"
  shows "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h u) = ri_ref_kind (G(n := Some K)) H u"
proof -
  have gn: "G n = None" using n by (simp add: dom_def)
  have hh: "H h = None" using h by (simp add: dom_def)
  show ?thesis by (cases u) (auto simp: gn hh)
qed

lemma ri_prom_ref_mem:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H"
  shows "(ri_prom_ref n h u \<in> ri_refs G (H(h := Some K))) = (u \<in> ri_refs (G(n := Some K)) H)"
  unfolding ri_refs_declared by (simp only: ri_prom_ref_kind[OF n h])

lemma ri_prom_ref_realize:
  assumes ch: "c h = n"
  shows "ri_realize_ref c (ri_prom_ref n h u) = ri_realize_ref c u"
  by (cases u) (auto simp: ch)

lemma ri_prom_chart_update:
  assumes c: "ri_chart_ok G H c" and h: "h \<notin> dom H"
  shows "ri_chart_ok G H (c(h := n))"
proof -
  have at: "\<And>j. j \<in> dom H \<Longrightarrow> (c(h := n)) j = c j"
  proof -
    fix j :: ri_handle
    assume j: "j \<in> dom H"
    have ne: "j \<noteq> h" using j h by auto
    show "(c(h := n)) j = c j" using ne by simp
  qed
  have im: "(c(h := n)) ` dom H = c ` dom H"
    by (rule image_cong, rule refl, rule at)
  have inj: "inj_on (c(h := n)) (dom H)"
  proof (rule inj_onI)
    fix a b :: ri_handle
    assume a: "a \<in> dom H" and b: "b \<in> dom H" and eq: "(c(h := n)) a = (c(h := n)) b"
    have aa: "(c(h := n)) a = c a" by (rule at, fact a)
    have bb: "(c(h := n)) b = c b" by (rule at, fact b)
    show "a = b" by (rule inj_onD, fact c[unfolded ri_chart_ok_def, THEN conjunct1], fact eq[unfolded aa bb], fact a, fact b)
  qed
  show ?thesis unfolding ri_chart_ok_def im
    by (rule conjI, fact inj, fact c[unfolded ri_chart_ok_def, THEN conjunct2])
qed

lemma ri_prom_chart_iff:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n"
  shows "ri_chart_ok (G(n := Some K)) H c \<longleftrightarrow> ri_chart_ok G (H(h := Some K)) c"
proof (rule iffI)
  assume ok: "ri_chart_ok (G(n := Some K)) H c"
  have small: "ri_chart_ok G H c" by (rule ri_public_discharge_chart(1), fact n, fact ok)
  have fr: "n \<notin> dom (ri_chart_env G H c)" by (rule ri_public_discharge_chart(2), fact n, fact ok)
  have upd: "ri_chart_ok G (H(h := Some K)) (c(h := n))" by (rule ri_chart_handle_single, fact small, fact h, fact fr)
  have eq: "c(h := n) = c" unfolding at[symmetric] by (rule ext) simp
  show "ri_chart_ok G (H(h := Some K)) c" by (fact upd[unfolded eq])
next
  assume ok: "ri_chart_ok G (H(h := Some K)) c"
  have small: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, fact ok)
  have fr: "c h \<notin> dom (ri_chart_env G H c)" by (rule ri_chart_handle_shrink_fresh, fact ok, fact h)
  show "ri_chart_ok (G(n := Some K)) H c" by (rule ri_chart_public_single, fact small, fact fr[unfolded at])
qed

lemma ri_prom_chart_env:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n"
    and ok: "ri_chart_ok (G(n := Some K)) H c"
  shows "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c"
proof -
  have target: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_prom_chart_iff[THEN iffD1], fact n, fact h, fact at, fact ok)
  have left: "ri_chart_env G (H(h := Some K)) c = (ri_chart_env G H c)(c h := Some K)"
    by (rule ri_chart_handle_shrink_env, fact target, fact h)
  have right: "ri_chart_env (G(n := Some K)) H c = (ri_chart_env G H c)(n := Some K)"
    by (rule ri_public_discharge_chart(3), fact n, fact ok)
  show ?thesis unfolding left right at by (rule refl)
qed

lemma ri_prom_rep_iff:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n"
  shows "ri_config_rep (G(n := Some K)) H T c P \<longleftrightarrow> ri_config_rep G (H(h := Some K)) T c P"
proof (rule iffI)
  assume cp: "ri_config_rep (G(n := Some K)) H T c P"
  have ok: "ri_chart_ok (G(n := Some K)) H c" by (rule ri_config_rep_chart, fact cp)
  have target: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_prom_chart_iff[THEN iffD1], fact n, fact h, fact at, fact ok)
  have env: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c" by (rule ri_prom_chart_env, fact n, fact h, fact at, fact ok)
  have world: "ri_world_wf G H T" by (rule ri_public_discharge_world, fact n, rule ri_config_rep_world, fact cp)
  show "ri_config_rep G (H(h := Some K)) T c P" unfolding ri_config_rep_def env
    by (rule conjI, rule ri_world_ext_handle, fact world, rule conjI, fact target, rule ri_config_rep_proc, fact cp)
next
  assume cp: "ri_config_rep G (H(h := Some K)) T c P"
  have ok: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have source: "ri_chart_ok (G(n := Some K)) H c" by (rule ri_prom_chart_iff[THEN iffD2], fact n, fact h, fact at, fact ok)
  have env: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c" by (rule ri_prom_chart_env, fact n, fact h, fact at, fact source)
  have world: "ri_world_wf G (H(h := Some K)) T" by (rule ri_config_rep_world, fact cp)
  have small: "ri_world_wf G H T" using world unfolding ri_world_wf_def ri_scope_dom_update by simp
  have fin: "finite (dom (G(n := Some K)))" by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), fact small)
  have body: "ri_proc_wf (ri_chart_env G (H(h := Some K)) c) T P" by (rule ri_config_rep_proc, fact cp)
  show "ri_config_rep (G(n := Some K)) H T c P" unfolding ri_config_rep_def
    by (rule conjI, rule ri_world_ext_public, fact small, fact fin, rule conjI, fact source, fact body[unfolded env])
qed

lemma ri_prom_refresh_iff:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and c: "c h = n" and d: "d h = n"
  shows "ri_chart_refresh (G(n := Some K)) H T c d p \<longleftrightarrow> ri_chart_refresh G (H(h := Some K)) T c d p"
proof (rule iffI)
  assume r: "ri_chart_refresh (G(n := Some K)) H T c d p"
  show "ri_chart_refresh G (H(h := Some K)) T c d p"
  proof (rule ri_chart_refresh_from_refs)
    show "ri_name_only_perm p" by (fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  next
    fix u :: ri_reference
    assume u: "u \<in> ri_refs G (H(h := Some K))"
    have mem: "ri_prom_ref n h u \<in> ri_refs (G(n := Some K)) H"
      using u ri_prom_ref_mem[OF n h, where u="ri_prom_ref n h u" and K=K] by simp
    have eq: "p \<bullet> ri_realize_ref c (ri_prom_ref n h u) = ri_realize_ref d (ri_prom_ref n h u)"
      by (rule ri_chart_refresh_ref, fact r, fact mem)
    show "p \<bullet> ri_realize_ref c u = ri_realize_ref d u" by (fact eq[unfolded ri_prom_ref_realize[where c=c and h=h and n=n, OF c] ri_prom_ref_realize[where c=d and h=h and n=n, OF d]])
  qed
next
  assume r: "ri_chart_refresh G (H(h := Some K)) T c d p"
  show "ri_chart_refresh (G(n := Some K)) H T c d p"
  proof (rule ri_chart_refresh_from_refs)
    show "ri_name_only_perm p" by (fact r[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  next
    fix u :: ri_reference
    assume u: "u \<in> ri_refs (G(n := Some K)) H"
    have mem: "ri_prom_ref n h u \<in> ri_refs G (H(h := Some K))" by (rule ri_prom_ref_mem[OF n h, THEN iffD2], fact u)
    have eq: "p \<bullet> ri_realize_ref c (ri_prom_ref n h u) = ri_realize_ref d (ri_prom_ref n h u)" by (rule ri_chart_refresh_ref, fact r, fact mem)
    show "p \<bullet> ri_realize_ref c u = ri_realize_ref d u" by (fact eq[unfolded ri_prom_ref_realize[where c=c and h=h and n=n, OF c] ri_prom_ref_realize[where c=d and h=h and n=n, OF d]])
  qed
qed

lemma ri_prom_orbit_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and c: "c h = n" and d: "d h = n"
  shows "ri_config_orbit (G(n := Some K)) H T c P d Q \<longleftrightarrow> ri_config_orbit G (H(h := Some K)) T c P d Q"
proof (rule iffI)
  assume orb: "ri_config_orbit (G(n := Some K)) H T c P d Q"
  from orb obtain p where cp: "ri_config_rep (G(n := Some K)) H T c P" and dq: "ri_config_rep (G(n := Some K)) H T d Q"
    and r: "ri_chart_refresh (G(n := Some K)) H T c d p" and sc: "ri_sc (ri_chart_env (G(n := Some K)) H d) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have env: "ri_chart_env G (H(h := Some K)) d = ri_chart_env (G(n := Some K)) H d"
    by (rule ri_prom_chart_env, fact n, fact h, fact d, rule ri_config_rep_chart, fact dq)
  show "ri_config_orbit G (H(h := Some K)) T c P d Q" unfolding ri_config_orbit_def env
    by (rule conjI, rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact c, fact cp,
        rule conjI, rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact d, fact dq,
        rule exI[where x=p], rule conjI, rule ri_prom_refresh_iff[THEN iffD1], fact n, fact h, fact c, fact d, fact r, fact sc)
next
  assume orb: "ri_config_orbit G (H(h := Some K)) T c P d Q"
  from orb obtain p where cp: "ri_config_rep G (H(h := Some K)) T c P" and dq: "ri_config_rep G (H(h := Some K)) T d Q"
    and r: "ri_chart_refresh G (H(h := Some K)) T c d p" and sc: "ri_sc (ri_chart_env G (H(h := Some K)) d) T (p \<bullet> P) Q"
    unfolding ri_config_orbit_def by (elim conjE exE)
  have dq': "ri_config_rep (G(n := Some K)) H T d Q" by (rule ri_prom_rep_iff[THEN iffD2], fact n, fact h, fact d, fact dq)
  have env: "ri_chart_env G (H(h := Some K)) d = ri_chart_env (G(n := Some K)) H d"
    by (rule ri_prom_chart_env, fact n, fact h, fact d, rule ri_config_rep_chart, fact dq')
  show "ri_config_orbit (G(n := Some K)) H T c P d Q" unfolding ri_config_orbit_def
    by (rule conjI, rule ri_prom_rep_iff[THEN iffD2], fact n, fact h, fact c, fact cp,
        rule conjI, fact dq', rule exI[where x=p], rule conjI, rule ri_prom_refresh_iff[THEN iffD2], fact n, fact h, fact c, fact d, fact r, fact sc[unfolded env])
qed

lemma ri_prom_normalize:
  assumes cp: "ri_config_rep G H T c P" and h: "h \<notin> dom H"
  shows "ri_config_orbit G H T c P (c(h := n)) P"
proof -
  have ok: "ri_chart_ok G H (c(h := n))" by (rule ri_prom_chart_update, rule ri_config_rep_chart, fact cp, fact h)
  have r: "ri_chart_refresh G H T c (c(h := n)) 0"
  proof (rule ri_chart_refresh_from_refs, rule ri_name_only_zero)
    fix u :: ri_reference
    assume u: "u \<in> ri_refs G H"
    show "0 \<bullet> ri_realize_ref c u = ri_realize_ref (c(h := n)) u"
      using u h by (cases u) (auto simp: ri_refs_def permute_zero)
  qed
  have orb: "ri_config_orbit G H T c P (c(h := n)) (0 \<bullet> P)" by (rule ri_config_refresh_rep, fact cp, fact ok, fact r)
  show ?thesis by (fact orb[unfolded permute_zero])
qed

end
