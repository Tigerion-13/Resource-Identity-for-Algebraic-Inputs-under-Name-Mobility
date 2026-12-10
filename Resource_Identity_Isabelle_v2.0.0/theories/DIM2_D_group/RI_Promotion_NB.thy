theory RI_Promotion_NB
  imports RI_Public_Discharge_Alpha
begin

section \<open>Handle Seal Class\<close>

(* Source theory: RI_Handle_Seal_Class (v1.1.0). Original body follows. *)

text \<open>Single-handle Seal on configuration classes. The actual
restriction uses the very same chart coordinate, rather than allocating
another concrete name. The existing restriction orbit theorem discharges
the transport obligation of ri_config_graph.\<close>
definition ri_handle_seal_raw :: "ri_handle \<Rightarrow> 'd::fs ri_kind \<Rightarrow> ri_chart \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_handle_seal_raw h K c P R \<longleftrightarrow> R = RIPNew (c h) K P"

lemma ri_handle_seal_raw_total:
  assumes fr: "h \<notin> dom H" and cp: "ri_config_rep G (H(h := Some K)) T c P"
  shows "\<exists>R. ri_handle_seal_raw h K c P R \<and> ri_config_rep G H T c R"
proof -
  have graph: "ri_handle_seal_raw h K c P (RIPNew (c h) K P)" unfolding ri_handle_seal_raw_def by (rule refl)
  have cr: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact fr)
  show ?thesis by (rule exI[where x="RIPNew (c h) K P"], rule conjI, fact graph, fact cr)
qed

lemma ri_handle_seal_raw_orbit:
  assumes fr: "h \<notin> dom H" and orb: "ri_config_orbit G (H(h := Some K)) T c P d Q"
    and graph: "ri_handle_seal_raw h K c P R"
  shows "\<exists>S. ri_handle_seal_raw h K d Q S \<and> ri_config_orbit G H T c R d S"
proof -
  have r: "R = RIPNew (c h) K P" by (fact graph[unfolded ri_handle_seal_raw_def])
  have out: "ri_config_orbit G H T c (RIPNew (c h) K P) d (RIPNew (d h) K Q)"
    by (rule ri_config_seal_orbit, fact orb, fact fr)
  have graph_s: "ri_handle_seal_raw h K d Q (RIPNew (d h) K Q)" unfolding ri_handle_seal_raw_def by (rule refl)
  show ?thesis unfolding r by (rule exI[where x="RIPNew (d h) K Q"], rule conjI, fact graph_s, fact out)
qed

lemma ri_handle_seal_raw_unique:
  assumes r: "ri_handle_seal_raw h K c P R" and s: "ri_handle_seal_raw h K c P S"
  shows "R = S"
  by (rule trans, fact r[unfolded ri_handle_seal_raw_def], fact s[unfolded ri_handle_seal_raw_def, symmetric])

definition ri_handle_seal :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_handle \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_handle_seal G H T h K X Y \<longleftrightarrow> h \<notin> dom H \<and>
    ri_config_graph G (H(h := Some K)) T G H T (ri_handle_seal_raw h K) X Y"

lemma ri_handle_sealI:
  assumes fr: "h \<notin> dom H" and cp: "ri_config_rep G (H(h := Some K)) T c P"
  shows "ri_handle_seal G H T h K (ri_config_class G (H(h := Some K)) T c P) (ri_config_class G H T c (RIPNew (c h) K P))"
proof -
  have cr: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact fr)
  have graph: "ri_handle_seal_raw h K c P (RIPNew (c h) K P)" unfolding ri_handle_seal_raw_def by (rule refl)
  show ?thesis unfolding ri_handle_seal_def by (rule conjI, fact fr, rule ri_config_graphI, fact cp, fact cr, fact graph)
qed

lemma ri_handle_seal_target:
  assumes h: "ri_handle_seal G H T a K X Y"
  shows "Y \<in> ri_config_carrier G H T"
  by (rule ri_config_graph_target, fact h[unfolded ri_handle_seal_def, THEN conjunct2])

lemma ri_handle_seal_total:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fr: "h \<notin> dom H" and x: "X \<in> ri_config_carrier G (H(h := Some K)) T"
  shows "\<exists>Y. ri_handle_seal G H T h K X Y"
proof -
  have ex: "\<exists>Y. ri_config_graph G (H(h := Some K)) T G H T (ri_handle_seal_raw h K) X Y"
  proof (rule ri_config_graph_total, fact x)
    fix c :: ri_chart and P :: "'d ri_proc"
    assume cp: "ri_config_rep G (H(h := Some K)) T c P"
    show "\<exists>R. ri_handle_seal_raw h K c P R \<and> ri_config_rep G H T c R" by (rule ri_handle_seal_raw_total, fact fr, fact cp)
  qed
  from ex obtain Y where out: "ri_config_graph G (H(h := Some K)) T G H T (ri_handle_seal_raw h K) X Y" by (elim exE)
  show ?thesis unfolding ri_handle_seal_def by (rule exI[where x=Y], rule conjI, fact fr, fact out)
qed

lemma ri_handle_seal_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes y: "ri_handle_seal G H T h K X Y" and z: "ri_handle_seal G H T h K X Z"
  shows "Y = Z"
proof -
  note fr = y[unfolded ri_handle_seal_def, THEN conjunct1]
  note g = y[unfolded ri_handle_seal_def, THEN conjunct2]
  note j = z[unfolded ri_handle_seal_def, THEN conjunct2]
  show ?thesis
  proof (rule ri_config_graph_unique, fact g, fact j)
    fix c d :: ri_chart and P R Q :: "'d ri_proc"
    assume orb: "ri_config_orbit G (H(h := Some K)) T c P d Q" and graph: "ri_handle_seal_raw h K c P R"
    show "\<exists>S. ri_handle_seal_raw h K d Q S \<and> ri_config_orbit G H T c R d S"
      by (rule ri_handle_seal_raw_orbit, fact fr, fact orb, fact graph)
  next
    fix c :: ri_chart and P R S :: "'d ri_proc"
    assume r: "ri_handle_seal_raw h K c P R" and s: "ri_handle_seal_raw h K c P S"
    show "R = S" by (rule ri_handle_seal_raw_unique, fact r, fact s)
  qed
qed

lemma ri_handle_seal_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fr: "h \<notin> dom H" and x: "X \<in> ri_config_carrier G (H(h := Some K)) T"
  shows "\<exists>!Y. ri_handle_seal G H T h K X Y"
proof -
  have ex: "\<exists>Y. ri_handle_seal G H T h K X Y" by (rule ri_handle_seal_total, fact fr, fact x)
  from ex obtain Y where y: "ri_handle_seal G H T h K X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y], fact y)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_handle_seal G H T h K X Z"
    show "Z = Y" by (rule ri_handle_seal_unique, fact z, fact y)
  qed
qed

lemma ri_handle_seal_rep:
  assumes h: "ri_handle_seal G H T a K X Y" and cp: "ri_config_rep G (H(a := Some K)) T c P"
    and x: "X = ri_config_class G (H(a := Some K)) T c P"
  shows "Y = ri_config_class G H T c (RIPNew (c a) K P)"
proof -
  have fr: "a \<notin> dom H" by (fact h[unfolded ri_handle_seal_def, THEN conjunct1])
  have g: "ri_handle_seal G H T a K X (ri_config_class G H T c (RIPNew (c a) K P))"
    unfolding x by (rule ri_handle_sealI, fact fr, fact cp)
  show ?thesis by (rule ri_handle_seal_unique, fact h, fact g)
qed


section \<open>Promotion Charts\<close>

(* Source theory: RI_Promotion_Charts (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Promotion Class\<close>

(* Source theory: RI_Promotion_Class (v1.1.0). Original body follows. *)

text \<open>Promotion uses a shared normalized chart. This is a graph
between dependent carriers; its totality, functionality and converse
are proved, not assumed. The concrete process is unchanged.\<close>
definition ri_promotion :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  ri_name \<Rightarrow> ri_handle \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_promotion G H T n h K X Y \<longleftrightarrow>
    n \<notin> dom G \<and> h \<notin> dom H \<and>
    (\<exists>c P. c h = n \<and> ri_config_rep (G(n := Some K)) H T c P \<and>
      X = ri_config_class (G(n := Some K)) H T c P \<and>
      Y = ri_config_class G (H(h := Some K)) T c P)"

lemma ri_promotionI:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
  shows "ri_promotion G H T n h K (ri_config_class (G(n := Some K)) H T c P) (ri_config_class G (H(h := Some K)) T c P)"
  unfolding ri_promotion_def
  by (rule conjI, fact n, rule conjI, fact h, rule exI[where x=c], rule exI[where x=P],
      rule conjI, fact at, rule conjI, fact cp, rule conjI, rule refl, rule refl)

lemma ri_promotion_carriers:
  assumes g: "ri_promotion G H T n h K X Y"
  shows "X \<in> ri_config_carrier (G(n := Some K)) H T" "Y \<in> ri_config_carrier G (H(h := Some K)) T"
proof -
  from g obtain c P where n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and x: "X = ri_config_class (G(n := Some K)) H T c P"
    and y: "Y = ri_config_class G (H(h := Some K)) T c P" unfolding ri_promotion_def by (elim conjE exE)
  have target: "ri_config_rep G (H(h := Some K)) T c P" by (rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact at, fact cp)
  show "X \<in> ri_config_carrier (G(n := Some K)) H T" unfolding x by (rule ri_config_class_member, fact cp)
  show "Y \<in> ri_config_carrier G (H(h := Some K)) T" unfolding y by (rule ri_config_class_member, fact target)
qed

lemma ri_promotion_total:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and x: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>Y. ri_promotion G H T n h K X Y"
proof -
  from x obtain c P where cp: "ri_config_rep (G(n := Some K)) H T c P" and x: "X = ri_config_class (G(n := Some K)) H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  let ?d = "c(h := n)"
  have orb: "ri_config_orbit (G(n := Some K)) H T c P ?d P" by (rule ri_prom_normalize, fact cp, fact h)
  have dp: "ri_config_rep (G(n := Some K)) H T ?d P" by (rule ri_config_orbit_rep(2), fact orb)
  have eq: "ri_config_class (G(n := Some K)) H T c P = ri_config_class (G(n := Some K)) H T ?d P"
    by (rule ri_config_class_eq[THEN iffD2], fact cp, fact dp, fact orb)
  have at: "?d h = n" by (rule fun_upd_same)
  show ?thesis unfolding x eq
    by (rule exI[where x="ri_config_class G (H(h := Some K)) T ?d P"], rule ri_promotionI, fact n, fact h, fact at, fact dp)
qed

lemma ri_promotion_unique:
  assumes a: "ri_promotion G H T n h K X Y" and b: "ri_promotion G H T n h K X Z"
  shows "Y = Z"
proof -
  from a obtain c P where n: "n \<notin> dom G" and h: "h \<notin> dom H" and c: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and x: "X = ri_config_class (G(n := Some K)) H T c P"
    and y: "Y = ri_config_class G (H(h := Some K)) T c P" unfolding ri_promotion_def by (elim conjE exE)
  from b obtain d Q where d: "d h = n" and dq: "ri_config_rep (G(n := Some K)) H T d Q"
    and x': "X = ri_config_class (G(n := Some K)) H T d Q" and z: "Z = ri_config_class G (H(h := Some K)) T d Q"
    unfolding ri_promotion_def by (elim conjE exE)
  have eq: "ri_config_class (G(n := Some K)) H T c P = ri_config_class (G(n := Some K)) H T d Q" by (rule trans, fact x[symmetric], fact x')
  have orb: "ri_config_orbit (G(n := Some K)) H T c P d Q" by (rule ri_config_class_eq[THEN iffD1], fact cp, fact dq, fact eq)
  have out: "ri_config_orbit G (H(h := Some K)) T c P d Q" by (rule ri_prom_orbit_iff[THEN iffD1], fact n, fact h, fact c, fact d, fact orb)
  show ?thesis unfolding y z
    by (rule ri_config_class_eq[THEN iffD2], rule ri_config_orbit_rep(1), fact out, rule ri_config_orbit_rep(2), fact out, fact out)
qed

lemma ri_promotion_rep:
  assumes g: "ri_promotion G H T n h K X Y" and cp: "ri_config_rep (G(n := Some K)) H T c P" and at: "c h = n"
    and x: "X = ri_config_class (G(n := Some K)) H T c P"
  shows "Y = ri_config_class G (H(h := Some K)) T c P"
proof -
  have n: "n \<notin> dom G" by (fact g[unfolded ri_promotion_def, THEN conjunct1])
  have h: "h \<notin> dom H" by (fact g[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have out: "ri_promotion G H T n h K X (ri_config_class G (H(h := Some K)) T c P)"
    unfolding x by (rule ri_promotionI, fact n, fact h, fact at, fact cp)
  show ?thesis by (rule ri_promotion_unique, fact g, fact out)
qed

lemma ri_promotion_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and x: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>!Y. ri_promotion G H T n h K X Y"
proof -
  have ex: "\<exists>Y. ri_promotion G H T n h K X Y" by (rule ri_promotion_total, fact n, fact h, fact x)
  from ex obtain Y where y: "ri_promotion G H T n h K X Y" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Y], fact y)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_promotion G H T n h K X Z"
    show "Z = Y" by (rule ri_promotion_unique, fact z, fact y)
  qed
qed

lemma ri_promotion_injective:
  assumes a: "ri_promotion G H T n h K X Y" and b: "ri_promotion G H T n h K Z Y"
  shows "X = Z"
proof -
  from a obtain c P where n: "n \<notin> dom G" and h: "h \<notin> dom H" and c: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and x: "X = ri_config_class (G(n := Some K)) H T c P"
    and y: "Y = ri_config_class G (H(h := Some K)) T c P" unfolding ri_promotion_def by (elim conjE exE)
  from b obtain d Q where d: "d h = n" and dq: "ri_config_rep (G(n := Some K)) H T d Q"
    and z: "Z = ri_config_class (G(n := Some K)) H T d Q" and y': "Y = ri_config_class G (H(h := Some K)) T d Q"
    unfolding ri_promotion_def by (elim conjE exE)
  have cp': "ri_config_rep G (H(h := Some K)) T c P" by (rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact c, fact cp)
  have dq': "ri_config_rep G (H(h := Some K)) T d Q" by (rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact d, fact dq)
  have eq: "ri_config_class G (H(h := Some K)) T c P = ri_config_class G (H(h := Some K)) T d Q" by (rule trans, fact y[symmetric], fact y')
  have orb: "ri_config_orbit G (H(h := Some K)) T c P d Q" by (rule ri_config_class_eq[THEN iffD1], fact cp', fact dq', fact eq)
  have out: "ri_config_orbit (G(n := Some K)) H T c P d Q" by (rule ri_prom_orbit_iff[THEN iffD2], fact n, fact h, fact c, fact d, fact orb)
  show ?thesis unfolding x z by (rule ri_config_class_eq[THEN iffD2], fact cp, fact dq, fact out)
qed

lemma ri_promotion_surjective:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and y: "Y \<in> ri_config_carrier G (H(h := Some K)) T"
  shows "\<exists>X. ri_promotion G H T n h K X Y"
proof -
  from y obtain c P where cp: "ri_config_rep G (H(h := Some K)) T c P" and y: "Y = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have w: "ri_world_wf G (H(h := Some K)) T" by (rule ri_config_rep_world, fact cp)
  have fg: "finite (dom (G(n := Some K)))" by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), fact w)
  have fh: "finite (dom H)" using ri_world_finite_parts(2)[OF w] unfolding ri_scope_dom_update by simp
  have ex: "\<exists>d. ri_chart_ok (G(n := Some K)) H d" by (rule ri_chart_exists, fact fg, fact fh)
  from ex obtain d where d: "ri_chart_ok (G(n := Some K)) H d" by (elim exE)
  let ?e = "d(h := n)"
  have old: "ri_chart_ok (G(n := Some K)) H ?e" by (rule ri_prom_chart_update, fact d, fact h)
  have at: "?e h = n" by (rule fun_upd_same)
  have new: "ri_chart_ok G (H(h := Some K)) ?e" by (rule ri_prom_chart_iff[THEN iffD1], fact n, fact h, fact at, fact old)
  have exq: "\<exists>Q. ri_config_orbit G (H(h := Some K)) T c P ?e Q" by (rule ri_config_common_chart, fact cp, fact new)
  from exq obtain Q where orb: "ri_config_orbit G (H(h := Some K)) T c P ?e Q" by (elim exE)
  have eqp: "ri_config_rep G (H(h := Some K)) T ?e Q" by (rule ri_config_orbit_rep(2), fact orb)
  have source: "ri_config_rep (G(n := Some K)) H T ?e Q" by (rule ri_prom_rep_iff[THEN iffD2], fact n, fact h, fact at, fact eqp)
  have eq: "ri_config_class G (H(h := Some K)) T c P = ri_config_class G (H(h := Some K)) T ?e Q" by (rule ri_config_class_eq[THEN iffD2], fact cp, fact eqp, fact orb)
  show ?thesis unfolding y eq
    by (rule exI[where x="ri_config_class (G(n := Some K)) H T ?e Q"], rule ri_promotionI, fact n, fact h, fact at, fact source)
qed


section \<open>Promotion NB\<close>

(* Source theory: RI_Promotion_NB (v1.1.0). Original body follows. *)

text \<open>Pointwise semantic relabelling. It leaves all value indices
and payload expressions unchanged. On a shared chart the concrete
label is literally identical, in both directions.\<close>
definition ri_prom_demand :: "ri_name \<Rightarrow> ri_handle \<Rightarrow> ri_sem_demand \<Rightarrow> ri_sem_demand" where
  "ri_prom_demand n h d z = map_option (ri_prom_ref n h) (d z)"

fun ri_prom_nb :: "ri_name \<Rightarrow> ri_handle \<Rightarrow> ri_sem_nb \<Rightarrow> ri_sem_nb" where
  "ri_prom_nb n h RISNTau = RISNTau"
| "ri_prom_nb n h (RISNVOut u v) = RISNVOut (ri_prom_ref n h u) v"
| "ri_prom_nb n h (RISNNOut u v) = RISNNOut (ri_prom_ref n h u) (ri_prom_ref n h v)"
| "ri_prom_nb n h (RISNDemand d) = RISNDemand (ri_prom_demand n h d)"

lemma ri_prom_demand_dom [simp]: "dom (ri_prom_demand n h d) = dom d"
  unfolding ri_prom_demand_def dom_def by (auto split: option.splits)

lemma ri_prom_demand_invol [simp]: "ri_prom_demand n h (ri_prom_demand n h d) = d"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_prom_demand n h (ri_prom_demand n h d) z = d z"
  proof (cases "d z")
    case None
    show ?thesis unfolding ri_prom_demand_def None by simp
  next
    case (Some u)
    show ?thesis unfolding ri_prom_demand_def Some by simp
  qed
qed

lemma ri_prom_nb_invol [simp]: "ri_prom_nb n h (ri_prom_nb n h l) = l"
  by (cases l) simp_all

lemma ri_prom_demand_ok_iff:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H"
  shows "ri_sem_demand_ok G (H(h := Some K)) T (ri_prom_demand n h d) \<longleftrightarrow> ri_sem_demand_ok (G(n := Some K)) H T d"
proof -
  have rows: "(\<forall>z u. ri_prom_demand n h d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D))) =
    (\<forall>z u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind (G(n := Some K)) H u = Some (RIValueKind D)))"
  proof (rule iffI)
    assume left: "\<forall>z u. ri_prom_demand n h d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D))"
    show "\<forall>z u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind (G(n := Some K)) H u = Some (RIValueKind D))"
    proof (intro allI impI)
      fix z :: ri_vvar and u :: ri_reference
      assume row: "d z = Some u"
      have at: "ri_prom_demand n h d z = Some (ri_prom_ref n h u)" unfolding ri_prom_demand_def row by simp
      have ex: "\<exists>D. ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h u) = Some (RIValueKind D)" using left at by blast
      show "\<exists>D. ri_ref_kind (G(n := Some K)) H u = Some (RIValueKind D)" by (fact ex[unfolded ri_prom_ref_kind[OF n h]])
    qed
  next
    assume right: "\<forall>z u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind (G(n := Some K)) H u = Some (RIValueKind D))"
    show "\<forall>z u. ri_prom_demand n h d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D))"
    proof (intro allI impI)
      fix z :: ri_vvar and u :: ri_reference
      assume at: "ri_prom_demand n h d z = Some u"
      obtain v where row: "d z = Some v" and u: "u = ri_prom_ref n h v" using at unfolding ri_prom_demand_def by (cases "d z") auto
      have ex: "\<exists>D. ri_ref_kind (G(n := Some K)) H v = Some (RIValueKind D)" using right row by blast
      show "\<exists>D. ri_ref_kind G (H(h := Some K)) u = Some (RIValueKind D)" unfolding u ri_prom_ref_kind[OF n h] by (fact ex)
    qed
  qed
  show ?thesis unfolding ri_sem_demand_ok_def ri_prom_demand_dom rows by (rule refl)
qed

lemma ri_prom_demand_target:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H"
  shows "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d) = ri_sem_demand_target (G(n := Some K)) H T d"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h d) z = ri_sem_demand_target (G(n := Some K)) H T d z"
    unfolding ri_sem_demand_target_def ri_prom_demand_def ri_ref_dimension_def
    by (cases "d z") (simp_all add: ri_prom_ref_kind[OF n h])
qed

lemma ri_prom_demand_realize:
  assumes at: "c h = n"
  shows "ri_realize_demand c (ri_prom_demand n h d) = ri_realize_demand c d"
proof (rule ext)
  fix z :: ri_vvar
  show "ri_realize_demand c (ri_prom_demand n h d) z = ri_realize_demand c d z"
    unfolding ri_realize_demand_def ri_prom_demand_def
    by (cases "d z") (simp_all add: ri_prom_ref_realize[where c=c and h=h and n=n, OF at])
qed

lemma ri_prom_nb_ok_iff:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H"
  shows "ri_nb_ok G (H(h := Some K)) T (ri_prom_nb n h l) \<longleftrightarrow> ri_nb_ok (G(n := Some K)) H T l"
  by (cases l) (simp_all only: ri_prom_nb.simps ri_nb_ok.simps ri_prom_ref_kind[OF n h] ri_prom_ref_mem[OF n h] ri_prom_demand_ok_iff[OF n h])

lemma ri_prom_nb_target:
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H"
  shows "ri_nb_target G (H(h := Some K)) T (ri_prom_nb n h l) = ri_nb_target (G(n := Some K)) H T l"
  by (cases l) (simp_all only: ri_prom_nb.simps ri_nb_target.simps ri_prom_demand_target[OF n h])

lemma ri_prom_nb_realize:
  assumes at: "c h = n"
  shows "ri_nb_realize c (ri_prom_nb n h l) = ri_nb_realize c l"
  by (cases l) (simp_all only: ri_prom_nb.simps ri_nb_realize.simps ri_prom_ref_realize[where c=c and h=h and n=n, OF at] ri_prom_demand_realize[where c=c and h=h and n=n, OF at])

lemma ri_prom_nb_raw_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n" and ok: "ri_chart_ok (G(n := Some K)) H c"
  shows "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (ri_nb_realize c l) Q \<longleftrightarrow>
    ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (ri_nb_realize c (ri_prom_nb n h l)) Q"
  unfolding ri_prom_chart_env[OF n h at ok] ri_prom_nb_realize[where c=c and h=h and n=n, OF at] by (rule refl)

text \<open>Both source and target are transported by the proved graph.
Reflection uses the very same concrete action and injectivity of promotion.
The demand case here has fixed binder indices (A-NB), not yet DRes.\<close>
lemma ri_prom_nb_step_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes x: "ri_promotion G H T n h K X U"
    and y: "ri_promotion G H (ri_nb_target (G(n := Some K)) H T l) n h K Y V"
    and label: "ri_nb_ok (G(n := Some K)) H T l"
  shows "ri_nb_class_step k (G(n := Some K)) H T X l Y \<longleftrightarrow>
    ri_nb_class_step k G (H(h := Some K)) T U (ri_prom_nb n h l) V"
proof -
  from x obtain c P where n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P" and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P" unfolding ri_promotion_def by (elim conjE exE)
  have up: "ri_config_rep G (H(h := Some K)) T c P" by (rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact at, fact cp)
  have ok: "ri_chart_ok (G(n := Some K)) H c" by (rule ri_config_rep_chart, fact cp)
  let ?S = "ri_nb_target (G(n := Some K)) H T l"
  let ?l = "ri_prom_nb n h l"
  have lab: "ri_nb_ok G (H(h := Some K)) T ?l" by (rule ri_prom_nb_ok_iff[OF n h, THEN iffD2], fact label)
  have target: "ri_nb_target G (H(h := Some K)) T ?l = ?S" by (rule ri_prom_nb_target, fact n, fact h)
  show ?thesis
  proof (rule iffI)
    assume st: "ri_nb_class_step k (G(n := Some K)) H T X l Y"
    have ex: "\<exists>Q. ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (ri_nb_realize c l) Q \<and> Y = ri_config_class (G(n := Some K)) H ?S c Q"
      by (rule ri_nb_class_step_rep[THEN iffD1], fact cp, fact label, fact st[unfolded xx])
    from ex obtain Q where step: "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (ri_nb_realize c l) Q" and yy: "Y = ri_config_class (G(n := Some K)) H ?S c Q" by (elim exE conjE)
    have cq: "ri_config_rep (G(n := Some K)) H ?S c Q" by (rule ri_nb_endpoint, fact cp, fact label, fact step)
    have vv: "V = ri_config_class G (H(h := Some K)) ?S c Q" by (rule ri_promotion_rep, fact y, fact cq, fact at, fact yy)
    have moved: "ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (ri_nb_realize c ?l) Q" by (rule ri_prom_nb_raw_iff[THEN iffD1], fact n, fact h, fact at, fact ok, fact step)
    have intro_step: "ri_nb_class_step k G (H(h := Some K)) T U ?l (ri_config_class G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T ?l) c Q)"
      unfolding uu by (rule ri_nb_class_step_intro, fact up, fact lab, fact moved)
    show "ri_nb_class_step k G (H(h := Some K)) T U ?l V" unfolding vv by (fact intro_step[unfolded target])
  next
    assume st: "ri_nb_class_step k G (H(h := Some K)) T U ?l V"
    have ex: "\<exists>Q. ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (ri_nb_realize c ?l) Q \<and> V = ri_config_class G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T ?l) c Q"
      by (rule ri_nb_class_step_rep[THEN iffD1], fact up, fact lab, fact st[unfolded uu])
    from ex obtain Q where step: "ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (ri_nb_realize c ?l) Q" and vv: "V = ri_config_class G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T ?l) c Q" by (elim exE conjE)
    have moved: "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (ri_nb_realize c l) Q" by (rule ri_prom_nb_raw_iff[THEN iffD2], fact n, fact h, fact at, fact ok, fact step)
    have cq: "ri_config_rep (G(n := Some K)) H ?S c Q" by (rule ri_nb_endpoint, fact cp, fact label, fact moved)
    have out: "ri_promotion G H ?S n h K (ri_config_class (G(n := Some K)) H ?S c Q) V"
      unfolding vv target by (rule ri_promotionI, fact n, fact h, fact at, fact cq)
    have yy: "Y = ri_config_class (G(n := Some K)) H ?S c Q" by (rule ri_promotion_injective, fact y, fact out)
    show "ri_nb_class_step k (G(n := Some K)) H T X l Y" unfolding xx yy by (rule ri_nb_class_step_intro, fact cp, fact label, fact moved)
  qed
qed

end
