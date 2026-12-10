theory RI_Residual_World_Extension
  imports RI_Promotion_NB
begin

section \<open>Promotion Seal Naturality\<close>

(* Source theory: RI_Promotion_Seal_Naturality (v1.1.0). Original body follows. *)

text \<open>The binding raw actions also retain exactly the same concrete
step. This is not yet a map on the NRes/HRes/DRes quotient carriers.\<close>
lemma ri_prom_nin_raw_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n" and ok: "ri_chart_ok (G(n := Some K)) H c"
  shows "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (RIANIn (ri_realize_ref c u) m L) Q \<longleftrightarrow>
    ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (RIANIn (ri_realize_ref c (ri_prom_ref n h u)) m L) Q"
  unfolding ri_prom_chart_env[OF n h at ok] ri_prom_ref_realize[where c=c and h=h and n=n, OF at] by (rule refl)

lemma ri_prom_bout_raw_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n" and ok: "ri_chart_ok (G(n := Some K)) H c"
  shows "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (RIABOut (ri_realize_ref c u) m L) Q \<longleftrightarrow>
    ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (RIABOut (ri_realize_ref c (ri_prom_ref n h u)) m L) Q"
  unfolding ri_prom_chart_env[OF n h at ok] ri_prom_ref_realize[where c=c and h=h and n=n, OF at] by (rule refl)

text \<open>Seal--extension naturality (FV157 B.97). The extended-world
representative is selected by the actual public-extension graph; hence
its sealed name already avoids the enlarged public domain. No freshness
assumption on an arbitrary old chart is needed.\<close>
lemma ri_seal_extension_naturality:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X Y"
    and ext_first: "ri_public_extension G (H(h := Some K)) T J X U"
    and ext_after: "ri_public_extension G H T J Y V"
    and seal_after: "ri_handle_seal J H T h K U Z"
  shows "V = Z"
proof -
  from ext_first obtain c P where ext: "ri_ctx_extends G J" and fj: "finite (dom J)"
    and cp: "ri_config_rep G (H(h := Some K)) T c P" and chart: "ri_chart_ok J (H(h := Some K)) c"
    and x: "X = ri_config_class G (H(h := Some K)) T c P" and u: "U = ri_config_class J (H(h := Some K)) T c P"
    unfolding ri_public_extension_def by (elim conjE exE)
  have h: "h \<notin> dom H" by (fact sealed[unfolded ri_handle_seal_def, THEN conjunct1])
  have jp: "ri_config_rep J (H(h := Some K)) T c P" by (rule ri_config_public_rep, fact cp, fact ext, fact fj, fact chart)
  have y: "Y = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sealed, fact cp, fact x)
  have z: "Z = ri_config_class J H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact seal_after, fact jp, fact u)
  have sr: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact h)
  have small: "ri_chart_ok J H c" by (rule ri_chart_handle_shrink, fact chart)
  have graph: "ri_public_extension G H T J Y Z"
    unfolding y z ri_public_extension_def
    by (rule conjI, fact ext, rule conjI, fact fj, rule exI[where x=c], rule exI[where x="RIPNew (c h) K P"],
        rule conjI, fact sr, rule conjI, fact small, rule conjI, rule refl, rule refl)
  show ?thesis by (rule ri_public_extension_unique, fact ext_after, fact graph)
qed


section \<open>Promotion World Naturality\<close>

(* Source theory: RI_Promotion_World_Naturality (v1.1.0). Original body follows. *)

text \<open>Coordinate form of a realizing permutation. The facts below
are used to retain exactly the same concrete permutation on both routes
of the naturality squares.\<close>
lemma ri_iso_realizes_name_at:
  assumes r: "ri_iso_realizes G H f g c d p" and a: "a \<in> dom G"
  shows "p \<bullet> a = f a"
proof -
  have m: "RIPublic a \<in> ri_refs G H" unfolding ri_refs_def
    by (rule UnI1, rule imageI, fact a)
  have eq: "p \<bullet> ri_realize_ref c (RIPublic a) = ri_realize_ref d (ri_iso_ref f g (RIPublic a))"
    by (rule ri_iso_realizes_at, fact r, fact m)
  show ?thesis by (fact eq[unfolded ri_realize_ref.simps ri_iso_ref.simps])
qed

lemma ri_iso_realizes_handle_at:
  assumes r: "ri_iso_realizes G H f g c d p" and a: "a \<in> dom H"
  shows "p \<bullet> c a = d (g a)"
proof -
  have m: "RIHandle a \<in> ri_refs G H" unfolding ri_refs_def
    by (rule UnI2, rule imageI, fact a)
  have eq: "p \<bullet> ri_realize_ref c (RIHandle a) = ri_realize_ref d (ri_iso_ref f g (RIHandle a))"
    by (rule ri_iso_realizes_at, fact r, fact m)
  show ?thesis by (fact eq[unfolded ri_realize_ref.simps ri_iso_ref.simps])
qed

lemma ri_iso_realizes_coordsI:
  assumes names_only: "ri_name_only_perm p"
    and names: "\<And>a::ri_name. a \<in> dom G \<Longrightarrow> p \<bullet> a = f a"
    and handles: "\<And>a::ri_handle. a \<in> dom H \<Longrightarrow> p \<bullet> c a = d (g a)"
  shows "ri_iso_realizes G H f g c d p"
proof (unfold ri_iso_realizes_def, rule conjI, fact names_only, rule ballI)
  fix u :: ri_reference
  assume u: "u \<in> ri_refs G H"
  show "p \<bullet> ri_realize_ref c u = ri_realize_ref d (ri_iso_ref f g u)"
  proof (cases u)
    case (RIPublic a)
    have a: "a \<in> dom G" using u unfolding RIPublic ri_refs_def by auto
    show ?thesis unfolding RIPublic ri_realize_ref.simps ri_iso_ref.simps
      by (rule names, fact a)
  next
    case (RIHandle a)
    have a: "a \<in> dom H" using u unfolding RIHandle ri_refs_def by auto
    show ?thesis unfolding RIHandle ri_realize_ref.simps ri_iso_ref.simps
      by (rule handles, fact a)
  qed
qed

lemma ri_prom_realizes_world:
  assumes r: "ri_iso_realizes (G(n := Some K)) H (f(n := m)) g c d p"
    and n: "n \<notin> dom G" and h: "h \<notin> dom H"
    and cn: "c h = n" and dm: "d j = m"
  shows "ri_iso_realizes G (H(h := Some K)) f (g(h := j)) c d p"
proof (rule ri_iso_realizes_coordsI, rule ri_iso_realizes_only, fact r)
  fix a :: ri_name
  assume a: "a \<in> dom G"
  have an: "a \<noteq> n" using a n by auto
  have mem: "a \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI2, fact a)
  have eq: "p \<bullet> a = (f(n := m)) a" by (rule ri_iso_realizes_name_at, fact r, fact mem)
  show "p \<bullet> a = f a" using eq an by simp
next
  fix a :: ri_handle
  assume a: "a \<in> dom (H(h := Some K))"
  show "p \<bullet> c a = d ((g(h := j)) a)"
  proof (cases "a = h")
    case True
    have mem: "n \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
    have eq: "p \<bullet> n = (f(n := m)) n" by (rule ri_iso_realizes_name_at, fact r, fact mem)
    have pn: "p \<bullet> n = m" by (fact eq[unfolded fun_upd_same])
    show ?thesis unfolding True cn fun_upd_same dm by (fact pn)
  next
    case False
    have ins: "a \<in> insert h (dom H)" by (fact a[unfolded ri_scope_dom_update])
    have mem: "a \<in> dom H" using ins False by (elim insertE) auto
    have eq: "p \<bullet> c a = d (g a)" by (rule ri_iso_realizes_handle_at, fact r, fact mem)
    show ?thesis using False eq by simp
  qed
qed

lemma ri_prom_normalized_chart_exists:
  assumes w: "ri_world_wf (G(n := Some K)) H T" and h: "h \<notin> dom H"
  shows "\<exists>c. ri_chart_ok (G(n := Some K)) H c \<and> c h = n"
proof -
  have ex: "\<exists>c. ri_chart_ok (G(n := Some K)) H c"
    by (rule ri_chart_exists, rule ri_world_finite_parts(1), fact w, rule ri_world_finite_parts(2), fact w)
  from ex obtain c where c: "ri_chart_ok (G(n := Some K)) H c" by (elim exE)
  have d: "ri_chart_ok (G(n := Some K)) H (c(h := n))" by (rule ri_prom_chart_update, fact c, fact h)
  show ?thesis by (rule exI[where x="c(h := n)"], rule conjI, fact d, rule fun_upd_same)
qed

text \<open>FV157 (B.98). The maps f and g are the old coordinate maps;
the two actual world actions certify their respective extended
isomorphisms. No equality of maps outside declared domains is needed.\<close>
lemma ri_promotion_world_naturality:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prom: "ri_promotion G H T n h K X Y"
    and pub_act: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) L (f(n := m)) g X U"
    and han_act: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y V"
    and prom_after: "ri_promotion J L T m j K U Z"
  shows "V = Z"
proof -
  from prom obtain c P where n: "n \<notin> dom G" and h: "h \<notin> dom H" and cn: "c h = n"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and x: "X = ri_config_class (G(n := Some K)) H T c P"
    and y: "Y = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have m: "m \<notin> dom J" by (fact prom_after[unfolded ri_promotion_def, THEN conjunct1])
  have j: "j \<notin> dom L" by (fact prom_after[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have ip: "ri_world_iso (G(n := Some K)) H (J(m := Some K)) L (f(n := m)) g"
    by (fact pub_act[unfolded ri_world_action_def, THEN conjunct1])
  have ih: "ri_world_iso G (H(h := Some K)) J (L(j := Some K)) f (g(h := j))"
    by (fact han_act[unfolded ri_world_action_def, THEN conjunct1])
  have w: "ri_world_wf (G(n := Some K)) H T" by (rule ri_config_rep_world, fact cp)
  have wt: "ri_world_wf (J(m := Some K)) L T" by (rule ri_world_iso_world, fact ip, fact w)
  have ex: "\<exists>d. ri_chart_ok (J(m := Some K)) L d \<and> d j = m"
    by (rule ri_prom_normalized_chart_exists, fact wt, fact j)
  from ex obtain d where dc: "ri_chart_ok (J(m := Some K)) L d" and dm: "d j = m" by (elim exE conjE)
  have perms: "\<exists>p. ri_iso_realizes (G(n := Some K)) H (f(n := m)) g c d p"
    by (rule ri_iso_realizes_exists, fact ip, fact w, rule ri_config_rep_chart, fact cp, fact dc)
  from perms obtain p where p: "ri_iso_realizes (G(n := Some K)) H (f(n := m)) g c d p" by (elim exE)
  have raw_pub: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) L (f(n := m)) g X
    (ri_config_class (J(m := Some K)) L T d (p \<bullet> P))"
    unfolding x by (rule ri_world_action_intro, fact ip, fact cp, fact dc, fact p)
  have u: "U = ri_config_class (J(m := Some K)) L T d (p \<bullet> P)"
    by (rule ri_world_action_unique, fact pub_act, fact raw_pub)
  have dp: "ri_config_rep (J(m := Some K)) L T d (p \<bullet> P)"
    by (rule ri_iso_config_rep, fact ip, fact cp, fact dc, fact p)
  have hp: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact cn, fact cp)
  have hc: "ri_chart_ok J (L(j := Some K)) d"
    by (rule ri_prom_chart_iff[THEN iffD1], fact m, fact j, fact dm, fact dc)
  have pr: "ri_iso_realizes G (H(h := Some K)) f (g(h := j)) c d p"
    by (rule ri_prom_realizes_world, fact p, fact n, fact h, fact cn, fact dm)
  have raw_han: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y
    (ri_config_class J (L(j := Some K)) T d (p \<bullet> P))"
    unfolding y by (rule ri_world_action_intro, fact ih, fact hp, fact hc, fact pr)
  have v: "V = ri_config_class J (L(j := Some K)) T d (p \<bullet> P)"
    by (rule ri_world_action_unique, fact han_act, fact raw_han)
  have z: "Z = ri_config_class J (L(j := Some K)) T d (p \<bullet> P)"
    by (rule ri_promotion_rep, fact prom_after, fact dp, fact dm, fact u)
  show ?thesis by (rule trans, fact v, fact z[symmetric])
qed

lemma ri_promotion_world_square_total:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes x: "X \<in> ri_config_carrier (G(n := Some K)) H T"
    and n: "n \<notin> dom G" and h: "h \<notin> dom H"
    and m: "m \<notin> dom J" and j: "j \<notin> dom L"
    and ip: "ri_world_iso (G(n := Some K)) H (J(m := Some K)) L (f(n := m)) g"
    and ih: "ri_world_iso G (H(h := Some K)) J (L(j := Some K)) f (g(h := j))"
  shows "\<exists>Y U V. ri_promotion G H T n h K X Y \<and>
    ri_world_action (G(n := Some K)) H T (J(m := Some K)) L (f(n := m)) g X U \<and>
    ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y V \<and>
    ri_promotion J L T m j K U V"
proof -
  have ex_y: "\<exists>Y. ri_promotion G H T n h K X Y" by (rule ri_promotion_total, fact n, fact h, fact x)
  from ex_y obtain Y where y: "ri_promotion G H T n h K X Y" by (elim exE)
  have yc: "Y \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_promotion_carriers(2), fact y)
  have ex_u: "\<exists>U. ri_world_action (G(n := Some K)) H T (J(m := Some K)) L (f(n := m)) g X U"
    by (rule ri_world_action_total, fact ip, fact x)
  from ex_u obtain U where u: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) L (f(n := m)) g X U" by (elim exE)
  have uc: "U \<in> ri_config_carrier (J(m := Some K)) L T" by (rule ri_world_action_target, fact u)
  have ex_v: "\<exists>V. ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y V"
    by (rule ri_world_action_total, fact ih, fact yc)
  from ex_v obtain V where v: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y V" by (elim exE)
  have ex_z: "\<exists>Z. ri_promotion J L T m j K U Z" by (rule ri_promotion_total, fact m, fact j, fact uc)
  from ex_z obtain Z where z: "ri_promotion J L T m j K U Z" by (elim exE)
  have eq: "V = Z" by (rule ri_promotion_world_naturality, fact y, fact u, fact v, fact z)
  have zv: "ri_promotion J L T m j K U V" by (fact z[unfolded eq[symmetric]])
  show ?thesis by (rule exI[where x=Y], rule exI[where x=U], rule exI[where x=V],
      rule conjI, fact y, rule conjI, fact u, rule conjI, fact v, fact zv)
qed


section \<open>Seal World Naturality\<close>

(* Source theory: RI_Seal_World_Naturality (v1.1.0). Original body follows. *)

lemma ri_iso_realizes_handle_restrict:
  assumes r: "ri_iso_realizes G (H(h := Some K)) f (g(h := j)) c d p"
    and h: "h \<notin> dom H"
  shows "ri_iso_realizes G H f g c d p"
proof (rule ri_iso_realizes_coordsI, rule ri_iso_realizes_only, fact r)
  fix a :: ri_name
  assume a: "a \<in> dom G"
  show "p \<bullet> a = f a" by (rule ri_iso_realizes_name_at, fact r, fact a)
next
  fix a :: ri_handle
  assume a: "a \<in> dom H"
  have ne: "a \<noteq> h" using a h by auto
  have mem: "a \<in> dom (H(h := Some K))" unfolding ri_scope_dom_update
    by (rule insertI2, fact a)
  have eq: "p \<bullet> c a = d ((g(h := j)) a)"
    by (rule ri_iso_realizes_handle_at, fact r, fact mem)
  show "p \<bullet> c a = d (g a)" using eq ne by simp
qed

text \<open>FV157 (B.99). Restrict the realizing permutation itself,
not merely its action on the abstract configurations. The same concrete
binder is used on the two routes.\<close>
lemma ri_seal_world_naturality:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X Y"
    and extended: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) X U"
    and base_act: "ri_world_action G H T J L f g Y V"
    and seal_after: "ri_handle_seal J L T j K U Z"
  shows "V = Z"
proof -
  from extended obtain c P d p where i: "ri_world_iso G (H(h := Some K)) J (L(j := Some K)) f (g(h := j))"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and dc: "ri_chart_ok J (L(j := Some K)) d"
    and p: "ri_iso_realizes G (H(h := Some K)) f (g(h := j)) c d p"
    and x: "X = ri_config_class G (H(h := Some K)) T c P"
    and u: "U = ri_config_class J (L(j := Some K)) T d (p \<bullet> P)"
    unfolding ri_world_action_def by (elim conjE exE)
  have h: "h \<notin> dom H" by (fact sealed[unfolded ri_handle_seal_def, THEN conjunct1])
  have j: "j \<notin> dom L" by (fact seal_after[unfolded ri_handle_seal_def, THEN conjunct1])
  have ib: "ri_world_iso G H J L f g" by (fact base_act[unfolded ri_world_action_def, THEN conjunct1])
  have dp: "ri_config_rep J (L(j := Some K)) T d (p \<bullet> P)"
    by (rule ri_iso_config_rep, fact i, fact cp, fact dc, fact p)
  have y: "Y = ri_config_class G H T c (RIPNew (c h) K P)"
    by (rule ri_handle_seal_rep, fact sealed, fact cp, fact x)
  have z: "Z = ri_config_class J L T d (RIPNew (d j) K (p \<bullet> P))"
    by (rule ri_handle_seal_rep, fact seal_after, fact dp, fact u)
  have cr: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact h)
  have dsmall: "ri_chart_ok J L d" by (rule ri_chart_handle_shrink, fact dc)
  have r: "ri_iso_realizes G H f g c d p" by (rule ri_iso_realizes_handle_restrict, fact p, fact h)
  have mem: "h \<in> dom (H(h := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
  have ph: "p \<bullet> c h = d ((g(h := j)) h)" by (rule ri_iso_realizes_handle_at, fact p, fact mem)
  have pj: "p \<bullet> c h = d j" by (fact ph[unfolded fun_upd_same])
  have moved: "p \<bullet> RIPNew (c h) K P = RIPNew (d j) K (p \<bullet> P)"
    unfolding ri_proc.perm_simps permute_pure pj by (rule refl)
  have act: "ri_world_action G H T J L f g Y
    (ri_config_class J L T d (p \<bullet> RIPNew (c h) K P))"
    unfolding y by (rule ri_world_action_intro, fact ib, fact cr, fact dsmall, fact r)
  have act_z: "ri_world_action G H T J L f g Y Z"
    unfolding z by (fact act[unfolded moved])
  show ?thesis by (rule ri_world_action_unique, fact base_act, fact act_z)
qed

lemma ri_single_move_update_id:
  "ri_single_move a b = id(a := b)"
  by (rule ext) (simp add: ri_single_move_def)

lemma ri_id_update_self:
  "id(a := a) = id"
  by (rule ext) simp

text \<open>Sealing a binding residual is independent of the fresh
handle selected for opening. This follows from the actual Seal/world
square, rather than a new axiom about residual classes.\<close>
lemma ri_seal_alpha_equal:
  assumes alpha: "ri_handle_res_alpha G H T K a X b U"
    and sx: "ri_handle_seal G H T a K X Y"
    and su: "ri_handle_seal G H T b K U Z"
  shows "Y = Z"
proof -
  have ext: "ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (id(a := b)) X U"
    unfolding ri_single_move_update_id[symmetric]
    by (rule ri_handle_res_alpha_parts(3), fact alpha)
  have base: "ri_world_action G H T G H id id Y Y"
    by (rule ri_world_action_id, rule ri_handle_seal_target, fact sx)
  show ?thesis by (rule ri_seal_world_naturality, fact sx, fact ext, fact base, fact su)
qed

lemma ri_seal_open_equal:
  assumes C: "C \<in> ri_handle_res_carrier G H T K"
    and ox: "ri_handle_res_open G H T K C a X"
    and ou: "ri_handle_res_open G H T K C b U"
    and sx: "ri_handle_seal G H T a K X Y"
    and su: "ri_handle_seal G H T b K U Z"
  shows "Y = Z"
proof -
  from C obtain c P where eq: "C = ri_handle_res_class G H T K c P"
    unfolding ri_handle_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ax: "ri_handle_res_alpha G H T K c P a X" by (fact ox[unfolded eq ri_handle_res_open_rep])
  have au: "ri_handle_res_alpha G H T K c P b U" by (fact ou[unfolded eq ri_handle_res_open_rep])
  have alpha: "ri_handle_res_alpha G H T K a X b U"
    by (rule ri_handle_res_alpha_trans, rule ri_handle_res_alpha_sym, fact ax, fact au)
  show ?thesis by (rule ri_seal_alpha_equal, fact alpha, fact sx, fact su)
qed

lemma ri_seal_world_square_total:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes x: "X \<in> ri_config_carrier G (H(h := Some K)) T"
    and h: "h \<notin> dom H" and j: "j \<notin> dom L"
    and ib: "ri_world_iso G H J L f g"
    and ie: "ri_world_iso G (H(h := Some K)) J (L(j := Some K)) f (g(h := j))"
  shows "\<exists>Y U V. ri_handle_seal G H T h K X Y \<and>
    ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) X U \<and>
    ri_world_action G H T J L f g Y V \<and> ri_handle_seal J L T j K U V"
proof -
  have ex_y: "\<exists>Y. ri_handle_seal G H T h K X Y" by (rule ri_handle_seal_total, fact h, fact x)
  from ex_y obtain Y where y: "ri_handle_seal G H T h K X Y" by (elim exE)
  have yc: "Y \<in> ri_config_carrier G H T" by (rule ri_handle_seal_target, fact y)
  have ex_u: "\<exists>U. ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) X U"
    by (rule ri_world_action_total, fact ie, fact x)
  from ex_u obtain U where u: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) X U" by (elim exE)
  have uc: "U \<in> ri_config_carrier J (L(j := Some K)) T" by (rule ri_world_action_target, fact u)
  have ex_v: "\<exists>V. ri_world_action G H T J L f g Y V" by (rule ri_world_action_total, fact ib, fact yc)
  from ex_v obtain V where v: "ri_world_action G H T J L f g Y V" by (elim exE)
  have ex_z: "\<exists>Z. ri_handle_seal J L T j K U Z" by (rule ri_handle_seal_total, fact j, fact uc)
  from ex_z obtain Z where z: "ri_handle_seal J L T j K U Z" by (elim exE)
  have eq: "V = Z" by (rule ri_seal_world_naturality, fact y, fact u, fact v, fact z)
  have zv: "ri_handle_seal J L T j K U V" by (fact z[unfolded eq[symmetric]])
  show ?thesis by (rule exI[where x=Y], rule exI[where x=U], rule exI[where x=V],
      rule conjI, fact y, rule conjI, fact u, rule conjI, fact v, fact zv)
qed

text \<open>Seal descends all the way to the handle residual class.
The existential opening does not make this operation nondeterministic:
ri_seal_open_equal identifies every possible result.\<close>
definition ri_handle_res_seal :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  'd ri_kind \<Rightarrow> 'd ri_handle_res_class_type \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_handle_res_seal G H T K C Y \<longleftrightarrow>
    C \<in> ri_handle_res_carrier G H T K \<and>
    (\<exists>a X. ri_handle_res_open G H T K C a X \<and> ri_handle_seal G H T a K X Y)"

lemma ri_handle_res_seal_target:
  assumes s: "ri_handle_res_seal G H T K C Y"
  shows "Y \<in> ri_config_carrier G H T"
proof -
  from s obtain a X where seal: "ri_handle_seal G H T a K X Y"
    unfolding ri_handle_res_seal_def by (elim conjE exE)
  show ?thesis by (rule ri_handle_seal_target, fact seal)
qed

lemma ri_handle_res_seal_unique:
  assumes s: "ri_handle_res_seal G H T K C Y" and t: "ri_handle_res_seal G H T K C Z"
  shows "Y = Z"
proof -
  from s obtain a X where carrier: "C \<in> ri_handle_res_carrier G H T K"
    and ox: "ri_handle_res_open G H T K C a X" and sx: "ri_handle_seal G H T a K X Y"
    unfolding ri_handle_res_seal_def by (elim conjE exE)
  from t obtain b U where ou: "ri_handle_res_open G H T K C b U" and su: "ri_handle_seal G H T b K U Z"
    unfolding ri_handle_res_seal_def by (elim conjE exE)
  show ?thesis by (rule ri_seal_open_equal, fact carrier, fact ox, fact ou, fact sx, fact su)
qed

lemma ri_handle_res_seal_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes carrier: "C \<in> ri_handle_res_carrier G H T K"
  shows "\<exists>!Y. ri_handle_res_seal G H T K C Y"
proof -
  from carrier obtain a X where a: "a \<notin> dom H" and x: "X \<in> ri_config_carrier G (H(a := Some K)) T"
    and eq: "C = ri_handle_res_class G H T K a X"
    unfolding ri_handle_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ox: "ri_handle_res_open G H T K C a X" unfolding eq ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact a, fact x)
  have ex: "\<exists>Y. ri_handle_seal G H T a K X Y" by (rule ri_handle_seal_total, fact a, fact x)
  from ex obtain Y where y: "ri_handle_seal G H T a K X Y" by (elim exE)
  have s: "ri_handle_res_seal G H T K C Y" unfolding ri_handle_res_seal_def
    by (rule conjI, fact carrier, rule exI[where x=a], rule exI[where x=X], rule conjI, fact ox, fact y)
  show ?thesis
  proof (rule ex1I[where a=Y], fact s)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_handle_res_seal G H T K C Z"
    show "Z = Y" by (rule ri_handle_res_seal_unique, fact z, fact s)
  qed
qed

lemma ri_handle_res_seal_open:
  assumes s: "ri_handle_res_seal G H T K C Y"
    and open_at: "ri_handle_res_open G H T K C a X"
  shows "ri_handle_seal G H T a K X Y"
proof -
  from s obtain b U where carrier: "C \<in> ri_handle_res_carrier G H T K"
    and ou: "ri_handle_res_open G H T K C b U" and su: "ri_handle_seal G H T b K U Y"
    unfolding ri_handle_res_seal_def by (elim conjE exE)
  from carrier obtain c P where eq: "C = ri_handle_res_class G H T K c P"
    unfolding ri_handle_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have al: "ri_handle_res_alpha G H T K c P a X" by (fact open_at[unfolded eq ri_handle_res_open_rep])
  have a: "a \<notin> dom H" by (rule ri_handle_res_alpha_parts(2), fact al)
  have x: "X \<in> ri_config_carrier G (H(a := Some K)) T" by (rule ri_handle_res_alpha_target, fact al)
  have ex: "\<exists>Z. ri_handle_seal G H T a K X Z" by (rule ri_handle_seal_total, fact a, fact x)
  from ex obtain Z where z: "ri_handle_seal G H T a K X Z" by (elim exE)
  have same: "Y = Z" by (rule ri_seal_open_equal, fact carrier, fact ou, fact open_at, fact su, fact z)
  show ?thesis by (fact z[unfolded same[symmetric]])
qed


section \<open>Promotion Extension Naturality\<close>

(* Source theory: RI_Promotion_Extension_Naturality (v1.1.0). Original body follows. *)

text \<open>First treat the fixed-coordinate square when the public
coordinate avoids the enlarged public context. Use the representative
from the actual extension graph, and normalize only the unused handle
coordinate on both public-side worlds.\<close>
lemma ri_prom_extension_fixed:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prom: "ri_promotion G H T n h K X Y"
    and ext_han: "ri_public_extension G (H(h := Some K)) T J Y V"
    and ext_pub: "ri_public_extension (G(n := Some K)) H T (J(n := Some K)) X U"
    and prom_after: "ri_promotion J H T n h K U Z"
  shows "V = Z"
proof -
  have n: "n \<notin> dom G" by (fact prom[unfolded ri_promotion_def, THEN conjunct1])
  have h: "h \<notin> dom H" by (fact prom[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have nj: "n \<notin> dom J" by (fact prom_after[unfolded ri_promotion_def, THEN conjunct1])
  have ext: "ri_ctx_extends G J" by (fact ext_han[unfolded ri_public_extension_def, THEN conjunct1])
  have fj: "finite (dom J)" by (fact ext_han[unfolded ri_public_extension_def, THEN conjunct2, THEN conjunct1])
  from ext_pub obtain c P where e: "ri_ctx_extends (G(n := Some K)) (J(n := Some K))"
    and fin: "finite (dom (J(n := Some K)))"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and chart: "ri_chart_ok (J(n := Some K)) H c"
    and x: "X = ri_config_class (G(n := Some K)) H T c P"
    and u: "U = ri_config_class (J(n := Some K)) H T c P"
    unfolding ri_public_extension_def by (elim conjE exE)
  let ?d = "c(h := n)"
  have dc: "?d h = n" by (rule fun_upd_same)
  have jp: "ri_config_rep (J(n := Some K)) H T c P"
    by (rule ri_config_public_rep, fact cp, fact e, fact fin, fact chart)
  have orb_g: "ri_config_orbit (G(n := Some K)) H T c P ?d P"
    by (rule ri_prom_normalize, fact cp, fact h)
  have orb_j: "ri_config_orbit (J(n := Some K)) H T c P ?d P"
    by (rule ri_prom_normalize, fact jp, fact h)
  have gp: "ri_config_rep (G(n := Some K)) H T ?d P" by (rule ri_config_orbit_rep(2), fact orb_g)
  have jdp: "ri_config_rep (J(n := Some K)) H T ?d P" by (rule ri_config_orbit_rep(2), fact orb_j)
  have xeq: "ri_config_class (G(n := Some K)) H T c P = ri_config_class (G(n := Some K)) H T ?d P"
    by (rule ri_config_class_eq[THEN iffD2], fact cp, fact gp, fact orb_g)
  have ueq: "ri_config_class (J(n := Some K)) H T c P = ri_config_class (J(n := Some K)) H T ?d P"
    by (rule ri_config_class_eq[THEN iffD2], fact jp, fact jdp, fact orb_j)
  have x_at: "X = ri_config_class (G(n := Some K)) H T ?d P" by (rule trans, fact x, fact xeq)
  have u_at: "U = ri_config_class (J(n := Some K)) H T ?d P" by (rule trans, fact u, fact ueq)
  have y: "Y = ri_config_class G (H(h := Some K)) T ?d P"
    by (rule ri_promotion_rep, fact prom, fact gp, fact dc, fact x_at)
  have z: "Z = ri_config_class J (H(h := Some K)) T ?d P"
    by (rule ri_promotion_rep, fact prom_after, fact jdp, fact dc, fact u_at)
  have hp: "ri_config_rep G (H(h := Some K)) T ?d P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact n, fact h, fact dc, fact gp)
  have hj: "ri_config_rep J (H(h := Some K)) T ?d P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nj, fact h, fact dc, fact jdp)
  have hc: "ri_chart_ok J (H(h := Some K)) ?d" by (rule ri_config_rep_chart, fact hj)
  have graph: "ri_public_extension G (H(h := Some K)) T J Y Z"
    unfolding y z ri_public_extension_def
    by (rule conjI, fact ext, rule conjI, fact fj,
        rule exI[where x="?d"], rule exI[where x=P], rule conjI, fact hp,
        rule conjI, fact hc, rule conjI, rule refl, rule refl)
  show ?thesis by (rule ri_public_extension_unique, fact ext_han, fact graph)
qed

text \<open>FV157 (B.96), including n in dom J. Refresh the public
coordinate to m first. The intermediate promotion is the same old
handle-world configuration by (B.98), then the fixed-coordinate square
applies. Every edge is an actual graph already proved total on its
proper carrier.\<close>
lemma ri_promotion_extension_naturality:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prom: "ri_promotion G H T n h K X Y"
    and renamed_act: "ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id X U"
    and ext_han: "ri_public_extension G (H(h := Some K)) T J Y V"
    and ext_pub: "ri_public_extension (G(m := Some K)) H T (J(m := Some K)) U Z"
    and prom_after: "ri_promotion J H T m h K Z R"
  shows "V = R"
proof -
  have h: "h \<notin> dom H" by (fact prom[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have mj: "m \<notin> dom J" by (fact prom_after[unfolded ri_promotion_def, THEN conjunct1])
  have ext: "ri_ctx_extends G J" by (fact ext_han[unfolded ri_public_extension_def, THEN conjunct1])
  have sub: "dom G \<subseteq> dom J" by (rule ri_ctx_extension_domain, fact ext)
  have mg: "m \<notin> dom G"
  proof
    assume mem: "m \<in> dom G"
    have bad: "m \<in> dom J" by (rule subsetD, fact sub, fact mem)
    from mj bad show False by contradiction
  qed
  have uc: "U \<in> ri_config_carrier (G(m := Some K)) H T"
    by (rule ri_world_action_target, fact renamed_act)
  have ex: "\<exists>B. ri_promotion G H T m h K U B"
    by (rule ri_promotion_total, fact mg, fact h, fact uc)
  from ex obtain B where b: "ri_promotion G H T m h K U B" by (elim exE)
  have yc: "Y \<in> ri_config_carrier G (H(h := Some K)) T"
    by (rule ri_promotion_carriers(2), fact prom)
  have ident: "ri_world_action G (H(h := Some K)) T G (H(h := Some K)) id id Y Y"
    by (rule ri_world_action_id, fact yc)
  have pub_act: "ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (id(n := m)) id X U"
    unfolding ri_single_move_update_id[symmetric] by (fact renamed_act)
  have han_act: "ri_world_action G (H(h := Some K)) T G (H(h := Some K)) id (id(h := h)) Y Y"
    unfolding ri_id_update_self by (fact ident)
  have eq: "Y = B" by (rule ri_promotion_world_naturality, fact prom, fact pub_act, fact han_act, fact b)
  have b': "ri_promotion G H T m h K U Y" by (fact b[unfolded eq[symmetric]])
  show ?thesis by (rule ri_prom_extension_fixed, fact b', fact ext_han, fact ext_pub, fact prom_after)
qed

text \<open>Existence of the renamed public-side extension is not an
extra postulate: the context inclusion is proved on every declared row.\<close>
lemma ri_ctx_extends_update_fresh:
  assumes e: "ri_ctx_extends G J" and n: "n \<notin> dom J"
  shows "ri_ctx_extends (G(n := Some K)) (J(n := Some K))"
proof (unfold ri_ctx_extends_def, intro allI impI)
  fix a L
  assume row: "(G(n := Some K)) a = Some L"
  show "(J(n := Some K)) a = Some L"
  proof (cases "a = n")
    case True
    show ?thesis unfolding True fun_upd_same by (fact row[unfolded True fun_upd_same])
  next
    case False
    have old: "G a = Some L" using row False by simp
    have new_row: "J a = Some L" by (rule ri_ctx_extends_at, fact e, fact old)
    show ?thesis using new_row False by simp
  qed
qed

text \<open>Non-vacuity of the full square, even if the original n is
among the new public declarations. The renamed coordinate m is any
fresh name in the enlarged public world.\<close>
lemma ri_promotion_extension_square_total:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes x: "X \<in> ri_config_carrier (G(n := Some K)) H T"
    and n: "n \<notin> dom G" and h: "h \<notin> dom H"
    and ext: "ri_ctx_extends G J" and fin: "finite (dom J)" and m: "m \<notin> dom J"
  shows "\<exists>Y U Z V. ri_promotion G H T n h K X Y \<and>
    ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id X U \<and>
    ri_public_extension G (H(h := Some K)) T J Y V \<and>
    ri_public_extension (G(m := Some K)) H T (J(m := Some K)) U Z \<and>
    ri_promotion J H T m h K Z V"
proof -
  have sub: "dom G \<subseteq> dom J" by (rule ri_ctx_extension_domain, fact ext)
  have mg: "m \<notin> dom G"
  proof
    assume mem: "m \<in> dom G"
    have bad: "m \<in> dom J" by (rule subsetD, fact sub, fact mem)
    from m bad show False by contradiction
  qed
  have ex_y: "\<exists>Y. ri_promotion G H T n h K X Y"
    by (rule ri_promotion_total, fact n, fact h, fact x)
  from ex_y obtain Y where y: "ri_promotion G H T n h K X Y" by (elim exE)
  have yc: "Y \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_promotion_carriers(2), fact y)
  have ex_u: "\<exists>U. ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id X U"
    by (rule ri_world_action_total, rule ri_name_res_iso, fact n, fact mg, fact x)
  from ex_u obtain U where u: "ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id X U" by (elim exE)
  have uc: "U \<in> ri_config_carrier (G(m := Some K)) H T" by (rule ri_world_action_target, fact u)
  have ex_v: "\<exists>V. ri_public_extension G (H(h := Some K)) T J Y V"
    by (rule ri_public_extension_total, fact yc, fact ext, fact fin)
  from ex_v obtain V where v: "ri_public_extension G (H(h := Some K)) T J Y V" by (elim exE)
  have e: "ri_ctx_extends (G(m := Some K)) (J(m := Some K))" by (rule ri_ctx_extends_update_fresh, fact ext, fact m)
  have fj: "finite (dom (J(m := Some K)))" by (rule ri_ctx_update_finite, fact fin)
  have ex_z: "\<exists>Z. ri_public_extension (G(m := Some K)) H T (J(m := Some K)) U Z"
    by (rule ri_public_extension_total, fact uc, fact e, fact fj)
  from ex_z obtain Z where z: "ri_public_extension (G(m := Some K)) H T (J(m := Some K)) U Z" by (elim exE)
  have zc: "Z \<in> ri_config_carrier (J(m := Some K)) H T" by (rule ri_public_extension_target, fact z)
  have ex_r: "\<exists>R. ri_promotion J H T m h K Z R"
    by (rule ri_promotion_total, fact m, fact h, fact zc)
  from ex_r obtain R where r: "ri_promotion J H T m h K Z R" by (elim exE)
  have eq: "V = R" by (rule ri_promotion_extension_naturality, fact y, fact u, fact v, fact z, fact r)
  have rv: "ri_promotion J H T m h K Z V" by (fact r[unfolded eq[symmetric]])
  show ?thesis by (rule exI[where x=Y], rule exI[where x=U], rule exI[where x=Z], rule exI[where x=V],
      rule conjI, fact y, rule conjI, fact u, rule conjI, fact v, rule conjI, fact z, fact rv)
qed


section \<open>Residual World Extension\<close>

(* Source theory: RI_Residual_World_Extension (v1.1.0). Original body follows. *)

text \<open>Extend a declaration-preserving map on its actual domain, not
on the entire atom sort. The new source and target coordinates are fresh
only in the respective base contexts.\<close>
lemma ri_res_update_bij:
  assumes bij: "bij_betw f A B" and a: "a \<notin> A" and b: "b \<notin> B"
  shows "bij_betw (f(a := b)) (insert a A) (insert b B)"
proof -
  have im: "f ` A = B" by (fact bij[unfolded bij_betw_def, THEN conjunct2])
  have inj: "inj_on f A" by (fact bij[unfolded bij_betw_def, THEN conjunct1])
  have old: "(f(a := b)) ` A = f ` A"
  proof (rule image_cong, rule refl)
    fix x assume x: "x \<in> A"
    have ne: "x \<noteq> a" using x a by auto
    show "(f(a := b)) x = f x" using ne by simp
  qed
  have old_image: "\<And>x. x \<in> A \<Longrightarrow> f x \<in> B"
  proof -
    fix x assume xA: "x \<in> A"
    have xm: "f x \<in> f ` A" by (rule imageI, fact xA)
    show "f x \<in> B" by (fact xm[unfolded im])
  qed
  have new_inj: "inj_on (f(a := b)) (insert a A)"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> insert a A" and y: "y \<in> insert a A"
      and eq: "(f(a := b)) x = (f(a := b)) y"
    show "x = y"
    proof (cases "x = a")
      case True
      note xa = True
      show ?thesis
      proof (cases "y = a")
        case True
        show ?thesis unfolding xa True by (rule refl)
      next
        case False
        have ym: "y \<in> A" using y False by auto
        have fy: "f y \<in> B" by (rule old_image, fact ym)
        have same: "b = f y" using eq xa False by simp
        have bad: "b \<in> B" by (fact fy[unfolded same[symmetric]])
        from b bad show ?thesis by contradiction
      qed
    next
      case False
      note xa = False
      have xm: "x \<in> A" using x xa by auto
      show ?thesis
      proof (cases "y = a")
        case True
        have fx: "f x \<in> B" by (rule old_image, fact xm)
        have same: "f x = b" using eq xa True by simp
        have bad: "b \<in> B" by (fact fx[unfolded same])
        from b bad show ?thesis by contradiction
      next
        case False
        have ym: "y \<in> A" using y False by auto
        have same: "f x = f y" using eq xa False by simp
        show ?thesis by (rule inj_onD, fact inj, fact same, fact xm, fact ym)
      qed
    qed
  qed
  show ?thesis unfolding bij_betw_def
    by (rule conjI, fact new_inj, simp only: image_insert fun_upd_same old im)
qed

lemma ri_res_update_decls:
  assumes bij: "bij_betw f (dom C) (dom E)"
    and decl: "\<forall>x\<in>dom C. E (f x) = C x"
    and a: "a \<notin> dom C" and b: "b \<notin> dom E"
  shows "\<forall>x\<in>dom (C(a := Some K)). (E(b := Some K)) ((f(a := b)) x) = (C(a := Some K)) x"
  unfolding ri_scope_dom_update
proof (rule ballI)
  fix x assume x: "x \<in> insert a (dom C)"
  show "(E(b := Some K)) ((f(a := b)) x) = (C(a := Some K)) x"
  proof (cases "x = a")
    case True
    show ?thesis unfolding True by (simp only: fun_upd_same)
  next
    case False
    have xd: "x \<in> dom C" using x False by auto
    have im: "f ` dom C = dom E" by (fact bij[unfolded bij_betw_def, THEN conjunct2])
    have fx_image: "f x \<in> f ` dom C" by (rule imageI, fact xd)
    have fx: "f x \<in> dom E" by (fact fx_image[unfolded im])
    have ne: "f x \<noteq> b" using fx b by auto
    have row: "E (f x) = C x" by (rule bspec, fact decl, fact xd)
    show ?thesis using False ne row by simp
  qed
qed

lemma ri_world_iso_public_update:
  assumes iso: "ri_world_iso G H J L f g" and a: "a \<notin> dom G" and b: "b \<notin> dom J"
  shows "ri_world_iso (G(a := Some K)) H (J(b := Some K)) L (f(a := b)) g"
  unfolding ri_world_iso_def
proof (intro conjI)
  show "bij_betw (f(a := b)) (dom (G(a := Some K))) (dom (J(b := Some K)))"
    unfolding ri_scope_dom_update by (rule ri_res_update_bij, rule ri_world_iso_parts(1), fact iso, fact a, fact b)
  show "bij_betw g (dom H) (dom L)" by (rule ri_world_iso_parts(2), fact iso)
  show "\<forall>x\<in>dom (G(a := Some K)). (J(b := Some K)) ((f(a := b)) x) = (G(a := Some K)) x"
    by (rule ri_res_update_decls, rule ri_world_iso_parts(1), fact iso, rule ri_world_iso_parts(3), fact iso, fact a, fact b)
  show "\<forall>x\<in>dom H. L (g x) = H x" by (rule ri_world_iso_parts(4), fact iso)
qed

lemma ri_world_iso_handle_update:
  assumes iso: "ri_world_iso G H J L f g" and a: "a \<notin> dom H" and b: "b \<notin> dom L"
  shows "ri_world_iso G (H(a := Some K)) J (L(b := Some K)) f (g(a := b))"
  unfolding ri_world_iso_def
proof (intro conjI)
  show "bij_betw f (dom G) (dom J)" by (rule ri_world_iso_parts(1), fact iso)
  show "bij_betw (g(a := b)) (dom (H(a := Some K))) (dom (L(b := Some K)))"
    unfolding ri_scope_dom_update by (rule ri_res_update_bij, rule ri_world_iso_parts(2), fact iso, fact a, fact b)
  show "\<forall>x\<in>dom G. J (f x) = G x" by (rule ri_world_iso_parts(3), fact iso)
  show "\<forall>x\<in>dom (H(a := Some K)). (L(b := Some K)) ((g(a := b)) x) = (H(a := Some K)) x"
    by (rule ri_res_update_decls, rule ri_world_iso_parts(2), fact iso, rule ri_world_iso_parts(4), fact iso, fact a, fact b)
qed

lemma ri_res_update_square:
  assumes im: "f ` A = B" and aa: "a \<notin> A" and aa': "a' \<notin> A"
    and bb: "b \<notin> B" and bb': "b' \<notin> B" and xx: "x \<in> insert a' A"
  shows "(ri_single_move b b' \<circ> ((f(a := b)) \<circ> ri_single_move a' a)) x = (f(a' := b')) x"
proof (cases "x = a'")
  case True
  show ?thesis unfolding True by (simp only: comp_apply ri_single_move_at fun_upd_same)
next
  case False
  have xA: "x \<in> A" using xx False by auto
  have ne: "x \<noteq> a" using xA aa by auto
  have fx: "f x \<in> B" using xA im by auto
  have fb: "f x \<noteq> b" using fx bb by auto
  show ?thesis using False ne fb by (simp add: ri_single_move_def)
qed

lemma ri_world_action_source:
  assumes act: "ri_world_action G H T J L f g X Y"
  shows "X \<in> ri_config_carrier G H T"
proof -
  have rev_act: "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Y X"
    by (rule ri_world_action_inverse, fact act)
  show ?thesis by (rule ri_world_action_target, fact rev_act)
qed

lemma ri_config_carrier_world:
  assumes mem: "X \<in> ri_config_carrier G H T"
  shows "ri_world_wf G H T"
proof -
  from mem obtain c P where cp: "ri_config_rep G H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  show ?thesis by (rule ri_config_rep_world, fact cp)
qed


lemma ri_res_update_inverse_on:
  assumes bij: "bij_betw f A B" and a: "a \<notin> A" and b: "b \<notin> B"
    and x: "x \<in> insert b B"
  shows "inv_into (insert a A) (f(a := b)) x = ((inv_into A f)(b := a)) x"
proof -
  have new_bij: "bij_betw (f(a := b)) (insert a A) (insert b B)"
    by (rule ri_res_update_bij, fact bij, fact a, fact b)
  have new_inj: "inj_on (f(a := b)) (insert a A)" by (fact new_bij[unfolded bij_betw_def, THEN conjunct1])
  show ?thesis
  proof (cases "x = b")
    case True
    have at: "inv_into (insert a A) (f(a := b)) ((f(a := b)) a) = a"
      by (rule inv_into_f_f, fact new_inj, rule insertI1)
    show ?thesis unfolding True fun_upd_same by (fact at[unfolded fun_upd_same])
  next
    case False
    have xb: "x \<in> B" using x False by auto
    have im: "f ` A = B" by (fact bij[unfolded bij_betw_def, THEN conjunct2])
    have inj: "inj_on f A" by (fact bij[unfolded bij_betw_def, THEN conjunct1])
    have xim: "x \<in> f ` A" by (fact xb[unfolded im[symmetric]])
    from xim obtain y where y: "y \<in> A" and xy: "x = f y" by (elim imageE)
    have ya: "y \<noteq> a" using y a by auto
    have upd: "(f(a := b)) y = f y" using ya by simp
    have at: "inv_into (insert a A) (f(a := b)) ((f(a := b)) y) = y"
      by (rule inv_into_f_f, fact new_inj, rule insertI2, fact y)
    have lhs: "inv_into (insert a A) (f(a := b)) x = y"
      unfolding xy by (fact at[unfolded upd])
    have rhs0: "inv_into A f (f y) = y" by (rule inv_into_f_f, fact inj, fact y)
    have rhs_base: "inv_into A f x = y" unfolding xy by (fact rhs0)
    have rhs: "((inv_into A f)(b := a)) x = y" using False rhs_base by simp
    show ?thesis by (rule trans, fact lhs, fact rhs[symmetric])
  qed
qed

end
