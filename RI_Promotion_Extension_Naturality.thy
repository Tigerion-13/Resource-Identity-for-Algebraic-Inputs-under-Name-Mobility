theory RI_Promotion_Extension_Naturality
  imports RI_Seal_World_Naturality
begin

text \<open>First treat the fixed-coordinate square when the public
coordinate avoids the enlarged public context. Use the representative
from the actual extension graph, and normalize only the unused handle
coordinate on both public-side worlds.\<close>
lemma ri_prom_extension_fixed:
  fixes G J :: "'d::fs ri_nctx"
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
  fixes G J :: "'d::fs ri_nctx"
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
  fixes G J :: "'d::fs ri_nctx"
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

end
