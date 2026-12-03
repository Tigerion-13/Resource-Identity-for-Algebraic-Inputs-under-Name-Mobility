theory RI_Promotion_Binding_Square
  imports RI_Promotion_Demand_Lifting
begin

lemma ri_prom_distinct_updates:
  assumes distinct_at: "a \<noteq> b"
  shows "(F(a := v))(b := w) = (F(b := w))(a := v)"
  by (rule ext) (auto simp: fun_upd_def distinct_at)

lemma ri_prom_move_fixed:
  assumes distinct_at: "n \<noteq> a"
  shows "(ri_single_move a b)(n := n) = ri_single_move a b"
  by (rule ext) (auto simp: fun_upd_def ri_single_move_def distinct_at)

lemma ri_prom_identity_update:
  "(id(a := a)) = id"
  by (rule ext) (auto simp: fun_upd_def)

text \<open>Both extended actions are constructed from the same base
isomorphism. Naturality then identifies the prescribed promoted body,
in either direction. No global injectivity of coordinate maps is used.\<close>
lemma ri_prom_extended_action_iff:
  fixes G J :: "'d::fs ri_nctx"
  assumes iso_at: "ri_world_iso G H J L f g"
    and left_at: "ri_promotion G H T n h K X U"
    and right_at: "ri_promotion J L T n h K Y V"
  shows "ri_world_action (G(n := Some K)) H T (J(n := Some K)) L (f(n := n)) g X Y \<longleftrightarrow>
    ri_world_action G (H(h := Some K)) T J (L(h := Some K)) f (g(h := h)) U V"
proof -
  have ng: "n \<notin> dom G" by (fact left_at[unfolded ri_promotion_def, THEN conjunct1])
  have nj: "n \<notin> dom J" by (fact right_at[unfolded ri_promotion_def, THEN conjunct1])
  have hh: "h \<notin> dom H" by (fact left_at[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have hl: "h \<notin> dom L" by (fact right_at[unfolded ri_promotion_def, THEN conjunct2, THEN conjunct1])
  have pub_iso: "ri_world_iso (G(n := Some K)) H (J(n := Some K)) L (f(n := n)) g"
    by (rule ri_world_iso_public_update, fact iso_at, fact ng, fact nj)
  have han_iso: "ri_world_iso G (H(h := Some K)) J (L(h := Some K)) f (g(h := h))"
    by (rule ri_world_iso_handle_update, fact iso_at, fact hh, fact hl)
  show ?thesis
  proof (rule iffI)
    assume pub_act: "ri_world_action (G(n := Some K)) H T (J(n := Some K)) L (f(n := n)) g X Y"
    have ex_at: "\<exists>Z. ri_world_action G (H(h := Some K)) T J (L(h := Some K)) f (g(h := h)) U Z"
      by (rule ri_world_action_total, fact han_iso, rule ri_promotion_carriers(2), fact left_at)
    from ex_at obtain Z where han_act: "ri_world_action G (H(h := Some K)) T J (L(h := Some K)) f (g(h := h)) U Z" by (elim exE)
    have eq_at: "Z = V" by (rule ri_promotion_world_naturality, fact left_at, fact pub_act, fact han_act, fact right_at)
    show "ri_world_action G (H(h := Some K)) T J (L(h := Some K)) f (g(h := h)) U V" by (fact han_act[unfolded eq_at])
  next
    assume han_act: "ri_world_action G (H(h := Some K)) T J (L(h := Some K)) f (g(h := h)) U V"
    have ex_at: "\<exists>Z. ri_world_action (G(n := Some K)) H T (J(n := Some K)) L (f(n := n)) g X Z"
      by (rule ri_world_action_total, fact pub_iso, rule ri_promotion_carriers(1), fact left_at)
    from ex_at obtain Z where pub_act: "ri_world_action (G(n := Some K)) H T (J(n := Some K)) L (f(n := n)) g X Z" by (elim exE)
    have ex_prom: "\<exists>W. ri_promotion J L T n h K Z W"
      by (rule ri_promotion_total, fact nj, fact hl, rule ri_world_action_target, fact pub_act)
    from ex_prom obtain W where z_prom: "ri_promotion J L T n h K Z W" by (elim exE)
    have eq_at: "V = W" by (rule ri_promotion_world_naturality, fact left_at, fact pub_act, fact han_act, fact z_prom)
    have z_at: "ri_promotion J L T n h K Z V" by (fact z_prom[unfolded eq_at[symmetric]])
    have body_eq: "Z = Y" by (rule ri_promotion_injective, fact z_at, fact right_at)
    show "ri_world_action (G(n := Some K)) H T (J(n := Some K)) L (f(n := n)) g X Y" by (fact pub_act[unfolded body_eq])
  qed
qed

end
