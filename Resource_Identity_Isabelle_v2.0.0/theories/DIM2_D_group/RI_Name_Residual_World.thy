theory RI_Name_Residual_World
  imports RI_Residual_World_Extension
begin

lemma ri_name_res_world_alpha_square:
  assumes iso: "ri_world_iso G H J L f g"
    and left_alpha: "ri_name_res_alpha G H T K a2 X2 a X"
    and middle: "ri_world_action (G(a := Some K)) H T (J(b := Some K)) L (f(a := b)) g X Y"
    and right_alpha: "ri_name_res_alpha J L T K b Y b2 Y2"
  shows "ri_world_action (G(a2 := Some K)) H T (J(b2 := Some K)) L (f(a2 := b2)) g X2 Y2"
proof -
  have first: "ri_world_action (G(a2 := Some K)) H T (G(a := Some K)) H (ri_single_move a2 a) id X2 X" by (rule ri_name_res_alpha_parts(3), fact left_alpha)
  have last: "ri_world_action (J(b := Some K)) L T (J(b2 := Some K)) L (ri_single_move b b2) id Y Y2" by (rule ri_name_res_alpha_parts(3), fact right_alpha)
  have mid: "ri_world_action (G(a2 := Some K)) H T (J(b := Some K)) L ((f(a := b)) \<circ> ri_single_move a2 a) (g \<circ> id) X2 Y"
    by (rule ri_world_action_comp, fact first, fact middle)
  have all_act: "ri_world_action (G(a2 := Some K)) H T (J(b2 := Some K)) L (ri_single_move b b2 \<circ> ((f(a := b)) \<circ> ri_single_move a2 a)) (id \<circ> (g \<circ> id)) X2 Y2"
    by (rule ri_world_action_comp, fact mid, fact last)
  have a2: "a2 \<notin> dom G" by (rule ri_name_res_alpha_parts(1), fact left_alpha)
  have a: "a \<notin> dom G" by (rule ri_name_res_alpha_parts(2), fact left_alpha)
  have b: "b \<notin> dom J" by (rule ri_name_res_alpha_parts(1), fact right_alpha)
  have b2: "b2 \<notin> dom J" by (rule ri_name_res_alpha_parts(2), fact right_alpha)
  have ie: "ri_world_iso (G(a2 := Some K)) H (J(b2 := Some K)) L (f(a2 := b2)) g" by (rule ri_world_iso_public_update, fact iso, fact a2, fact b2)
  have im: "f ` dom G = dom J" by (fact ri_world_iso_parts(1)[OF iso, unfolded bij_betw_def, THEN conjunct2])
  have eq: "\<And>x. x \<in> dom (G(a2 := Some K)) \<Longrightarrow> (ri_single_move b b2 \<circ> ((f(a := b)) \<circ> ri_single_move a2 a)) x = (f(a2 := b2)) x"
  proof -
    fix x :: ri_name
    assume xd: "x \<in> dom (G(a2 := Some K))"
    have xi: "x \<in> insert a2 (dom G)" by (fact xd[unfolded ri_scope_dom_update])
    show "(ri_single_move b b2 \<circ> ((f(a := b)) \<circ> ri_single_move a2 a)) x = (f(a2 := b2)) x"
      by (rule ri_res_update_square[where A="dom G" and B="dom J"], fact im, fact a, fact a2, fact b, fact b2, fact xi)
  qed
  show ?thesis
    by (rule ri_world_action_agree, fact all_act, fact ie, rule eq, assumption, simp only: comp_apply id_apply)
qed

text \<open>Opening data determine the same residual class, independently
of the chosen fresh coordinate.\<close>
lemma ri_name_res_open_data:
  assumes carr: "C \<in> ri_name_res_carrier G H T K" and op: "ri_name_res_open G H T K C a X"
  shows "a \<notin> dom G" "X \<in> ri_config_carrier (G(a := Some K)) H T" "C = ri_name_res_class G H T K a X"
proof -
  from carr obtain z Z where z: "z \<notin> dom G" and Z: "Z \<in> ri_config_carrier (G(z := Some K)) H T"
    and C: "C = ri_name_res_class G H T K z Z"
    unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have al: "ri_name_res_alpha G H T K z Z a X" by (fact op[unfolded C ri_name_res_open_rep])
  show a: "a \<notin> dom G" by (rule ri_name_res_alpha_parts(2), fact al)
  show X: "X \<in> ri_config_carrier (G(a := Some K)) H T" by (rule ri_name_res_alpha_target, fact al)
  have eq: "ri_name_res_class G H T K z Z = ri_name_res_class G H T K a X"
    by (rule ri_name_res_class_eq[THEN iffD2], fact z, fact Z, fact a, fact X, fact al)
  show "C = ri_name_res_class G H T K a X" by (rule trans, fact C, fact eq)
qed

lemma ri_name_res_carrier_intro:
  assumes a: "a \<notin> dom G" and X: "X \<in> ri_config_carrier (G(a := Some K)) H T"
  shows "(ri_name_res_class G H T K a X) \<in> ri_name_res_carrier G H T K"
  unfolding ri_name_res_carrier_def mem_Collect_eq
  by (rule exI[where x=a], rule exI[where x=X], rule conjI, fact a, rule conjI, fact X, rule refl)

lemma ri_name_res_open_self:
  assumes a: "a \<notin> dom G" and X: "X \<in> ri_config_carrier (G(a := Some K)) H T"
  shows "ri_name_res_open G H T K (ri_name_res_class G H T K a X) a X"
  unfolding ri_name_res_open_rep by (rule ri_name_res_alpha_refl, fact a, fact X)

text \<open>Transport of a residual class is witnessed by actual world
action between two openings. All openings are interchangeable by the
proved alpha square.\<close>
definition ri_name_res_world :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> (ri_name \<Rightarrow> ri_name) \<Rightarrow> (ri_handle \<Rightarrow> ri_handle) \<Rightarrow>
    'd ri_kind \<Rightarrow> 'd ri_name_res_class_type \<Rightarrow> 'd ri_name_res_class_type \<Rightarrow> bool" where
  "ri_name_res_world G H T J L f g K C D \<longleftrightarrow>
    ri_world_iso G H J L f g \<and> C \<in> ri_name_res_carrier G H T K \<and> D \<in> ri_name_res_carrier J L T K \<and>
    (\<exists>a b X Y. ri_name_res_open G H T K C a X \<and> ri_name_res_open J L T K D b Y \<and> ri_world_action (G(a := Some K)) H T (J(b := Some K)) L (f(a := b)) g X Y)"

lemma ri_name_res_world_intro:
  assumes iso: "ri_world_iso G H J L f g" and a: "a \<notin> dom G" and b: "b \<notin> dom J"
    and act: "ri_world_action (G(a := Some K)) H T (J(b := Some K)) L (f(a := b)) g X Y"
  shows "ri_name_res_world G H T J L f g K (ri_name_res_class G H T K a X) (ri_name_res_class J L T K b Y)"
proof -
  have X: "X \<in> ri_config_carrier (G(a := Some K)) H T" by (rule ri_world_action_source, fact act)
  have Y: "Y \<in> ri_config_carrier (J(b := Some K)) L T" by (rule ri_world_action_target, fact act)
  show ?thesis unfolding ri_name_res_world_def
    by (rule conjI, fact iso, rule conjI, rule ri_name_res_carrier_intro, fact a, fact X,
        rule conjI, rule ri_name_res_carrier_intro, fact b, fact Y,
        rule exI[where x=a], rule exI[where x=b], rule exI[where x=X], rule exI[where x=Y],
        rule conjI, rule ri_name_res_open_self, fact a, fact X, rule conjI, rule ri_name_res_open_self, fact b, fact Y, fact act)
qed

lemma ri_name_res_world_open:
  assumes trans_res: "ri_name_res_world G H T J L f g K C D" and left_open: "ri_name_res_open G H T K C a2 X2"
    and right_open: "ri_name_res_open J L T K D b2 Y2"
  shows "ri_world_action (G(a2 := Some K)) H T (J(b2 := Some K)) L (f(a2 := b2)) g X2 Y2"
proof -
  from trans_res obtain a b X Y where iso: "ri_world_iso G H J L f g"
    and c: "C \<in> ri_name_res_carrier G H T K" and d: "D \<in> ri_name_res_carrier J L T K"
    and ca: "ri_name_res_open G H T K C a X" and db: "ri_name_res_open J L T K D b Y"
    and mid: "ri_world_action (G(a := Some K)) H T (J(b := Some K)) L (f(a := b)) g X Y"
    unfolding ri_name_res_world_def by (elim conjE exE)
  have ceq: "C = ri_name_res_class G H T K a2 X2" by (rule ri_name_res_open_data(3), fact c, fact left_open)
  have deq: "D = ri_name_res_class J L T K b Y" by (rule ri_name_res_open_data(3), fact d, fact db)
  have al: "ri_name_res_alpha G H T K a2 X2 a X" by (fact ca[unfolded ceq ri_name_res_open_rep])
  have ar: "ri_name_res_alpha J L T K b Y b2 Y2" by (fact right_open[unfolded deq ri_name_res_open_rep])
  show ?thesis by (rule ri_name_res_world_alpha_square, fact iso, fact al, fact mid, fact ar)
qed

lemma ri_name_res_world_total_at:
  assumes iso: "ri_world_iso G H J L f g" and c: "C \<in> ri_name_res_carrier G H T K" and b: "b \<notin> dom J"
  shows "\<exists>D. ri_name_res_world G H T J L f g K C D"
proof -
  from c obtain a X where a: "a \<notin> dom G" and X: "X \<in> ri_config_carrier (G(a := Some K)) H T"
    and C: "C = ri_name_res_class G H T K a X"
    unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ex: "\<exists>Y. ri_world_action (G(a := Some K)) H T (J(b := Some K)) L (f(a := b)) g X Y"
    by (rule ri_world_action_total, rule ri_world_iso_public_update, fact iso, fact a, fact b, fact X)
  from ex obtain Y where moved: "ri_world_action (G(a := Some K)) H T (J(b := Some K)) L (f(a := b)) g X Y" by (elim exE)
  show ?thesis unfolding C
    by (rule exI[where x="ri_name_res_class J L T K b Y"], rule ri_name_res_world_intro, fact iso, fact a, fact b, fact moved)
qed

lemma ri_name_res_world_total:
  assumes iso: "ri_world_iso G H J L f g" and c: "C \<in> ri_name_res_carrier G H T K"
  shows "\<exists>D. ri_name_res_world G H T J L f g K C D"
proof -
  from c obtain a X where X: "X \<in> ri_config_carrier (G(a := Some K)) H T"
    unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have w: "ri_world_wf (G(a := Some K)) H T" by (rule ri_config_carrier_world, fact X)
  have base: "ri_world_wf G H T" using w unfolding ri_world_wf_def ri_scope_dom_update by simp
  have target: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact base)
  have fin: "finite (atom ` dom J)" by (rule finite_imageI, rule ri_world_finite_parts(1), fact target)
  obtain b :: ri_name where b_at: "atom b \<notin> atom ` dom J" by (rule obtain_at_base[OF fin])
  have b: "b \<notin> dom J" using b_at by auto
  show ?thesis by (rule ri_name_res_world_total_at[where b=b], fact iso, fact c, fact b)
qed

lemma ri_name_res_world_unique:
  assumes ab: "ri_name_res_world G H T J L f g K C D" and ac: "ri_name_res_world G H T J L f g K C E"
  shows "D = E"
proof -
  from ab obtain a b X Y where c: "C \<in> ri_name_res_carrier G H T K" and d: "D \<in> ri_name_res_carrier J L T K"
    and ca: "ri_name_res_open G H T K C a X" and db: "ri_name_res_open J L T K D b Y"
    and mid: "ri_world_action (G(a := Some K)) H T (J(b := Some K)) L (f(a := b)) g X Y"
    unfolding ri_name_res_world_def by (elim conjE exE)
  have ec: "E \<in> ri_name_res_carrier J L T K" by (fact ac[unfolded ri_name_res_world_def, THEN conjunct2, THEN conjunct2, THEN conjunct1])
  have b: "b \<notin> dom J" by (rule ri_name_res_open_data(1), fact d, fact db)
  have ex: "\<exists>!Z. ri_name_res_open J L T K E b Z" by (rule ri_name_res_open_total_unique, fact ec, fact b)
  from ex obtain Z where ez: "ri_name_res_open J L T K E b Z" by (elim ex1E)
  have act: "ri_world_action (G(a := Some K)) H T (J(b := Some K)) L (f(a := b)) g X Z" by (rule ri_name_res_world_open, fact ac, fact ca, fact ez)
  have yz: "Y = Z" by (rule ri_world_action_unique, fact mid, fact act)
  have d_eq: "D = ri_name_res_class J L T K b Y" by (rule ri_name_res_open_data(3), fact d, fact db)
  have e_eq: "E = ri_name_res_class J L T K b Z" by (rule ri_name_res_open_data(3), fact ec, fact ez)
  show ?thesis unfolding d_eq e_eq yz by (rule refl)
qed

lemma ri_name_res_world_exists_unique:
  assumes iso: "ri_world_iso G H J L f g" and c: "C \<in> ri_name_res_carrier G H T K"
  shows "\<exists>!D. ri_name_res_world G H T J L f g K C D"
proof -
  from ri_name_res_world_total[OF iso c] obtain D where d: "ri_name_res_world G H T J L f g K C D" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=D], fact d)
    fix E assume e: "ri_name_res_world G H T J L f g K C E"
    show "E = D" by (rule ri_name_res_world_unique, fact e, fact d)
  qed
qed


lemma ri_name_res_world_inverse:
  assumes trans_res: "ri_name_res_world G H T J L f g K C D"
  shows "ri_name_res_world J L T G H (inv_into (dom G) f) (inv_into (dom H) g) K D C"
proof -
  from trans_res obtain a b X Y where iso: "ri_world_iso G H J L f g"
    and c: "C \<in> ri_name_res_carrier G H T K" and d: "D \<in> ri_name_res_carrier J L T K"
    and ca: "ri_name_res_open G H T K C a X" and db: "ri_name_res_open J L T K D b Y"
    and mid: "ri_world_action (G(a := Some K)) H T (J(b := Some K)) L (f(a := b)) g X Y"
    unfolding ri_name_res_world_def by (elim conjE exE)
  have a: "a \<notin> dom G" by (rule ri_name_res_open_data(1), fact c, fact ca)
  have b: "b \<notin> dom J" by (rule ri_name_res_open_data(1), fact d, fact db)
  have ceq: "C = ri_name_res_class G H T K a X" by (rule ri_name_res_open_data(3), fact c, fact ca)
  have deq: "D = ri_name_res_class J L T K b Y" by (rule ri_name_res_open_data(3), fact d, fact db)
  have inverse_iso: "ri_world_iso J L G H (inv_into (dom G) f) (inv_into (dom H) g)" by (rule ri_world_iso_inverse, fact iso)
  have inverse_ext: "ri_world_iso (J(b := Some K)) L (G(a := Some K)) H ((inv_into (dom G) f)(b := a)) (inv_into (dom H) g)"
    by (rule ri_world_iso_public_update, fact inverse_iso, fact b, fact a)
  have rev_act: "ri_world_action (J(b := Some K)) L T (G(a := Some K)) H (inv_into (dom (G(a := Some K))) (f(a := b))) (inv_into (dom H) g) Y X"
    by (rule ri_world_action_inverse, fact mid)
  have bij: "bij_betw f (dom G) (dom J)" by (rule ri_world_iso_parts(1), fact iso)
  have eq: "\<And>x. x \<in> dom (J(b := Some K)) \<Longrightarrow>
    inv_into (dom (G(a := Some K))) (f(a := b)) x = ((inv_into (dom G) f)(b := a)) x"
  proof -
    fix x :: ri_name
    assume xd: "x \<in> dom (J(b := Some K))"
    have xi: "x \<in> insert b (dom J)" by (fact xd[unfolded ri_scope_dom_update])
    show "inv_into (dom (G(a := Some K))) (f(a := b)) x = ((inv_into (dom G) f)(b := a)) x"
      unfolding ri_scope_dom_update
      by (rule ri_res_update_inverse_on[where A="dom G" and B="dom J"], fact bij, fact a, fact b, fact xi)
  qed
  have moved: "ri_world_action (J(b := Some K)) L T (G(a := Some K)) H ((inv_into (dom G) f)(b := a)) (inv_into (dom H) g) Y X"
    by (rule ri_world_action_agree, fact rev_act, fact inverse_ext, rule eq, assumption, rule refl)
  show ?thesis unfolding ceq deq
    by (rule ri_name_res_world_intro, fact inverse_iso, fact b, fact a, fact moved)
qed

lemma ri_name_res_world_injective:
  assumes ab: "ri_name_res_world G H T J L f g K C D" and eb: "ri_name_res_world G H T J L f g K E D"
  shows "C = E"
proof -
  have rev_c: "ri_name_res_world J L T G H (inv_into (dom G) f) (inv_into (dom H) g) K D C" by (rule ri_name_res_world_inverse, fact ab)
  have rev_e: "ri_name_res_world J L T G H (inv_into (dom G) f) (inv_into (dom H) g) K D E" by (rule ri_name_res_world_inverse, fact eb)
  show ?thesis by (rule ri_name_res_world_unique, fact rev_c, fact rev_e)
qed


lemma ri_name_res_world_surjective:
  assumes iso: "ri_world_iso G H J L f g" and d: "D \<in> ri_name_res_carrier J L T K"
  shows "\<exists>C. ri_name_res_world G H T J L f g K C D"
proof -
  from d obtain b Y where b: "b \<notin> dom J" and Y: "Y \<in> ri_config_carrier (J(b := Some K)) L T"
    and D: "D = ri_name_res_class J L T K b Y"
    unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have w: "ri_world_wf (J(b := Some K)) L T" by (rule ri_config_carrier_world, fact Y)
  have base_wf: "ri_world_wf J L T" using w unfolding ri_world_wf_def ri_scope_dom_update by simp
  have inv_iso: "ri_world_iso J L G H (inv_into (dom G) f) (inv_into (dom H) g)" by (rule ri_world_iso_inverse, fact iso)
  have src_wf: "ri_world_wf G H T" by (rule ri_world_iso_world, fact inv_iso, fact base_wf)
  have fin: "finite (atom ` dom G)" by (rule finite_imageI, rule ri_world_finite_parts(1), fact src_wf)
  obtain a :: ri_name where a_at: "atom a \<notin> atom ` dom G" by (rule obtain_at_base[OF fin])
  have a: "a \<notin> dom G" using a_at by auto
  have ex: "\<exists>X. ri_world_action (G(a := Some K)) H T (J(b := Some K)) L (f(a := b)) g X Y"
    by (rule ri_world_action_surjective, rule ri_world_iso_public_update, fact iso, fact a, fact b, fact Y)
  from ex obtain X where moved: "ri_world_action (G(a := Some K)) H T (J(b := Some K)) L (f(a := b)) g X Y" by (elim exE)
  show ?thesis unfolding D
    by (rule exI[where x="ri_name_res_class G H T K a X"], rule ri_name_res_world_intro, fact iso, fact a, fact b, fact moved)
qed

end
