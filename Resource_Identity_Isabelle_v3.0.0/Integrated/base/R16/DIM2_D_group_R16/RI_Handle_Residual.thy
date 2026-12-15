theory RI_Handle_Residual
  imports RI_Residual_Coordinates
begin

lemma ri_handle_res_iso:
  assumes a: "a \<notin> dom H" and b: "b \<notin> dom H"
  shows "ri_world_iso G (H(a := Some K)) G (H(b := Some K)) id (ri_single_move a b)"
proof -
  have bij: "bij_betw (ri_single_move a b) (dom (H(a := Some K))) (dom (H(b := Some K)))"
    unfolding ri_scope_dom_update by (rule ri_single_move_bij, fact a, fact b)
  have ident: "bij_betw id (dom G) (dom G)"
    by (simp add: bij_betw_def inj_on_def)
  have dec: "\<forall>x\<in>dom (H(a := Some K)). (H(b := Some K)) (ri_single_move a b x) = (H(a := Some K)) x"
    by (rule ri_single_move_declarations, fact a, fact b)
  have same: "\<forall>x\<in>dom G. G (id x) = G x" by (rule ballI, simp only: id_apply)
  show ?thesis unfolding ri_world_iso_def
    by (rule conjI, fact ident, rule conjI, fact bij, rule conjI, fact same, fact dec)
qed

lemma ri_handle_res_action_comp:
  assumes a: "a \<notin> dom H" and b: "b \<notin> dom H" and c: "c \<notin> dom H"
    and xy: "ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b) X Y"
    and yz: "ri_world_action G (H(b := Some K)) T G (H(c := Some K)) id (ri_single_move b c) Y Z"
  shows "ri_world_action G (H(a := Some K)) T G (H(c := Some K)) id (ri_single_move a c) X Z"
proof -
  have act: "ri_world_action G (H(a := Some K)) T G (H(c := Some K)) (id \<circ> id) (ri_single_move b c \<circ> ri_single_move a b) X Z"
    by (rule ri_world_action_comp, fact xy, fact yz)
  have iso: "ri_world_iso G (H(a := Some K)) G (H(c := Some K)) id (ri_single_move a c)" by (rule ri_handle_res_iso, fact a, fact c)
  have move: "\<And>x. x \<in> dom (H(a := Some K)) \<Longrightarrow> (ri_single_move b c \<circ> ri_single_move a b) x = ri_single_move a c x"
  proof -
    fix x :: ri_handle
    assume x_dom: "x \<in> dom (H(a := Some K))"
    have x_insert: "x \<in> insert a (dom H)"
      by (fact x_dom[unfolded ri_scope_dom_update])
    show "(ri_single_move b c \<circ> ri_single_move a b) x = ri_single_move a c x"
      by (rule ri_single_move_comp_on[where A="dom H"], fact a, fact b, fact x_insert)
  qed
  show ?thesis by (rule ri_world_action_agree, fact act, fact iso, simp only: comp_apply id_apply, rule move, assumption)
qed

text \<open>A dependent carrier: the configuration must inhabit precisely
the world extended by its own fresh binder. Alpha is the unique
base-fixing coordinate transport.\<close>
definition ri_handle_res_alpha :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_kind \<Rightarrow>
    ri_handle \<Rightarrow> 'd ri_conf_class \<Rightarrow> ri_handle \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_handle_res_alpha G H T K a X b Y \<longleftrightarrow>
    a \<notin> dom H \<and> b \<notin> dom H \<and> ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b) X Y"

lemma ri_handle_res_alpha_parts:
  assumes h: "ri_handle_res_alpha G H T K a X b Y"
  shows "a \<notin> dom H" "b \<notin> dom H" "ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b) X Y"
proof -
  show "a \<notin> dom H" by (fact h[unfolded ri_handle_res_alpha_def, THEN conjunct1])
  show "b \<notin> dom H" by (fact h[unfolded ri_handle_res_alpha_def, THEN conjunct2, THEN conjunct1])
  show "ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b) X Y" by (fact h[unfolded ri_handle_res_alpha_def, THEN conjunct2, THEN conjunct2])
qed

lemma ri_handle_res_alpha_refl:
  assumes a: "a \<notin> dom H" and x: "X \<in> ri_config_carrier G (H(a := Some K)) T"
  shows "ri_handle_res_alpha G H T K a X a X"
  unfolding ri_handle_res_alpha_def ri_single_move_id
  by (rule conjI, fact a, rule conjI, fact a, rule ri_world_action_id, fact x)

lemma ri_handle_res_alpha_trans:
  assumes xy: "ri_handle_res_alpha G H T K a X b Y" and yz: "ri_handle_res_alpha G H T K b Y c Z"
  shows "ri_handle_res_alpha G H T K a X c Z"
  unfolding ri_handle_res_alpha_def
  by (rule conjI, rule ri_handle_res_alpha_parts(1), fact xy, rule conjI, rule ri_handle_res_alpha_parts(2), fact yz,
      rule ri_handle_res_action_comp, rule ri_handle_res_alpha_parts(1), fact xy, rule ri_handle_res_alpha_parts(2), fact xy,
      rule ri_handle_res_alpha_parts(2), fact yz, rule ri_handle_res_alpha_parts(3), fact xy, rule ri_handle_res_alpha_parts(3), fact yz)

lemma ri_handle_res_alpha_source:
  assumes h: "ri_handle_res_alpha G H T K a X b Y"
  shows "X \<in> ri_config_carrier G (H(a := Some K)) T"
proof -
  have act: "ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b) X Y" by (rule ri_handle_res_alpha_parts(3), fact h)
  have inv: "ri_world_action G (H(b := Some K)) T G (H(a := Some K)) (inv_into (dom G) id) (inv_into (dom (H(a := Some K))) (ri_single_move a b)) Y X"
    by (rule ri_world_action_inverse, fact act)
  show ?thesis by (rule ri_world_action_target, fact inv)
qed

lemma ri_handle_res_alpha_target:
  assumes h: "ri_handle_res_alpha G H T K a X b Y"
  shows "Y \<in> ri_config_carrier G (H(b := Some K)) T"
  by (rule ri_world_action_target, rule ri_handle_res_alpha_parts(3), fact h)

lemma ri_handle_res_alpha_total:
  assumes a: "a \<notin> dom H" and b: "b \<notin> dom H" and x: "X \<in> ri_config_carrier G (H(a := Some K)) T"
  shows "\<exists>Y. ri_handle_res_alpha G H T K a X b Y"
proof -
  have ex: "\<exists>Y. ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b) X Y"
    by (rule ri_world_action_total, rule ri_handle_res_iso, fact a, fact b, fact x)
  from ex obtain Y where y: "ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b) X Y" by (elim exE)
  show ?thesis unfolding ri_handle_res_alpha_def by (rule exI[where x=Y], rule conjI, fact a, rule conjI, fact b, fact y)
qed

lemma ri_handle_res_alpha_unique:
  assumes xy: "ri_handle_res_alpha G H T K a X b Y" and xz: "ri_handle_res_alpha G H T K a X b Z"
  shows "Y = Z"
  by (rule ri_world_action_unique, rule ri_handle_res_alpha_parts(3), fact xy, rule ri_handle_res_alpha_parts(3), fact xz)

lemma ri_handle_res_alpha_sym:
  assumes xy: "ri_handle_res_alpha G H T K a X b Y"
  shows "ri_handle_res_alpha G H T K b Y a X"
proof -
  have ex: "\<exists>Z. ri_handle_res_alpha G H T K b Y a Z"
    by (rule ri_handle_res_alpha_total, rule ri_handle_res_alpha_parts(2), fact xy,
        rule ri_handle_res_alpha_parts(1), fact xy, rule ri_handle_res_alpha_target, fact xy)
  from ex obtain Z where yz: "ri_handle_res_alpha G H T K b Y a Z" by (elim exE)
  have xz: "ri_handle_res_alpha G H T K a X a Z" by (rule ri_handle_res_alpha_trans, fact xy, fact yz)
  have xx: "ri_handle_res_alpha G H T K a X a X" by (rule ri_handle_res_alpha_refl, rule ri_handle_res_alpha_parts(1), fact xy, rule ri_handle_res_alpha_source, fact xy)
  have eq: "Z = X" by (rule ri_handle_res_alpha_unique, fact xz, fact xx)
  show ?thesis by (fact yz[unfolded eq])
qed

type_synonym 'd ri_handle_res_class_type = "(ri_handle \<times> 'd ri_conf_class) set"

definition ri_handle_res_class :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_kind \<Rightarrow> ri_handle \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_handle_res_class_type" where
  "ri_handle_res_class G H T K a X = {(b,Y). ri_handle_res_alpha G H T K a X b Y}"

definition ri_handle_res_carrier :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_handle_res_class_type set" where
  "ri_handle_res_carrier G H T K = {C. \<exists>a X. a \<notin> dom H \<and> X \<in> ri_config_carrier G (H(a := Some K)) T \<and> C = ri_handle_res_class G H T K a X}"

lemma ri_handle_res_class_eq:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes a: "a \<notin> dom H" and x: "X \<in> ri_config_carrier G (H(a := Some K)) T"
    and b: "b \<notin> dom H" and y: "Y \<in> ri_config_carrier G (H(b := Some K)) T"
  shows "ri_handle_res_class G H T K a X = ri_handle_res_class G H T K b Y \<longleftrightarrow> ri_handle_res_alpha G H T K a X b Y"
proof (rule iffI)
  assume eq: "ri_handle_res_class G H T K a X = ri_handle_res_class G H T K b Y"
  have yy: "ri_handle_res_alpha G H T K b Y b Y" by (rule ri_handle_res_alpha_refl, fact b, fact y)
  have mem: "(b,Y) \<in> ri_handle_res_class G H T K b Y" unfolding ri_handle_res_class_def by (simp only: mem_Collect_eq split_conv yy)
  have mem2: "(b,Y) \<in> ri_handle_res_class G H T K a X" unfolding eq by (fact mem)
  show "ri_handle_res_alpha G H T K a X b Y" by (fact mem2[unfolded ri_handle_res_class_def mem_Collect_eq split_conv])
next
  assume xy: "ri_handle_res_alpha G H T K a X b Y"
  show "ri_handle_res_class G H T K a X = ri_handle_res_class G H T K b Y"
  proof (rule set_eqI)
    fix z :: "ri_handle \<times> 'd ri_conf_class"
    obtain c Z where z: "z = (c,Z)" by (cases z) auto
    have eq: "ri_handle_res_alpha G H T K a X c Z \<longleftrightarrow> ri_handle_res_alpha G H T K b Y c Z"
    proof (rule iffI)
      assume xz: "ri_handle_res_alpha G H T K a X c Z"
      show "ri_handle_res_alpha G H T K b Y c Z" by (rule ri_handle_res_alpha_trans, rule ri_handle_res_alpha_sym, fact xy, fact xz)
    next
      assume yz: "ri_handle_res_alpha G H T K b Y c Z"
      show "ri_handle_res_alpha G H T K a X c Z" by (rule ri_handle_res_alpha_trans, fact xy, fact yz)
    qed
    show "(z \<in> ri_handle_res_class G H T K a X) = (z \<in> ri_handle_res_class G H T K b Y)"
      unfolding z ri_handle_res_class_def by (simp only: mem_Collect_eq split_conv eq)
  qed
qed

text \<open>Opening is a graph: no choice of chart or realizing permutation
occurs in its definition. The target coordinate need only be fresh in
the base world, not in every possible chart.\<close>
definition ri_handle_res_open :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_handle_res_class_type \<Rightarrow> ri_handle \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_handle_res_open G H T K C b Y \<longleftrightarrow> (b,Y) \<in> C"

lemma ri_handle_res_open_rep:
  "ri_handle_res_open G H T K (ri_handle_res_class G H T K a X) b Y \<longleftrightarrow> ri_handle_res_alpha G H T K a X b Y"
  unfolding ri_handle_res_open_def ri_handle_res_class_def by (simp only: mem_Collect_eq split_conv)

lemma ri_handle_res_open_total_unique:
  assumes C: "C \<in> ri_handle_res_carrier G H T K" and b: "b \<notin> dom H"
  shows "\<exists>!Y. ri_handle_res_open G H T K C b Y"
proof -
  from C obtain a X where a: "a \<notin> dom H" and x: "X \<in> ri_config_carrier G (H(a := Some K)) T" and eq: "C = ri_handle_res_class G H T K a X"
    unfolding ri_handle_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ex: "\<exists>Y. ri_handle_res_alpha G H T K a X b Y" by (rule ri_handle_res_alpha_total, fact a, fact b, fact x)
  from ex obtain Y where y: "ri_handle_res_alpha G H T K a X b Y" by (elim exE)
  show ?thesis unfolding eq ri_handle_res_open_rep
  proof (rule ex1I[where a=Y])
    show "ri_handle_res_alpha G H T K a X b Y" by (fact y)
    fix Z assume zz: "ri_handle_res_alpha G H T K a X b Z"
    show "Z = Y" by (rule ri_handle_res_alpha_unique, fact zz, fact y)
  qed
qed

lemma ri_handle_res_open_target:
  assumes C: "C \<in> ri_handle_res_carrier G H T K" and op: "ri_handle_res_open G H T K C b Y"
  shows "Y \<in> ri_config_carrier G (H(b := Some K)) T"
proof -
  from C obtain a X where eq: "C = ri_handle_res_class G H T K a X"
    unfolding ri_handle_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have al: "ri_handle_res_alpha G H T K a X b Y" by (fact op[unfolded eq ri_handle_res_open_rep])
  show ?thesis by (rule ri_handle_res_alpha_target, fact al)
qed

end
