theory RI_Seal_World_Naturality
  imports RI_Promotion_World_Naturality
begin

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
  fixes G J :: "'d::fs ri_nctx"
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
  fixes G J :: "'d::fs ri_nctx"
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
definition ri_handle_res_seal :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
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
  fixes G :: "'d::fs ri_nctx"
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

end
