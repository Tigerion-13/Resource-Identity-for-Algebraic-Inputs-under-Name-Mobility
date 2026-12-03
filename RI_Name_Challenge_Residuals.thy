theory RI_Name_Challenge_Residuals
  imports RI_Fresh_Name_Close
begin

lemma ri_fresh_open_equal:
  assumes C: "C \<in> ri_name_res_carrier G H T K"
    and ox: "ri_name_res_open G H T K C a X"
    and ou: "ri_name_res_open G H T K C b U"
    and sx: "ri_name_close_at G H T a K X Y"
    and su: "ri_name_close_at G H T b K U Z"
  shows "Y = Z"
proof -
  from C obtain c P where eq: "C = ri_name_res_class G H T K c P"
    unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ax: "ri_name_res_alpha G H T K c P a X" by (fact ox[unfolded eq ri_name_res_open_rep])
  have au: "ri_name_res_alpha G H T K c P b U" by (fact ou[unfolded eq ri_name_res_open_rep])
  have alpha: "ri_name_res_alpha G H T K a X b U"
    by (rule ri_name_res_alpha_trans, rule ri_name_res_alpha_sym, fact ax, fact au)
  show ?thesis by (rule ri_name_close_alpha_equal, fact alpha, fact sx, fact su)
qed

definition ri_fresh_receive :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  'd ri_kind \<Rightarrow> 'd ri_name_res_class_type \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_fresh_receive G H T K C Y \<longleftrightarrow>
    C \<in> ri_name_res_carrier G H T K \<and>
    (\<exists>a X. ri_name_res_open G H T K C a X \<and> ri_name_close_at G H T a K X Y)"

lemma ri_fresh_receive_target:
  assumes s: "ri_fresh_receive G H T K C Y"
  shows "Y \<in> ri_config_carrier G H T"
proof -
  from s obtain a X where seal: "ri_name_close_at G H T a K X Y"
    unfolding ri_fresh_receive_def by (elim conjE exE)
  show ?thesis by (rule ri_name_close_at_target, fact seal)
qed

lemma ri_fresh_receive_unique:
  assumes s: "ri_fresh_receive G H T K C Y" and t: "ri_fresh_receive G H T K C Z"
  shows "Y = Z"
proof -
  from s obtain a X where carrier: "C \<in> ri_name_res_carrier G H T K"
    and ox: "ri_name_res_open G H T K C a X" and sx: "ri_name_close_at G H T a K X Y"
    unfolding ri_fresh_receive_def by (elim conjE exE)
  from t obtain b U where ou: "ri_name_res_open G H T K C b U" and su: "ri_name_close_at G H T b K U Z"
    unfolding ri_fresh_receive_def by (elim conjE exE)
  show ?thesis by (rule ri_fresh_open_equal, fact carrier, fact ox, fact ou, fact sx, fact su)
qed

lemma ri_fresh_receive_exists_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes carrier: "C \<in> ri_name_res_carrier G H T K"
  shows "\<exists>!Y. ri_fresh_receive G H T K C Y"
proof -
  from carrier obtain a X where a: "a \<notin> dom G" and x: "X \<in> ri_config_carrier (G(a := Some K)) H T"
    and eq: "C = ri_name_res_class G H T K a X"
    unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ox: "ri_name_res_open G H T K C a X" unfolding eq ri_name_res_open_rep
    by (rule ri_name_res_alpha_refl, fact a, fact x)
  have ex: "\<exists>Y. ri_name_close_at G H T a K X Y" by (rule ri_name_close_at_total, fact a, fact x)
  from ex obtain Y where y: "ri_name_close_at G H T a K X Y" by (elim exE)
  have s: "ri_fresh_receive G H T K C Y" unfolding ri_fresh_receive_def
    by (rule conjI, fact carrier, rule exI[where x=a], rule exI[where x=X], rule conjI, fact ox, fact y)
  show ?thesis
  proof (rule ex1I[where a=Y], fact s)
    fix Z :: "'d ri_conf_class"
    assume z: "ri_fresh_receive G H T K C Z"
    show "Z = Y" by (rule ri_fresh_receive_unique, fact z, fact s)
  qed
qed

lemma ri_fresh_receive_open:
  assumes s: "ri_fresh_receive G H T K C Y"
    and open_at: "ri_name_res_open G H T K C a X"
  shows "ri_name_close_at G H T a K X Y"
proof -
  from s obtain b U where carrier: "C \<in> ri_name_res_carrier G H T K"
    and ou: "ri_name_res_open G H T K C b U" and su: "ri_name_close_at G H T b K U Y"
    unfolding ri_fresh_receive_def by (elim conjE exE)
  from carrier obtain c P where eq: "C = ri_name_res_class G H T K c P"
    unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have al: "ri_name_res_alpha G H T K c P a X" by (fact open_at[unfolded eq ri_name_res_open_rep])
  have a: "a \<notin> dom G" by (rule ri_name_res_alpha_parts(2), fact al)
  have x: "X \<in> ri_config_carrier (G(a := Some K)) H T" by (rule ri_name_res_alpha_target, fact al)
  have ex: "\<exists>Z. ri_name_close_at G H T a K X Z" by (rule ri_name_close_at_total, fact a, fact x)
  from ex obtain Z where z: "ri_name_close_at G H T a K X Z" by (elim exE)
  have same: "Y = Z" by (rule ri_fresh_open_equal, fact carrier, fact ou, fact open_at, fact su, fact z)
  show ?thesis by (fact z[unfolded same[symmetric]])
qed

text \<open>Known reception on the name residual quotient. The reference
may be public or a handle. It is not a public discharge operation.\<close>
definition ri_known_receive_res :: "'d::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
  'd ri_kind \<Rightarrow> ri_reference \<Rightarrow> 'd ri_name_res_class_type \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_known_receive_res G H T K u C Y \<longleftrightarrow>
    C \<in> ri_name_res_carrier G H T K \<and>
    (\<exists>a X. ri_name_res_open G H T K C a X \<and> ri_known_receive G H T a K u X Y)"

lemma ri_name_res_open_alpha:
  assumes carrier_at: "C \<in> ri_name_res_carrier G H T K"
    and ox: "ri_name_res_open G H T K C a X" and oy: "ri_name_res_open G H T K C b U"
  shows "ri_name_res_alpha G H T K a X b U"
proof -
  from carrier_at obtain c P where eq_at: "C = ri_name_res_class G H T K c P"
    unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ax: "ri_name_res_alpha G H T K c P a X" by (fact ox[unfolded eq_at ri_name_res_open_rep])
  have ay: "ri_name_res_alpha G H T K c P b U" by (fact oy[unfolded eq_at ri_name_res_open_rep])
  show ?thesis by (rule ri_name_res_alpha_trans, rule ri_name_res_alpha_sym, fact ax, fact ay)
qed

lemma ri_known_receive_res_open:
  assumes recv_at: "ri_known_receive_res G H T K u C Y" and open_at: "ri_name_res_open G H T K C a X"
  shows "ri_known_receive G H T a K u X Y"
proof -
  from recv_at obtain b U where carrier_at: "C \<in> ri_name_res_carrier G H T K"
    and ob: "ri_name_res_open G H T K C b U" and rb: "ri_known_receive G H T b K u U Y"
    unfolding ri_known_receive_res_def by (elim conjE exE)
  have alpha_at: "ri_name_res_alpha G H T K b U a X" by (rule ri_name_res_open_alpha, fact carrier_at, fact ob, fact open_at)
  show ?thesis by (rule ri_known_receive_alpha, fact alpha_at, fact rb)
qed

lemma ri_known_receive_res_target:
  assumes recv_at: "ri_known_receive_res G H T K u C Y"
  shows "Y \<in> ri_config_carrier G H T"
proof -
  from recv_at obtain a X where rx: "ri_known_receive G H T a K u X Y"
    unfolding ri_known_receive_res_def by (elim conjE exE)
  show ?thesis by (rule ri_known_receive_target, fact rx)
qed

lemma ri_known_receive_res_unique:
  assumes ry: "ri_known_receive_res G H T K u C Y" and rz: "ri_known_receive_res G H T K u C Z"
  shows "Y = Z"
proof -
  from ry obtain a X where ox: "ri_name_res_open G H T K C a X" and rx: "ri_known_receive G H T a K u X Y"
    unfolding ri_known_receive_res_def by (elim conjE exE)
  have rz_at: "ri_known_receive G H T a K u X Z" by (rule ri_known_receive_res_open, fact rz, fact ox)
  show ?thesis by (rule ri_known_receive_unique, fact rx, fact rz_at)
qed

lemma ri_known_receive_res_exists_unique:
  fixes G :: "'d::fs ri_nctx"
  assumes carrier_at: "C \<in> ri_name_res_carrier G H T K" and decl_at: "ri_ref_kind G H u = Some K"
  shows "\<exists>!Y. ri_known_receive_res G H T K u C Y"
proof -
  from carrier_at obtain a X where fresh_at: "a \<notin> dom G" and xc: "X \<in> ri_config_carrier (G(a := Some K)) H T"
    and eq_at: "C = ri_name_res_class G H T K a X" unfolding ri_name_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have ox: "ri_name_res_open G H T K C a X" unfolding eq_at ri_name_res_open_rep
    by (rule ri_name_res_alpha_refl, fact fresh_at, fact xc)
  have ex_at: "\<exists>Y. ri_known_receive G H T a K u X Y"
    by (rule ri_known_receive_total, fact fresh_at, fact decl_at, fact xc)
  from ex_at obtain Y where ry: "ri_known_receive G H T a K u X Y" by (elim exE)
  have res_at: "ri_known_receive_res G H T K u C Y" unfolding ri_known_receive_res_def
    by (rule conjI, fact carrier_at, rule exI[where x=a], rule exI[where x=X], rule conjI, fact ox, fact ry)
  show ?thesis
  proof (rule ex1I[where a=Y], fact res_at)
    fix Z :: "'d ri_conf_class"
    assume rz: "ri_known_receive_res G H T K u C Z"
    show "Z = Y" by (rule ri_known_receive_res_unique, fact rz, fact res_at)
  qed
qed

end
