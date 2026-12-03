theory RI_Semantic_Supply
  imports RI_Demand_Residual_Lifting
begin

text \<open>Admissibility is a predicate on the actual demand indices.
It is not a predicate on a set of subjects or on a bare residual class.
The assignment is total in HOL; only its restriction to dom d is relevant.\<close>
type_synonym ri_supply = "ri_vvar \<Rightarrow> ri_value_expression"

definition ri_sem_supply_ok :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> bool" where
  "ri_sem_supply_ok G H T d v \<longleftrightarrow>
    (\<forall>z u. d z = Some u \<longrightarrow>
      (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D))"

lemma ri_sem_supply_row:
  assumes pay: "ri_sem_supply_ok G H T d v" and at: "d z = Some u"
  shows "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
proof -
  have row: "\<forall>u. d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D)"
    by (rule spec[where x=z], fact pay[unfolded ri_sem_supply_ok_def])
  have imp: "d z = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D)"
    by (rule spec[where x=u], fact row)
  show ?thesis by (rule mp, fact imp, fact at)
qed

lemma ri_sem_supply_realize:
  assumes c: "ri_chart_ok G H c" and d: "ri_sem_demand_ok G H T d"
  shows "ri_sem_supply_ok G H T d v \<longleftrightarrow>
    ri_demand_assignment (ri_chart_env G H c) T (ri_realize_demand c d) v"
proof (rule iffI)
  assume pay: "ri_sem_supply_ok G H T d v"
  show "ri_demand_assignment (ri_chart_env G H c) T (ri_realize_demand c d) v"
  proof (unfold ri_demand_assignment_def, intro allI impI)
    fix z :: ri_vvar and a :: ri_name
    assume at: "ri_realize_demand c d z = Some a"
    obtain u where row: "d z = Some u" and eq: "a = ri_realize_ref c u"
      using at unfolding ri_realize_demand_def by (cases "d z") auto
    have ex: "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      by (rule ri_sem_supply_row, fact pay, fact row)
    from ex obtain D where kind: "ri_ref_kind G H u = Some (RIValueKind D)" and adm: "ri_value_adm T (v z) D"
      by (elim exE conjE)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact d, fact row)
    have dec: "ri_chart_env G H c a = Some (RIValueKind D)"
      unfolding eq by (rule trans, rule ri_chart_ref_at, fact c, fact mem, fact kind)
    show "\<exists>D. ri_chart_env G H c a = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      by (rule exI[where x=D], rule conjI, fact dec, fact adm)
  qed
next
  assume pay: "ri_demand_assignment (ri_chart_env G H c) T (ri_realize_demand c d) v"
  show "ri_sem_supply_ok G H T d v"
  proof (unfold ri_sem_supply_ok_def, intro allI impI)
    fix z :: ri_vvar and u :: ri_reference
    assume row: "d z = Some u"
    have at: "ri_realize_demand c d z = Some (ri_realize_ref c u)"
      unfolding ri_realize_demand_def row by simp
    have ex: "\<exists>D. ri_chart_env G H c (ri_realize_ref c u) = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      using pay at unfolding ri_demand_assignment_def by blast
    from ex obtain D where dec: "ri_chart_env G H c (ri_realize_ref c u) = Some (RIValueKind D)" and adm: "ri_value_adm T (v z) D"
      by (elim exE conjE)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact d, fact row)
    have eq: "ri_chart_env G H c (ri_realize_ref c u) = ri_ref_kind G H u"
      by (rule ri_chart_ref_at, fact c, fact mem)
    have kind: "ri_ref_kind G H u = Some (RIValueKind D)" by (rule trans, fact eq[symmetric], fact dec)
    show "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
      by (rule exI[where x=D], rule conjI, fact kind, fact adm)
  qed
qed

lemma ri_sem_supply_transport:
  assumes pay: "ri_sem_supply_ok G H T d v"
    and m: "ri_demand_joint_move G H T c d b e p"
  shows "ri_sem_supply_ok G H T e (ri_supply_move p v)"
proof (unfold ri_sem_supply_ok_def, intro allI impI)
  fix y :: ri_vvar and u :: ri_reference
  assume ey: "e y = Some u"
  let ?z = "(-p) \<bullet> y"
  have py: "p \<bullet> ?z = y" by simp
  have row: "e (p \<bullet> ?z) = d ?z" by (rule spec, rule ri_demand_joint_parts(4), fact m)
  have dz: "d ?z = Some u"
    by (rule trans, fact row[unfolded py, symmetric], fact ey)
  have ex: "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v ?z) D"
    by (rule ri_sem_supply_row, fact pay, fact dz)
  show "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (ri_supply_move p v y) D"
    unfolding ri_supply_move_def by (fact ex)
qed

lemma ri_supply_move_refresh:
  assumes r: "ri_chart_refresh G H T c b p"
  shows "ri_supply_move p v = v"
proof (rule ext)
  fix z :: ri_vvar
  have pz: "p \<bullet> z = z" by (rule ri_chart_refresh_value_fixed, fact r)
  have inv: "(-p) \<bullet> z = z" by (rule ri_boundary_inverse_fixed, fact pz)
  show "ri_supply_move p v z = v z" unfolding ri_supply_move_def inv by (rule refl)
qed

lemma ri_sem_supply_agree:
  assumes pay: "ri_sem_supply_ok G H T d v"
    and eq: "\<And>z. z \<in> dom d \<Longrightarrow> v z = w z"
  shows "ri_sem_supply_ok G H T d w"
proof (unfold ri_sem_supply_ok_def, intro allI impI)
  fix z :: ri_vvar and u :: ri_reference
  assume at: "d z = Some u"
  have mem: "z \<in> dom d" by (rule domI, fact at)
  have same: "v z = w z" by (rule eq, fact mem)
  have ex: "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (v z) D"
    by (rule ri_sem_supply_row, fact pay, fact at)
  show "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D) \<and> ri_value_adm T (w z) D" by (fact ex[unfolded same])
qed

end
