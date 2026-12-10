theory RI_Promotion_Handle_Residual
  imports RI_Promotion_Binding_Square
begin

lemma ri_handle_res_promote_common_fresh:
  assumes fresh_at: "a \<notin> dom (H(h := Some K))"
  shows "a \<notin> dom H" "a \<notin> dom (H(h := Some K))" "a \<noteq> h"
  using fresh_at unfolding ri_scope_dom_update by auto

lemma ri_handle_res_promote_body_carriers:
  assumes fresh_at: "a \<notin> dom (H(h := Some K))" and prom_at: "ri_promotion G (H(a := Some L)) T n h K X U"
  shows "X \<in> ri_config_carrier (G(n := Some K)) (H(a := Some L)) T" "U \<in> ri_config_carrier G ((H(h := Some K))(a := Some L)) T"
proof -
  have neq_at: "a \<noteq> h" by (rule ri_handle_res_promote_common_fresh(3), fact fresh_at)
  have comm_at: "((H(a := Some L))(h := Some K)) = ((H(h := Some K))(a := Some L))"
    by (rule ri_prom_distinct_updates, fact neq_at)
  show "X \<in> ri_config_carrier (G(n := Some K)) (H(a := Some L)) T" 
    by (rule ri_promotion_carriers(1), fact prom_at)
  have tgt_at: "U \<in> ri_config_carrier G ((H(a := Some L))(h := Some K)) T"
    by (rule ri_promotion_carriers(2), fact prom_at)
  show "U \<in> ri_config_carrier G ((H(h := Some K))(a := Some L)) T"
    by (fact tgt_at[unfolded comm_at])
qed

lemma ri_handle_res_promote_alpha_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fresh_a: "a \<notin> dom (H(h := Some K))" and fresh_b: "b \<notin> dom (H(h := Some K))"
    and left_at: "ri_promotion G (H(a := Some L)) T n h K X U" and right_at: "ri_promotion G (H(b := Some L)) T n h K Y V"
  shows "ri_handle_res_alpha (G(n := Some K)) H T L a X b Y \<longleftrightarrow> ri_handle_res_alpha G (H(h := Some K)) T L a U b V"
proof -
  have an: "a \<noteq> h" by (rule ri_handle_res_promote_common_fresh(3), fact fresh_a)
  have bn: "b \<noteq> h" by (rule ri_handle_res_promote_common_fresh(3), fact fresh_b)
  have af: "a \<notin> dom H" by (rule ri_handle_res_promote_common_fresh(1), fact fresh_a)
  have bf: "b \<notin> dom H" by (rule ri_handle_res_promote_common_fresh(1), fact fresh_b)
  have comm_a: "((H(a := Some L))(h := Some K)) = ((H(h := Some K))(a := Some L))" by (rule ri_prom_distinct_updates, fact an)
  have comm_b: "((H(b := Some L))(h := Some K)) = ((H(h := Some K))(b := Some L))" by (rule ri_prom_distinct_updates, fact bn)
  have iso_at: "ri_world_iso G (H(a := Some L)) G (H(b := Some L)) id (ri_single_move a b)"
    by (rule ri_handle_res_iso, fact af, fact bf)
  have square_at: "ri_world_action (G(n := Some K)) (H(a := Some L)) T (G(n := Some K)) (H(b := Some L)) (id(n := n)) (ri_single_move a b) X Y \<longleftrightarrow> ri_world_action G ((H(a := Some L))(h := Some K)) T G ((H(b := Some L))(h := Some K)) id ((ri_single_move a b)(h := h)) U V"
    by (rule ri_prom_extended_action_iff, fact iso_at, fact left_at, fact right_at)
  have move_eq: "(ri_single_move a b)(h := h) = ri_single_move a b"
    by (rule ri_prom_move_fixed) (use an in auto)
  have sa_at: "a \<notin> dom H" by (rule ri_handle_res_promote_common_fresh(1), fact fresh_a)
  have sb_at: "b \<notin> dom H" by (rule ri_handle_res_promote_common_fresh(1), fact fresh_b)
  have ta_at: "a \<notin> dom (H(h := Some K))" by (rule ri_handle_res_promote_common_fresh(2), fact fresh_a)
  have tb_at: "b \<notin> dom (H(h := Some K))" by (rule ri_handle_res_promote_common_fresh(2), fact fresh_b)
  show ?thesis unfolding ri_handle_res_alpha_def
    by (simp only: sa_at sb_at ta_at tb_at simp_thms square_at[unfolded comm_a comm_b move_eq ri_prom_identity_update])
qed

definition ri_handle_res_promote :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_name \<Rightarrow> ri_handle \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_handle_res_class_type \<Rightarrow> 'd ri_handle_res_class_type \<Rightarrow> bool" where
  "ri_handle_res_promote G H T n h K L C D \<longleftrightarrow>
    (\<exists>a X U. a \<notin> dom (H(h := Some K)) \<and> ri_promotion G (H(a := Some L)) T n h K X U \<and>
      C = ri_handle_res_class (G(n := Some K)) H T L a X \<and> D = ri_handle_res_class G (H(h := Some K)) T L a U)"

lemma ri_handle_res_promoteI:
  assumes fresh_at: "a \<notin> dom (H(h := Some K))" and prom_at: "ri_promotion G (H(a := Some L)) T n h K X U"
  shows "ri_handle_res_promote G H T n h K L (ri_handle_res_class (G(n := Some K)) H T L a X) (ri_handle_res_class G (H(h := Some K)) T L a U)"
  unfolding ri_handle_res_promote_def
  by (rule exI[where x=a], rule exI[where x=X], rule exI[where x=U], rule conjI, fact fresh_at, rule conjI, fact prom_at, rule conjI, rule refl, rule refl)

lemma ri_handle_res_promote_carriers:
  assumes rel_at: "ri_handle_res_promote G H T n h K L C D"
  shows "C \<in> ri_handle_res_carrier (G(n := Some K)) H T L" "D \<in> ri_handle_res_carrier G (H(h := Some K)) T L"
proof -
  from rel_at obtain a X U where fresh_at: "a \<notin> dom (H(h := Some K))" and prom_at: "ri_promotion G (H(a := Some L)) T n h K X U"
    and ceq: "C = ri_handle_res_class (G(n := Some K)) H T L a X" and deq: "D = ri_handle_res_class G (H(h := Some K)) T L a U"
    unfolding ri_handle_res_promote_def by (elim exE conjE)
  show "C \<in> ri_handle_res_carrier (G(n := Some K)) H T L" unfolding ri_handle_res_carrier_def mem_Collect_eq
    by (rule exI[where x=a], rule exI[where x=X], rule conjI, rule ri_handle_res_promote_common_fresh(1), fact fresh_at,
        rule conjI, rule ri_handle_res_promote_body_carriers(1), fact fresh_at, fact prom_at, fact ceq)
  show "D \<in> ri_handle_res_carrier G (H(h := Some K)) T L" unfolding ri_handle_res_carrier_def mem_Collect_eq
    by (rule exI[where x=a], rule exI[where x=U], rule conjI, rule ri_handle_res_promote_common_fresh(2), fact fresh_at,
        rule conjI, rule ri_handle_res_promote_body_carriers(2), fact fresh_at, fact prom_at, fact deq)
qed

lemma ri_handle_res_promote_class_eq_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fresh_a: "a \<notin> dom (H(h := Some K))" and fresh_b: "b \<notin> dom (H(h := Some K))"
    and left_at: "ri_promotion G (H(a := Some L)) T n h K X U" and right_at: "ri_promotion G (H(b := Some L)) T n h K Y V"
  shows "(ri_handle_res_class (G(n := Some K)) H T L a X = ri_handle_res_class (G(n := Some K)) H T L b Y) \<longleftrightarrow>
    (ri_handle_res_class G (H(h := Some K)) T L a U = ri_handle_res_class G (H(h := Some K)) T L b V)"
proof -
  have old_eq: "(ri_handle_res_class (G(n := Some K)) H T L a X = ri_handle_res_class (G(n := Some K)) H T L b Y) \<longleftrightarrow> ri_handle_res_alpha (G(n := Some K)) H T L a X b Y"
    by (rule ri_handle_res_class_eq, rule ri_handle_res_promote_common_fresh(1), fact fresh_a,
        rule ri_handle_res_promote_body_carriers(1), fact fresh_a, fact left_at,
        rule ri_handle_res_promote_common_fresh(1), fact fresh_b, rule ri_handle_res_promote_body_carriers(1), fact fresh_b, fact right_at)
  have new_eq: "(ri_handle_res_class G (H(h := Some K)) T L a U = ri_handle_res_class G (H(h := Some K)) T L b V) \<longleftrightarrow> ri_handle_res_alpha G (H(h := Some K)) T L a U b V"
    by (rule ri_handle_res_class_eq, rule ri_handle_res_promote_common_fresh(2), fact fresh_a,
        rule ri_handle_res_promote_body_carriers(2), fact fresh_a, fact left_at,
        rule ri_handle_res_promote_common_fresh(2), fact fresh_b, rule ri_handle_res_promote_body_carriers(2), fact fresh_b, fact right_at)
  show ?thesis unfolding old_eq new_eq by (rule ri_handle_res_promote_alpha_iff, fact fresh_a, fact fresh_b, fact left_at, fact right_at)
qed

lemma ri_handle_res_promote_unique:
  assumes left_rel: "ri_handle_res_promote G H T n h K L C D" and right_rel: "ri_handle_res_promote G H T n h K L C E"
  shows "D = E"
proof -
  from left_rel obtain a X U where fresh_a: "a \<notin> dom (H(h := Some K))" and left_at: "ri_promotion G (H(a := Some L)) T n h K X U"
    and ceq: "C = ri_handle_res_class (G(n := Some K)) H T L a X" and deq: "D = ri_handle_res_class G (H(h := Some K)) T L a U"
    unfolding ri_handle_res_promote_def by (elim exE conjE)
  from right_rel obtain b Y V where fresh_b: "b \<notin> dom (H(h := Some K))" and right_at: "ri_promotion G (H(b := Some L)) T n h K Y V"
    and ceq2: "C = ri_handle_res_class (G(n := Some K)) H T L b Y" and deq2: "E = ri_handle_res_class G (H(h := Some K)) T L b V"
    unfolding ri_handle_res_promote_def by (elim exE conjE)
  have eq_at: "ri_handle_res_class (G(n := Some K)) H T L a X = ri_handle_res_class (G(n := Some K)) H T L b Y" by (rule trans, fact ceq[symmetric], fact ceq2)
  show ?thesis unfolding deq deq2
    by (rule ri_handle_res_promote_class_eq_iff[THEN iffD1], fact fresh_a, fact fresh_b, fact left_at, fact right_at, fact eq_at)
qed

lemma ri_handle_res_promote_injective:
  assumes left_rel: "ri_handle_res_promote G H T n h K L C D" and right_rel: "ri_handle_res_promote G H T n h K L E D"
  shows "C = E"
proof -
  from left_rel obtain a X U where fresh_a: "a \<notin> dom (H(h := Some K))" and left_at: "ri_promotion G (H(a := Some L)) T n h K X U"
    and ceq: "C = ri_handle_res_class (G(n := Some K)) H T L a X" and deq: "D = ri_handle_res_class G (H(h := Some K)) T L a U"
    unfolding ri_handle_res_promote_def by (elim exE conjE)
  from right_rel obtain b Y V where fresh_b: "b \<notin> dom (H(h := Some K))" and right_at: "ri_promotion G (H(b := Some L)) T n h K Y V"
    and ceq2: "E = ri_handle_res_class (G(n := Some K)) H T L b Y" and deq2: "D = ri_handle_res_class G (H(h := Some K)) T L b V"
    unfolding ri_handle_res_promote_def by (elim exE conjE)
  have eq_at: "ri_handle_res_class G (H(h := Some K)) T L a U = ri_handle_res_class G (H(h := Some K)) T L b V" by (rule trans, fact deq[symmetric], fact deq2)
  show ?thesis unfolding ceq ceq2
    by (rule ri_handle_res_promote_class_eq_iff[THEN iffD2], fact fresh_a, fact fresh_b, fact left_at, fact right_at, fact eq_at)
qed

lemma ri_handle_res_promote_total:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and carrier_at: "C \<in> ri_handle_res_carrier (G(n := Some K)) H T L"
  shows "\<exists>D. ri_handle_res_promote G H T n h K L C D"
proof -
  from carrier_at obtain z Z where body_at: "Z \<in> ri_config_carrier (G(n := Some K)) (H(z := Some L)) T"
    unfolding ri_handle_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have world_at: "ri_world_wf (G(n := Some K)) (H(z := Some L)) T" by (rule ri_config_carrier_world, fact body_at)
  have finite_at: "finite (dom (H(z := Some L)))" by (rule ri_world_finite_parts(2), fact world_at)
  have finite_common: "finite (dom (H(h := Some K)))" using finite_at unfolding ri_scope_dom_update by simp
  have finite_atoms: "finite (atom ` dom (H(h := Some K)))" by (rule finite_imageI, fact finite_common)
  obtain a :: ri_handle where atom_at: "atom a \<notin> atom ` dom (H(h := Some K))" by (rule obtain_at_base[OF finite_atoms])
  have fresh_at: "a \<notin> dom (H(h := Some K))" using atom_at by auto
  have binder_at: "a \<notin> dom H" by (rule ri_handle_res_promote_common_fresh(1), fact fresh_at)
  have neq_at: "a \<noteq> h" by (rule ri_handle_res_promote_common_fresh(3), fact fresh_at)
  have comm_at: "((H(a := Some L))(h := Some K)) = ((H(h := Some K))(a := Some L))" by (rule ri_prom_distinct_updates, fact neq_at)
  have ex_open: "\<exists>!X. ri_handle_res_open (G(n := Some K)) H T L C a X" by (rule ri_handle_res_open_total_unique, fact carrier_at, fact binder_at)
  from ex_open obtain X where opened_at: "ri_handle_res_open (G(n := Some K)) H T L C a X" by (elim ex1E)
  have body_carrier: "X \<in> ri_config_carrier (G(n := Some K)) (H(a := Some L)) T" by (rule ri_handle_res_open_target, fact carrier_at, fact opened_at)
  have class_at: "C = ri_handle_res_class (G(n := Some K)) H T L a X" by (rule ri_handle_res_open_data(3), fact carrier_at, fact opened_at)
  have nf_at: "n \<notin> dom G" by (fact nf)
  have hf_at: "h \<notin> dom (H(a := Some L))" using hf neq_at unfolding ri_scope_dom_update by auto
  have ex_prom: "\<exists>U. ri_promotion G (H(a := Some L)) T n h K X U"
    by (rule ri_promotion_total, fact nf_at, fact hf_at, fact body_carrier)
  from ex_prom obtain U where prom_at: "ri_promotion G (H(a := Some L)) T n h K X U" by (elim exE)
  show ?thesis unfolding class_at
    by (rule exI[where x="ri_handle_res_class G (H(h := Some K)) T L a U"], rule ri_handle_res_promoteI, fact fresh_at, fact prom_at)
qed

lemma ri_handle_res_promote_surjective:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and carrier_at: "D \<in> ri_handle_res_carrier G (H(h := Some K)) T L"
  shows "\<exists>C. ri_handle_res_promote G H T n h K L C D"
proof -
  from carrier_at obtain z Z where body_at: "Z \<in> ri_config_carrier G ((H(h := Some K))(z := Some L)) T"
    unfolding ri_handle_res_carrier_def mem_Collect_eq by (elim exE conjE)
  have world_at: "ri_world_wf G ((H(h := Some K))(z := Some L)) T" by (rule ri_config_carrier_world, fact body_at)
  have finite_at: "finite (dom ((H(h := Some K))(z := Some L)))" by (rule ri_world_finite_parts(2), fact world_at)
  have finite_common: "finite (dom (H(h := Some K)))" using finite_at unfolding ri_scope_dom_update by simp
  have finite_atoms: "finite (atom ` dom (H(h := Some K)))" by (rule finite_imageI, fact finite_common)
  obtain a :: ri_handle where atom_at: "atom a \<notin> atom ` dom (H(h := Some K))" by (rule obtain_at_base[OF finite_atoms])
  have fresh_at: "a \<notin> dom (H(h := Some K))" using atom_at by auto
  have binder_at: "a \<notin> dom (H(h := Some K))" by (rule ri_handle_res_promote_common_fresh(2), fact fresh_at)
  have neq_at: "a \<noteq> h" by (rule ri_handle_res_promote_common_fresh(3), fact fresh_at)
  have comm_at: "((H(a := Some L))(h := Some K)) = ((H(h := Some K))(a := Some L))" by (rule ri_prom_distinct_updates, fact neq_at)
  have ex_open: "\<exists>!U. ri_handle_res_open G (H(h := Some K)) T L D a U" by (rule ri_handle_res_open_total_unique, fact carrier_at, fact binder_at)
  from ex_open obtain U where opened_at: "ri_handle_res_open G (H(h := Some K)) T L D a U" by (elim ex1E)
  have body_carrier: "U \<in> ri_config_carrier G ((H(h := Some K))(a := Some L)) T" by (rule ri_handle_res_open_target, fact carrier_at, fact opened_at)
  have class_at: "D = ri_handle_res_class G (H(h := Some K)) T L a U" by (rule ri_handle_res_open_data(3), fact carrier_at, fact opened_at)
  have nf_at: "n \<notin> dom G" by (fact nf)
  have hf_at: "h \<notin> dom (H(a := Some L))" using hf neq_at unfolding ri_scope_dom_update by auto
  have ex_prom: "\<exists>X. ri_promotion G (H(a := Some L)) T n h K X U"
    by (rule ri_promotion_surjective, fact nf_at, fact hf_at, fact body_carrier[unfolded comm_at[symmetric]])
  from ex_prom obtain X where prom_at: "ri_promotion G (H(a := Some L)) T n h K X U" by (elim exE)
  show ?thesis unfolding class_at
    by (rule exI[where x="ri_handle_res_class (G(n := Some K)) H T L a X"], rule ri_handle_res_promoteI, fact fresh_at, fact prom_at)
qed

lemma ri_handle_res_promote_exists_unique:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and carrier_at: "C \<in> ri_handle_res_carrier (G(n := Some K)) H T L"
  shows "\<exists>!D. ri_handle_res_promote G H T n h K L C D"
proof -
  have ex_at: "\<exists>D. ri_handle_res_promote G H T n h K L C D" by (rule ri_handle_res_promote_total, fact nf, fact hf, fact carrier_at)
  from ex_at obtain D where rel_at: "ri_handle_res_promote G H T n h K L C D" by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=D], fact rel_at)
    fix E :: "'d ri_handle_res_class_type"
    assume other_at: "ri_handle_res_promote G H T n h K L C E"
    show "E = D" by (rule ri_handle_res_promote_unique, fact other_at, fact rel_at)
  qed
qed


text \<open>Every common fresh opening realizes the same promotion graph;
there is no dependence on the witness used to define the residual map.\<close>
lemma ri_handle_res_promote_open:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and rel_at: "ri_handle_res_promote G H T n h K L C D"
    and fresh_at: "a \<notin> dom (H(h := Some K))"
    and source_open: "ri_handle_res_open (G(n := Some K)) H T L C a X"
    and target_open: "ri_handle_res_open G (H(h := Some K)) T L D a U"
  shows "ri_promotion G (H(a := Some L)) T n h K X U"
proof -
  have source_carrier: "C \<in> ri_handle_res_carrier (G(n := Some K)) H T L" by (rule ri_handle_res_promote_carriers(1), fact rel_at)
  have target_carrier: "D \<in> ri_handle_res_carrier G (H(h := Some K)) T L" by (rule ri_handle_res_promote_carriers(2), fact rel_at)
  have x_at: "X \<in> ri_config_carrier (G(n := Some K)) (H(a := Some L)) T" by (rule ri_handle_res_open_target, fact source_carrier, fact source_open)
  have u_at: "U \<in> ri_config_carrier G ((H(h := Some K))(a := Some L)) T" by (rule ri_handle_res_open_target, fact target_carrier, fact target_open)
  have ceq: "C = ri_handle_res_class (G(n := Some K)) H T L a X" by (rule ri_handle_res_open_data(3), fact source_carrier, fact source_open)
  have deq: "D = ri_handle_res_class G (H(h := Some K)) T L a U" by (rule ri_handle_res_open_data(3), fact target_carrier, fact target_open)
  have neq_at: "a \<noteq> h" by (rule ri_handle_res_promote_common_fresh(3), fact fresh_at)
  have comm_at: "((H(a := Some L))(h := Some K)) = ((H(h := Some K))(a := Some L))" by (rule ri_prom_distinct_updates, fact neq_at)
  have nf_at: "n \<notin> dom G" by (fact nf)
  have hf_at: "h \<notin> dom (H(a := Some L))" using hf neq_at unfolding ri_scope_dom_update by auto
  have ex_at: "\<exists>Z. ri_promotion G (H(a := Some L)) T n h K X Z"
    by (rule ri_promotion_total, fact nf_at, fact hf_at, fact x_at)
  from ex_at obtain Z where prom_at: "ri_promotion G (H(a := Some L)) T n h K X Z" by (elim exE)
  have z_rel: "ri_handle_res_promote G H T n h K L C (ri_handle_res_class G (H(h := Some K)) T L a Z)"
    unfolding ceq by (rule ri_handle_res_promoteI, fact fresh_at, fact prom_at)
  have eq_at: "D = ri_handle_res_class G (H(h := Some K)) T L a Z" by (rule ri_handle_res_promote_unique, fact rel_at, fact z_rel)
  have z_at: "Z \<in> ri_config_carrier G ((H(h := Some K))(a := Some L)) T" by (rule ri_handle_res_promote_body_carriers(2), fact fresh_at, fact prom_at)
  have eq_class: "ri_handle_res_class G (H(h := Some K)) T L a Z = ri_handle_res_class G (H(h := Some K)) T L a U" by (rule trans, fact eq_at[symmetric], fact deq)
  have fresh_target: "a \<notin> dom (H(h := Some K))" by (rule ri_handle_res_promote_common_fresh(2), fact fresh_at)
  have alpha_at: "ri_handle_res_alpha G (H(h := Some K)) T L a Z a U"
    by (rule ri_handle_res_class_eq[THEN iffD1], fact fresh_target, fact z_at, fact fresh_target, fact u_at, fact eq_class)
  have self_at: "ri_handle_res_alpha G (H(h := Some K)) T L a Z a Z" by (rule ri_handle_res_alpha_refl, fact fresh_target, fact z_at)
  have body_eq: "Z = U" by (rule ri_handle_res_alpha_unique, fact self_at, fact alpha_at)
  show ?thesis by (fact prom_at[unfolded body_eq])
qed

end
