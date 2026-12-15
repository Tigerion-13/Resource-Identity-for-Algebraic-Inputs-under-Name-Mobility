theory RI_RW6_D5_T2
  imports "RI_RW6_D5_Completeness.RI_RW6_D5_Completeness"
begin

text \<open>Finite input observations under Occurrence, with no residual
  completeness premise. The sort and finite-context restriction are those of
  the existing operational full abstraction theorem, not of the algebraic
  completeness theorem. No process-level equivalence is asserted here.\<close>

theorem ri_paper_occurrence_equational_characterization:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
    and D :: "'d ri_dim"
    and e f :: ri_input
  assumes fg: "finite (dom G)"
    and te: "ri_input_dim G e D"
    and tf: "ri_input_dim G f D"
  shows "ri_input_ewbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D"
    and "ri_input_sbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D"
    and "ri_input_wbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D"
    and "ri_input_iso Occurrence e Occurrence f \<longleftrightarrow> rw6_eq G e f D"
proof -
  have complete_step: "ri_input_iso Occurrence e Occurrence f \<Longrightarrow> rw6_eq G e f D"
  proof -
    assume input_iso: "ri_input_iso Occurrence e Occurrence f"
    show "rw6_eq G e f D"
      by (rule rw5_occurrence_complete[OF te tf input_iso])
  qed
  show "ri_input_ewbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D"
  proof (rule rw3_t2_bridge_if_complete(1)[where G=G and e=e and f=f and D=D])
    show "finite (dom G)" by (fact fg)
    show "ri_input_dim G e D" by (fact te)
    show "ri_input_dim G f D" by (fact tf)
    show "ri_input_iso Occurrence e Occurrence f \<Longrightarrow> rw6_eq G e f D"
      by (fact complete_step)
  qed
  show "ri_input_sbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D"
  proof (rule rw3_t2_bridge_if_complete(2)[where G=G and e=e and f=f and D=D])
    show "finite (dom G)" by (fact fg)
    show "ri_input_dim G e D" by (fact te)
    show "ri_input_dim G f D" by (fact tf)
    show "ri_input_iso Occurrence e Occurrence f \<Longrightarrow> rw6_eq G e f D"
      by (fact complete_step)
  qed
  show "ri_input_wbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D"
  proof (rule rw3_t2_bridge_if_complete(3)[where G=G and e=e and f=f and D=D])
    show "finite (dom G)" by (fact fg)
    show "ri_input_dim G e D" by (fact te)
    show "ri_input_dim G f D" by (fact tf)
    show "ri_input_iso Occurrence e Occurrence f \<Longrightarrow> rw6_eq G e f D"
      by (fact complete_step)
  qed
  show "ri_input_iso Occurrence e Occurrence f \<longleftrightarrow> rw6_eq G e f D"
    by (rule rw5_occurrence_equations_iff[OF te tf])
qed

text \<open>Four adjacent Boolean equivalences, jointly rather than a
  left-associated chain of Boolean equality. This is the five-way statement
  in the order of the original finite input full abstraction theorem.\<close>

theorem rw5_t2_five_way:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
    and D :: "'d ri_dim"
    and e f :: ri_input
  assumes fg: "finite (dom G)"
    and te: "ri_input_dim G e D"
    and tf: "ri_input_dim G f D"
  shows
    "(ri_input_ewbc Occurrence G e f D \<longleftrightarrow> ri_input_iso Occurrence e Occurrence f) \<and>
     (ri_input_iso Occurrence e Occurrence f \<longleftrightarrow> ri_input_sbc Occurrence G e f D) \<and>
     (ri_input_sbc Occurrence G e f D \<longleftrightarrow> ri_input_wbc Occurrence G e f D) \<and>
     (ri_input_wbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D)"
proof -
  note obs_1 = ri_paper_finite_input_full_abstraction(1)[OF fg te tf, where k=Occurrence]
  note obs_2 = ri_paper_finite_input_full_abstraction(2)[OF fg te tf, where k=Occurrence]
  note obs_3 = ri_paper_finite_input_full_abstraction(3)[OF fg te tf, where k=Occurrence]
  note obs_4 = ri_paper_occurrence_equational_characterization(3)[OF fg te tf]
  show ?thesis
  proof (intro conjI)
    show "ri_input_ewbc Occurrence G e f D \<longleftrightarrow> ri_input_iso Occurrence e Occurrence f"
      by (fact obs_1)
    show "ri_input_iso Occurrence e Occurrence f \<longleftrightarrow> ri_input_sbc Occurrence G e f D"
      by (fact obs_2)
    show "ri_input_sbc Occurrence G e f D \<longleftrightarrow> ri_input_wbc Occurrence G e f D"
      by (fact obs_3)
    show "ri_input_wbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D"
      by (fact obs_4)
  qed
qed

end
