theory RI_RW6_D5_Completeness
  imports "RI_RW6_D5_Descent.RI_RW6_D5_Descent"
begin

text \<open>Strong induction on the number of actual occurrence roles, for
  arbitrary typed inputs. NNF is constructed inside each induction step;
  neither the induction hypothesis nor the public theorem requires NNF.\<close>

lemma rw5_roles_card_pos:
  fixes e :: ri_input
  shows "0 < card (ri_roles e)"
proof -
  have fin: "finite (ri_roles e)" by (rule rw4_roles_finite)
  have ne: "ri_roles e \<noteq> {}" by (rule rw4_roles_nonempty)
  have proper: "({}::bool list set) \<subset> ri_roles e"
  proof (rule psubsetI)
    show "({}::bool list set) \<subseteq> ri_roles e" by simp
    show "({}::bool list set) \<noteq> ri_roles e" using ne by auto
  qed
  have lt: "card ({}::bool list set) < card (ri_roles e)"
    by (rule psubset_card_mono[OF fin proper])
  show ?thesis using lt by simp
qed

lemma rw5_eq_role_card:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim"
    and e f :: ri_input
  assumes derived: "rw6_eq G e f D"
  shows "card (ri_roles e) = card (ri_roles f)"
proof -
  have iso: "rw3_role_iso e f" by (rule rw3_eq_role_sound[OF derived])
  show ?thesis by (rule rw4_iso_card[OF iso])
qed

lemma rw5_nnf_step:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim"
    and e f :: ri_input
  assumes te: "ri_input_dim G e D" and tf: "ri_input_dim G f D"
    and en: "rw3_nnf e" and fnnf: "rw3_nnf f"
    and iso: "rw3_role_iso e f"
    and smaller: "\<And>t u A. card (ri_roles t) < card (ri_roles e) \<Longrightarrow>
      ri_input_dim G t A \<Longrightarrow> ri_input_dim G u A \<Longrightarrow>
      rw3_role_iso t u \<Longrightarrow> rw6_eq G t u A"
  shows "rw6_eq G e f D"
proof (cases "card (ri_roles e)=1")
  case True
  show ?thesis by (rule rw4_nnf_base[OF en fnnf True iso te])
next
  case False
  have pos: "0 < card (ri_roles e)" by (rule rw5_roles_card_pos)
  have large: "1 < card (ri_roles e)" using pos False by arith
  from rw5_nnf_composite[OF en large] obtain b :: bool and x y :: ri_input
    where root_eq: "e=rw4_op b x y"
    by (elim exE) (rule that; assumption)
  have many: "1 < length (rw4_flat b e)" unfolding root_eq by (rule rw5_root_flat_large)
  show ?thesis
  proof (rule rw5_nnf_composite_step[where G=G and D=D and e=e and f=f and b=b])
    show "ri_input_dim G e D" by (fact te)
    show "ri_input_dim G f D" by (fact tf)
    show "rw3_nnf e" by (fact en)
    show "rw3_nnf f" by (fact fnnf)
    show "rw3_role_iso e f" by (fact iso)
    show "1 < length (rw4_flat b e)" by (fact many)
    fix t u :: ri_input and A :: "'g ri_dim"
    assume lt: "card (ri_roles t) < card (ri_roles e)" and tt: "ri_input_dim G t A"
      and ut: "ri_input_dim G u A" and tu: "rw3_role_iso t u"
    show "rw6_eq G t u A" by (rule smaller[OF lt tt ut tu])
  qed
qed

lemma rw5_role_complete_measure:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim"
    and e f :: ri_input and n :: nat
  assumes measure_eq: "card (ri_roles e) = n"
    and te: "ri_input_dim G e D" and tf: "ri_input_dim G f D"
    and iso: "rw3_role_iso e f"
  shows "rw6_eq G e f D"
  using measure_eq te tf iso
proof (induction n arbitrary: e f D rule: less_induct)
  case (less n)
  have en_ex: "\<exists>p. rw3_nnf p \<and> rw6_eq G e p D"
    by (rule conjunct1[OF rw3_typed_nnf[OF less.prems(2)]])
  from en_ex obtain p :: ri_input where pn: "rw3_nnf p" and ep: "rw6_eq G e p D"
    by (elim exE conjE) (rule that; assumption)
  have fn_ex: "\<exists>q. rw3_nnf q \<and> rw6_eq G f q D"
    by (rule conjunct1[OF rw3_typed_nnf[OF less.prems(3)]])
  from fn_ex obtain q :: ri_input where qn: "rw3_nnf q" and fq: "rw6_eq G f q D"
    by (elim exE conjE) (rule that; assumption)
  have pt: "ri_input_dim G p D" by (rule conjunct2[OF rw6_eq_typed[OF ep]])
  have qt: "ri_input_dim G q D" by (rule conjunct2[OF rw6_eq_typed[OF fq]])
  have peq: "rw6_eq G p e D" by (rule rw6_eq.Sym[OF ep])
  have pe: "rw3_role_iso p e" by (rule rw3_eq_role_sound[OF peq])
  have fq_iso: "rw3_role_iso f q" by (rule rw3_eq_role_sound[OF fq])
  have pf: "rw3_role_iso p f" by (rule rw3_pres_trans[OF pe less.prems(4)])
  have pq: "rw3_role_iso p q" by (rule rw3_pres_trans[OF pf fq_iso])
  have cp: "card (ri_roles p) = card (ri_roles e)" by (rule rw5_eq_role_card[OF peq])
  have p_measure: "card (ri_roles p) = n" by (rule trans[OF cp less.prems(1)])
  have core_eq: "rw6_eq G p q D"
  proof (rule rw5_nnf_step[where G=G and D=D and e=p and f=q])
    show "ri_input_dim G p D" by (fact pt)
    show "ri_input_dim G q D" by (fact qt)
    show "rw3_nnf p" by (fact pn)
    show "rw3_nnf q" by (fact qn)
    show "rw3_role_iso p q" by (fact pq)
    fix t u :: ri_input and A :: "'g ri_dim"
    assume lt: "card (ri_roles t) < card (ri_roles p)"
      and tt: "ri_input_dim G t A" and ut: "ri_input_dim G u A"
      and tu: "rw3_role_iso t u"
    have lt_n: "card (ri_roles t) < n" by (fact lt[unfolded p_measure])
    show "rw6_eq G t u A"
    proof (rule less.IH[OF lt_n])
      show "card (ri_roles t) = card (ri_roles t)" by (rule refl)
      show "ri_input_dim G t A" by (fact tt)
      show "ri_input_dim G u A" by (fact ut)
      show "rw3_role_iso t u" by (fact tu)
    qed
  qed
  have eq_q: "rw6_eq G e q D" by (rule rw6_eq.Trans[OF ep core_eq])
  have reverse_eq: "rw6_eq G q f D" by (rule rw6_eq.Sym[OF fq])
  show ?case by (rule rw6_eq.Trans[OF eq_q reverse_eq])
qed

(* No NNF, finite-context, completeness premise or grade restriction beyond
   ab_group_add is present in either public algebraic statement. *)
theorem rw5_role_complete:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim"
    and e f :: ri_input
  assumes te: "ri_input_dim G e D" and tf: "ri_input_dim G f D"
    and iso: "rw3_role_iso e f"
  shows "rw6_eq G e f D"
proof (rule rw5_role_complete_measure[where G=G and D=D and e=e and f=f and n="card (ri_roles e)"])
  show "card (ri_roles e) = card (ri_roles e)" by (rule refl)
  show "ri_input_dim G e D" by (fact te)
  show "ri_input_dim G f D" by (fact tf)
  show "rw3_role_iso e f" by (fact iso)
qed

theorem rw5_occurrence_complete:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim"
    and e f :: ri_input
  assumes te: "ri_input_dim G e D" and tf: "ri_input_dim G f D"
    and iso: "ri_input_iso Occurrence e Occurrence f"
  shows "rw6_eq G e f D"
proof -
  have role_iso: "rw3_role_iso e f" by (rule rw3_role_iso_iff[THEN iffD2, OF iso])
  show ?thesis by (rule rw5_role_complete[OF te tf role_iso])
qed

theorem rw5_occurrence_equations_iff:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim"
    and e f :: ri_input
  assumes te: "ri_input_dim G e D" and tf: "ri_input_dim G f D"
  shows "ri_input_iso Occurrence e Occurrence f \<longleftrightarrow> rw6_eq G e f D"
proof (rule iffI)
  assume iso: "ri_input_iso Occurrence e Occurrence f"
  show "rw6_eq G e f D" by (rule rw5_occurrence_complete[OF te tf iso])
next
  assume derived: "rw6_eq G e f D"
  show "ri_input_iso Occurrence e Occurrence f" by (rule rw3_equations_sound[OF derived])
qed

end
