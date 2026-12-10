theory RI_Owner_SC_Compatible_Transport
  imports RI_Bound_Output_Exposure_Converse
begin

section \<open>Active Owner Extraction\<close>

(* Source theory: RI_Active_Owner_Extraction (v1.1.0). Original body follows. *)

text \<open>Open one selected active restriction, leaving every other
  constructor in place. The opening coordinate is absent from the
  entire path environment; an inactive continuation is never traversed.
  This is a presentation certificate, not a new LTS rule or a physical
  declaration ID attached to the alpha quotient.\<close>

inductive ri_owner_extract :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  OEHere: "n \<notin> dom G \<Longrightarrow> ri_proc_wf (G(n := Some K)) T P \<Longrightarrow>
    ri_owner_extract G T n K (RIPNew n K P) P"
| OELeft: "ri_owner_extract G T n K P A \<Longrightarrow> ri_proc_wf G T Q \<Longrightarrow>
    ri_owner_extract G T n K (RIPPar P Q) (RIPPar A Q)"
| OERight: "ri_proc_wf G T P \<Longrightarrow> ri_owner_extract G T n K Q B \<Longrightarrow>
    ri_owner_extract G T n K (RIPPar P Q) (RIPPar P B)"
| OENew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> m \<notin> dom G \<Longrightarrow>
    ri_owner_extract (G(m := Some L)) T n K P A \<Longrightarrow>
    ri_owner_extract G T n K (RIPNew m L P) (RIPNew m L A)"

lemma ri_owner_extract_fresh:
  assumes at: "ri_owner_extract G T n K P A"
  shows "n \<notin> dom G"
  using at
proof (induction rule: ri_owner_extract.induct)
  case OEHere
  show ?case by (fact OEHere.hyps(1))
next
  case OELeft
  show ?case by (fact OELeft.IH)
next
  case OERight
  show ?case by (fact OERight.IH)
next
  case (OENew G T m L n K P A)
  show ?case
  proof
    assume hit_at: "n \<in> dom G"
    have hit_big: "n \<in> dom (G(m := Some L))"
      unfolding ri_scope_dom_update by (rule insertI2, fact hit_at)
    from OENew.IH hit_big show False by (rule notE)
  qed
qed

lemma ri_owner_close_wf:
  assumes nf: "n \<notin> dom G" and wf_at: "ri_proc_wf (G(n := Some K)) T P"
  shows "ri_proc_wf G T (RIPNew n K P)"
proof -
  note fin_at = ri_proc_wf_finite[OF wf_at]
  have fg: "finite (dom G)" using fin_at[THEN conjunct1] unfolding ri_scope_dom_update by auto
  show ?thesis by (rule ri_proc_wf.WFNew, fact fg, fact fin_at[THEN conjunct2], fact nf, fact wf_at)
qed

lemma ri_owner_extract_source:
  assumes at: "ri_owner_extract G T n K P A"
  shows "ri_proc_wf G T P"
  using at
proof (induction rule: ri_owner_extract.induct)
  case OEHere
  show ?case by (rule ri_owner_close_wf, fact OEHere.hyps(1), fact OEHere.hyps(2))
next
  case OELeft
  note fin_at = ri_proc_wf_finite[OF OELeft.hyps(2)]
  show ?case by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact OELeft.IH, fact OELeft.hyps(2))
next
  case OERight
  note fin_at = ri_proc_wf_finite[OF OERight.hyps(1)]
  show ?case by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact OERight.hyps(1), fact OERight.IH)
next
  case OENew
  show ?case by (rule ri_proc_wf.WFNew, fact OENew.hyps(1), fact OENew.hyps(2), fact OENew.hyps(3), fact OENew.IH)
qed

lemma ri_owner_weaken_one:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf_at: "ri_proc_wf G T P" and nf: "n \<notin> dom G"
  shows "ri_proc_wf (G(n := Some K)) T P"
proof -
  note fin_at = ri_proc_wf_finite[OF wf_at]
  show ?thesis by (rule ri_proc_wf_weaken, fact wf_at, rule ri_ctx_update_finite,
      fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend,
      fact nf, simp add: ri_ctx_extends_def)
qed

lemma ri_owner_extract_target:
  assumes at: "ri_owner_extract G T n K P A"
  shows "ri_proc_wf (G(n := Some K)) T A"
  using at
proof (induction rule: ri_owner_extract.induct)
  case OEHere
  show ?case by (fact OEHere.hyps(2))
next
  case (OELeft G T n K P A Q)
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact OELeft.hyps(1))
  have q_at: "ri_proc_wf (G(n := Some K)) T Q"
    by (rule ri_owner_weaken_one, fact OELeft.hyps(2), fact nf)
  note fin_at = ri_proc_wf_finite[OF q_at]
  show ?case by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact OELeft.IH, fact q_at)
next
  case (OERight G T P n K Q B)
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact OERight.hyps(2))
  have p_at: "ri_proc_wf (G(n := Some K)) T P"
    by (rule ri_owner_weaken_one, fact OERight.hyps(1), fact nf)
  note fin_at = ri_proc_wf_finite[OF p_at]
  show ?case by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact p_at, fact OERight.IH)
next
  case (OENew G T m L n K P A)
  have fresh_big: "n \<notin> dom (G(m := Some L))" by (rule ri_owner_extract_fresh, fact OENew.hyps(4))
  have mn: "m \<noteq> n" using fresh_big unfolding ri_scope_dom_update by auto
  have mf: "m \<notin> dom (G(n := Some K))" using OENew.hyps(3) mn unfolding ri_scope_dom_update by auto
  have env_at: "(G(m := Some L))(n := Some K) = (G(n := Some K))(m := Some L)"
    by (rule ri_sc_update_comm, fact mn)
  show ?case by (rule ri_proc_wf.WFNew, rule ri_ctx_update_finite, fact OENew.hyps(1),
      fact OENew.hyps(2), fact mf, fact OENew.IH[unfolded env_at])
qed

text \<open>Derived commutation and scope hoisting, retaining the literal
  opened term. No new SC generator is introduced.\<close>
lemma ri_owner_new_comm_wf:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and mf: "m \<notin> dom G" and nm: "n \<noteq> m"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf_at: "ri_proc_wf ((G(n := Some K))(m := Some L)) T P"
  shows "ri_sc G T (RIPNew n K (RIPNew m L P)) (RIPNew m L (RIPNew n K P))"
proof -
  have mf_big: "m \<notin> dom (G(n := Some K))" using mf nm unfolding ri_scope_dom_update by auto
  have nf_big: "n \<notin> dom (G(m := Some L))" using nf nm unfolding ri_scope_dom_update by auto
  have env_at: "(G(n := Some K))(m := Some L) = (G(m := Some L))(n := Some K)"
    by (rule ri_sc_update_comm, fact nm)
  have lhs: "ri_proc_wf G T (RIPNew n K (RIPNew m L P))"
    by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact nf, rule ri_proc_wf.WFNew,
        rule ri_ctx_update_finite, fact fg, fact ft, fact mf_big, fact wf_at)
  have rhs: "ri_proc_wf G T (RIPNew m L (RIPNew n K P))"
    by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact mf, rule ri_proc_wf.WFNew,
        rule ri_ctx_update_finite, fact fg, fact ft, fact nf_big, fact wf_at[unfolded env_at])
  show ?thesis by (rule ri_sc.SCNewComm, fact nf, fact mf, fact nm, fact lhs, fact rhs)
qed

lemma ri_owner_hoist_left:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and wf_at: "ri_proc_wf (G(n := Some K)) T A"
    and q_at: "ri_proc_wf G T Q"
  shows "ri_sc G T (RIPPar (RIPNew n K A) Q) (RIPNew n K (RIPPar A Q))"
proof -
  note fin_at = ri_proc_wf_finite[OF q_at]
  have new_at: "ri_proc_wf G T (RIPNew n K A)"
    by (rule ri_proc_wf.WFNew, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact nf, fact wf_at)
  have q_big: "ri_proc_wf (G(n := Some K)) T Q"
    by (rule ri_owner_weaken_one, fact q_at, fact nf)
  have unused_at: "n \<notin> ri_proc_names Q" using ri_proc_wf_names[OF q_at] nf by blast
  have first_at: "ri_sc G T (RIPPar (RIPNew n K A) Q) (RIPPar Q (RIPNew n K A))"
    by (rule ri_sc_par_comm_wf, fact new_at, fact q_at)
  have mid_at: "ri_sc G T (RIPPar Q (RIPNew n K A)) (RIPNew n K (RIPPar Q A))"
    by (rule ri_sc.SCSym, rule ri_sc_extrusion, fact nf, fact unused_at, fact q_big, fact wf_at)
  have end_at: "ri_sc G T (RIPNew n K (RIPPar Q A)) (RIPNew n K (RIPPar A Q))"
    by (rule ri_sc.SCNew, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact nf,
        rule ri_sc_par_comm_wf, fact q_big, fact wf_at)
  show ?thesis by (rule ri_sc.SCTrans, fact first_at, rule ri_sc.SCTrans, fact mid_at, fact end_at)
qed

lemma ri_owner_extract_reclose:
  assumes at: "ri_owner_extract G T n K P A"
  shows "ri_sc G T P (RIPNew n K A)"
  using at
proof (induction rule: ri_owner_extract.induct)
  case OEHere
  show ?case by (rule ri_sc.SCRef, rule ri_owner_close_wf, fact OEHere.hyps(1), fact OEHere.hyps(2))
next
  case (OELeft G T n K P A Q)
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact OELeft.hyps(1))
  have first_at: "ri_sc G T (RIPPar P Q) (RIPPar (RIPNew n K A) Q)"
    by (rule ri_sc_par_left, fact OELeft.IH, fact OELeft.hyps(2))
  have end_at: "ri_sc G T (RIPPar (RIPNew n K A) Q) (RIPNew n K (RIPPar A Q))"
    by (rule ri_owner_hoist_left, fact nf, rule ri_owner_extract_target, fact OELeft.hyps(1), fact OELeft.hyps(2))
  show ?case by (rule ri_sc.SCTrans, fact first_at, fact end_at)
next
  case (OERight G T P n K Q B)
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact OERight.hyps(2))
  have unused_at: "n \<notin> ri_proc_names P" using ri_proc_wf_names[OF OERight.hyps(1)] nf by blast
  have first_at: "ri_sc G T (RIPPar P Q) (RIPPar P (RIPNew n K B))"
    by (rule ri_sc_par_right, fact OERight.hyps(1), fact OERight.IH)
  have end_at: "ri_sc G T (RIPPar P (RIPNew n K B)) (RIPNew n K (RIPPar P B))"
    by (rule ri_sc.SCSym, rule ri_sc_extrusion, fact nf, fact unused_at,
        rule ri_owner_weaken_one, fact OERight.hyps(1), fact nf,
        rule ri_owner_extract_target, fact OERight.hyps(2))
  show ?case by (rule ri_sc.SCTrans, fact first_at, fact end_at)
next
  case (OENew G T m L n K P A)
  have fresh_big: "n \<notin> dom (G(m := Some L))" by (rule ri_owner_extract_fresh, fact OENew.hyps(4))
  have nf: "n \<notin> dom G" and mn: "m \<noteq> n" using fresh_big unfolding ri_scope_dom_update by auto+
  have first_at: "ri_sc G T (RIPNew m L P) (RIPNew m L (RIPNew n K A))"
    by (rule ri_sc.SCNew, fact OENew.hyps(1), fact OENew.hyps(2), fact OENew.hyps(3), fact OENew.IH)
  have end_at: "ri_sc G T (RIPNew m L (RIPNew n K A)) (RIPNew n K (RIPNew m L A))"
    by (rule ri_owner_new_comm_wf, fact OENew.hyps(3), fact nf, fact mn,
        fact OENew.hyps(1), fact OENew.hyps(2), rule ri_owner_extract_target, fact OENew.hyps(4))
  show ?case by (rule ri_sc.SCTrans, fact first_at, fact end_at)
qed

lemma ri_owner_extract_names:
  assumes at: "ri_owner_extract G T n K P A"
  shows "ri_proc_names P = ri_proc_names A - {n}"
proof -
  have sc_at: "ri_sc G T P (RIPNew n K A)" by (rule ri_owner_extract_reclose, fact at)
  show ?thesis by (fact ri_sc_names[OF sc_at, unfolded ri_names_new])
qed

text \<open>The literal opened body can be used in an actual Open. This
  implication does not choose a different output or assert that an
  arbitrary outer BOut selects the extracted owner.\<close>
lemma ri_owner_extract_bout:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes at: "ri_owner_extract G T n K P A"
    and chan_at: "G a = Some RINameKind"
    and child_at: "ri_lts k (G(n := Some K)) T A (RIANOut a n) Q"
  shows "ri_lts k G T P (RIABOut a n K) Q"
proof -
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact at)
  have subj: "a \<in> dom G" by (rule domI, fact chan_at)
  have an: "a \<noteq> n" using subj nf by auto
  have tgt_at: "ri_proc_wf (G(n := Some K)) T Q"
    by (fact ri_lts_subject[OF child_at, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have src_at: "ri_proc_wf G T (RIPNew n K A)"
    by (rule ri_owner_close_wf, fact nf, rule ri_owner_extract_target, fact at)
  have form_at: "ri_lts_ok G T (RIPNew n K A) (RIABOut a n K) Q"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact src_at, rule conjI, rule conjI, fact chan_at, fact nf, fact tgt_at)
  have middle_at: "ri_lts k G T (RIPNew n K A) (RIABOut a n K) Q"
    by (rule ri_lts.LOpen, fact nf, fact an, fact child_at, fact form_at)
  show ?thesis by (rule ri_lts_source_sc, rule ri_owner_extract_reclose, fact at, fact middle_at)
qed


section \<open>Owner Extraction Transport\<close>

(* Source theory: RI_Owner_Extraction_Transport (v1.1.0). Original body follows. *)

lemma ri_owner_extract_perm:
  assumes at: "ri_owner_extract G T n K P A"
  shows "ri_owner_extract (p \<bullet> G) (p \<bullet> T) (p \<bullet> n) K (p \<bullet> P) (p \<bullet> A)"
  using at
proof (induction rule: ri_owner_extract.induct)
  case OEHere
  note wf_at = ri_proc_wf_perm_forward[where p=p, OF OEHere.hyps(2), unfolded ri_ctx_update_perm]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_owner_extract.OEHere, rule ri_ctx_absent_perm, fact OEHere.hyps(1), fact wf_at)
next
  case OELeft
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_owner_extract.OELeft, fact OELeft.IH, rule ri_proc_wf_perm_forward, fact OELeft.hyps(2))
next
  case OERight
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_owner_extract.OERight, rule ri_proc_wf_perm_forward, fact OERight.hyps(1), fact OERight.IH)
next
  case OENew
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_owner_extract.OENew, rule ri_ctx_perm_finite, fact OENew.hyps(1),
        rule ri_ctx_perm_finite, fact OENew.hyps(2), rule ri_ctx_absent_perm, fact OENew.hyps(3),
        fact OENew.IH[unfolded ri_ctx_update_perm])
qed

lemma ri_owner_extract_refresh:
  assumes at: "ri_owner_extract G T n K P A" and mf: "m \<notin> dom G"
  shows "ri_owner_extract G T m K P ((atom n \<rightleftharpoons> atom m) \<bullet> A)"
proof -
  have wf_at: "ri_proc_wf G T P" by (rule ri_owner_extract_source, fact at)
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact at)
  note fin_at = ri_proc_wf_finite[OF wf_at]
  let ?p = "(atom n \<rightleftharpoons> atom m)"
  note fixed_at = ri_name_swap_outer[OF fin_at[THEN conjunct1] fin_at[THEN conjunct2] nf mf]
  have fixed_p: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, fact wf_at, fact nf, fact mf)
  have pn: "?p \<bullet> n = m" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have moved_at: "ri_owner_extract (?p \<bullet> G) (?p \<bullet> T) (?p \<bullet> n) K (?p \<bullet> P) (?p \<bullet> A)"
    by (rule ri_owner_extract_perm, fact at)
  show ?thesis by (fact moved_at[unfolded fixed_at pn fixed_p])
qed

text \<open>Strengthening follows the selected path, rather than choosing
  a different owner in a newly typed representative. The source names
  exclude the selected binder; the opened body may use that name.\<close>
lemma ri_owner_extract_strengthen:
  assumes at: "ri_owner_extract G T n K P A" and ext_at: "ri_ctx_extends H G"
    and names_at: "ri_proc_names P \<subseteq> dom H"
  shows "ri_owner_extract H T n K P A"
  using at ext_at names_at
proof (induction arbitrary: H rule: ri_owner_extract.induct)
  case (OEHere n G K T P)
  have nf: "n \<notin> dom H" by (rule ri_ctx_extends_absent_small, fact OEHere.prems(1), fact OEHere.hyps(1))
  have ext_big: "ri_ctx_extends (H(n := Some K)) (G(n := Some K))"
    by (rule ri_ctx_extends_update_same, fact OEHere.prems(1))
  have sub_at: "ri_proc_names P \<subseteq> dom (H(n := Some K))"
    using OEHere.prems(2) unfolding ri_names_new ri_scope_dom_update by auto
  show ?case by (rule ri_owner_extract.OEHere, fact nf, rule ri_proc_wf_restrict_names,
      fact OEHere.hyps(2), fact ext_big, fact sub_at)
next
  case (OELeft G T n K P A Q)
  have p_at: "ri_proc_names P \<subseteq> dom H" and q_at: "ri_proc_names Q \<subseteq> dom H"
    using OELeft.prems(2) unfolding ri_names_par by auto+
  show ?case by (rule ri_owner_extract.OELeft, rule OELeft.IH, fact OELeft.prems(1), fact p_at,
      rule ri_proc_wf_restrict_names, fact OELeft.hyps(2), fact OELeft.prems(1), fact q_at)
next
  case (OERight G T P n K Q B)
  have p_at: "ri_proc_names P \<subseteq> dom H" and q_at: "ri_proc_names Q \<subseteq> dom H"
    using OERight.prems(2) unfolding ri_names_par by auto+
  show ?case by (rule ri_owner_extract.OERight, rule ri_proc_wf_restrict_names,
      fact OERight.hyps(1), fact OERight.prems(1), fact p_at, rule OERight.IH, fact OERight.prems(1), fact q_at)
next
  case (OENew G T m L n K P A)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small, fact OENew.prems(1), fact OENew.hyps(1))
  have mf: "m \<notin> dom H" by (rule ri_ctx_extends_absent_small, fact OENew.prems(1), fact OENew.hyps(3))
  have ext_big: "ri_ctx_extends (H(m := Some L)) (G(m := Some L))"
    by (rule ri_ctx_extends_update_same, fact OENew.prems(1))
  have sub_at: "ri_proc_names P \<subseteq> dom (H(m := Some L))"
    using OENew.prems(2) unfolding ri_names_new ri_scope_dom_update by auto
  show ?case by (rule ri_owner_extract.OENew, fact fh, fact OENew.hyps(2), fact mf,
      rule OENew.IH, fact ext_big, fact sub_at)
qed

text \<open>Weakening allows arbitrary clashes with *retained* printed
  binders. The induction is generalized over the permutation of the
  entire current subtree, so a retained binder can be refreshed before
  applying the very same induction hypothesis. The selected coordinate
  is held fixed in this refresh.\<close>
lemma ri_owner_extract_weaken_perm:
  assumes at: "ri_owner_extract G T n K P A"
    and ext_at: "ri_ctx_extends (p \<bullet> G) H"
    and nf: "p \<bullet> n \<notin> dom H" and fh: "finite (dom H)"
  shows "ri_owner_extract H (p \<bullet> T) (p \<bullet> n) K (p \<bullet> P) (p \<bullet> A)"
  using at ext_at nf fh
proof (induction arbitrary: H p rule: ri_owner_extract.induct)
  case OEHere
  note wf_at = ri_proc_wf_perm_forward[where p=p, OF OEHere.hyps(2), unfolded ri_ctx_update_perm]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_owner_extract.OEHere, fact OEHere.prems(2), rule ri_proc_wf_weaken, fact wf_at,
        rule ri_ctx_update_finite, fact OEHere.prems(3), rule ri_proc_wf_finite[THEN conjunct2], fact wf_at,
        rule ri_ctx_extends_update_same, fact OEHere.prems(1), simp add: ri_ctx_extends_def)
next
  case OELeft
  note wf_at = ri_proc_wf_perm_forward[where p=p, OF OELeft.hyps(2)]
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_owner_extract.OELeft, rule OELeft.IH, fact OELeft.prems(1), fact OELeft.prems(2), fact OELeft.prems(3),
        rule ri_proc_wf_weaken, fact wf_at, fact OELeft.prems(3), rule ri_proc_wf_finite[THEN conjunct2], fact wf_at,
        fact OELeft.prems(1), simp add: ri_ctx_extends_def)
next
  case OERight
  note wf_at = ri_proc_wf_perm_forward[where p=p, OF OERight.hyps(1)]
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_owner_extract.OERight, rule ri_proc_wf_weaken, fact wf_at, fact OERight.prems(3),
        rule ri_proc_wf_finite[THEN conjunct2], fact wf_at, fact OERight.prems(1), simp add: ri_ctx_extends_def,
        rule OERight.IH, fact OERight.prems(1), fact OERight.prems(2), fact OERight.prems(3))
next
  case (OENew G T m L n K P A)
  let ?E = "p \<bullet> G"
  let ?U = "p \<bullet> T"
  let ?b = "p \<bullet> m"
  let ?c = "p \<bullet> n"
  have fe: "finite (dom ?E)" by (rule ri_ctx_perm_finite, fact OENew.hyps(1))
  have fu: "finite (dom ?U)" by (rule ri_ctx_perm_finite, fact OENew.hyps(2))
  have bf: "?b \<notin> dom ?E" by (rule ri_ctx_absent_perm, fact OENew.hyps(3))
  have fresh_big: "n \<notin> dom (G(m := Some L))" by (rule ri_owner_extract_fresh, fact OENew.hyps(4))
  have cf_mid: "?c \<notin> dom (p \<bullet> (G(m := Some L)))"
    by (rule ri_ctx_absent_perm, fact fresh_big)
  have cf: "?c \<notin> dom (?E(?b := Some L))"
    by (fact cf_mid[unfolded ri_ctx_update_perm])
  have bc: "?b \<noteq> ?c" using cf unfolding ri_scope_dom_update by auto
  have finite_at: "finite (atom ` insert ?c (dom H))" using OENew.prems(3) by simp
  obtain d :: ri_name where outside_at: "atom d \<notin> atom ` insert ?c (dom H)"
    by (rule obtain_at_base[OF finite_at])
  have dh: "d \<notin> dom H" and dc: "d \<noteq> ?c" using outside_at by auto+
  have de: "d \<notin> dom ?E" by (rule ri_ctx_extends_absent_small, fact OENew.prems(1), fact dh)
  let ?q = "(atom ?b \<rightleftharpoons> atom d)"
  note fixed_at = ri_name_swap_outer[OF fe fu bf de]
  have qb: "?q \<bullet> ?b = d" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have bca: "atom ?b \<noteq> atom ?c" using bc by simp
  have dca: "atom d \<noteq> atom ?c" using dc by simp
  have qc: "?q \<bullet> ?c = ?c" by (rule ri_swap_fix_atom, fact bca, fact dca)
  have env_at: "(?q + p) \<bullet> (G(m := Some L)) = ?E(d := Some L)"
    by (simp only: permute_plus ri_ctx_update_perm fixed_at qb)
  have val_at: "(?q + p) \<bullet> T = ?U" by (simp only: permute_plus fixed_at)
  have name_at: "(?q + p) \<bullet> n = ?c" by (simp only: permute_plus qc)
  have ext_big: "ri_ctx_extends ((?q + p) \<bullet> (G(m := Some L))) (H(d := Some L))"
    unfolding env_at by (rule ri_ctx_extends_update_same, fact OENew.prems(1))
  have fresh_h: "(?q + p) \<bullet> n \<notin> dom (H(d := Some L))"
    using OENew.prems(2) dc unfolding name_at ri_scope_dom_update by simp
  have finite_h: "finite (dom (H(d := Some L)))" by (rule ri_ctx_update_finite, fact OENew.prems(3))
  have inner_at: "ri_owner_extract (H(d := Some L)) ((?q + p) \<bullet> T) ((?q + p) \<bullet> n) K
      ((?q + p) \<bullet> P) ((?q + p) \<bullet> A)"
    by (rule OENew.IH, fact ext_big, fact fresh_h, fact finite_h)
  have inner_mid: "ri_owner_extract (H(d := Some L)) ?U ?c K
      ((?q + p) \<bullet> P) ((?q + p) \<bullet> A)"
    by (fact inner_at[unfolded val_at name_at])
  have inner_new: "ri_owner_extract (H(d := Some L)) ?U ?c K (?q \<bullet> (p \<bullet> P)) (?q \<bullet> (p \<bullet> A))"
    by (fact inner_mid[unfolded permute_plus])
  have out_at: "ri_owner_extract H ?U ?c K (RIPNew d L (?q \<bullet> (p \<bullet> P))) (RIPNew d L (?q \<bullet> (p \<bullet> A)))"
    by (rule ri_owner_extract.OENew, fact OENew.prems(3), fact fu, fact dh, fact inner_new)
  have source_at: "ri_proc_wf (?E(?b := Some L)) ?U (p \<bullet> P)"
    by (rule ri_proc_wf_perm_forward[OF ri_owner_extract_source[OF OENew.hyps(4)], unfolded ri_ctx_update_perm])
  have target_at: "ri_proc_wf ((?E(?b := Some L))(?c := Some K)) ?U (p \<bullet> A)"
    by (rule ri_proc_wf_perm_forward[OF ri_owner_extract_target[OF OENew.hyps(4)], unfolded ri_ctx_update_perm])
  have env_comm: "(?E(?b := Some L))(?c := Some K) = (?E(?c := Some K))(?b := Some L)"
    by (rule ri_sc_update_comm, fact bc)
  have df_big: "d \<notin> dom (?E(?c := Some K))" using de dc unfolding ri_scope_dom_update by auto
  have alpha_p: "RIPNew ?b L (p \<bullet> P) = RIPNew d L (?q \<bullet> (p \<bullet> P))"
    by (rule ri_new_typed_alpha, fact source_at, fact de)
  have alpha_a: "RIPNew ?b L (p \<bullet> A) = RIPNew d L (?q \<bullet> (p \<bullet> A))"
    by (rule ri_new_typed_alpha, fact target_at[unfolded env_comm], fact df_big)
  show ?case unfolding ri_proc.perm_simps permute_pure alpha_p alpha_a by (fact out_at)
qed

lemma ri_owner_extract_weaken:
  assumes at: "ri_owner_extract G T n K P A" and ext_at: "ri_ctx_extends G H"
    and nf: "n \<notin> dom H" and fh: "finite (dom H)"
  shows "ri_owner_extract H T n K P A"
proof -
  have ext0: "ri_ctx_extends ((0::perm) \<bullet> G) H" by (simp only: permute_zero, fact ext_at)
  have nf0: "(0::perm) \<bullet> n \<notin> dom H" by (simp only: permute_zero, fact nf)
  have moved_at: "ri_owner_extract H ((0::perm) \<bullet> T) ((0::perm) \<bullet> n) K ((0::perm) \<bullet> P) ((0::perm) \<bullet> A)"
    by (rule ri_owner_extract_weaken_perm, fact at, fact ext0, fact nf0, fact fh)
  show ?thesis by (fact moved_at[unfolded permute_zero])
qed


section \<open>Owner SC Local Squares\<close>

(* Source theory: RI_Owner_SC_Local_Squares (v1.1.0). Original body follows. *)

text \<open>Actual selected-owner squares for the two scope-moving SC
  generators. A square has two extraction certificates and an original
  typed SC between the opened bodies. Its reverse uses the same two
  certificates and the symmetric SC, not another selected owner.
  These lemmas take the selected position in the elementary rule as
  input; they do not yet invert arbitrary extraction certificates at
  alpha-equivalent constructor representatives.\<close>

definition ri_owner_square where
  "ri_owner_square G T n K P Q A B \<longleftrightarrow>
    ri_owner_extract G T n K P A \<and> ri_owner_extract G T n K Q B \<and>
    ri_sc (G(n := Some K)) T A B"

lemma ri_owner_squareI:
  assumes l: "ri_owner_extract G T n K P A" and r: "ri_owner_extract G T n K Q B"
    and s: "ri_sc (G(n := Some K)) T A B"
  shows "ri_owner_square G T n K P Q A B"
  unfolding ri_owner_square_def by (rule conjI, fact l, rule conjI, fact r, fact s)

lemma ri_owner_square_sym:
  assumes sq: "ri_owner_square G T n K P Q A B"
  shows "ri_owner_square G T n K Q P B A"
proof -
  note l = sq[unfolded ri_owner_square_def, THEN conjunct1]
  note r = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct1]
  note sc_at = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct2]
  show ?thesis by (rule ri_owner_squareI, fact r, fact l, rule ri_sc.SCSym, fact sc_at)
qed

lemma ri_owner_square_new_comm_outer:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and mf: "m \<notin> dom G" and nm: "n \<noteq> m"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf_at: "ri_proc_wf ((G(n := Some K))(m := Some L)) T P"
  shows "ri_owner_square G T n K
      (RIPNew n K (RIPNew m L P)) (RIPNew m L (RIPNew n K P))
      (RIPNew m L P) (RIPNew m L P)"
proof -
  have mf_big: "m \<notin> dom (G(n := Some K))" using mf nm unfolding ri_scope_dom_update by auto
  have nf_big: "n \<notin> dom (G(m := Some L))" using nf nm unfolding ri_scope_dom_update by auto
  have env_at: "(G(n := Some K))(m := Some L) = (G(m := Some L))(n := Some K)"
    by (rule ri_sc_update_comm, fact nm)
  have body_at: "ri_proc_wf (G(n := Some K)) T (RIPNew m L P)"
    by (rule ri_owner_close_wf, fact mf_big, fact wf_at)
  have l: "ri_owner_extract G T n K (RIPNew n K (RIPNew m L P)) (RIPNew m L P)"
    by (rule ri_owner_extract.OEHere, fact nf, fact body_at)
  have r: "ri_owner_extract G T n K (RIPNew m L (RIPNew n K P)) (RIPNew m L P)"
    by (rule ri_owner_extract.OENew, fact fg, fact ft, fact mf,
        rule ri_owner_extract.OEHere, fact nf_big, fact wf_at[unfolded env_at])
  show ?thesis by (rule ri_owner_squareI, fact l, fact r, rule ri_sc.SCRef, fact body_at)
qed

lemma ri_owner_square_new_comm_inner:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and mf: "m \<notin> dom G" and nm: "n \<noteq> m"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf_at: "ri_proc_wf ((G(n := Some K))(m := Some L)) T P"
  shows "ri_owner_square G T m L
      (RIPNew n K (RIPNew m L P)) (RIPNew m L (RIPNew n K P))
      (RIPNew n K P) (RIPNew n K P)"
proof -
  have mn: "m \<noteq> n" using nm by simp
  have env_at: "(G(n := Some K))(m := Some L) = (G(m := Some L))(n := Some K)"
    by (rule ri_sc_update_comm, fact nm)
  have sq: "ri_owner_square G T m L
      (RIPNew m L (RIPNew n K P)) (RIPNew n K (RIPNew m L P))
      (RIPNew n K P) (RIPNew n K P)"
    by (rule ri_owner_square_new_comm_outer, fact mf, fact nf, fact mn, fact fg, fact ft, fact wf_at[unfolded env_at])
  show ?thesis by (rule ri_owner_square_sym, fact sq)
qed

lemma ri_owner_square_new_comm_deep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and mf: "m \<notin> dom G" and nm: "n \<noteq> m"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
    and at: "ri_owner_extract ((G(n := Some K))(m := Some L)) T c J P A"
  shows "ri_owner_square G T c J
      (RIPNew n K (RIPNew m L P)) (RIPNew m L (RIPNew n K P))
      (RIPNew n K (RIPNew m L A)) (RIPNew m L (RIPNew n K A))"
proof -
  have cf_big: "c \<notin> dom ((G(n := Some K))(m := Some L))" by (rule ri_owner_extract_fresh, fact at)
  have cf: "c \<notin> dom G" and nc: "n \<noteq> c" and mc: "m \<noteq> c"
    using cf_big unfolding ri_scope_dom_update by auto+
  have mf_big: "m \<notin> dom (G(n := Some K))" using mf nm unfolding ri_scope_dom_update by auto
  have nf_big: "n \<notin> dom (G(m := Some L))" using nf nm unfolding ri_scope_dom_update by auto
  have env_at: "(G(n := Some K))(m := Some L) = (G(m := Some L))(n := Some K)"
    by (rule ri_sc_update_comm, fact nm)
  have l: "ri_owner_extract G T c J (RIPNew n K (RIPNew m L P)) (RIPNew n K (RIPNew m L A))"
    by (rule ri_owner_extract.OENew, fact fg, fact ft, fact nf, rule ri_owner_extract.OENew,
        rule ri_ctx_update_finite, fact fg, fact ft, fact mf_big, fact at)
  have r: "ri_owner_extract G T c J (RIPNew m L (RIPNew n K P)) (RIPNew m L (RIPNew n K A))"
    by (rule ri_owner_extract.OENew, fact fg, fact ft, fact mf, rule ri_owner_extract.OENew,
        rule ri_ctx_update_finite, fact fg, fact ft, fact nf_big, fact at[unfolded env_at])
  have wf_at: "ri_proc_wf (((G(n := Some K))(m := Some L))(c := Some J)) T A"
    by (rule ri_owner_extract_target, fact at)
  have comm1: "((G(n := Some K))(m := Some L))(c := Some J) = ((G(n := Some K))(c := Some J))(m := Some L)"
    by (rule ri_sc_update_comm, fact mc)
  have comm2: "(G(n := Some K))(c := Some J) = (G(c := Some J))(n := Some K)"
    by (rule ri_sc_update_comm, fact nc)
  have wf_new: "ri_proc_wf (((G(c := Some J))(n := Some K))(m := Some L)) T A"
    by (fact wf_at[unfolded comm1 comm2])
  have nf_new: "n \<notin> dom (G(c := Some J))" using nf nc unfolding ri_scope_dom_update by auto
  have mf_new: "m \<notin> dom (G(c := Some J))" using mf mc unfolding ri_scope_dom_update by auto
  have sc_at: "ri_sc (G(c := Some J)) T (RIPNew n K (RIPNew m L A)) (RIPNew m L (RIPNew n K A))"
    by (rule ri_owner_new_comm_wf, fact nf_new, fact mf_new, fact nm,
        rule ri_ctx_update_finite, fact fg, fact ft, fact wf_new)
  show ?thesis by (rule ri_owner_squareI, fact l, fact r, fact sc_at)
qed

lemma ri_owner_square_extr_crossed:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes mf: "m \<notin> dom G" and p_at: "ri_proc_wf G T P"
    and q_at: "ri_proc_wf (G(m := Some L)) T Q"
  shows "ri_owner_square G T m L
      (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q)) (RIPPar P Q) (RIPPar P Q)"
proof -
  have p_big: "ri_proc_wf (G(m := Some L)) T P" by (rule ri_owner_weaken_one, fact p_at, fact mf)
  note fin_at = ri_proc_wf_finite[OF q_at]
  have both_at: "ri_proc_wf (G(m := Some L)) T (RIPPar P Q)"
    by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact p_big, fact q_at)
  show ?thesis by (rule ri_owner_squareI, rule ri_owner_extract.OEHere, fact mf, fact both_at,
      rule ri_owner_extract.OERight, fact p_at, rule ri_owner_extract.OEHere, fact mf, fact q_at,
      rule ri_sc.SCRef, fact both_at)
qed

lemma ri_owner_square_extr_left:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes mf: "m \<notin> dom G" and cm: "c \<noteq> m"
    and at: "ri_owner_extract G T c J P A"
    and q_at: "ri_proc_wf (G(m := Some L)) T Q"
  shows "ri_owner_square G T c J
      (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q))
      (RIPNew m L (RIPPar A Q)) (RIPPar A (RIPNew m L Q))"
proof -
  have p_at: "ri_proc_wf G T P" by (rule ri_owner_extract_source, fact at)
  note fin_at = ri_proc_wf_finite[OF p_at]
  have cf: "c \<notin> dom G" by (rule ri_owner_extract_fresh, fact at)
  have cf_big: "c \<notin> dom (G(m := Some L))" using cf cm unfolding ri_scope_dom_update by auto
  have mf_big: "m \<notin> dom (G(c := Some J))" using mf cm unfolding ri_scope_dom_update by auto
  have big_at: "ri_owner_extract (G(m := Some L)) T c J P A"
    by (rule ri_owner_extract_weaken, fact at, rule ri_ctx_fresh_extend, fact mf, fact cf_big,
        rule ri_ctx_update_finite, fact fin_at[THEN conjunct1])
  have l: "ri_owner_extract G T c J (RIPNew m L (RIPPar P Q)) (RIPNew m L (RIPPar A Q))"
    by (rule ri_owner_extract.OENew, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact mf,
        rule ri_owner_extract.OELeft, fact big_at, fact q_at)
  have r: "ri_owner_extract G T c J (RIPPar P (RIPNew m L Q)) (RIPPar A (RIPNew m L Q))"
    by (rule ri_owner_extract.OELeft, fact at, rule ri_owner_close_wf, fact mf, fact q_at)
  have a_at: "ri_proc_wf (G(c := Some J)) T A" by (rule ri_owner_extract_target, fact at)
  have unused_at: "m \<notin> ri_proc_names A" using ri_proc_wf_names[OF a_at] mf_big by blast
  have env_at: "(G(c := Some J))(m := Some L) = (G(m := Some L))(c := Some J)"
    by (rule ri_sc_update_comm, fact cm)
  have q_big: "ri_proc_wf ((G(m := Some L))(c := Some J)) T Q"
    by (rule ri_owner_weaken_one, fact q_at, fact cf_big)
  have q_new: "ri_proc_wf ((G(c := Some J))(m := Some L)) T Q" by (simp only: env_at, fact q_big)
  have sc_at: "ri_sc (G(c := Some J)) T (RIPNew m L (RIPPar A Q)) (RIPPar A (RIPNew m L Q))"
    by (rule ri_sc_extrusion, fact mf_big, fact unused_at, rule ri_owner_weaken_one, fact a_at, fact mf_big, fact q_new)
  show ?thesis by (rule ri_owner_squareI, fact l, fact r, fact sc_at)
qed

lemma ri_owner_square_extr_right:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes mf: "m \<notin> dom G" and p_at: "ri_proc_wf G T P"
    and at: "ri_owner_extract (G(m := Some L)) T c J Q B"
  shows "ri_owner_square G T c J
      (RIPNew m L (RIPPar P Q)) (RIPPar P (RIPNew m L Q))
      (RIPNew m L (RIPPar P B)) (RIPPar P (RIPNew m L B))"
proof -
  note fin_at = ri_proc_wf_finite[OF p_at]
  have cf_big: "c \<notin> dom (G(m := Some L))" by (rule ri_owner_extract_fresh, fact at)
  have cf: "c \<notin> dom G" and mc: "m \<noteq> c" using cf_big unfolding ri_scope_dom_update by auto+
  have mf_big: "m \<notin> dom (G(c := Some J))" using mf mc unfolding ri_scope_dom_update by auto
  have p_big: "ri_proc_wf (G(m := Some L)) T P" by (rule ri_owner_weaken_one, fact p_at, fact mf)
  have l: "ri_owner_extract G T c J (RIPNew m L (RIPPar P Q)) (RIPNew m L (RIPPar P B))"
    by (rule ri_owner_extract.OENew, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact mf,
        rule ri_owner_extract.OERight, fact p_big, fact at)
  have r: "ri_owner_extract G T c J (RIPPar P (RIPNew m L Q)) (RIPPar P (RIPNew m L B))"
    by (rule ri_owner_extract.OERight, fact p_at, rule ri_owner_extract.OENew,
        fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact mf, fact at)
  have env_at: "(G(m := Some L))(c := Some J) = (G(c := Some J))(m := Some L)"
    by (rule ri_sc_update_comm, fact mc)
  have b_at: "ri_proc_wf ((G(m := Some L))(c := Some J)) T B" by (rule ri_owner_extract_target, fact at)
  have unused_at: "m \<notin> ri_proc_names P" using ri_proc_wf_names[OF p_at] mf by blast
  have sc_at: "ri_sc (G(c := Some J)) T (RIPNew m L (RIPPar P B)) (RIPPar P (RIPNew m L B))"
    by (rule ri_sc_extrusion, fact mf_big, fact unused_at, rule ri_owner_weaken_one, rule ri_owner_weaken_one,
        fact p_at, fact cf, fact mf_big, fact b_at[unfolded env_at])
  show ?thesis by (rule ri_owner_squareI, fact l, fact r, fact sc_at)
qed

text \<open>Recover a selected left extraction under the smaller context
  of Extr, using the actual non-incidence side condition. This is the
  reverse context change, not a new arbitrary-owner selection.\<close>
lemma ri_owner_extr_left_strengthen:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes mf: "m \<notin> dom G" and absent_at: "m \<notin> ri_proc_names P"
    and at: "ri_owner_extract (G(m := Some L)) T c J P A"
  shows "ri_owner_extract G T c J P A"
proof -
  have sub_big: "ri_proc_names P \<subseteq> dom (G(m := Some L))"
    by (rule ri_proc_wf_names, rule ri_owner_extract_source, fact at)
  have sub_at: "ri_proc_names P \<subseteq> dom G" using sub_big absent_at unfolding ri_scope_dom_update by auto
  show ?thesis by (rule ri_owner_extract_strengthen, fact at, rule ri_ctx_fresh_extend, fact mf, fact sub_at)
qed


lemma ri_owner_square_par_left:
  assumes sq: "ri_owner_square G T n K P Q A B" and r_at: "ri_proc_wf G T R"
  shows "ri_owner_square G T n K (RIPPar P R) (RIPPar Q R) (RIPPar A R) (RIPPar B R)"
proof -
  note l = sq[unfolded ri_owner_square_def, THEN conjunct1]
  note r = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct1]
  note sc_at = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct2]
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact l)
  show ?thesis by (rule ri_owner_squareI, rule ri_owner_extract.OELeft, fact l, fact r_at,
      rule ri_owner_extract.OELeft, fact r, fact r_at, rule ri_sc_par_left, fact sc_at,
      rule ri_owner_weaken_one, fact r_at, fact nf)
qed

lemma ri_owner_square_par_right:
  assumes sq: "ri_owner_square G T n K P Q A B" and r_at: "ri_proc_wf G T R"
  shows "ri_owner_square G T n K (RIPPar R P) (RIPPar R Q) (RIPPar R A) (RIPPar R B)"
proof -
  note l = sq[unfolded ri_owner_square_def, THEN conjunct1]
  note r = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct1]
  note sc_at = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct2]
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact l)
  show ?thesis by (rule ri_owner_squareI, rule ri_owner_extract.OERight, fact r_at, fact l,
      rule ri_owner_extract.OERight, fact r_at, fact r, rule ri_sc_par_right,
      rule ri_owner_weaken_one, fact r_at, fact nf, fact sc_at)
qed

lemma ri_owner_square_new:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and mf: "m \<notin> dom G"
    and sq: "ri_owner_square (G(m := Some L)) T n K P Q A B"
  shows "ri_owner_square G T n K (RIPNew m L P) (RIPNew m L Q) (RIPNew m L A) (RIPNew m L B)"
proof -
  note l = sq[unfolded ri_owner_square_def, THEN conjunct1]
  note r = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct1]
  note sc_at = sq[unfolded ri_owner_square_def, THEN conjunct2, THEN conjunct2]
  have nf_big: "n \<notin> dom (G(m := Some L))" by (rule ri_owner_extract_fresh, fact l)
  have mn: "m \<noteq> n" using nf_big unfolding ri_scope_dom_update by auto
  have mf_big: "m \<notin> dom (G(n := Some K))" using mf mn unfolding ri_scope_dom_update by auto
  have env_at: "(G(m := Some L))(n := Some K) = (G(n := Some K))(m := Some L)"
    by (rule ri_sc_update_comm, fact mn)
  show ?thesis by (rule ri_owner_squareI, rule ri_owner_extract.OENew, fact fg, fact ft, fact mf, fact l,
      rule ri_owner_extract.OENew, fact fg, fact ft, fact mf, fact r,
      rule ri_sc.SCNew, rule ri_ctx_update_finite, fact fg, fact ft, fact mf_big, fact sc_at[unfolded env_at])
qed

lemma ri_owner_square_active_context:
  assumes ctx_at: "ri_act_wf G T C H U" and sq: "ri_owner_square H U n K P Q A B"
  shows "ri_owner_square G T n K (ri_act_plug C P) (ri_act_plug C Q) (ri_act_plug C A) (ri_act_plug C B)"
  using ctx_at sq
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (fact AHole.prems)
next
  case ALeft
  show ?case unfolding ri_act_plug.simps by (rule ri_owner_square_par_left, rule ALeft.IH, fact ALeft.prems, fact ALeft.hyps(2))
next
  case ARight
  show ?case unfolding ri_act_plug.simps by (rule ri_owner_square_par_right, rule ARight.IH, fact ARight.prems, fact ARight.hyps(1))
next
  case ANew
  show ?case unfolding ri_act_plug.simps by (rule ri_owner_square_new, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), rule ANew.IH, fact ANew.prems)
qed

text \<open>Only an unused selected owner may be replaced by a virtual
  vacuous owner. The extracted body is still the literal opened term.
  This is a separate law, not an assertion that physical extraction is
  preserved through deletion of an empty restriction.\<close>
lemma ri_owner_extract_vacuous:
  assumes at: "ri_owner_extract G T n K P A" and unused_at: "n \<notin> ri_proc_names A"
  shows "ri_proc_wf G T A" and "ri_sc G T P A"
proof -
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact at)
  show wf_at: "ri_proc_wf G T A"
    by (rule ri_proc_wf_drop_name, rule ri_owner_extract_target, fact at, fact nf, fact unused_at)
  show "ri_sc G T P A" by (rule ri_sc.SCTrans, rule ri_owner_extract_reclose, fact at,
      rule ri_sc_vacuous_new, fact wf_at, fact nf)
qed


section \<open>Owner Extraction Inversion\<close>

(* Source theory: RI_Owner_Extraction_Inversion (v1.1.0). Original body follows. *)

text \<open>Constructor inversion on the alpha quotient. In the New case,
  the requested retained representative must differ from the opening
  coordinate. This is not a global freshness assumption: later transport
  refreshes the opening coordinate and returns it after the square.
  Here and deeper extraction are alternatives, not an assertion of a
  unique physical owner in the quotient.\<close>

lemma ri_owner_extract_par_inv:
  assumes at: "ri_owner_extract G T n K (RIPPar P Q) A"
  shows "(\<exists>B. A = RIPPar B Q \<and> ri_owner_extract G T n K P B) \<or>
    (\<exists>B. A = RIPPar P B \<and> ri_owner_extract G T n K Q B)"
  using at by (cases rule: ri_owner_extract.cases) (auto simp: ri_proc.eq_iff)

lemma ri_owner_extract_zero_impossible:
  "\<not> ri_owner_extract G T n K RIPZero A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_rep_impossible:
  "\<not> ri_owner_extract G T n K (RIPRep P) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_nin_impossible:
  "\<not> ri_owner_extract G T n K (RIPNIn a b L P) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_vin_impossible:
  "\<not> ri_owner_extract G T n K (RIPVIn e x P) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_nout_impossible:
  "\<not> ri_owner_extract G T n K (RIPNOut a b) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_vout_impossible:
  "\<not> ri_owner_extract G T n K (RIPVOut a v) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_ng_impossible:
  "\<not> ri_owner_extract G T n K (RIPNGuard c P) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_vg_impossible:
  "\<not> ri_owner_extract G T n K (RIPVGuard c P) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_new_shape:
  assumes at: "ri_owner_extract G T n K S A" and eq_at: "S = RIPNew m L P"
    and mf: "m \<notin> dom G" and mn: "m \<noteq> n"
  shows "(K = L \<and> A = (atom m \<rightleftharpoons> atom n) \<bullet> P) \<or>
    (\<exists>B. A = RIPNew m L B \<and> ri_owner_extract (G(m := Some L)) T n K P B)"
  using at eq_at mf mn
proof (induction arbitrary: m L P rule: ri_owner_extract.induct)
  case (OEHere n G K T A)
  have src: "ri_proc_wf G T (RIPNew n K A)"
    by (rule ri_owner_close_wf, fact OEHere.hyps(1), fact OEHere.hyps(2))
  have given: "ri_proc_wf G T (RIPNew m L P)" by (fact src[unfolded OEHere.prems(1)])
  have body_at: "ri_proc_wf (G(m := Some L)) T P"
    by (rule ri_boundary_wf_new_body, fact given, fact OEHere.prems(2))
  let ?p = "(atom m \<rightleftharpoons> atom n)"
  have alpha_at: "RIPNew m L P = RIPNew n L (?p \<bullet> P)"
    by (rule ri_new_typed_alpha, fact body_at, fact OEHere.hyps(1))
  have same: "RIPNew n K A = RIPNew n L (?p \<bullet> P)"
    by (rule trans, fact OEHere.prems(1), fact alpha_at)
  have kinds: "K = L" and bodies: "A = ?p \<bullet> P"
    using same by (simp_all add: ri_proc.eq_iff Abs1_eq)
  show ?case by (rule disjI1, rule conjI, fact kinds, fact bodies)
next
  case OELeft
  show ?case using OELeft.prems(1) by (simp add: ri_proc.eq_iff)
next
  case OERight
  show ?case using OERight.prems(1) by (simp add: ri_proc.eq_iff)
next
  case (OENew G T b J n K C D)
  have nf_big: "n \<notin> dom (G(b := Some J))"
    by (rule ri_owner_extract_fresh, fact OENew.hyps(4))
  have bn: "b \<noteq> n" using nf_big unfolding ri_scope_dom_update by auto
  let ?p = "(atom b \<rightleftharpoons> atom m)"
  have kinds: "J = L" using OENew.prems(1) by (simp add: ri_proc.eq_iff)
  have cw: "ri_proc_wf (G(b := Some J)) T C"
    by (rule ri_owner_extract_source, fact OENew.hyps(4))
  have dw: "ri_proc_wf ((G(b := Some J))(n := Some K)) T D"
    by (rule ri_owner_extract_target, fact OENew.hyps(4))
  have alpha_c: "RIPNew b J C = RIPNew m J (?p \<bullet> C)"
    by (rule ri_new_typed_alpha, fact cw, fact OENew.prems(2))
  have same: "RIPNew m J (?p \<bullet> C) = RIPNew m L P"
    by (rule trans, fact alpha_c[symmetric], fact OENew.prems(1))
  have body_c: "?p \<bullet> C = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
  note fixed_at = ri_name_swap_outer[OF OENew.hyps(1) OENew.hyps(2) OENew.hyps(3) OENew.prems(2)]
  have pb: "?p \<bullet> b = m" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have ba: "atom b \<noteq> atom n" using bn by simp
  have ma: "atom m \<noteq> atom n" using OENew.prems(3) by simp
  have pn: "?p \<bullet> n = n" by (rule ri_swap_fix_atom, fact ba, fact ma)
  have env_at: "?p \<bullet> (G(b := Some J)) = G(m := Some J)"
    by (simp only: ri_ctx_update_perm fixed_at pb)
  have moved: "ri_owner_extract (?p \<bullet> (G(b := Some J))) (?p \<bullet> T) (?p \<bullet> n) K (?p \<bullet> C) (?p \<bullet> D)"
    by (rule ri_owner_extract_perm, fact OENew.hyps(4))
  have moved_body: "ri_owner_extract (G(m := Some J)) T n K P (?p \<bullet> D)"
    by (fact moved[unfolded env_at fixed_at(2) pn body_c])
  have inner_at: "ri_owner_extract (G(m := Some L)) T n K P (?p \<bullet> D)"
    by (fact moved_body[unfolded kinds])
  have comm_at: "(G(b := Some J))(n := Some K) = (G(n := Some K))(b := Some J)"
    by (rule ri_sc_update_comm, fact bn)
  have mf_big: "m \<notin> dom (G(n := Some K))"
    using OENew.prems(2,3) unfolding ri_scope_dom_update by auto
  have alpha_d: "RIPNew b J D = RIPNew m J (?p \<bullet> D)"
    by (rule ri_new_typed_alpha, fact dw[unfolded comm_at], fact mf_big)
  have kind_d: "RIPNew m J (?p \<bullet> D) = RIPNew m L (?p \<bullet> D)"
    by (simp only: kinds)
  have eq_d: "RIPNew b J D = RIPNew m L (?p \<bullet> D)"
    by (rule trans, fact alpha_d, fact kind_d)
  show ?case by (rule disjI2, rule exI[where x="?p \<bullet> D"], rule conjI, fact eq_d, fact inner_at)
qed

lemma ri_owner_extract_new_inv:
  assumes at: "ri_owner_extract G T n K (RIPNew m L P) A"
    and mf: "m \<notin> dom G" and mn: "m \<noteq> n"
  shows "(K = L \<and> A = (atom m \<rightleftharpoons> atom n) \<bullet> P) \<or>
    (\<exists>B. A = RIPNew m L B \<and> ri_owner_extract (G(m := Some L)) T n K P B)"
  by (rule ri_owner_extract_new_shape, fact at, rule refl, fact mf, fact mn)

lemma ri_owner_extract_new_zero_not_live:
  assumes at: "ri_owner_extract G T n K (RIPNew m L RIPZero) A"
    and mf: "m \<notin> dom G" and mn: "m \<noteq> n"
  shows "n \<notin> ri_proc_names A"
proof -
  have split_at: "(K = L \<and> A = (atom m \<rightleftharpoons> atom n) \<bullet> RIPZero) \<or>
    (\<exists>B. A = RIPNew m L B \<and> ri_owner_extract (G(m := Some L)) T n K RIPZero B)"
    by (rule ri_owner_extract_new_inv, fact at, fact mf, fact mn)
  from split_at show ?thesis
  proof (rule disjE)
    assume here_at: "K = L \<and> A = (atom m \<rightleftharpoons> atom n) \<bullet> RIPZero"
    have eq_at: "A = RIPZero" by (fact here_at[THEN conjunct2, unfolded ri_proc.perm_simps])
    show ?thesis unfolding eq_at ri_names_zero by simp
  next
    assume deep_at: "\<exists>B. A = RIPNew m L B \<and> ri_owner_extract (G(m := Some L)) T n K RIPZero B"
    from deep_at obtain B where inner_at: "ri_owner_extract (G(m := Some L)) T n K RIPZero B" by blast
    from ri_owner_extract_zero_impossible inner_at show ?thesis by (rule notE)
  qed
qed


section \<open>Owner Live Transport\<close>

(* Source theory: RI_Owner_Live_Transport (v1.1.0). Original body follows. *)

text \<open>One direction of live-owner transport. The selected opening
  coordinate and its kind are preserved, and the lower edge is original
  typed SC. Composition uses the actual intermediate extraction.
  Vacuous owners are deliberately excluded: NewUnit deletes them.\<close>

definition ri_owner_transfer :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_owner_transfer G T P Q \<longleftrightarrow>
    (\<forall>n K A. ri_owner_extract G T n K P A \<longrightarrow> n \<in> ri_proc_names A \<longrightarrow>
      (\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B))"

lemma ri_owner_transferI:
  assumes step: "\<And>n K A. ri_owner_extract G T n K P A \<Longrightarrow> n \<in> ri_proc_names A \<Longrightarrow>
    \<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B"
  shows "ri_owner_transfer G T P Q"
  unfolding ri_owner_transfer_def by (intro allI impI, rule step, assumption+)

lemma ri_owner_transfer_at:
  assumes tr: "ri_owner_transfer G T P Q" and ext_at: "ri_owner_extract G T n K P A"
    and live_at: "n \<in> ri_proc_names A"
  shows "\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B"
  using tr[unfolded ri_owner_transfer_def] ext_at live_at by blast

lemma ri_owner_transfer_refl:
  "ri_owner_transfer G T P P"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A" and live_at: "n \<in> ri_proc_names A"
  show "\<exists>B. ri_owner_extract G T n K P B \<and> ri_sc (G(n := Some K)) T A B"
    by (rule exI[where x=A], rule conjI, fact ext_at, rule ri_sc.SCRef, rule ri_owner_extract_target, fact ext_at)
qed

lemma ri_owner_transfer_trans:
  assumes pq: "ri_owner_transfer G T P Q" and qr: "ri_owner_transfer G T Q R"
  shows "ri_owner_transfer G T P R"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A" and live_at: "n \<in> ri_proc_names A"
  from ri_owner_transfer_at[OF pq ext_at live_at] obtain B where
    qb: "ri_owner_extract G T n K Q B" and ab: "ri_sc (G(n := Some K)) T A B" by (elim exE conjE)
  have live_b: "n \<in> ri_proc_names B" by (fact live_at[unfolded ri_sc_names[OF ab]])
  from ri_owner_transfer_at[OF qr qb live_b] obtain C where
    rc: "ri_owner_extract G T n K R C" and bc: "ri_sc (G(n := Some K)) T B C" by (elim exE conjE)
  show "\<exists>C. ri_owner_extract G T n K R C \<and> ri_sc (G(n := Some K)) T A C"
    by (rule exI[where x=C], rule conjI, fact rc, rule ri_sc.SCTrans, fact ab, fact bc)
qed

lemma ri_owner_transfer_empty:
  assumes impossible: "\<And>n K A. ri_owner_extract G T n K P A \<Longrightarrow> False"
  shows "ri_owner_transfer G T P Q"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A" and live_at: "n \<in> ri_proc_names A"
  have bad: False by (rule impossible, fact ext_at)
  from bad show "\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B" by (rule FalseE)
qed

lemma ri_owner_transfer_finite_avoidance:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes finite_at: "finite F" and sc_at: "ri_sc G T P Q"
    and local_at: "\<And>n K A. n \<notin> F \<Longrightarrow> ri_owner_extract G T n K P A \<Longrightarrow>
      n \<in> ri_proc_names A \<Longrightarrow>
      \<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B"
  shows "ri_owner_transfer G T P Q"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A" and live_at: "n \<in> ri_proc_names A"
  have pw: "ri_proc_wf G T P" by (rule ri_sc_source, fact sc_at)
  have qw: "ri_proc_wf G T Q" by (rule ri_sc_target, fact sc_at)
  note fin_at = ri_proc_wf_finite[OF pw]
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  have finite_big: "finite (atom ` (F \<union> dom G))" using finite_at fin_at[THEN conjunct1] by simp
  obtain c :: ri_name where outside_at: "atom c \<notin> atom ` (F \<union> dom G)"
    by (rule obtain_at_base[OF finite_big])
  have cf: "c \<notin> dom G" and cF: "c \<notin> F" using outside_at by auto+
  let ?p = "(atom n \<rightleftharpoons> atom c)"
  note fixed_at = ri_name_swap_outer[OF fin_at[THEN conjunct1] fin_at[THEN conjunct2] nf cf]
  have pn: "?p \<bullet> n = c" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have inv_n_mid: "(- ?p) \<bullet> (?p \<bullet> n) = n" by (rule permute_minus_cancel)
  have inv_n: "(- ?p) \<bullet> c = n" by (fact inv_n_mid[unfolded pn])
  have inv_g_mid: "(- ?p) \<bullet> (?p \<bullet> G) = G" by (rule permute_minus_cancel)
  have inv_g: "(- ?p) \<bullet> G = G" by (fact inv_g_mid[unfolded fixed_at(1)])
  have inv_t_mid: "(- ?p) \<bullet> (?p \<bullet> T) = T" by (rule permute_minus_cancel)
  have inv_t: "(- ?p) \<bullet> T = T" by (fact inv_t_mid[unfolded fixed_at(2)])
  have q_fixed: "?p \<bullet> Q = Q" by (rule ri_name_swap_proc_fixed, fact qw, fact nf, fact cf)
  have inv_q_mid: "(- ?p) \<bullet> (?p \<bullet> Q) = Q" by (rule permute_minus_cancel)
  have inv_q: "(- ?p) \<bullet> Q = Q" by (fact inv_q_mid[unfolded q_fixed])
  have ext_c: "ri_owner_extract G T c K P (?p \<bullet> A)"
    by (rule ri_owner_extract_refresh, fact ext_at, fact cf)
  have live_c: "c \<in> ri_proc_names (?p \<bullet> A)"
  proof (rule ccontr)
    assume no: "c \<notin> ri_proc_names (?p \<bullet> A)"
    have old: "(- ?p) \<bullet> c \<notin> ri_proc_names ((- ?p) \<bullet> (?p \<bullet> A))"
      by (rule ri_sc_name_fresh_perm, fact no)
    have bad: "n \<notin> ri_proc_names A" by (fact old[unfolded inv_n permute_minus_cancel])
    from bad live_at show False by (rule notE)
  qed
  have ex_at: "\<exists>B. ri_owner_extract G T c K Q B \<and> ri_sc (G(c := Some K)) T (?p \<bullet> A) B"
    by (rule local_at, fact cF, fact ext_c, fact live_c)
  from ex_at obtain B where qb: "ri_owner_extract G T c K Q B"
    and ab: "ri_sc (G(c := Some K)) T (?p \<bullet> A) B" by (elim exE conjE)
  have env_at: "(- ?p) \<bullet> (G(c := Some K)) = G(n := Some K)"
    by (simp only: ri_ctx_update_perm inv_g inv_n)
  have moved: "ri_owner_extract ((- ?p) \<bullet> G) ((- ?p) \<bullet> T) ((- ?p) \<bullet> c) K ((- ?p) \<bullet> Q) ((- ?p) \<bullet> B)"
    by (rule ri_owner_extract_perm, fact qb)
  have qb_at: "ri_owner_extract G T n K Q ((- ?p) \<bullet> B)"
    by (fact moved[unfolded inv_g inv_t inv_n inv_q])
  have sc_move: "ri_sc ((- ?p) \<bullet> (G(c := Some K))) ((- ?p) \<bullet> T) ((- ?p) \<bullet> (?p \<bullet> A)) ((- ?p) \<bullet> B)"
    by (rule ri_sc_perm_forward, fact ab)
  have sc_new: "ri_sc (G(n := Some K)) T A ((- ?p) \<bullet> B)"
    by (fact sc_move[unfolded env_at inv_t permute_minus_cancel])
  show "\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B"
    by (rule exI[where x="(- ?p) \<bullet> B"], rule conjI, fact qb_at, fact sc_new)
qed

lemma ri_owner_transfer_par:
  assumes lsc: "ri_sc G T P P'" and rsc: "ri_sc G T Q Q'"
    and lt: "ri_owner_transfer G T P P'" and rt: "ri_owner_transfer G T Q Q'"
  shows "ri_owner_transfer G T (RIPPar P Q) (RIPPar P' Q')"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar P Q) A" and live_at: "n \<in> ri_proc_names A"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  note fin_at = ri_proc_wf_finite[OF ri_sc_source[OF lsc]]
  have pw: "ri_proc_wf G T P" by (rule ri_sc_source, fact lsc)
  have qw: "ri_proc_wf G T Q" by (rule ri_sc_source, fact rsc)
  have p_unused: "n \<notin> ri_proc_names P" using ri_proc_wf_names[OF pw] nf by blast
  have q_unused: "n \<notin> ri_proc_names Q" using ri_proc_wf_names[OF qw] nf by blast
  from ri_owner_extract_par_inv[OF ext_at]
  show "\<exists>B. ri_owner_extract G T n K (RIPPar P' Q') B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume ex_at: "\<exists>D. A = RIPPar D Q \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "A = RIPPar D Q" and de: "ri_owner_extract G T n K P D" by (elim exE conjE)
    have dl: "n \<in> ri_proc_names D" using live_at q_unused unfolding eq_at ri_names_par by blast
    from ri_owner_transfer_at[OF lt de dl] obtain E where ee: "ri_owner_extract G T n K P' E"
      and sc_de: "ri_sc (G(n := Some K)) T D E" by (elim exE conjE)
    have out_at: "ri_owner_extract G T n K (RIPPar P' Q') (RIPPar E Q')"
      by (rule ri_owner_extract.OELeft, fact ee, rule ri_sc_target, fact rsc)
    have sc_q: "ri_sc (G(n := Some K)) T Q Q'"
      by (rule ri_sc_weaken, fact rsc, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1],
          fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
    show ?thesis unfolding eq_at by (rule exI[where x="RIPPar E Q'"], rule conjI, fact out_at, rule ri_sc.SCPar, fact sc_de, fact sc_q)
  next
    assume ex_at: "\<exists>D. A = RIPPar P D \<and> ri_owner_extract G T n K Q D"
    from ex_at obtain D where eq_at: "A = RIPPar P D" and de: "ri_owner_extract G T n K Q D" by (elim exE conjE)
    have dl: "n \<in> ri_proc_names D" using live_at p_unused unfolding eq_at ri_names_par by blast
    from ri_owner_transfer_at[OF rt de dl] obtain E where ee: "ri_owner_extract G T n K Q' E"
      and sc_de: "ri_sc (G(n := Some K)) T D E" by (elim exE conjE)
    have out_at: "ri_owner_extract G T n K (RIPPar P' Q') (RIPPar P' E)"
      by (rule ri_owner_extract.OERight, rule ri_sc_target, fact lsc, fact ee)
    have sc_p: "ri_sc (G(n := Some K)) T P P'"
      by (rule ri_sc_weaken, fact lsc, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1],
          fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
    show ?thesis unfolding eq_at by (rule exI[where x="RIPPar P' E"], rule conjI, fact out_at, rule ri_sc.SCPar, fact sc_p, fact sc_de)
  qed
qed


section \<open>Owner SC Compatible Transport\<close>

(* Source theory: RI_Owner_SC_Compatible_Transport (v1.1.0). Original body follows. *)

text \<open>Compatible restriction transport, at arbitrary nominal
  representatives. The root-selected case moves the actual SC body
  to the requested opening coordinate. The deeper case uses the
  supplied child transport and recloses only the retained restriction.\<close>

lemma ri_owner_transfer_new:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes mf: "m \<notin> dom G" and fg: "finite (dom G)" and ft: "finite (dom T)"
    and child_sc: "ri_sc (G(m := Some L)) T P Q"
    and child_tr: "ri_owner_transfer (G(m := Some L)) T P Q"
  shows "ri_owner_transfer G T (RIPNew m L P) (RIPNew m L Q)"
proof (rule ri_owner_transfer_finite_avoidance[where F="{m}"])
  show "finite {m}" by simp
  show "ri_sc G T (RIPNew m L P) (RIPNew m L Q)"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact mf, fact child_sc)
  fix n K A assume outside_at: "n \<notin> {m}" and ext_at: "ri_owner_extract G T n K (RIPNew m L P) A"
    and live_at: "n \<in> ri_proc_names A"
  have mn: "m \<noteq> n" using outside_at by simp
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  from ri_owner_extract_new_inv[OF ext_at mf mn]
  show "\<exists>B. ri_owner_extract G T n K (RIPNew m L Q) B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    let ?p = "(atom m \<rightleftharpoons> atom n)"
    assume here_at: "K = L \<and> A = ?p \<bullet> P"
    note kind_at = here_at[THEN conjunct1]
    note eq_at = here_at[THEN conjunct2]
    note fixed_at = ri_name_swap_outer[OF fg ft mf nf]
    have pm: "?p \<bullet> m = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    have env_at: "?p \<bullet> (G(m := Some L)) = G(n := Some L)"
      by (simp only: ri_ctx_update_perm fixed_at pm)
    have qw: "ri_proc_wf (G(m := Some L)) T Q" by (rule ri_sc_target, fact child_sc)
    have base_at: "ri_owner_extract G T m L (RIPNew m L Q) Q"
      by (rule ri_owner_extract.OEHere, fact mf, fact qw)
    have new_at: "ri_owner_extract G T n L (RIPNew m L Q) (?p \<bullet> Q)"
      by (rule ri_owner_extract_refresh, fact base_at, fact nf)
    have out_at: "ri_owner_extract G T n K (RIPNew m L Q) (?p \<bullet> Q)"
      unfolding kind_at by (fact new_at)
    have moved: "ri_sc (?p \<bullet> (G(m := Some L))) (?p \<bullet> T) (?p \<bullet> P) (?p \<bullet> Q)"
      by (rule ri_sc_perm_forward, fact child_sc)
    have lower: "ri_sc (G(n := Some K)) T A (?p \<bullet> Q)"
      unfolding kind_at eq_at by (fact moved[unfolded env_at fixed_at(2)])
    show ?thesis by (rule exI[where x="?p \<bullet> Q"], rule conjI, fact out_at, fact lower)
  next
    assume deep_at: "\<exists>D. A = RIPNew m L D \<and> ri_owner_extract (G(m := Some L)) T n K P D"
    from deep_at obtain D where eq_at: "A = RIPNew m L D"
      and ext_d: "ri_owner_extract (G(m := Some L)) T n K P D" by (elim exE conjE)
    have live_d: "n \<in> ri_proc_names D" using live_at unfolding eq_at ri_names_new by blast
    from ri_owner_transfer_at[OF child_tr ext_d live_d] obtain E where
      ext_e: "ri_owner_extract (G(m := Some L)) T n K Q E"
      and de: "ri_sc ((G(m := Some L))(n := Some K)) T D E" by (elim exE conjE)
    have env_at: "(G(m := Some L))(n := Some K) = (G(n := Some K))(m := Some L)"
      by (rule ri_sc_update_comm, fact mn)
    have mf_big: "m \<notin> dom (G(n := Some K))" using mf mn unfolding ri_scope_dom_update by auto
    have out_at: "ri_owner_extract G T n K (RIPNew m L Q) (RIPNew m L E)"
      by (rule ri_owner_extract.OENew, fact fg, fact ft, fact mf, fact ext_e)
    have lower: "ri_sc (G(n := Some K)) T A (RIPNew m L E)" unfolding eq_at
      by (rule ri_sc.SCNew, rule ri_ctx_update_finite, fact fg, fact ft, fact mf_big, fact de[unfolded env_at])
    show ?thesis by (rule exI[where x="RIPNew m L E"], rule conjI, fact out_at, fact lower)
  qed
qed

lemma ri_owner_transfer_new_unit:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes mf: "m \<notin> dom G" and fg: "finite (dom G)" and ft: "finite (dom T)"
  shows "ri_owner_transfer G T (RIPNew m L RIPZero) RIPZero"
proof (rule ri_owner_transfer_finite_avoidance[where F="{m}"])
  show "finite {m}" by simp
  show "ri_sc G T (RIPNew m L RIPZero) RIPZero" by (rule ri_sc_new_unit, fact fg, fact ft, fact mf)
  fix n K A assume outside_at: "n \<notin> {m}" and ext_at: "ri_owner_extract G T n K (RIPNew m L RIPZero) A"
    and live_at: "n \<in> ri_proc_names A"
  have mn: "m \<noteq> n" using outside_at by simp
  have no: "n \<notin> ri_proc_names A"
    by (rule ri_owner_extract_new_zero_not_live, fact ext_at, fact mf, fact mn)
  from no live_at show "\<exists>B. ri_owner_extract G T n K RIPZero B \<and> ri_sc (G(n := Some K)) T A B" by (rule notE)
qed

lemma ri_owner_transfer_zero:
  "ri_owner_transfer G T RIPZero Q"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K RIPZero A" and live_at: "n \<in> ri_proc_names A"
  from ri_owner_extract_zero_impossible ext_at
  show "\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B" by (rule notE)
qed

lemma ri_owner_transfer_par_comm:
  assumes pw: "ri_proc_wf G T P" and qw: "ri_proc_wf G T Q"
  shows "ri_owner_transfer G T (RIPPar P Q) (RIPPar Q P)"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar P Q) A" and live_at: "n \<in> ri_proc_names A"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  from ri_owner_extract_par_inv[OF ext_at] show "\<exists>B. ri_owner_extract G T n K (RIPPar Q P) B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume ex_at: "\<exists>D. A = RIPPar D Q \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "A = RIPPar D Q" and de: "ri_owner_extract G T n K P D" by (elim exE conjE)
    have out_at: "ri_owner_extract G T n K (RIPPar Q P) (RIPPar Q D)"
      by (rule ri_owner_extract.OERight, fact qw, fact de)
    have lower: "ri_sc (G(n := Some K)) T A (RIPPar Q D)" unfolding eq_at
      by (rule ri_sc_par_comm_wf, rule ri_owner_extract_target, fact de, rule ri_owner_weaken_one, fact qw, fact nf)
    show ?thesis by (rule exI[where x="RIPPar Q D"], rule conjI, fact out_at, fact lower)
  next
    assume ex_at: "\<exists>D. A = RIPPar P D \<and> ri_owner_extract G T n K Q D"
    from ex_at obtain D where eq_at: "A = RIPPar P D" and de: "ri_owner_extract G T n K Q D" by (elim exE conjE)
    have out_at: "ri_owner_extract G T n K (RIPPar Q P) (RIPPar D P)"
      by (rule ri_owner_extract.OELeft, fact de, fact pw)
    have lower: "ri_sc (G(n := Some K)) T A (RIPPar D P)" unfolding eq_at
      by (rule ri_sc_par_comm_wf, rule ri_owner_weaken_one, fact pw, fact nf, rule ri_owner_extract_target, fact de)
    show ?thesis by (rule exI[where x="RIPPar D P"], rule conjI, fact out_at, fact lower)
  qed
qed

lemma ri_owner_transfer_par_unit:
  "ri_owner_transfer G T (RIPPar P RIPZero) P"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar P RIPZero) A" and live_at: "n \<in> ri_proc_names A"
  from ri_owner_extract_par_inv[OF ext_at] show "\<exists>B. ri_owner_extract G T n K P B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume ex_at: "\<exists>D. A = RIPPar D RIPZero \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "A = RIPPar D RIPZero" and de: "ri_owner_extract G T n K P D" by (elim exE conjE)
    show ?thesis unfolding eq_at by (rule exI[where x=D], rule conjI, fact de, rule ri_sc_par_unit, rule ri_owner_extract_target, fact de)
  next
    assume ex_at: "\<exists>D. A = RIPPar P D \<and> ri_owner_extract G T n K RIPZero D"
    from ex_at obtain D where de: "ri_owner_extract G T n K RIPZero D" by (elim exE conjE)
    from ri_owner_extract_zero_impossible de show ?thesis by (rule notE)
  qed
qed

lemma ri_owner_transfer_par_unit_reverse:
  "ri_owner_transfer G T P (RIPPar P RIPZero)"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A" and live_at: "n \<in> ri_proc_names A"
  note fin_at = ri_proc_wf_finite[OF ri_owner_extract_source[OF ext_at]]
  have zw: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2])
  show "\<exists>B. ri_owner_extract G T n K (RIPPar P RIPZero) B \<and> ri_sc (G(n := Some K)) T A B"
    by (rule exI[where x="RIPPar A RIPZero"], rule conjI, rule ri_owner_extract.OELeft, fact ext_at, fact zw,
        rule ri_sc.SCSym, rule ri_sc_par_unit, rule ri_owner_extract_target, fact ext_at)
qed

end
