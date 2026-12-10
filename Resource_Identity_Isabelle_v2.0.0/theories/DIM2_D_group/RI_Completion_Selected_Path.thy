theory RI_Completion_Selected_Path
  imports RI_Completion_Input_Fields
    RI_One_Shot_Test_Matching
    RI_Control_Head_Reduction
begin

section \<open>Output Guards\<close>

(* Source theory: RI_RC_B_Output_Guards (v1.1.0). Original body follows. *)

text \<open>The successful value test is universal over typed closings.
  It is not a test of the current or zero valuation.\<close>
lemma ri_rc_b_value_guard_exact:
  fixes T :: "'d::{fs,ab_group_add} ri_vctx"
  assumes fin: "finite (dom T)" and v: "ri_value_adm T v D"
    and w: "ri_value_adm T w D"
  shows "ri_vverdict T (ri_veq_atom w v) = RITrue \<longleftrightarrow> ri_value_eq T D w v"
  unfolding ri_vverdict_true_iff ri_vsat_atoms(1)
  by (rule ri_value_eq_closings_iff[OF fin w v, symmetric])

lemma ri_rc_b_name_guard_exact:
  "ri_nverdict G (ri_name_eq_atom m b) = RITrue \<longleftrightarrow> m = b"
  by (simp add: ri_nverdict_def ri_nsat_def)

text \<open>Only names of the tested kind may appear in the disequality
  test. A name of another kind cannot be the payload of this typed
  reception. The empty conjunction is represented by a reflexive atom.\<close>
fun ri_rc_b_fresh_test :: "ri_name \<Rightarrow> ri_name list \<Rightarrow> ri_ncond" where
  "ri_rc_b_fresh_test b [] = ri_name_eq_atom b b"
| "ri_rc_b_fresh_test b (a # as) = RIGAnd (RIGNot (ri_name_eq_atom b a)) (ri_rc_b_fresh_test b as)"

lemma ri_rc_b_fresh_test_sat:
  "ri_nsat f (ri_rc_b_fresh_test b as) \<longleftrightarrow> f b \<notin> f ` set as"
  by (induction as) (auto simp: ri_nsat_def)

lemma ri_rc_b_fresh_test_wf:
  assumes bm: "G b = Some K" and rows: "\<forall>a\<in>set as. G a = Some K"
  shows "ri_ncond_wf G (ri_rc_b_fresh_test b as)"
  using bm rows by (induction as) auto

lemma ri_rc_b_fresh_test_rename:
  "ri_ncond_rename f (ri_rc_b_fresh_test b as) = ri_rc_b_fresh_test (f b) (map f as)"
  by (induction as) (simp_all add: ri_ncond_rename_def)

lemma ri_rc_b_fresh_test_receive:
  assumes fresh: "b \<notin> set as"
  shows "ri_ncond_rename (id(b := m)) (ri_rc_b_fresh_test b as) = ri_rc_b_fresh_test m as"
proof -
  have mapped: "map (id(b := m)) as = as"
    using fresh by (induction as) auto
  show ?thesis unfolding ri_rc_b_fresh_test_rename fun_upd_same mapped by (rule refl)
qed

lemma ri_rc_b_fresh_test_verdict:
  "ri_nverdict G (ri_rc_b_fresh_test m as) = RITrue \<longleftrightarrow> m \<notin> set as"
  by (simp add: ri_nverdict_def ri_rc_b_fresh_test_sat)

lemma ri_rc_b_typed_fresh_test:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ext: "ri_ctx_extends G J" and gm: "J m = Some K"
    and enum: "set as = {a. G a = Some K}"
  shows "ri_nverdict J (ri_rc_b_fresh_test m as) = RITrue \<longleftrightarrow> m \<notin> dom G"
proof -
  have mem: "m \<in> set as \<longleftrightarrow> m \<in> dom G"
  proof (rule iffI)
    assume at: "m \<in> set as"
    have "G m = Some K" using at unfolding enum by simp
    then show "m \<in> dom G" by (rule domI)
  next
    assume at: "m \<in> dom G"
    from at obtain L where old: "G m = Some L" by (auto simp: dom_def)
    have big: "J m = Some L" by (rule ri_ctx_extends_at, fact ext, fact old)
    have eq: "L = K" using big gm by simp
    show "m \<in> set as" unfolding enum using old eq by simp
  qed
  show ?thesis unfolding ri_rc_b_fresh_test_verdict mem by (rule refl)
qed

lemma ri_rc_b_typed_fresh_test_enum:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fin: "finite (dom G)"
  shows "\<exists>as. distinct as \<and> set as = {a. G a = Some K}"
proof -
  have sub: "{a. G a = Some K} \<subseteq> dom G" by auto
  have f: "finite {a. G a = Some K}" by (rule finite_subset[OF sub fin])
  from ri_all_finite_list[OF f] show ?thesis by blast
qed

text \<open>Actual guard reductions cannot be certified as success merely
  from an evaluation of a single valuation. A false branch reaches zero;
  an unknown value guard has no isolated reduction.\<close>
lemma ri_rc_b_value_guard_reduction:
  assumes edge: "ri_red k G T (RIPVGuard (ri_veq_atom w v) A) B"
    and fin: "finite (dom T)" and w: "ri_value_adm T w D" and v: "ri_value_adm T v D"
  shows "(ri_value_eq T D w v \<and> ri_sc G T A B) \<or>
    (ri_vverdict T (ri_veq_atom w v) = RIFalse \<and> ri_sc G T RIPZero B)"
  using ri_control_vg_red[OF edge] ri_rc_b_value_guard_exact[OF fin v w] by blast

lemma ri_rc_b_name_guard_reduction:
  assumes edge: "ri_red k G T (RIPNGuard (ri_name_eq_atom m b) A) B"
  shows "(m = b \<and> ri_sc G T A B) \<or> (m \<noteq> b \<and> ri_sc G T RIPZero B)"
proof (cases "m = b")
  case True
  have verdict: "ri_nverdict G (ri_name_eq_atom m b) = RITrue"
    using True by (simp add: ri_nverdict_def ri_nsat_def)
  have residual: "ri_sc G T A B"
    using ri_control_ng_red[OF edge] verdict by simp
  show ?thesis by (rule disjI1, rule conjI, fact True, fact residual)
next
  case False
  have verdict: "ri_nverdict G (ri_name_eq_atom m b) = RIFalse"
    using False by (simp add: ri_nverdict_def ri_nsat_def)
  have residual: "ri_sc G T RIPZero B"
    using ri_control_ng_red[OF edge] verdict by simp
  show ?thesis by (rule disjI2, rule conjI, fact False, fact residual)
qed


section \<open>Selected Name\<close>

(* Source theory: RI_RC_B_Selected_Name (v1.1.0). Original body follows. *)

text \<open>Preserve the selected primitive leaf when changing the SC
  presentation of an actual mixed reduction. The certificate is wrapped,
  never reconstructed from the two endpoints of the reduction.\<close>
lemma ri_rc_b_record_pre_sc:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pre: "ri_sc G T A P" and edge: "ri_red_cert k G T P Q r"
  shows "\<exists>c M d N. ri_red_cert k G T A Q (RIBRCong c M r d N)"
proof -
  from ri_sc_route_exists[OF pre] obtain c M where left_route: "ri_sc_route G T A P c M"
    by (elim exE)
  have qw: "ri_proc_wf G T Q" by (rule ri_red_subject, rule ri_red_cert_forget, fact edge)
  have sc: "ri_sc G T Q Q" by (rule ri_sc.SCRef, fact qw)
  from ri_sc_route_exists[OF sc] obtain d N where right_route: "ri_sc_route G T Q Q d N"
    by (elim exE)
  have cert: "ri_red_cert k G T A Q (RIBRCong c M r d N)"
    by (rule ri_red_cert.RecCong, fact left_route, fact edge, fact right_route)
  show ?thesis by (intro exI, fact cert)
qed

text \<open>When all slots of the actual primitive originate in the left
  body, the right spectator is retained. This is a raw operational
  reflection, not the Causal Closure NWSS matching theorem.\<close>
lemma ri_rc_b_internal_left:
  assumes edge: "ri_red_cert k G T (RIPPar P F) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and origins: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
  shows "\<exists>A. ri_red k G T P A \<and> ri_sc G T (RIPPar A F) V"
proof -
  from ri_cpar_swap_record[OF edge leaf] obtain s where swapped: "ri_red_cert k G T (RIPPar F P) V s"
    and same: "ri_red_leaf s = ri_red_leaf r"
    and sides: "\<forall>t i j. (t,i) \<in> set (ri_primitive_slots p) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin s t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin s t i = RIBLeft # j)"
    by (elim exE conjE)
  have lf: "ri_red_leaf s = (J,U,L,W,p)" by (rule trans, fact same, fact leaf)
  have right_origins: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin s tag i = RIBRight # j"
    using origins sides by blast
  from ri_cpar_actual_internal_right[OF swapped lf right_origins] obtain C A where
    body: "ri_red k G T P A" and post: "ri_sc G T (RIPPar F A) V" by (elim exE conjE)
  note parts = ri_completion_wf_par_components[OF ri_sc_source[OF post]]
  have comm: "ri_sc G T (RIPPar A F) (RIPPar F A)"
    by (rule ri_sc_par_comm_wf, fact parts[THEN conjunct2], fact parts[THEN conjunct1])
  have final_sc: "ri_sc G T (RIPPar A F) V" by (rule ri_sc.SCTrans, fact comm, fact post)
  show ?thesis by (rule exI[where x=A], rule conjI, fact body, fact final_sc)
qed

text \<open>A selected name communication with the observer on the right.
  Keep the original N-Com leaf, its two origins, and the actual receive
  graph together with the sender action and the exact mixed target.
  In the private case the selected owner belongs to this certificate's
  current active path. No owner is chosen by comparing printed names
  in distinct processes.\<close>
definition ri_rc_b_selected_name where
  "ri_rc_b_selected_name k G T P a b K Body V r \<longleftrightarrow>
    (\<exists>J U L W m n A B i j S X Y.
      ri_red_cert k G T (RIPPar P (RIPNIn a b K Body)) V r \<and>
      ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B) \<and>
      ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j \<and>
      ri_lts k G T (RIPNIn a b K Body) (RIANIn a n K) X \<and>
      ((G m = Some K \<and>
        ri_all_cut G T P i S \<and> ri_lts k G T P (RIANOut a m) S \<and>
        ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y \<and>
        ri_sc G T (RIPPar S Y) V) \<or>
       (m \<notin> dom G \<and> J m = Some K \<and>
        m \<in> ri_boundary_binders (ri_red_path r) \<and> n \<noteq> m \<and>
        ri_lts k G T P (RIABOut a m K) S \<and>
        ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y \<and>
        ri_sc G T (RIPNew m K (RIPPar S Y)) V)))"

lemma ri_rc_b_selected_name_intro:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_red_cert k G T (RIPPar P (RIPNIn a b K Body)) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom u m n D A B)"
    and send: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
  shows "ri_rc_b_selected_name k G T P a b K Body V r"
proof (cases "m \<in> dom G")
  case True
  from ri_cpar_public_ncom_input[OF edge leaf send recv True] obtain S X Y where
    gm: "G m = Some D" and cut: "ri_all_cut G T P i S"
    and exposed: "ri_sc G T P (RIPPar (RIPNOut u m) S)"
    and receive_step: "ri_lts k G T (RIPNIn a b K Body) (RIANIn u n D) X"
    and graph: "ri_proc_subst (G(n := Some D)) T G T (id(n := m)) RI_X X Y"
    and post: "ri_sc G T (RIPPar S Y) V" by (elim exE conjE)
  have out: "ri_lts k G T P (RIANOut u m) S" by (rule ri_nout_exposure_lts, fact exposed)
  have ue: "u = a" and dk: "D = K" using ri_isolated_nin_label_exact[OF receive_step] by blast+
  have picked: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)" by (fact leaf[unfolded ue dk])
  have receive_at: "ri_lts k G T (RIPNIn a b K Body) (RIANIn a n K) X" by (fact receive_step[unfolded ue dk])
  have out_at: "ri_lts k G T P (RIANOut a m) S" by (fact out[unfolded ue])
  show ?thesis unfolding ri_rc_b_selected_name_def
    by (rule exI[where x=J], rule exI[where x=U], rule exI[where x=L], rule exI[where x=W],
        rule exI[where x=m], rule exI[where x=n], rule exI[where x=A], rule exI[where x=B],
        rule exI[where x=i], rule exI[where x=j], rule exI[where x=S], rule exI[where x=X], rule exI[where x=Y],
        rule conjI, fact edge, rule conjI, fact picked, rule conjI, fact send, rule conjI, fact recv,
        rule conjI, fact receive_at, rule disjI1, rule conjI, fact gm[unfolded dk], rule conjI, fact cut,
        rule conjI, fact out_at, rule conjI, fact graph[unfolded dk], fact post)
next
  case False
  from ri_cpar_private_ncom_raw[OF edge leaf send recv False] obtain S X Y where
    ne: "n \<noteq> m" and out: "ri_lts k G T P (RIABOut u m D) S"
    and receive_step: "ri_lts k G T (RIPNIn a b K Body) (RIANIn u n D) X"
    and graph: "ri_proc_subst (G(n := Some D)) T (G(m := Some D)) T (id(n := m)) RI_X X Y"
    and post: "ri_sc G T (RIPNew m D (RIPPar S Y)) V" by (elim exE conjE)
  have owner: "J m = Some D \<and> m \<in> ri_boundary_binders (ri_red_path r)"
    using ri_cpar_private_ncom_factor[OF edge leaf send recv False] by blast
  have ue: "u = a" and dk: "D = K" using ri_isolated_nin_label_exact[OF receive_step] by blast+
  have picked: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)" by (fact leaf[unfolded ue dk])
  have receive_at: "ri_lts k G T (RIPNIn a b K Body) (RIANIn a n K) X" by (fact receive_step[unfolded ue dk])
  have out_at: "ri_lts k G T P (RIABOut a m K) S" by (fact out[unfolded ue dk])
  show ?thesis unfolding ri_rc_b_selected_name_def
    by (rule exI[where x=J], rule exI[where x=U], rule exI[where x=L], rule exI[where x=W],
        rule exI[where x=m], rule exI[where x=n], rule exI[where x=A], rule exI[where x=B],
        rule exI[where x=i], rule exI[where x=j], rule exI[where x=S], rule exI[where x=X], rule exI[where x=Y],
        rule conjI, fact edge, rule conjI, fact picked, rule conjI, fact send, rule conjI, fact recv,
        rule conjI, fact receive_at, rule disjI2, rule conjI, fact False, rule conjI, fact owner[THEN conjunct1, unfolded dk],
        rule conjI, fact owner[THEN conjunct2], rule conjI, fact ne, rule conjI, fact out_at,
        rule conjI, fact graph[unfolded dk], fact post[unfolded dk])
qed

lemma ri_rc_b_pending_name_step:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_red_cert k G T (RIPPar P (RIPNIn a b K Body)) V r"
  shows "(\<exists>A. ri_red k G T P A \<and> ri_sc G T (RIPPar A (RIPNIn a b K Body)) V) \<or>
    ri_rc_b_selected_name k G T P a b K Body V r"
proof -
  from ri_red_cert_normalize[OF edge] obtain J U L W p d q where leaf: "ri_red_leaf r = (J,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by blast
  from ri_pack_pending_record_cases[OF edge leaf] show ?thesis
  proof (elim disjE)
    assume origins: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
    show ?thesis by (rule disjI1, rule ri_rc_b_internal_left, fact edge, fact leaf, fact origins)
  next
    assume crossing: "\<exists>u m n D A B i j. p = RIBPNCom u m n D A B \<and>
      ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    from crossing obtain u m n D A B i j where pe: "p = RIBPNCom u m n D A B"
      and send: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
      and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j" by (elim exE conjE)
    show ?thesis by (rule disjI2, rule ri_rc_b_selected_name_intro, fact edge, fact leaf[unfolded pe], fact send, fact recv)
  qed
qed


section \<open>Selected Path\<close>

(* Source theory: RI_RC_B_Selected_Path (v1.1.0). Original body follows. *)

text \<open>A finite reduction record is a list of original certified edges.
  This is only a proof witness for the existing reduction star. It adds
  no reduction, transition, or observational equivalence rule.\<close>
inductive ri_rc_b_record_path ::
  "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_red_record list \<Rightarrow> 'd ri_proc \<Rightarrow> bool"
  for k G T P where
  PathNil: "ri_rc_b_record_path k G T P [] P"
| PathSnoc: "ri_rc_b_record_path k G T P rs Q \<Longrightarrow>
    ri_red_cert k G T Q V r \<Longrightarrow> ri_rc_b_record_path k G T P (rs @ [r]) V"

lemma ri_rc_b_record_path_forget:
  assumes run: "ri_rc_b_record_path k G T P rs V"
  shows "ri_red_star k G T P V"
  using run by (induction rule: ri_rc_b_record_path.induct)
    (auto intro: rtranclp.rtrancl_refl rtranclp.rtrancl_into_rtrancl ri_red_cert_forget)

lemma ri_rc_b_record_path_total:
  assumes run: "ri_red_star k G T P V"
  shows "\<exists>rs. ri_rc_b_record_path k G T P rs V"
  using run
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x="[]"], rule ri_rc_b_record_path.PathNil)
next
  case (step Q V)
  from step.IH obtain rs where old: "ri_rc_b_record_path k G T P rs Q" by (elim exE)
  from ri_red_cert_iff[THEN iffD1, OF step.hyps(2)] obtain r where edge: "ri_red_cert k G T Q V r" by (elim exE)
  show ?case by (rule exI[where x="rs @ [r]"], rule ri_rc_b_record_path.PathSnoc, fact old, fact edge)
qed

text \<open>The chosen communication occurs at a specific edge of the
  input record list. The source presentation may be changed by SC,
  but the selected record is a RecCong wrapper around that very edge.
  Prefix and suffix are sublists of the original record path.\<close>
theorem ri_rc_b_first_name_path:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPPar P (RIPNIn a b K Body))"
    and run: "ri_rc_b_record_path k G T (RIPPar P (RIPNIn a b K Body)) rs V"
  shows "(\<exists>A. ri_red_star k G T P A \<and> ri_sc G T (RIPPar A (RIPNIn a b K Body)) V) \<or>
    (\<exists>A U W pre r post c M d N.
      rs = pre @ [r] @ post \<and>
      ri_rc_b_record_path k G T (RIPPar P (RIPNIn a b K Body)) pre U \<and>
      ri_red_cert k G T U W r \<and> ri_rc_b_record_path k G T W post V \<and>
      ri_red_star k G T P A \<and> ri_sc G T (RIPPar A (RIPNIn a b K Body)) U \<and>
      ri_rc_b_selected_name k G T A a b K Body W (RIBRCong c M r d N))"
  using run
proof (induction rule: ri_rc_b_record_path.induct)
  case PathNil
  show ?case by (rule disjI1, rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, rule ri_sc.SCRef, fact wf)
next
  case (PathSnoc rs Q V r)
  from PathSnoc.IH show ?case
  proof (elim disjE)
    assume pending: "\<exists>A. ri_red_star k G T P A \<and> ri_sc G T (RIPPar A (RIPNIn a b K Body)) Q"
    from pending obtain A where body: "ri_red_star k G T P A"
      and sc: "ri_sc G T (RIPPar A (RIPNIn a b K Body)) Q" by (elim exE conjE)
    from ri_rc_b_record_pre_sc[OF sc PathSnoc.hyps(2)] obtain c M d N where
      edge: "ri_red_cert k G T (RIPPar A (RIPNIn a b K Body)) V (RIBRCong c M r d N)" by (elim exE)
    from ri_rc_b_pending_name_step[OF edge] show ?thesis
    proof (elim disjE)
      assume internal: "\<exists>A'. ri_red k G T A A' \<and> ri_sc G T (RIPPar A' (RIPNIn a b K Body)) V"
      from internal obtain A' where raw: "ri_red k G T A A'"
        and terminal_sc: "ri_sc G T (RIPPar A' (RIPNIn a b K Body)) V" by (elim exE conjE)
      have body': "ri_red_star k G T P A'" by (rule rtranclp.rtrancl_into_rtrancl, fact body, fact raw)
      show ?thesis by (rule disjI1, rule exI[where x=A'], rule conjI, fact body', fact terminal_sc)
    next
      assume selected: "ri_rc_b_selected_name k G T A a b K Body V (RIBRCong c M r d N)"
      show ?thesis
        by (rule disjI2, rule exI[where x=A], rule exI[where x=Q], rule exI[where x=V],
            rule exI[where x=rs], rule exI[where x=r], rule exI[where x="[]"],
            rule exI[where x=c], rule exI[where x=M], rule exI[where x=d], rule exI[where x=N],
            rule conjI, simp, rule conjI, fact PathSnoc.hyps(1), rule conjI, fact PathSnoc.hyps(2),
            rule conjI, rule ri_rc_b_record_path.PathNil, rule conjI, fact body, rule conjI, fact sc, fact selected)
    qed
  next
    assume already: "\<exists>A U W pre s post c M d N.
      rs = pre @ [s] @ post \<and>
      ri_rc_b_record_path k G T (RIPPar P (RIPNIn a b K Body)) pre U \<and>
      ri_red_cert k G T U W s \<and> ri_rc_b_record_path k G T W post Q \<and>
      ri_red_star k G T P A \<and> ri_sc G T (RIPPar A (RIPNIn a b K Body)) U \<and>
      ri_rc_b_selected_name k G T A a b K Body W (RIBRCong c M s d N)"
    from already obtain A U W pre s post c M d N where split_at: "rs = pre @ [s] @ post"
      and trace_prefix: "ri_rc_b_record_path k G T (RIPPar P (RIPNIn a b K Body)) pre U"
      and old: "ri_red_cert k G T U W s" and suffix: "ri_rc_b_record_path k G T W post Q"
      and body: "ri_red_star k G T P A" and sc: "ri_sc G T (RIPPar A (RIPNIn a b K Body)) U"
      and selected: "ri_rc_b_selected_name k G T A a b K Body W (RIBRCong c M s d N)" by (elim exE conjE)
    have tail: "ri_rc_b_record_path k G T W (post @ [r]) V"
      by (rule ri_rc_b_record_path.PathSnoc, fact suffix, fact PathSnoc.hyps(2))
    have split_new: "rs @ [r] = pre @ [s] @ (post @ [r])" by (simp only: split_at append_assoc)
    show ?thesis
      by (rule disjI2, rule exI[where x=A], rule exI[where x=U], rule exI[where x=W],
          rule exI[where x=pre], rule exI[where x=s], rule exI[where x="post @ [r]"],
          rule exI[where x=c], rule exI[where x=M], rule exI[where x=d], rule exI[where x=N],
          rule conjI, fact split_new, rule conjI, fact trace_prefix, rule conjI, fact old, rule conjI, fact tail,
          rule conjI, fact body, rule conjI, fact sc, fact selected)
  qed
qed

text \<open>Applied to the very defender path chosen by EWBC. The
  result still has a pending alternative: the lock/control argument
  which eliminates it belongs to the subsequent output test.\<close>
lemma ri_rc_b_first_name_ewbc_path:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ew: "ri_ewbc k G T S (RIPPar P (RIPNIn a b K Body))"
    and source: "ri_red_star k G T S U"
  shows "\<exists>V rs. ri_ewbc k G T U V \<and>
    ri_rc_b_record_path k G T (RIPPar P (RIPNIn a b K Body)) rs V"
proof -
  from ri_weak_equiv_star[OF ew source] obtain V where path: "ri_red_star k G T (RIPPar P (RIPNIn a b K Body)) V"
    and end_ew: "ri_ewbc k G T U V" by (elim exE conjE)
  from ri_rc_b_record_path_total[OF path] obtain rs where records: "ri_rc_b_record_path k G T (RIPPar P (RIPNIn a b K Body)) rs V" by (elim exE)
  show ?thesis by (rule exI[where x=V], rule exI[where x=rs], rule conjI, fact end_ew, fact records)
qed

end
