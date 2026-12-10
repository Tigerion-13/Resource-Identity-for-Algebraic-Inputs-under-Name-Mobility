theory RI_Completion_Leaf_Output_Path
  imports RI_Completion_Leaf_Output
begin

text \<open>The selected receipt certificate includes the exact mixed edge,
its primitive and slot origin, a visible output of the original body,
the actual provider payload and receive graph, and the typed mixed
terminal SC. No later guard or lock success is asserted here.\<close>
definition ri_rc_b_selected_leaf where
  "ri_rc_b_selected_leaf k G T F a x P D V r \<longleftrightarrow>
    ri_red_cert k G T (RIPPar F (RIPVIn (RILeaf a) x P)) V r \<and>
    (\<exists>J U L W0 e E y C W rs v i j p w F0 A.
      ri_red_leaf r = (J,U,L,W0,RIBPVSync e E y C W rs v) \<and>
      ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i \<and>
      ri_causal_external_indices r rs = [j] \<and>
      ri_record_prefix_origin r RITagVOut (ri_boundary_slot j) = RIBLeft # p \<and>
      ri_boundary_cut G T F p F0 \<and>
      ri_public_output_at F p a w \<and>
      ri_value_eq T D w (v (rs ! j)) \<and>
      ri_lts k G T F (RIAVOut a w) F0 \<and>
      ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) P A \<and>
      ri_sc G T (RIPPar F0 A) V)"

lemma ri_rc_b_pending_leaf_step:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_red_cert k G T (RIPPar F (RIPVIn (RILeaf a) x P)) V r"
    and dim: "ri_input_dim G (RILeaf a) D" and xf: "x \<notin> dom T"
    and pw: "ri_proc_wf G (T(x := Some D)) P"
  shows "(\<exists>A. ri_red k G T F A \<and> ri_sc G T (RIPPar A (RIPVIn (RILeaf a) x P)) V) \<or>
    ri_rc_b_selected_leaf k G T F a x P D V r"
proof -
  from ri_red_cert_normalize[OF edge] obtain J U L W0 prim where
    leaf: "ri_red_leaf r = (J,U,L,W0,prim)"
    unfolding ri_red_routed_exposure_def by blast
  show ?thesis
  proof (cases "\<forall>(tag,i)\<in>set (ri_primitive_slots prim). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j")
    case True
    show ?thesis by (rule disjI1, rule ri_rc_b_internal_left[OF edge leaf True])
  next
    case False
    from False obtain tag i where slot: "(tag,i) \<in> set (ri_primitive_slots prim)"
      and not_left: "\<not> (\<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j)" by auto
    from ri_cpar_slot_side[OF edge leaf slot] not_left obtain j where
      right_at: "ri_record_prefix_origin r tag i = RIBRight # j" by blast
    have pos: "ri_record_prefix_origin r tag i \<in> ri_prefix_positions tag (RIPPar F (RIPVIn (RILeaf a) x P))"
      by (rule ri_record_prefix_slot_pair(3)[OF edge leaf slot])
    have tag_eq: "tag = RITagVIn" using pos unfolding right_at
      by (auto simp: ri_prefix_positions_par ri_path_prefix_def split: if_splits)
    from slot[unfolded tag_eq] obtain e E y C W rs v where
      pe: "prim = RIBPVSync e E y C W rs v" by (cases prim) auto
    have ie: "i = [RIBRight]" using slot unfolding tag_eq pe by auto
    have selected_leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e E y C W rs v)" by (fact leaf[unfolded pe])
    have recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # j"
      by (fact right_at[unfolded tag_eq ie])
    from ri_rc_b_leaf_selected_output[OF edge selected_leaf recv dim xf pw]
    obtain n p w F0 A where
      one: "ri_causal_external_indices r rs = [n]"
      and origin: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # p"
      and cut: "ri_boundary_cut G T F p F0" and look: "ri_public_output_at F p a w"
      and cmp: "ri_value_eq T D w (v (rs ! n))" and out: "ri_lts k G T F (RIAVOut a w) F0"
      and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) P A"
      and terminal_sc: "ri_sc G T (RIPPar F0 A) V" by (elim exE conjE)
    show ?thesis
      by (rule disjI2, unfold ri_rc_b_selected_leaf_def, rule conjI, fact edge,
          rule exI[where x=J], rule exI[where x=U], rule exI[where x=L], rule exI[where x=W0],
          rule exI[where x=e], rule exI[where x=E], rule exI[where x=y], rule exI[where x=C],
          rule exI[where x=W], rule exI[where x=rs], rule exI[where x=v], rule exI[where x=j],
          rule exI[where x=n], rule exI[where x=p], rule exI[where x=w], rule exI[where x=F0], rule exI[where x=A],
          rule conjI, fact selected_leaf, rule conjI, fact recv, rule conjI, fact one,
          rule conjI, fact origin, rule conjI, fact cut, rule conjI, fact look,
          rule conjI, fact cmp, rule conjI, fact out, rule conjI, fact graph, fact terminal_sc)
  qed
qed

text \<open>First reception in the given record list, allowing an initial SC
certificate. The actual suffix is retained verbatim; no successful path
is chosen in its place.\<close>
theorem ri_rc_b_first_leaf_path:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes initial_sc: "ri_sc G T (RIPPar P (RIPVIn (RILeaf a) x Body)) Start"
    and dim: "ri_input_dim G (RILeaf a) D" and xf: "x \<notin> dom T"
    and pw: "ri_proc_wf G (T(x := Some D)) Body"
    and run: "ri_rc_b_record_path k G T Start rs V"
  shows "(\<exists>A. ri_red_star k G T P A \<and> ri_sc G T (RIPPar A (RIPVIn (RILeaf a) x Body)) V) \<or>
    (\<exists>A U W pre r post c M d N.
      rs = pre @ [r] @ post \<and>
      ri_rc_b_record_path k G T Start pre U \<and>
      ri_red_cert k G T U W r \<and> ri_rc_b_record_path k G T W post V \<and>
      ri_red_star k G T P A \<and> ri_sc G T (RIPPar A (RIPVIn (RILeaf a) x Body)) U \<and>
      ri_rc_b_selected_leaf k G T A a x Body D W (RIBRCong c M r d N))"
  using run
proof (induction rule: ri_rc_b_record_path.induct)
  case PathNil
  show ?case by (rule disjI1, rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, fact initial_sc)
next
  case (PathSnoc rs Q V r)
  from PathSnoc.IH show ?case
  proof (elim disjE)
    assume pending: "\<exists>A. ri_red_star k G T P A \<and> ri_sc G T (RIPPar A (RIPVIn (RILeaf a) x Body)) Q"
    from pending obtain A where body: "ri_red_star k G T P A"
      and sc: "ri_sc G T (RIPPar A (RIPVIn (RILeaf a) x Body)) Q" by (elim exE conjE)
    from ri_rc_b_record_pre_sc[OF sc PathSnoc.hyps(2)] obtain c M d N where
      edge: "ri_red_cert k G T (RIPPar A (RIPVIn (RILeaf a) x Body)) V (RIBRCong c M r d N)" by (elim exE)
    from ri_rc_b_pending_leaf_step[OF edge dim xf pw] show ?thesis
    proof (elim disjE)
      assume internal: "\<exists>A'. ri_red k G T A A' \<and> ri_sc G T (RIPPar A' (RIPVIn (RILeaf a) x Body)) V"
      from internal obtain A' where raw: "ri_red k G T A A'"
        and terminal_sc: "ri_sc G T (RIPPar A' (RIPVIn (RILeaf a) x Body)) V" by (elim exE conjE)
      have body': "ri_red_star k G T P A'" by (rule rtranclp.rtrancl_into_rtrancl, fact body, fact raw)
      show ?thesis by (rule disjI1, rule exI[where x=A'], rule conjI, fact body', fact terminal_sc)
    next
      assume selected: "ri_rc_b_selected_leaf k G T A a x Body D V (RIBRCong c M r d N)"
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
      ri_rc_b_record_path k G T Start pre U \<and>
      ri_red_cert k G T U W s \<and> ri_rc_b_record_path k G T W post Q \<and>
      ri_red_star k G T P A \<and> ri_sc G T (RIPPar A (RIPVIn (RILeaf a) x Body)) U \<and>
      ri_rc_b_selected_leaf k G T A a x Body D W (RIBRCong c M s d N)"
    from already obtain A U W pre s post c M d N where split_at: "rs = pre @ [s] @ post"
      and trace_prefix: "ri_rc_b_record_path k G T Start pre U"
      and old: "ri_red_cert k G T U W s" and suffix: "ri_rc_b_record_path k G T W post Q"
      and body: "ri_red_star k G T P A" and sc: "ri_sc G T (RIPPar A (RIPVIn (RILeaf a) x Body)) U"
      and selected: "ri_rc_b_selected_leaf k G T A a x Body D W (RIBRCong c M s d N)" by (elim exE conjE)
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

end
