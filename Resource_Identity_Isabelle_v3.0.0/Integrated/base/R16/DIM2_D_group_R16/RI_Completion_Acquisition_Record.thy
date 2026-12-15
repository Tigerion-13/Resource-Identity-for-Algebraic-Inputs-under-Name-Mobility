theory RI_Completion_Acquisition_Record
  imports RI_Completion_Packet_Record
begin

text \<open>One real restoring-reader edge, classified by the slots of
its supplied certificate. On the reader branch keep the actual receive
graph, full restoration and the very same leaf (under an SC wrapper).\<close>
lemma ri_rc_b_acquire_record_step:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pw: "ri_proc_wf G T P"
    and rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set hs)" and hm: "h \<in> set hs" and dist: "distinct hs"
    and gm: "G (c h) = Some K" and nf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body A"
    and pre: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P)
       (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body))) S"
    and edge: "ri_red_cert k G T S V r"
  shows "(\<exists>Q. ri_red k G T P Q \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q)
        (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body))) V) \<or>
    (\<exists>f M g N J U L W n B C i j X Y.
      ri_red_cert k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P)
        (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body))) V (RIBRCong f M r g N) \<and>
      ri_red_leaf r = (J,U,L,W,RIBPNCom (t h) (c h) n K B C) \<and>
      ri_record_prefix_origin (RIBRCong f M r g N) RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin (RIBRCong f M r g N) RITagNIn [RIBRight] = RIBRight # j \<and>
      ri_lts k G T (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)) (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_sc G T Y (RIPPar (RIPNOut (t h) (c h)) A) \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) A) V)"
proof -
  let ?Packet = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Reader = "RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)"
  from ri_rc_b_record_pre_sc[OF pre edge] obtain f M g N where
    moved: "ri_red_cert k G T (RIPPar (RIPPar ?Packet P) ?Reader) V (RIBRCong f M r g N)" by (elim exE)
  let ?Record = "RIBRCong f M r g N"
  from ri_red_cert_normalize[OF moved] obtain J U L W p d q where leaf: "ri_red_leaf ?Record = (J,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by blast
  from ri_pack_pending_record_cases[OF moved leaf] show ?thesis
  proof (elim disjE)
    assume left: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin ?Record tag i = RIBLeft # j"
    show ?thesis by (rule disjI1, rule ri_pack_pending_internal[OF moved leaf left fresh])
  next
    assume cross: "\<exists>u m n D B C i j. p = RIBPNCom u m n D B C \<and>
      ri_record_prefix_origin ?Record RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin ?Record RITagNIn [RIBRight] = RIBRight # j"
    from cross obtain u m n D B C i j where pe: "p = RIBPNCom u m n D B C"
      and sender: "ri_record_prefix_origin ?Record RITagNOut [RIBLeft] = RIBLeft # i"
      and receiver: "ri_record_prefix_origin ?Record RITagNIn [RIBRight] = RIBRight # j" by (elim exE conjE)
    have chosen: "ri_red_leaf ?Record = (J,U,L,W,RIBPNCom u m n D B C)" by (fact leaf[unfolded pe])
    have tf: "t h \<notin> ri_proc_names P" using fresh hm by blast
    from ri_pack_pending_cross_actual[OF moved chosen sender receiver tf inj hm dist] obtain X Y where
      ue: "u = t h" and me: "m = c h" and dk: "D = K"
      and receive_step: "ri_lts k G T ?Reader (RIANIn (t h) n K) X"
      and actual_graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y"
      and post_sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V" by (elim exE conjE)
    have original_leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom (t h) (c h) n K B C)"
      using chosen[unfolded ue me dk] by simp
    have ch: "G (t h) = Some RINameKind" using rows hm by blast
    have intended: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X
      (RIPPar (RIPNOut (t h) b) Body) (RIPPar (RIPNOut (t h) (c h)) A)"
      by (rule ri_pack_acquire_restore_graph[OF ch nf graph])
    have receive_sc: "ri_sc G T Y (RIPPar (RIPNOut (t h) (c h)) A)"
      by (rule ri_isolated_nin_receive_exact[OF receive_step nf gm intended actual_graph])
    have terminal_sc: "ri_sc G T (RIPPar (RIPPar ?Packet P) A) V"
      by (rule ri_pack_restore_terminal[where h=h and hs=hs and c=c and t=t and P=P and A=A and Y=Y],
        fact pw, rule ri_proc_subst_target, fact graph, fact rows, fact hm, fact dist, fact receive_sc, fact post_sc)
    show ?thesis
      by (rule disjI2, rule exI[where x=f], rule exI[where x=M], rule exI[where x=g], rule exI[where x=N],
          rule exI[where x=J], rule exI[where x=U], rule exI[where x=L], rule exI[where x=W],
          rule exI[where x=n], rule exI[where x=B], rule exI[where x=C], rule exI[where x=i], rule exI[where x=j],
          rule exI[where x=X], rule exI[where x=Y], rule conjI, fact moved, rule conjI, fact original_leaf,
          rule conjI, fact sender, rule conjI, fact receiver, rule conjI, fact receive_step,
          rule conjI, fact actual_graph, rule conjI, fact receive_sc, fact terminal_sc)
  qed
qed

text \<open>Prefix decomposition at release. Unlike the endpoint-only
acquisition trace, the acquisition_prefix and acquisition_suffix here partition the supplied
record list. No new acquisition_suffix is generated from the two endpoints.\<close>
theorem ri_rc_b_acquisition_record_release:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes plan: "ri_pack_acquire_plan G T c t readers Z A"
    and pw: "ri_proc_wf G T P"
    and rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set hs)" and dist: "distinct hs" and sub: "set readers \<subseteq> set hs"
    and pre: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z) Start"
    and run: "ri_rc_b_record_path k G T Start rs V"
  shows "(\<exists>Q rem Z'. rem \<noteq> [] \<and> set rem \<subseteq> set hs \<and>
      ri_red_star k G T P Q \<and> rtranclp (ri_pack_acquire_next G T c t) (readers,Z) (rem,Z') \<and>
      ri_pack_acquire_plan G T c t rem Z' A \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) Z') V) \<or>
    (\<exists>Q W pre_records post_records. rs = pre_records @ post_records \<and>
      ri_rc_b_record_path k G T Start pre_records W \<and> ri_rc_b_record_path k G T W post_records V \<and>
      ri_red_star k G T P Q \<and> rtranclp (ri_pack_acquire_next G T c t) (readers,Z) ([],A) \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) A) W)"
  using run
proof (induction rule: ri_rc_b_record_path.induct)
  case PathNil
  show ?case
  proof (cases "readers = []")
    case True
    have eq: "Z = A" by (rule ri_pack_plan_empty, fact plan[unfolded True])
    show ?thesis unfolding True eq
      by (rule disjI2, rule exI[where x=P], rule exI[where x=Start], rule exI[where x="[]"], rule exI[where x="[]"],
          rule conjI, simp, rule conjI, rule ri_rc_b_record_path.PathNil, rule conjI, rule ri_rc_b_record_path.PathNil,
          rule conjI, rule rtranclp.rtrancl_refl, rule conjI, rule rtranclp.rtrancl_refl, fact pre[unfolded eq])
  next
    case False
    show ?thesis by (rule disjI1, rule exI[where x=P], rule exI[where x=readers], rule exI[where x=Z],
        rule conjI, fact False, rule conjI, fact sub, rule conjI, rule rtranclp.rtrancl_refl,
        rule conjI, rule rtranclp.rtrancl_refl, rule conjI, fact plan, fact pre)
  qed
next
  case (PathSnoc rs S V r)
  let ?Packet = "ri_pack_outputs c t hs :: 'd ri_proc"
  from PathSnoc.IH show ?case
  proof (elim disjE)
    assume pending: "\<exists>Q rem Z'. rem \<noteq> [] \<and> set rem \<subseteq> set hs \<and>
      ri_red_star k G T P Q \<and> rtranclp (ri_pack_acquire_next G T c t) (readers,Z) (rem,Z') \<and>
      ri_pack_acquire_plan G T c t rem Z' A \<and> ri_sc G T (RIPPar (RIPPar ?Packet Q) Z') S"
    from pending obtain Q rem Z' where ne: "rem \<noteq> []" and remsub: "set rem \<subseteq> set hs"
      and body: "ri_red_star k G T P Q" and phases: "rtranclp (ri_pack_acquire_next G T c t) (readers,Z) (rem,Z')"
      and pl: "ri_pack_acquire_plan G T c t rem Z' A" and sc: "ri_sc G T (RIPPar (RIPPar ?Packet Q) Z') S" by (elim exE conjE)
    from ne obtain h tail where re: "rem = h # tail" by (cases rem) auto
    from ri_pack_plan_cons[OF pl[unfolded re]] obtain K b Body B where gm: "G (c h) = Some K"
      and nf: "b \<notin> dom G" and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body B"
      and tailplan: "ri_pack_acquire_plan G T c t tail B A"
      and ze: "Z' = RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)" .
    have hm: "h \<in> set hs" and subtail: "set tail \<subseteq> set hs" using remsub unfolding re by auto+
    have qw: "ri_proc_wf G T Q" by (rule ri_red_star_subject[OF pw body])
    have qf: "t ` set hs \<inter> ri_proc_names Q = {}" using fresh ri_red_star_names_subset[OF body] by blast
    from ri_rc_b_acquire_record_step[where P=Q and c=c and t=t and hs=hs and h=h and b=b and Body=Body and A=B,
       OF qw rows qf inj hm dist gm nf graph sc[unfolded ze] PathSnoc.hyps(2)] show ?thesis
    proof (elim disjE)
      assume local_step: "\<exists>R. ri_red k G T Q R \<and>
        ri_sc G T (RIPPar (RIPPar ?Packet R) (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body))) V"
      from local_step[folded ze] obtain R where ed: "ri_red k G T Q R" and end_sc: "ri_sc G T (RIPPar (RIPPar ?Packet R) Z') V"
        by (elim exE conjE)
      have more: "ri_red_star k G T P R" by (rule rtranclp.rtrancl_into_rtrancl[OF body ed])
      show ?thesis by (rule disjI1, rule exI[where x=R], rule exI[where x=rem], rule exI[where x="Z'"],
          rule conjI, fact ne, rule conjI, fact remsub, rule conjI, fact more, rule conjI, fact phases,
          rule conjI, fact pl, fact end_sc)
    next
      assume acquired: "\<exists>f M g N J U L W n C D i j X Y.
        ri_red_cert k G T (RIPPar (RIPPar ?Packet Q) (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body))) V (RIBRCong f M r g N) \<and>
        ri_red_leaf r = (J,U,L,W,RIBPNCom (t h) (c h) n K C D) \<and>
        ri_record_prefix_origin (RIBRCong f M r g N) RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin (RIBRCong f M r g N) RITagNIn [RIBRight] = RIBRight # j \<and>
        ri_lts k G T (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)) (RIANIn (t h) n K) X \<and>
        ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
        ri_sc G T Y (RIPPar (RIPNOut (t h) (c h)) B) \<and> ri_sc G T (RIPPar (RIPPar ?Packet Q) B) V"
      have end_sc: "ri_sc G T (RIPPar (RIPPar ?Packet Q) B) V" using acquired by blast
      have advance: "ri_pack_acquire_next G T c t (rem,Z') (tail,B)"
        unfolding re ze
        by (rule ri_pack_acquire_next.Next[where G=G and T=T and c=c and t=t
              and h=h and rs=tail and b=b and K=K and Body=Body and B=B],
            fact gm, fact nf, fact graph)
      have advanced: "rtranclp (ri_pack_acquire_next G T c t) (readers,Z) (tail,B)"
        by (rule rtranclp.rtrancl_into_rtrancl[OF phases advance])
      show ?thesis
      proof (cases "tail = []")
        case True
        have eq: "B = A" by (rule ri_pack_plan_empty, fact tailplan[unfolded True])
        have path_at: "ri_rc_b_record_path k G T Start (rs @ [r]) V" by (rule ri_rc_b_record_path.PathSnoc[OF PathSnoc.hyps(1,2)])
        show ?thesis by (rule disjI2, rule exI[where x=Q], rule exI[where x=V], rule exI[where x="rs @ [r]"], rule exI[where x="[]"],
            rule conjI, simp, rule conjI, fact path_at, rule conjI, rule ri_rc_b_record_path.PathNil,
            rule conjI, fact body, rule conjI, fact advanced[unfolded True eq], fact end_sc[unfolded eq])
      next
        case False
        show ?thesis by (rule disjI1, rule exI[where x=Q], rule exI[where x=tail], rule exI[where x=B],
            rule conjI, fact False, rule conjI, fact subtail, rule conjI, fact body, rule conjI, fact advanced,
            rule conjI, fact tailplan, fact end_sc)
      qed
    qed
  next
    assume released: "\<exists>Q W pre_records post_records. rs = pre_records @ post_records \<and>
      ri_rc_b_record_path k G T Start pre_records W \<and> ri_rc_b_record_path k G T W post_records S \<and>
      ri_red_star k G T P Q \<and> rtranclp (ri_pack_acquire_next G T c t) (readers,Z) ([],A) \<and>
      ri_sc G T (RIPPar (RIPPar ?Packet Q) A) W"
    from released obtain Q W acquisition_prefix acquisition_suffix where split_at: "rs = acquisition_prefix @ acquisition_suffix"
      and rp: "ri_rc_b_record_path k G T Start acquisition_prefix W" and rt: "ri_rc_b_record_path k G T W acquisition_suffix S"
      and body: "ri_red_star k G T P Q" and phases: "rtranclp (ri_pack_acquire_next G T c t) (readers,Z) ([],A)"
      and sc: "ri_sc G T (RIPPar (RIPPar ?Packet Q) A) W" by (elim exE conjE)
    have more: "ri_rc_b_record_path k G T W (acquisition_suffix @ [r]) V" by (rule ri_rc_b_record_path.PathSnoc[OF rt PathSnoc.hyps(2)])
    have split_more: "rs @ [r] = acquisition_prefix @ (acquisition_suffix @ [r])" by (simp only: split_at append_assoc)
    show ?thesis by (rule disjI2, rule exI[where x=Q], rule exI[where x=W], rule exI[where x=acquisition_prefix], rule exI[where x="acquisition_suffix @ [r]"],
        rule conjI, fact split_more, rule conjI, fact rp, rule conjI, fact more, rule conjI, fact body, rule conjI, fact phases, fact sc)
  qed
qed

end
