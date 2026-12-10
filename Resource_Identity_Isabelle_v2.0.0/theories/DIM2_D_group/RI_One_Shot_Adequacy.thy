theory RI_One_Shot_Adequacy
  imports RI_Receiver_Pre_SC
begin

lemma ri_red_star_first:
  assumes path: "ri_red_star k G T P Q"
  shows "P = Q \<or> (\<exists>M. ri_red k G T P M \<and> ri_red_star k G T M Q)"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule disjI1, rule refl)
next
  case (step Y Z)
  from step.IH show ?case
  proof (rule disjE)
    assume eq: "P = Y"
    have first: "ri_red k G T P Z" by (fact step.hyps(2)[unfolded eq[symmetric]])
    show ?thesis by (rule disjI2, rule exI[where x=Z], rule conjI, rule first, rule rtranclp.rtrancl_refl)
  next
    assume h: "\<exists>M. ri_red k G T P M \<and> ri_red_star k G T M Y"
    from h obtain M where first: "ri_red k G T P M" and tail: "ri_red_star k G T M Y"
      by (elim exE conjE)
    have tail': "ri_red_star k G T M Z" by (rule rtranclp.rtrancl_into_rtrancl[OF tail step.hyps(2)])
    show ?thesis by (rule disjI2, rule exI[where x=M], rule conjI, rule first, rule tail')
  qed
qed

lemma ri_one_shot_success_first:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and z :: "'idx \<Rightarrow> int"
  assumes fresh: "s \<notin> subj ` set os"
    and success: "ri_weak_barb k G T (ri_one_shot subj z os e x c s) s"
  shows "\<exists>M. ri_red k G T (ri_one_shot subj z os e x c s) M \<and> ri_weak_barb k G T M s"
proof -
  let ?P = "ri_one_shot subj z os e x c s :: 'd ri_proc"
  from success obtain Q where path: "ri_red_star k G T ?P Q" and b: "ri_barb G T Q s"
    by (rule ri_weak_barbE)
  have split: "?P = Q \<or> (\<exists>M. ri_red k G T ?P M \<and> ri_red_star k G T M Q)"
    by (rule ri_red_star_first[OF path])
  from split show ?thesis
  proof (rule disjE)
    assume eq: "?P = Q"
    have initial: "ri_barb G T ?P s" by (fact b[unfolded eq[symmetric]])
    have no: "\<not> ri_barb G T ?P s" by (rule ri_one_shot_no_initial_success[OF fresh])
    show ?thesis by (rule FalseE, rule notE[OF no initial])
  next
    assume h: "\<exists>M. ri_red k G T ?P M \<and> ri_red_star k G T M Q"
    from h obtain M where first: "ri_red k G T ?P M" and tail: "ri_red_star k G T M Q"
      by (elim exE conjE)
    have weak: "ri_weak_barb k G T M s" by (rule ri_weak_barbI[OF tail b])
    show ?thesis by (rule exI[where x=M], rule conjI, rule first, rule weak)
  qed
qed

text \<open>Converse of FV157 Operational adequacy. The first original
  reduction is chosen from the given successful trace, not manufactured.
  Its pre-SC, actual receive graph, matching, and successful suffix are
  used together. The receiver-congruence premise is now a theorem.\<close>
lemma ri_one_shot_adequacy_backward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx" and z :: "'idx \<Rightarrow> int"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
    and suc: "G s = Some (RIValueKind E)"
    and fresh: "s \<notin> subj ` set os"
    and dec: "\<forall>j\<in>set os. \<exists>F. G (subj j) = Some (RIValueKind F)"
    and ds: "distinct os"
    and success: "ri_weak_barb k G T (ri_one_shot subj z os e x c s) s"
  shows "ri_input_models k e (set os) subj z c"
proof -
  let ?A = "dom G"
  have sub: "?A \<subseteq> dom G" by (rule subset_refl)
  have ea: "ri_input_names e \<subseteq> ?A" by (rule ri_input_names_typed[OF dim])
  have sm: "s \<in> ?A" using suc unfolding dom_def by simp
  have pub: "\<forall>j\<in>set os. subj j \<in> ?A"
  proof (rule ballI)
    fix j assume j: "j \<in> set os"
    from bspec[OF dec j] obtain F where d: "G (subj j) = Some (RIValueKind F)" by (elim exE)
    show "subj j \<in> ?A" using d unfolding dom_def by simp
  qed
  from ri_one_shot_success_first[OF fresh success] obtain Q where
    first: "ri_red k G T (ri_one_shot subj z os e x c s) Q"
    and tail: "ri_weak_barb k G T Q s" by (elim exE conjE)
  from first sub ea ds pub obtain C H U y P rs u F R i where
    ctx: "ri_act_wf G T C H U"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s)
      (ri_act_plug C (RIPPar (ri_provider_list e u rs) (RIPVIn e y P)))"
    and en: "ri_provider_enum k e rs" and pay: "ri_payload_resources H U k e u"
    and hd: "ri_input_dim H e F" and hy: "y \<notin> dom U"
    and recv: "ri_proc_subst H (U(y := Some F)) H U id (RI_X(y := ri_aggregate k e u)) P R"
    and post: "ri_sc G T (ri_act_plug C R) Q"
    and inj: "inj_on i (ri_resources k e)" and img: "i ` ri_resources k e \<subseteq> set os"
    and inc: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    and val: "\<forall>r\<in>ri_resources k e. ri_closed_eval (u r) = of_int (z (i r))"
    and agg: "ri_closed_eval (ri_aggregate k e u) = of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
    by (rule ri_one_shot_matched_exposure)
  have sc: "ri_sc H (U(y := Some F)) P
       (RIPVGuard (ri_veq_atom (RI_X y) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
    by (rule ri_one_shot_receiver_extract[OF fg ft dim fr suc ctx pre hy hd])
  show ?thesis
    by (rule ri_matched_suffix_reflects_model[where A="?A" and C=C and H=H and U=U
          and y=y and P=P and rs=rs and u=u and D=F and R=R and Q=Q and i=i],
        rule sub, rule sm, rule suc, rule fresh, rule ctx, rule pre, rule hd, rule pay,
        rule hy, rule sc, rule recv, rule post, rule tail, rule inj, rule img, rule inc, rule agg)
qed

text \<open>Full two-way operational adequacy at any finite well-typed
  environment with a fresh success name, including the original FV157
  empty value environment and unit success dimension. The provider list
  enumerates identifiers, not just distinct observable signatures.\<close>
lemma ri_one_shot_adequacy:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx" and z :: "'idx \<Rightarrow> int"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
    and suc: "G s = Some (RIValueKind E)"
    and fresh_input: "s \<notin> ri_input_names e"
    and fresh_providers: "s \<notin> subj ` Os"
    and dec: "\<forall>idx\<in>Os. \<exists>F. G (subj idx) = Some (RIValueKind F)"
    and en: "distinct os" "set os = Os"
  shows "ri_weak_barb k G T (ri_one_shot subj z os e x c s) s \<longleftrightarrow>
    ri_input_models k e Os subj z c"
proof (rule iffI)
  assume success: "ri_weak_barb k G T (ri_one_shot subj z os e x c s) s"
  have fresh: "s \<notin> subj ` set os" by (fact fresh_providers[unfolded en(2)[symmetric]])
  have ds: "\<forall>j\<in>set os. \<exists>F. G (subj j) = Some (RIValueKind F)" by (fact dec[unfolded en(2)[symmetric]])
  have model: "ri_input_models k e (set os) subj z c"
    by (rule ri_one_shot_adequacy_backward[OF fg ft dim fr suc fresh ds en(1) success])
  show "ri_input_models k e Os subj z c" by (fact model[unfolded en(2)])
next
  assume model: "ri_input_models k e Os subj z c"
  show "ri_weak_barb k G T (ri_one_shot subj z os e x c s) s"
    by (rule ri_one_shot_adequacy_forward, rule fg, rule ft, rule dim, rule fr, rule suc,
        rule fresh_input, rule fresh_providers, rule dec, rule en(1), rule en(2), rule model)
qed

end
