theory RI_One_Shot_Exposure
  imports RI_Test_Surface_SC
begin

text \<open>Concrete multiset equations for both provider presentations.
  The head abstraction retains each parallel occurrence even when its
  subject and evaluated payload coincide with another occurrence.\<close>
lemma ri_test_provider_surface:
  "ri_test_surface A (ri_provider_list e u rs :: 'd::fs ri_proc) M \<longleftrightarrow>
    M = mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho e r)) (ri_closed_eval (u r))) rs)"
  by (induction rs arbitrary: M) (auto simp: ri_test_surface_zero_iff ri_test_surface_par_iff ri_test_surface_vout_iff)

lemma ri_test_integer_surface:
  fixes z :: "'idx \<Rightarrow> int"
  shows "ri_test_surface A (ri_test_list (\<lambda>j. RIPVOut (subj j) (RI_C (of_int (z j)))) os :: 'd::fs ri_proc) M
    \<longleftrightarrow> M = mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os)"
  by (induction os arbitrary: M) (auto simp: ri_test_surface_zero_iff ri_test_surface_par_iff ri_test_surface_vout_iff ri_closed_eval_def)

lemma ri_one_shot_surface:
  fixes z :: "'idx \<Rightarrow> int"
  shows "ri_test_surface A (ri_one_shot subj z os e x c s :: 'd::fs ri_proc) M
    \<longleftrightarrow> M = mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os) + {#RITHVIn#}"
  unfolding ri_one_shot_def
  by (auto simp: ri_test_surface_par_iff ri_test_integer_surface ri_test_surface_vin_iff)

lemma ri_test_primitive_requires_vsync:
  assumes p: "ri_prim k G T L R" and f: "ri_test_surface A L N"
    and allowed: "\<forall>h\<in>set_mset N. h = RITHVIn \<or> (\<exists>a v. h = RITHVOut a v)"
  shows "\<exists>e x P rs u D. L = RIPPar (ri_provider_list e u rs) (RIPVIn e x P) \<and>
    ri_provider_enum k e rs \<and> ri_payload_resources G T k e u \<and> ri_input_dim G e D \<and>
    x \<notin> dom T \<and> ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P R"
  using p f allowed
proof (induction rule: ri_prim.induct)
  case NCom
  show ?case using NCom.prems by (auto simp: ri_test_surface_par_iff ri_test_surface_nout_iff ri_test_surface_nin_iff)
next
  case Spawn
  show ?case using Spawn.prems by (auto simp: ri_test_surface_rep_iff)
next
  case NGTrue
  show ?case using NGTrue.prems by (auto simp: ri_test_surface_ng_iff)
next
  case NGFalse
  show ?case using NGFalse.prems by (auto simp: ri_test_surface_ng_iff)
next
  case VGTrue
  show ?case using VGTrue.prems by (auto simp: ri_test_surface_vg_iff)
next
  case VGFalse
  show ?case using VGFalse.prems by (auto simp: ri_test_surface_vg_iff)
next
  case (VSync k e rs G T u D x P Q)
  show ?case by (rule exI[where x=e], rule exI[where x=x], rule exI[where x=P],
      rule exI[where x=rs], rule exI[where x=u], rule exI[where x=D],
      rule conjI, rule refl, rule conjI, rule VSync.hyps(1), rule conjI, rule VSync.hyps(2),
      rule conjI, rule VSync.hyps(3), rule conjI, rule VSync.hyps(4), rule VSync.hyps(5))
qed

lemma ri_test_provider_head_member:
  assumes h: "h \<in># mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os)"
  shows "\<exists>a v. h = RITHVOut a v"
  using h by auto

text \<open>Every actual first reduction of a canonical test exposes a
  V-Sync, with its actual substitution and a multiset decomposition.
  This is a necessary condition, not yet the full success reflection:
  the identity of the exposed input expression and its continuation
  are not encoded in the surface head tag.\<close>
lemma ri_one_shot_first_exposure:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::fs ri_nctx"
  assumes r: "ri_red k G T (ri_one_shot subj z os e x c s) Q"
    and sub: "A \<subseteq> dom G"
  obtains C H U f y P rs u D R B where
    "ri_act_wf G T C H U"
    "ri_sc G T (ri_one_shot subj z os e x c s)
       (ri_act_plug C (RIPPar (ri_provider_list f u rs) (RIPVIn f y P)))"
    "ri_provider_enum k f rs" "ri_payload_resources H U k f u"
    "ri_input_dim H f D" "y \<notin> dom U"
    "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k f u)) P R"
    "ri_sc G T (ri_act_plug C R) Q"
    "mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os) =
     mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho f r)) (ri_closed_eval (u r))) rs) + B"
proof -
  let ?M = "mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os)"
  have front: "ri_test_surface A (ri_one_shot subj z os e x c s :: 'd ri_proc) (?M + {#RITHVIn#})"
    by (rule ri_one_shot_surface[THEN iffD2], rule refl)
  from r sub front obtain C H U L R N B where ctx: "ri_act_wf G T C H U" and prim: "ri_prim k H U L R"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s) (ri_act_plug C L)"
    and post: "ri_sc G T (ri_act_plug C R) Q"
    and n: "ri_test_surface A L N" and eq: "?M + {#RITHVIn#} = N+B"
    by (rule ri_test_surface_red_exposure)
  have allowed: "\<forall>h\<in>set_mset N. h = RITHVIn \<or> (\<exists>a v. h = RITHVOut a v)"
  proof (rule ballI)
    fix h assume h: "h \<in> set_mset N"
    have mem: "h \<in># N+B" using h by simp
    have mem': "h \<in># ?M + {#RITHVIn#}" by (fact mem[unfolded eq[symmetric]])
    show "h = RITHVIn \<or> (\<exists>a v. h = RITHVOut a v)" using mem' by auto
  qed
  from ri_test_primitive_requires_vsync[OF prim n allowed] obtain f y P rs u D where
    shape: "L = RIPPar (ri_provider_list f u rs) (RIPVIn f y P)"
    and en: "ri_provider_enum k f rs" and pay: "ri_payload_resources H U k f u"
    and dim: "ri_input_dim H f D" and fresh: "y \<notin> dom U"
    and step: "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k f u)) P R"
    by (elim exE conjE)
  let ?V = "mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho f r)) (ri_closed_eval (u r))) rs)"
  have nn: "N = ?V + {#RITHVIn#}"
    using n unfolding shape ri_test_surface_par_iff ri_test_provider_surface ri_test_surface_vin_iff by auto
  have eq': "?M + {#RITHVIn#} = (?V+B) + {#RITHVIn#}"
    using eq unfolding nn by (simp add: ac_simps)
  have cancel: "?M = ?V+B" using eq' by simp
  show thesis by (rule that, rule ctx, rule pre[unfolded shape], rule en, rule pay, rule dim, rule fresh, rule step, rule post, rule cancel)
qed


lemma ri_one_shot_no_initial_success:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::fs ri_nctx"
  assumes fresh: "s \<notin> subj ` set os"
  shows "\<not> ri_barb G T (ri_one_shot subj z os e x c s) s"
proof
  assume barb: "ri_barb G T (ri_one_shot subj z os e x c s) s"
  from barb obtain C H U L where pub: "s \<in> dom G" and c: "ri_act_wf G T C H U"
    and w: "ri_proc_wf H U L" and out: "ri_output_on s L"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s) (ri_act_plug C L)"
    and fn: "s \<in> ri_proc_names (ri_act_plug C L)" by (rule ri_barbE)
  let ?A = "dom G"
  let ?M = "mset (map (\<lambda>j. RITHVOut (ri_test_subject ?A (subj j)) (of_int (z j))) os) + {#RITHVIn#}"
  have f: "ri_test_surface ?A (ri_one_shot subj z os e x c s :: 'd ri_proc) ?M"
    by (rule ri_one_shot_surface[THEN iffD2], rule refl)
  have sub: "?A \<subseteq> dom G" by (rule subset_refl)
  have v: "ri_test_surface ?A (ri_act_plug C L) ?M"
    by (rule ri_test_surface_sc_iff[OF pre sub, THEN iffD1], rule f)
  from ri_test_surface_plug_split[OF c sub v] obtain N B where n: "ri_test_surface ?A L N" and eq: "?M = N+B" by (elim exE conjE)
  from out show False unfolding ri_output_on_def
  proof (elim disjE exE)
    fix m assume shape: "L = RIPNOut s m"
    have nn: "N = {#RITHNOut#}" using n unfolding shape ri_test_surface_nout_iff by assumption
    have mem: "RITHNOut \<in># N+B" unfolding nn by simp
    have mem': "RITHNOut \<in># ?M" by (fact mem[unfolded eq[symmetric]])
    have in_prov: "RITHNOut \<in>#
        mset (map (\<lambda>j. RITHVOut (ri_test_subject ?A (subj j)) (of_int (z j))) os)"
      using mem' by simp
    have impossible: "\<exists>a v. RITHNOut = RITHVOut a v"
      by (rule ri_test_provider_head_member[where A="?A" and subj=subj and z=z and os=os],
          rule in_prov)
    from impossible show False by simp
  next
    fix w assume shape: "L = RIPVOut s w"
    have sub_s: "ri_test_subject ?A s = Some s" using pub unfolding ri_test_subject_def by simp
    have nn: "N = {#RITHVOut (Some s) (ri_closed_eval w)#}" using n unfolding shape ri_test_surface_vout_iff sub_s by assumption
    have mem: "RITHVOut (Some s) (ri_closed_eval w) \<in># N+B" unfolding nn by simp
    have mem': "RITHVOut (Some s) (ri_closed_eval w) \<in># ?M" by (fact mem[unfolded eq[symmetric]])
    have ex: "\<exists>j\<in>set os. ri_test_subject ?A (subj j) = Some s" using mem' by auto
    from ex obtain j where j: "j \<in> set os" and e: "ri_test_subject ?A (subj j) = Some s" by (elim bexE)
    have name: "subj j = s" using e unfolding ri_test_subject_def by (auto split: if_splits)
    show False using fresh j name by auto
  qed
qed

end
