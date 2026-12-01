theory RI_Inert_Test_Suffix
  imports RI_Live_Guard
begin

text \<open>Arbitrary suffixes of a failed test. Non-success value outputs
  and active value guards are the only allowed heads. No active guard
  may be true even at the zero valuation. VGFalse may delete such a
  guard, but no rule can reveal its continuation. The property is
  preserved by every actual original reduction, not a selected path.\<close>
definition ri_safe_head where
  "ri_safe_head s h \<longleftrightarrow>
    (\<exists>a v. h = RITHVOut a v \<and> a \<noteq> Some s)"

definition ri_inert_heads where
  "ri_inert_heads s M \<longleftrightarrow>
    (\<forall>h\<in>set_mset M. h = RITHVG \<or> ri_safe_head s h)"

lemma ri_inert_heads_add:
  "ri_inert_heads s (M+N) \<longleftrightarrow>
    ri_inert_heads s M \<and> ri_inert_heads s N"
  unfolding ri_inert_heads_def by auto

lemma ri_inert_heads_zero: "ri_inert_heads s {#}"
  unfolding ri_inert_heads_def by simp

lemma ri_inert_heads_guard: "ri_inert_heads s {#RITHVG#}"
  unfolding ri_inert_heads_def by simp

lemma ri_inert_heads_member:
  assumes h: "ri_inert_heads s M" and m: "a \<in># M"
  shows "a = RITHVG \<or> ri_safe_head s a"
proof -
  have mem: "a \<in> set_mset M" using m by simp
  show ?thesis by (rule bspec[OF h[unfolded ri_inert_heads_def] mem])
qed

lemma ri_inert_heads_rest:
  assumes h: "ri_inert_heads s M" and eq: "M = N+B"
  shows "ri_inert_heads s B"
  by (rule conjunct2, rule ri_inert_heads_add[THEN iffD1], rule h[unfolded eq])

lemma ri_inert_heads_primitive:
  assumes p: "ri_prim k G T L R" and f: "ri_test_surface A L N"
    and safe: "ri_inert_heads s N" and dead: "\<not> ri_live_guard L"
  shows "N = {#RITHVG#} \<and> R = RIPZero"
  using p f safe dead
proof (induction rule: ri_prim.induct)
  case NCom
  show ?case using NCom.prems(1,2)
    by (auto simp: ri_test_surface_par_iff ri_test_surface_nout_iff ri_test_surface_nin_iff ri_inert_heads_def ri_safe_head_def)
next
  case Spawn
  show ?case using Spawn.prems(1,2)
    by (auto simp: ri_test_surface_rep_iff ri_inert_heads_def ri_safe_head_def)
next
  case NGTrue
  show ?case using NGTrue.prems(1,2)
    by (auto simp: ri_test_surface_ng_iff ri_inert_heads_def ri_safe_head_def)
next
  case NGFalse
  show ?case using NGFalse.prems(1,2)
    by (auto simp: ri_test_surface_ng_iff ri_inert_heads_def ri_safe_head_def)
next
  case (VGTrue T c G P)
  have fin: "finite (dom T)" by (rule ri_proc_wf_finite[OF VGTrue.hyps(2), THEN conjunct2])
  have truth: "ri_vtruth (\<lambda>_. 0) c" by (rule ri_guard_true_zero[OF fin VGTrue.hyps(3)])
  have live: "ri_live_guard (RIPVGuard c P)" by (rule ri_live_guard.Here[OF truth])
  show ?case by (rule FalseE, rule notE, rule VGTrue.prems(3), rule live)
next
  case VGFalse
  have eq: "N = {#RITHVG#}" by (rule ri_test_surface_vg_iff[THEN iffD1], rule VGFalse.prems(1))
  show ?case by (rule conjI, rule eq, rule refl)
next
  case (VSync k e rs G T u D x P Q)
  let ?V = "mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho e r)) (ri_closed_eval (u r))) rs)"
  have nn: "N = ?V + {#RITHVIn#}"
    using VSync.prems(1)
    unfolding ri_test_surface_par_iff ri_test_provider_surface ri_test_surface_vin_iff
    by auto
  have mem: "RITHVIn \<in># N" unfolding nn by simp
  have bad: "RITHVIn = RITHVG \<or> ri_safe_head s RITHVIn"
    by (rule ri_inert_heads_member[OF VSync.prems(2) mem])
  show ?case using bad unfolding ri_safe_head_def by simp
qed

lemma ri_inert_surface_no_barb:
  assumes sub: "A \<subseteq> dom G" and s: "s \<in> A"
    and f: "ri_test_surface A P M" and safe: "ri_inert_heads s M"
  shows "\<not> ri_barb G T P s"
proof (rule notI)
  assume barb: "ri_barb G T P s"
  from barb obtain C H U L where pub: "s \<in> dom G" and ctx: "ri_act_wf G T C H U"
    and wf: "ri_proc_wf H U L" and out: "ri_output_on s L"
    and pre: "ri_sc G T P (ri_act_plug C L)"
    and names: "s \<in> ri_proc_names (ri_act_plug C L)" by (rule ri_barbE)
  have whole: "ri_test_surface A (ri_act_plug C L) M"
    by (rule ri_test_surface_sc_iff[OF pre sub, THEN iffD1], rule f)
  from ri_test_surface_plug_split[OF ctx sub whole] obtain N B where
    n: "ri_test_surface A L N" and eq: "M = N+B" by (elim exE conjE)
  have n_safe: "ri_inert_heads s N"
    by (rule conjunct1, rule ri_inert_heads_add[THEN iffD1], rule safe[unfolded eq])
  from out show False unfolding ri_output_on_def
  proof (elim disjE exE)
    fix m assume shape: "L = RIPNOut s m"
    have nn: "N = {#RITHNOut#}" by (rule ri_test_surface_nout_iff[THEN iffD1], rule n[unfolded shape])
    have bad: "ri_inert_heads s {#RITHNOut#}" by (fact n_safe[unfolded nn])
    show False using bad unfolding ri_inert_heads_def ri_safe_head_def by simp
  next
    fix v assume shape: "L = RIPVOut s v"
    have subj: "ri_test_subject A s = Some s" unfolding ri_test_subject_def by (simp only: s if_True)
    have nn0: "N = {#RITHVOut (ri_test_subject A s) (ri_closed_eval v)#}"
      using n unfolding shape ri_test_surface_vout_iff by assumption
    have nn: "N = {#RITHVOut (Some s) (ri_closed_eval v)#}"
      by (fact nn0[unfolded subj])
    have bad: "ri_inert_heads s {#RITHVOut (Some s) (ri_closed_eval v)#}" by (fact n_safe[unfolded nn])
    show False using bad unfolding ri_inert_heads_def ri_safe_head_def by simp
  qed
qed

definition ri_inert_test where
  "ri_inert_test A s P \<longleftrightarrow>
     (\<exists>M. ri_test_surface A P M \<and> ri_inert_heads s M) \<and> \<not> ri_live_guard P"

lemma ri_inert_test_red:
  assumes r: "ri_red k G T P Q" and sub: "A \<subseteq> dom G"
    and inert: "ri_inert_test A s P"
  shows "ri_inert_test A s Q"
proof -
  note data = inert[unfolded ri_inert_test_def]
  from data[THEN conjunct1] obtain M where f: "ri_test_surface A P M"
    and safe: "ri_inert_heads s M" by (elim exE conjE)
  have dead: "\<not> ri_live_guard P" by (fact data[THEN conjunct2])
  from r sub f obtain C H U L R N B where
    ctx: "ri_act_wf G T C H U" and prim: "ri_prim k H U L R"
    and pre: "ri_sc G T P (ri_act_plug C L)" and post: "ri_sc G T (ri_act_plug C R) Q"
    and n: "ri_test_surface A L N" and eq: "M = N+B" by (rule ri_test_surface_red_exposure)
  have whole: "ri_test_surface A (ri_act_plug C L) M"
    by (rule ri_test_surface_sc_iff[OF pre sub, THEN iffD1], rule f)
  have allowed: "ri_inert_heads s N"
    by (rule conjunct1, rule ri_inert_heads_add[THEN iffD1], rule safe[unfolded eq])
  have dead_pre: "\<not> ri_live_guard (ri_act_plug C L)"
  proof (rule notI)
    assume live: "ri_live_guard (ri_act_plug C L)"
    have orig: "ri_live_guard P" by (rule ri_live_guard_sc_iff[OF pre, THEN iffD2], rule live)
    show False by (rule notE[OF dead orig])
  qed
  have dead_hole: "\<not> ri_live_guard L"
  proof (rule notI)
    assume h: "ri_live_guard L"
    have live: "ri_live_guard (ri_act_plug C L)"
      by (rule ri_live_guard_plug_iff[where C=C and P=L, THEN iffD2], rule disjI2, rule h)
    show False by (rule notE[OF dead_pre live])
  qed
  have dead_ctx: "\<not> ri_live_guard (ri_act_plug C RIPZero)"
  proof (rule notI)
    assume h: "ri_live_guard (ri_act_plug C RIPZero)"
    have live: "ri_live_guard (ri_act_plug C L)"
      by (rule ri_live_guard_plug_iff[where C=C and P=L, THEN iffD2], rule disjI1, rule h)
    show False by (rule notE[OF dead_pre live])
  qed
  have result: "N = {#RITHVG#} \<and> R = RIPZero"
    by (rule ri_inert_heads_primitive[OF prim n allowed dead_hole])
  have zero: "R = RIPZero" by (fact result[THEN conjunct2])
  have rf: "ri_test_surface A R {#}" unfolding zero by (rule ri_test_surface.FZero)
  from ri_test_surface_plug_replace[OF ctx sub whole n rf] obtain B' where
    rest: "M = N+B'" and replaced: "ri_test_surface A (ri_act_plug C R) ({#}+B')" by (elim exE conjE)
  have safe_rest: "ri_inert_heads s B'" by (rule ri_inert_heads_rest[OF safe rest])
  have safe_target: "ri_inert_heads s ({#}+B')"
    by (rule ri_inert_heads_add[THEN iffD2], rule conjI, rule ri_inert_heads_zero, rule safe_rest)
  have f_target: "ri_test_surface A Q ({#}+B')"
    by (rule ri_test_surface_sc_iff[OF post sub, THEN iffD1], rule replaced)
  have dead_target: "\<not> ri_live_guard Q"
  proof (rule notI)
    assume live: "ri_live_guard Q"
    have orig: "ri_live_guard (ri_act_plug C R)"
      by (rule ri_live_guard_sc_iff[OF post, THEN iffD2], rule live)
    show False by (rule notE, rule dead_ctx, rule orig[unfolded zero])
  qed
  show ?thesis unfolding ri_inert_test_def
    by (rule conjI, rule exI[where x="{#}+B'"], rule conjI, rule f_target, rule safe_target, rule dead_target)
qed

lemma ri_inert_test_star:
  assumes path: "ri_red_star k G T P Q" and sub: "A \<subseteq> dom G"
    and inert: "ri_inert_test A s P"
  shows "ri_inert_test A s Q"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (fact inert)
next
  case (step Y Z)
  show ?case by (rule ri_inert_test_red[OF step.hyps(2) sub step.IH])
qed

lemma ri_inert_test_no_success:
  assumes sub: "A \<subseteq> dom G" and s: "s \<in> A" and inert: "ri_inert_test A s P"
  shows "\<not> ri_weak_barb k G T P s"
proof (rule notI)
  assume weak: "ri_weak_barb k G T P s"
  from weak[unfolded ri_weak_barb_def] obtain Q where path: "ri_red_star k G T P Q"
    and barb: "ri_barb G T Q s" by (elim exE conjE)
  have inv: "ri_inert_test A s Q" by (rule ri_inert_test_star[OF path sub inert])
  from inv[unfolded ri_inert_test_def, THEN conjunct1] obtain M where
    f: "ri_test_surface A Q M" and safe: "ri_inert_heads s M" by (elim exE conjE)
  have no: "\<not> ri_barb G T Q s" by (rule ri_inert_surface_no_barb[OF sub s f safe])
  show False by (rule notE[OF no barb])
qed

end
