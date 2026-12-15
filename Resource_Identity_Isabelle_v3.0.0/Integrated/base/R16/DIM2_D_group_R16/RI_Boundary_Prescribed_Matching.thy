theory RI_Boundary_Prescribed_Matching
  imports RI_Demand_Completion
begin

section \<open>Boundary Indexed Matching\<close>

(* Source theory: RI_Boundary_Indexed_Matching (v1.1.0). Original body follows. *)

text \<open>Local coordinates for a fixed V-Sync leaf. A chosen resource
  is matched to a distinct external binder, never to a set of output
  terms. The actual resource payload is retained. This is not yet a
  provenance theorem for arbitrary structural-congruence derivations.\<close>

lemma ri_boundary_payload_lift:
  assumes inj: "inj_on z (ri_resources k e)"
    and pay: "ri_payload_resources G T k e v"
  shows "ri_demand_assignment G T (ri_canonical_demand k e z)
    (v \<circ> inv_into (ri_resources k e) z)"
proof (unfold ri_demand_assignment_def, intro allI impI)
  fix y a assume at: "ri_canonical_demand k e z y = Some a"
  have mem: "y \<in> dom (ri_canonical_demand k e z)" using at by (simp add: dom_def)
  have im: "y \<in> z ` ri_resources k e" by (fact mem[unfolded ri_canonical_demand_dom])
  obtain r where r: "r \<in> ri_resources k e" and y: "y = z r" using im by (elim imageE) auto
  have sel: "ri_canonical_demand k e z (z r) = Some (ri_rho e r)"
    by (rule ri_canonical_demand_at, rule inj, rule r)
  have aa: "a = ri_rho e r" using at[unfolded y] sel by simp
  have inv: "inv_into (ri_resources k e) z (z r) = r"
    by (rule inv_into_f_f, rule inj, rule r)
  obtain D where dec: "G (ri_rho e r) = Some (RIValueKind D)"
    and adm: "ri_value_adm T (v r) D" using pay r unfolding ri_payload_resources_def by blast
  show "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T ((v \<circ> inv_into (ri_resources k e) z) y) D"
    unfolding aa y comp_apply inv by (rule exI[where x=D], rule conjI, rule dec, rule adm)
qed

lemma ri_boundary_payload_at:
  assumes inj: "inj_on z A" and mem: "r \<in> A"
  shows "(v \<circ> inv_into A z) (z r) = v r"
proof -
  have inv: "inv_into A z (z r) = r" by (rule inv_into_f_f, rule inj, rule mem)
  show ?thesis by (simp only: comp_apply inv)
qed

lemma ri_boundary_payload_aggregate:
  assumes inj: "inj_on z (ri_resources k e)"
  shows "ri_aggregate k e ((v \<circ> inv_into (ri_resources k e) z) \<circ> z) = ri_aggregate k e v"
unfolding ri_aggregate_polynomial
proof (rule ri_subst_expr_agree)
  fix r assume mem: "r \<in> ri_expr_vars (ri_res_expr k e)"
  have r: "r \<in> ri_resources k e" by (fact mem[unfolded ri_res_vars])
  show "((v \<circ> inv_into (ri_resources k e) z) \<circ> z) r = v r"
    unfolding comp_apply by (simp only: inv_into_f_f[OF inj r])
qed

lemma ri_boundary_provider_exact:
  assumes inj: "inj_on z (ri_resources k e)" and sub: "set rs \<subseteq> ri_resources k e"
  shows "(ri_demand_providers (ri_canonical_demand k e z)
      (v \<circ> inv_into (ri_resources k e) z) (map z rs) :: 'd::fs ri_proc) = ri_provider_list e v rs"
  using sub
proof (induction rs)
  case Nil show ?case by (simp add: ri_demand_providers_def ri_test_list.simps ri_provider_list.simps)
next
  case (Cons r rs)
  have r: "r \<in> ri_resources k e" using Cons.prems by simp
  have sub: "set rs \<subseteq> ri_resources k e" using Cons.prems by simp
  have at: "ri_canonical_demand k e z (z r) = Some (ri_rho e r)"
    by (rule ri_canonical_demand_at, rule inj, rule r)
  have p: "(v \<circ> inv_into (ri_resources k e) z) (z r) = v r"
    by (rule ri_boundary_payload_at, rule inj, rule r)
  have ml: "map z (r # rs) = z r # map z rs" by simp
  note tail = Cons.IH[OF sub]
  have hd: "(RIPVOut (the (ri_canonical_demand k e z (z r))) ((v \<circ> inv_into (ri_resources k e) z) (z r)) :: 'd ri_proc) = RIPVOut (ri_rho e r) (v r)"
    unfolding p by (simp add: at)
  show ?case unfolding ml ri_demand_providers_def ri_test_list.simps ri_provider_list.simps
    by (simp only: hd tail[unfolded ri_demand_providers_def])
qed

text \<open>Extending an injective assignment on a selected subset to
  the complete resource carrier, without changing the selected binders.\<close>
lemma ri_boundary_extend_indices:
  fixes A E :: "'r set" and b :: "'r \<Rightarrow> ri_vvar"
  assumes fin: "finite A" and ff: "finite F" and sub: "E \<subseteq> A"
    and inj: "inj_on b E" and fr: "b ` E \<inter> F = {}"
  shows "\<exists>z. inj_on z A \<and> z ` A \<inter> F = {} \<and> (\<forall>r\<in>E. z r = b r)"
proof -
  have fe: "finite E" by (rule finite_subset, rule sub, rule fin)
  have fb: "finite (F \<union> b ` E)" using ff fe by simp
  have fc: "finite (A - E)" using fin by simp
  obtain c :: "'r \<Rightarrow> ri_vvar" where ci: "inj_on c (A - E)"
    and cf: "c ` (A - E) \<inter> (F \<union> b ` E) = {}"
    using ri_finite_fresh_binders[OF fc fb] by (elim exE conjE)
  let ?z = "\<lambda>r. if r \<in> E then b r else c r"
  have no_overlap: "b ` E \<inter> c ` (A - E) = {}"
  proof (rule equals0I)
    fix y assume hy: "y \<in> b ` E \<inter> c ` (A - E)"
    have hb: "y \<in> b ` E" by (rule IntD1[OF hy])
    have hc: "y \<in> c ` (A - E)" by (rule IntD2[OF hy])
    have hu: "y \<in> F \<union> b ` E" by (rule UnI2[OF hb])
    have both: "y \<in> c ` (A - E) \<inter> (F \<union> b ` E)"
      by (rule IntI[OF hc hu])
    have impossible: "y \<in> {}" by (fact both[unfolded cf])
    show False by (rule emptyE[OF impossible])
  qed
  have bi: "inj_on ?z A"
  proof (rule inj_onI)
    fix r s assume r: "r \<in> A" and s: "s \<in> A" and eq: "?z r = ?z s"
    show "r = s"
    proof (cases "r \<in> E")
      case True
      note re = True
      show ?thesis
      proof (cases "s \<in> E")
        case True
        have same: "b r = b s" using eq re True by simp
        show ?thesis by (rule inj_onD, rule inj, rule same, rule re, rule True)
      next
        case False
        have same: "b r = c s" using eq re False by simp
        have l: "b r \<in> b ` E" by (rule imageI, rule re)
        have ss: "s \<in> A - E" by (rule DiffI[OF s False])
        have rr: "c s \<in> c ` (A - E)" by (rule imageI, rule ss)
        have rr_at_l: "b r \<in> c ` (A - E)"
          by (subst same, rule rr)
        have both: "b r \<in> b ` E \<inter> c ` (A - E)"
          by (rule IntI[OF l rr_at_l])
        have impossible: "b r \<in> {}" by (fact both[unfolded no_overlap])
        show ?thesis by (rule emptyE[OF impossible])
      qed
    next
      case False
      note re = False
      have rr: "r \<in> A - E" by (rule DiffI[OF r re])
      show ?thesis
      proof (cases "s \<in> E")
        case True
        have same: "c r = b s" using eq re True by simp
        have l: "c r \<in> c ` (A - E)" by (rule imageI, rule rr)
        have r': "b s \<in> b ` E" by (rule imageI, rule True)
        have l_at_r: "b s \<in> c ` (A - E)"
          by (subst same[symmetric], rule l)
        have both: "b s \<in> b ` E \<inter> c ` (A - E)"
          by (rule IntI[OF r' l_at_r])
        have impossible: "b s \<in> {}" by (fact both[unfolded no_overlap])
        show ?thesis by (rule emptyE[OF impossible])
      next
        case False
        have ss: "s \<in> A - E" by (rule DiffI[OF s False])
        have same: "c r = c s" using eq re False by simp
        show ?thesis by (rule inj_onD, rule ci, rule same, rule rr, rule ss)
      qed
    qed
  qed
  have image_sub: "?z ` A \<subseteq> b ` E \<union> c ` (A - E)"
  proof (rule subsetI)
    fix y assume y: "y \<in> ?z ` A"
    obtain r where r: "r \<in> A" and yr: "y = ?z r" using y by (elim imageE) auto
    show "y \<in> b ` E \<union> c ` (A - E)"
    proof (cases "r \<in> E")
      case True
      have b: "y = b r" unfolding yr by (simp only: True if_True)
      show ?thesis unfolding b by (rule UnI1, rule imageI, rule True)
    next
      case False
      have c: "y = c r" unfolding yr by (simp only: False if_False)
      have rr: "r \<in> A - E" by (rule DiffI[OF r False])
      show ?thesis unfolding c by (rule UnI2, rule imageI, rule rr)
    qed
  qed
  have fresh: "?z ` A \<inter> F = {}"
  proof (rule equals0I)
    fix y assume hy: "y \<in> ?z ` A \<inter> F"
    have hA: "y \<in> ?z ` A" by (rule IntD1[OF hy])
    have hF: "y \<in> F" by (rule IntD2[OF hy])
    have hu: "y \<in> b ` E \<union> c ` (A - E)"
      by (rule subsetD[OF image_sub hA])
    from hu show False
    proof (rule UnE)
      assume hb: "y \<in> b ` E"
      have both: "y \<in> b ` E \<inter> F" by (rule IntI[OF hb hF])
      have impossible: "y \<in> {}" by (fact both[unfolded fr])
      show False by (rule emptyE[OF impossible])
    next
      assume hc: "y \<in> c ` (A - E)"
      have hU: "y \<in> F \<union> b ` E" by (rule UnI1[OF hF])
      have both: "y \<in> c ` (A - E) \<inter> (F \<union> b ` E)"
        by (rule IntI[OF hc hU])
      have impossible: "y \<in> {}" by (fact both[unfolded cf])
      show False by (rule emptyE[OF impossible])
    qed
  qed
  have eq: "\<forall>r\<in>E. ?z r = b r" by simp
  show ?thesis by (rule exI[where x="?z"], rule conjI, rule bi, rule conjI, rule fresh, rule eq)
qed


section \<open>Boundary Leaf\<close>

(* Source theory: RI_Boundary_Leaf (v1.1.0). Original body follows. *)

text \<open>Recover the labelled derivative from the very receive graph
  of the fixed V-Sync instance, not an existentially chosen reduction.
  This local result includes both all-external and mixed leaves.\<close>
lemma ri_boundary_vin_exact:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dim: "ri_input_dim G e D" and fresh: "x \<notin> dom T"
    and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and pay: "ri_payload_resources G T k e v"
    and recv: "ri_proc_subst G (T(x := Some D)) G T id
      (RI_X(x := ri_aggregate k e v)) P R"
    and d_def: "d = ri_canonical_demand k e z"
    and u_def: "u = v \<circ> inv_into (ri_resources k e) z"
  shows "\<exists>A. ri_lts k G T (RIPVIn e x P) (RIADemand d) A \<and>
      ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
proof -
  have src: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_proc_subst_source, rule recv)
  have dst: "ri_proc_wf G T R" by (rule ri_proc_subst_target, rule recv)
  note fin = ri_proc_wf_finite[OF dst]
  have fg: "finite (dom G)" by (rule fin[THEN conjunct1])
  have ft: "finite (dom T)" by (rule fin[THEN conjunct2])
  have fr0: "z ` ri_resources k e \<inter> dom T = {}" using fr by blast
  have ok: "ri_demand_ok G T d" unfolding d_def by (rule ri_canonical_demand_ok, rule dim, rule inj, rule fr0)
  have du: "ri_demand_assignment G T d u" unfolding d_def u_def
    by (rule ri_boundary_payload_lift, rule inj, rule pay)
  obtain A where first: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T d) id
    (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P A"
    using ri_canonical_receive_exists[OF dim ft inj fr src] unfolding d_def by (elim exE)
  have w: "ri_proc_wf G (ri_demand_target G T d) A" by (rule ri_proc_subst_target, rule first)
  obtain B where full: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A B"
    using ri_demand_full_total[OF ok du w ft] by (elim exE)
  have graph: "ri_proc_subst G (T(x := Some D)) G T id
      (RI_X(x := ri_aggregate k e (u \<circ> z))) P B"
    by (rule ri_canonical_full_receive, rule ok[unfolded d_def], rule first[unfolded d_def], rule full[unfolded d_def])
  have eqagg: "ri_aggregate k e (u \<circ> z) = ri_aggregate k e v" unfolding u_def
    by (rule ri_boundary_payload_aggregate, rule inj)
  have eq: "B = R" by (rule ri_proc_subst_unique, rule graph[unfolded eqagg], rule recv)
  have wf: "ri_proc_wf G T (RIPVIn e x P)" by (rule ri_proc_wf.WFVIn, rule fg, rule ft, rule dim, rule fresh, rule src)
  have ne: "dom d \<noteq> {}" unfolding d_def by (rule ri_canonical_demand_nonempty)
  have form: "ri_lts_ok G T (RIPVIn e x P) (RIADemand d) A"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, rule wf, rule conjI, rule conjI, rule ok, rule ne, rule w)
  have step: "ri_lts k G T (RIPVIn e x P) (RIADemand d) A"
    unfolding d_def by (rule ri_lts.LVIn, rule dim, rule fresh, rule inj, rule fr,
      rule first[unfolded d_def], rule form[unfolded d_def])
  show ?thesis by (rule exI[where x=A], rule conjI, rule step, rule full[unfolded eq])
qed

lemma ri_boundary_partial_full_graph:
  assumes ok: "ri_demand_ok G T d" and sub: "J \<subseteq> dom d"
    and pay: "ri_demand_assignment G T d u"
    and first: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - J))) id (ri_demand_subst J u) A B"
    and full: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
  shows "ri_proc_subst G (ri_demand_target G T (ri_demand_restrict d (dom d - J))) G T id
    (ri_demand_subst (dom (ri_demand_restrict d (dom d - J))) u) B R"
proof -
  let ?e = "ri_demand_restrict d (dom d - J)"
  have eok: "ri_demand_ok G T ?e" by (rule ri_demand_ok_restrict, rule ok)
  have epay: "ri_demand_assignment G T ?e u" by (rule ri_demand_assignment_restrict, rule pay)
  have w: "ri_proc_wf G (ri_demand_target G T ?e) B" by (rule ri_proc_subst_target, rule first)
  have rw: "ri_proc_wf G T R" by (rule ri_proc_subst_target, rule full)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], rule rw)
  obtain S where g: "ri_proc_subst G (ri_demand_target G T ?e) G T id (ri_demand_subst (dom ?e) u) B S"
    using ri_demand_full_total[OF eok epay w ft] by (elim exE)
  have jp: "ri_demand_assignment G T (ri_demand_restrict d J) u" by (rule ri_demand_assignment_restrict, rule pay)
  have comp: "ri_proc_subst G (ri_demand_target G T d) G T id
    (ri_demand_subst (dom d) (\<lambda>x. if x \<in> J then u x else u x)) A S"
    by (rule ri_demand_full_merge_graph, rule ok, rule sub, rule jp, rule first, rule g)
  have eqmap: "(\<lambda>x. if x \<in> J then u x else u x) = u" by (rule ext, simp)
  have eq: "S = R" by (rule ri_proc_subst_unique, rule comp[unfolded eqmap], rule full)
  show ?thesis by (fact g[unfolded eq])
qed

text \<open>Mixed leaf: the selected internal provider list is concrete,
  and its consumption uses LVFill with the actual partial graph. The
  residual full graph terminates at the original receive result.\<close>
lemma ri_boundary_vfill_exact:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes step: "ri_lts k G T P (RIADemand d) A"
    and pay: "ri_demand_assignment G T d u"
    and full: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and sc: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and b_def: "b = ri_demand_restrict d (dom d - set js)"
  shows "\<exists>B. ri_lts k G T (RIPPar P Q) (RIADemand b) (RIPPar B Q') \<and>
    ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) (RIPPar B Q') (RIPPar R Q')"
proof -
  have jp: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    by (rule ri_demand_assignment_restrict, rule pay)
  obtain B where first: "ri_proc_subst G (ri_demand_target G T d) G (ri_demand_target G T b) id (ri_demand_subst (set js) u) A B"
    and out: "ri_lts k G T (RIPPar P Q) (RIADemand b) (RIPPar B Q')"
    using ri_lts_vfill_exists[OF step dist ne proper jp sc] unfolding b_def by (elim exE conjE)
  have ok: "ri_demand_ok G T d" by (rule ri_lts_demand_ok, rule step)
  have sub: "set js \<subseteq> dom d" by (rule ri_completion_proper_subset, rule proper)
  have rest: "ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) B R"
    unfolding b_def by (rule ri_boundary_partial_full_graph, rule ok, rule sub, rule pay, rule first[unfolded b_def], rule full)
  have q: "ri_proc_wf G T Q'" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, rule sc)
  have bok: "ri_demand_ok G T b" unfolding b_def by (rule ri_demand_ok_restrict, rule ok)
  have bp: "ri_demand_assignment G T b u" unfolding b_def by (rule ri_demand_assignment_restrict, rule pay)
  have g: "ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) (RIPPar B Q') (RIPPar R Q')"
    by (rule ri_demand_full_par, rule rest, rule bok, rule bp, rule q)
  show ?thesis by (rule exI[where x=B], rule conjI, rule out, rule g)
qed


section \<open>Boundary Exposed Partition\<close>

(* Source theory: RI_Boundary_Exposed_Partition (v1.1.0). Original body follows. *)

lemma ri_boundary_lts_cong:
  assumes step: "ri_lts k G T P l A" and pre: "ri_sc G T S P"
    and post: "ri_sc (ri_action_nctx G l) (ri_action_vctx G T l) A B"
  shows "ri_lts k G T S l B"
proof -
  have form: "ri_lts_ok G T S l B" unfolding ri_lts_ok_def
    by (rule conjI, rule ri_sc_source, rule pre, rule conjI, rule ri_lts_label, rule step,
        rule ri_sc_target, rule post)
  show ?thesis by (rule ri_lts.LCong, rule pre, rule step, rule post, rule form)
qed

lemma ri_boundary_vin_passive:
  assumes step: "ri_lts k G T P (RIADemand d) A"
    and pay: "ri_demand_assignment G T d u"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    and sc: "ri_sc G T Q Q'"
  shows "ri_lts k G T (RIPPar P Q) (RIADemand d) (RIPPar A Q')"
    and "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar A Q') (RIPPar R Q')"
proof -
  have p: "ri_proc_wf G T P" by (rule ri_lts_source, rule step)
  have q: "ri_proc_wf G T Q'" by (rule ri_sc_target, rule sc)
  have l: "ri_lts k G T (RIPPar P Q') (RIADemand d) (RIPPar A Q')"
    by (rule ri_lts_par_intro, rule step, rule q)
  have pre: "ri_sc G T (RIPPar P Q) (RIPPar P Q')" by (rule ri_sc_par_right, rule p, rule sc)
  have post: "ri_sc G (ri_demand_target G T d) (RIPPar A Q') (RIPPar A Q')"
    by (rule ri_sc.SCRef, rule ri_lts_subject[OF l, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  show "ri_lts k G T (RIPPar P Q) (RIADemand d) (RIPPar A Q')"
    by (rule ri_boundary_lts_cong, rule l, rule pre, unfold ri_action_nctx.simps ri_action_vctx.simps, rule post)
  show "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar A Q') (RIPPar R Q')"
    by (rule ri_demand_full_par, rule graph, rule ri_lts_demand_ok, rule step, rule pay, rule q)
qed

text \<open>Local decomposition for every nonempty external part of an
  exposed primitive, including an empty internal part. The resource
  enumeration rs and actual receive graph come from the fixed leaf.
  The displayed internal enumeration is a subset of its resources.
  No condition equates provider process terms to identify indices.\<close>
theorem ri_boundary_exposed_vsync:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes en: "ri_provider_enum k e rs"
    and pay: "ri_payload_resources G T k e v"
    and dim: "ri_input_dim G e D" and fresh: "x \<notin> dom T"
    and recv: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e v)) P R"
    and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and di: "distinct is" and proper: "set is \<subset> ri_resources k e"
    and sc: "ri_sc G T Q (RIPPar (ri_provider_list e v is) Q')"
    and d_def: "d = ri_canonical_demand k e z"
    and u_def: "u = v \<circ> inv_into (ri_resources k e) z"
    and b_def: "b = ri_demand_restrict d (dom d - set (map z is))"
    and es_def: "es = filter (\<lambda>r. r \<notin> set is) rs"
  shows "\<exists>B. ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) B \<and>
      ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) B (RIPPar R Q') \<and>
      distinct (map z es) \<and> set (map z es) = dom b \<and>
      ri_demand_providers b u (map z es) = (ri_provider_list e v es :: 'd ri_proc)"
proof -
  let ?A = "ri_resources k e"
  let ?js = "map z is"
  have dr: "distinct rs" and sr: "set rs = ?A" using en unfolding ri_provider_enum_def by auto
  have sub: "set is \<subseteq> ?A" by (rule ri_completion_proper_subset, rule proper)
  have domd: "dom d = z ` ?A" unfolding d_def by (rule ri_canonical_demand_dom)
  have js: "set ?js = z ` set is" by simp
  have jsub: "set ?js \<subseteq> dom d" unfolding js domd using sub by blast
  have ji: "inj_on z (set is)" using inj sub unfolding inj_on_def by blast
  have dj: "distinct ?js" using di ji by (simp add: distinct_map)
  have jproper0: "z ` set is \<subset> z ` ?A"
  proof -
    obtain r where r: "r \<in> ?A" "r \<notin> set is" using proper by blast
    have notin: "z r \<notin> z ` set is" using inj sub r unfolding inj_on_def by blast
    have mem: "z r \<in> z ` ?A" by (rule imageI, rule r(1))
    show ?thesis using jsub[unfolded js domd] notin mem by blast
  qed
  have jproper: "set ?js \<subset> dom d" unfolding js domd by (rule jproper0)
  have se: "set es = ?A - set is" unfolding es_def using sr by auto
  have de: "distinct es" unfolding es_def using dr by simp
  have ei: "inj_on z (set es)" using inj unfolding se inj_on_def by blast
  have dz: "distinct (map z es)" using de ei by (simp add: distinct_map)
  have image_diff: "z ` (?A - set is) = z ` ?A - z ` set is"
    using inj sub unfolding inj_on_def by blast
  have dom_b: "dom b = dom d - set ?js" unfolding b_def by (rule ri_demand_full_remainder)
  have sz: "set (map z es) = dom b" by (simp only: set_map se image_diff dom_b domd js)
  have esub: "set es \<subseteq> ?A" unfolding se by blast
  have ep0: "(ri_demand_providers d u (map z es) :: 'd ri_proc) = ri_provider_list e v es"
    unfolding d_def u_def by (rule ri_boundary_provider_exact, rule inj, rule esub)
  have ep1: "(ri_demand_providers b u (map z es) :: 'd ri_proc) = ri_demand_providers d u (map z es)"
    unfolding b_def by (rule ri_demand_providers_restrict, unfold sz dom_b, rule subset_refl)
  have ep: "(ri_demand_providers b u (map z es) :: 'd ri_proc) = ri_provider_list e v es"
    by (rule trans, rule ep1, rule ep0)
  have jp0: "(ri_demand_providers d u ?js :: 'd ri_proc) = ri_provider_list e v is"
    unfolding d_def u_def by (rule ri_boundary_provider_exact, rule inj, rule sub)
  have jp1: "(ri_demand_providers (ri_demand_restrict d (set ?js)) u ?js :: 'd ri_proc) = ri_demand_providers d u ?js"
    by (rule ri_demand_providers_restrict, rule subset_refl)
  have jp: "(ri_demand_providers (ri_demand_restrict d (set ?js)) u ?js :: 'd ri_proc) = ri_provider_list e v is"
    by (rule trans, rule jp1, rule jp0)
  obtain A where step: "ri_lts k G T (RIPVIn e x P) (RIADemand d) A"
    and full: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    using ri_boundary_vin_exact[OF dim fresh inj fr pay recv d_def u_def] by (elim exE conjE)
  have du: "ri_demand_assignment G T d u" unfolding d_def u_def
    by (rule ri_boundary_payload_lift, rule inj, rule pay)
  have result: "\<exists>B. ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) B \<and>
      ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) B (RIPPar R Q')"
  proof (cases "is = []")
    case True
    have empty: "set ?js = {}" unfolding True by simp
    have rem: "dom d - set ?js = dom d" using empty by simp
    have b: "b = d" unfolding b_def rem by (rule ri_demand_restrict_all)
    have qq: "ri_proc_wf G T Q'" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, rule sc)
    have z: "ri_proc_wf G T RIPZero" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_target, rule sc[unfolded True ri_provider_list.simps])
    have l: "ri_sc G T Q (RIPPar RIPZero Q')" by (fact sc[unfolded True ri_provider_list.simps])
    have m: "ri_sc G T (RIPPar RIPZero Q') (RIPPar Q' RIPZero)" by (rule ri_sc_par_comm_wf, rule z, rule qq)
    have n: "ri_sc G T (RIPPar Q' RIPZero) Q'" by (rule ri_sc_par_unit, rule qq)
    have qq': "ri_sc G T Q Q'" by (rule ri_sc.SCTrans, rule l, rule ri_sc.SCTrans, rule m, rule n)
    note facts = ri_boundary_vin_passive[OF step du full qq']
    show ?thesis unfolding b by (rule exI[where x="RIPPar A Q'"], rule conjI, rule facts(1), rule facts(2))
  next
    case False
    have ne: "set ?js \<noteq> {}" using False by simp
    have sc': "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set ?js)) u ?js) Q')"
      unfolding jp by (rule sc)
    obtain B where out: "ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) (RIPPar B Q')"
      and g: "ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) (RIPPar B Q') (RIPPar R Q')"
      using ri_boundary_vfill_exact[OF step du full dj ne jproper sc' b_def] by (elim exE conjE)
    show ?thesis by (rule exI[where x="RIPPar B Q'"], rule conjI, rule out, rule g)
  qed
  obtain B where out: "ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand b) B"
    and g: "ri_proc_subst G (ri_demand_target G T b) G T id (ri_demand_subst (dom b) u) B (RIPPar R Q')"
    using result by (elim exE conjE)
  show ?thesis by (rule exI[where x=B], rule conjI, rule out, rule conjI, rule g,
    rule conjI, rule dz, rule conjI, rule sz, rule ep)
qed


section \<open>Boundary Active Transport\<close>

(* Source theory: RI_Boundary_Active_Transport (v1.1.0). Original body follows. *)

text \<open>Transport the reconstructed label and its actual full graph
  together through an arbitrary typed active path. The outer assignment
  must be well typed; a local restriction cannot leak a private subject.
  This lemma does not establish that the source SC of an arbitrary
  reduction preserves a selected occurrence matching.\<close>
lemma ri_boundary_subjects_declared:
  assumes ok: "ri_demand_ok G T d"
  shows "ri_demand_subjects d \<subseteq> dom G"
proof (rule subsetI)
  fix a assume a: "a \<in> ri_demand_subjects d"
  obtain z where at: "d z = Some a" using a unfolding ri_demand_subjects_def by blast
  obtain D where dec: "G a = Some (RIValueKind D)" using ok at unfolding ri_demand_ok_def by blast
  show "a \<in> dom G" using dec by (simp add: dom_def)
qed

lemma ri_boundary_ok_extend:
  assumes ok: "ri_demand_ok G T d" and fr: "n \<notin> dom G"
  shows "ri_demand_ok (G(n := Some K)) T d"
proof -
  have fin: "finite (dom d)" by (rule ok[unfolded ri_demand_ok_def, THEN conjunct1])
  have dis: "dom d \<inter> dom T = {}" by (rule ok[unfolded ri_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have dec: "\<forall>z a. d z = Some a \<longrightarrow> (\<exists>D. (G(n := Some K)) a = Some (RIValueKind D))"
  proof (intro allI impI)
    fix z a assume at: "d z = Some a"
    obtain D where a: "G a = Some (RIValueKind D)" using ok at unfolding ri_demand_ok_def by blast
    have b: "(G(n := Some K)) a = Some (RIValueKind D)"
      by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, rule fr, rule a)
    show "\<exists>D. (G(n := Some K)) a = Some (RIValueKind D)" by (rule exI[where x=D], rule b)
  qed
  show ?thesis unfolding ri_demand_ok_def by (rule conjI, rule fin, rule conjI, rule dis, rule dec)
qed

lemma ri_boundary_par_right:
  assumes step: "ri_lts k G T P (RIADemand d) A"
    and pay: "ri_demand_assignment G T d u"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    and q: "ri_proc_wf G T Q"
  shows "ri_lts k G T (RIPPar Q P) (RIADemand d) (RIPPar Q A)"
    and "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar Q A) (RIPPar Q R)"
proof -
  have p: "ri_proc_wf G T P" by (rule ri_lts_source, rule step)
  have s: "ri_lts k G T (RIPPar P Q) (RIADemand d) (RIPPar A Q)"
    by (rule ri_lts_par_intro, rule step, rule q)
  have pre: "ri_sc G T (RIPPar Q P) (RIPPar P Q)" by (rule ri_sc_par_comm_wf, rule q, rule p)
  have w: "ri_proc_wf G (ri_demand_target G T d) (RIPPar A Q)"
    by (rule ri_lts_subject[OF s, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  note parts = ri_completion_wf_par_components[OF w]
  have post: "ri_sc G (ri_demand_target G T d) (RIPPar A Q) (RIPPar Q A)"
    by (rule ri_sc_par_comm_wf, rule parts[THEN conjunct1], rule parts[THEN conjunct2])
  show "ri_lts k G T (RIPPar Q P) (RIADemand d) (RIPPar Q A)"
    by (rule ri_boundary_lts_cong, rule s, rule pre, unfold ri_action_nctx.simps ri_action_vctx.simps, rule post)
  have ok: "ri_demand_ok G T d" by (rule ri_lts_demand_ok, rule step)
  have passive_graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) Q Q"
    by (rule ri_demand_full_passive, rule ok, rule pay, rule q)
  show "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPPar Q A) (RIPPar Q R)"
    by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, rule graph, rule passive_graph, rule graph)
qed

lemma ri_boundary_res_lift:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and ok: "ri_demand_ok G T d" and pay: "ri_demand_assignment G T d u"
    and step: "ri_lts k (G(n := Some K)) T P (RIADemand d) A"
    and graph: "ri_proc_subst (G(n := Some K)) (ri_demand_target (G(n := Some K)) T d)
      (G(n := Some K)) T id (ri_demand_subst (dom d) u) A R"
  shows "ri_lts k G T (RIPNew n K P) (RIADemand d) (RIPNew n K A)"
    and "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (RIPNew n K A) (RIPNew n K R)"
proof -
  let ?H = "G(n := Some K)"
  let ?U = "ri_demand_target G T d"
  have sub: "ri_demand_subjects d \<subseteq> dom G" by (rule ri_boundary_subjects_declared, rule ok)
  have no: "n \<notin> ri_demand_subjects d" using sub fr by blast
  have names: "n \<notin> ri_action_names (RIADemand d :: 'd ri_action)" unfolding ri_action_names.simps by (rule no)
  have teq: "ri_demand_target ?H T d = ?U" by (rule ri_demand_target_fresh_name, rule no)
  have p: "ri_proc_wf ?H T P" by (rule ri_lts_source, rule step)
  have a: "ri_proc_wf ?H ?U A"
    by (rule ri_lts_subject[OF step, unfolded ri_action_nctx.simps ri_action_vctx.simps teq])
  have fu: "finite (dom ?U)" by (rule ri_demand_target_finite, rule ok, rule ft)
  have src: "ri_proc_wf G T (RIPNew n K P)" by (rule ri_proc_wf.WFNew, rule fg, rule ft, rule fr, rule p)
  have dst: "ri_proc_wf G ?U (RIPNew n K A)" by (rule ri_proc_wf.WFNew, rule fg, rule fu, rule fr, rule a)
  have label: "ri_action_wf ?H T (RIADemand d :: 'd ri_action)" by (rule ri_lts_label, rule step)
  have ne: "dom d \<noteq> {}" by (rule label[unfolded ri_action_wf.simps, THEN conjunct2])
  have form: "ri_lts_ok G T (RIPNew n K P) (RIADemand d) (RIPNew n K A)"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, rule src, rule conjI, rule conjI, rule ok, rule ne, rule dst)
  show "ri_lts k G T (RIPNew n K P) (RIADemand d) (RIPNew n K A)"
    by (rule ri_lts.LRes, rule fg, rule ft, rule fr, rule step, rule names, rule form)
  have pair: "ri_subst_pair G ?U G T id (ri_demand_subst (dom d) u)"
    by (rule ri_demand_full_pair, rule ok, rule fg, rule ft, rule pay)
  have ideq: "(id(n := n) :: ri_name \<Rightarrow> ri_name) = id" by (rule ext, simp add: fun_upd_apply)
  show "ri_proc_subst G ?U G T id (ri_demand_subst (dom d) u) (RIPNew n K A) (RIPNew n K R)"
    by (rule ri_proc_subst.PSNew, rule pair, rule fr, rule fr, unfold ideq, rule graph[unfolded teq])
qed

lemma ri_boundary_active_lift:
  assumes c: "ri_act_wf G T C H U"
    and ok: "ri_demand_ok G T d" and pay: "ri_demand_assignment G T d u"
    and step: "ri_lts k H U P (RIADemand d) A"
    and graph: "ri_proc_subst H (ri_demand_target H U d) H U id (ri_demand_subst (dom d) u) A R"
  shows "ri_lts k G T (ri_act_plug C P) (RIADemand d) (ri_act_plug C A) \<and>
    ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) (ri_act_plug C A) (ri_act_plug C R)"
  using c ok pay step graph
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule conjI, rule AHole.prems(3), rule AHole.prems(4))
next
  case ALeft
  note ih = ALeft.IH[OF ALeft.prems]
  note step = ih[THEN conjunct1]
  note graph = ih[THEN conjunct2]
  show ?case unfolding ri_act_plug.simps
    by (rule conjI, rule ri_lts_par_intro, rule step, rule ALeft.hyps(2),
      rule ri_demand_full_par, rule graph, rule ALeft.prems(1), rule ALeft.prems(2), rule ALeft.hyps(2))
next
  case ARight
  note ih = ARight.IH[OF ARight.prems]
  note facts = ri_boundary_par_right[OF ih[THEN conjunct1] ARight.prems(2) ih[THEN conjunct2] ARight.hyps(1)]
  show ?case unfolding ri_act_plug.simps by (rule conjI, rule facts(1), rule facts(2))
next
  case (ANew G0 T0 n K C0 H0 U0)
  have ok': "ri_demand_ok (G0(n := Some K)) T0 d" by (rule ri_boundary_ok_extend, rule ANew.prems(1), rule ANew.hyps(3))
  have pay': "ri_demand_assignment (G0(n := Some K)) T0 d u" by (rule ri_demand_assignment_name_extend, rule ANew.prems(2), rule ANew.hyps(3))
  note ih = ANew.IH[OF ok' pay' ANew.prems(3,4)]
  note facts = ri_boundary_res_lift[OF ANew.hyps(1,2,3) ANew.prems(1,2) ih[THEN conjunct1] ih[THEN conjunct2]]
  show ?case unfolding ri_act_plug.simps by (rule conjI, rule facts(1), rule facts(2))
qed

text \<open>Endpoint closure uses the actual target-side graph; no
  arbitrary change to the receive result is permitted.\<close>
lemma ri_boundary_endpoint_cong:
  assumes step: "ri_lts k G T P (RIADemand d) A"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R"
    and pre: "ri_sc G T S P" and post: "ri_sc G T R Q"
  shows "ri_lts k G T S (RIADemand d) A \<and>
    ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A R \<and> ri_sc G T R Q"
proof -
  have a: "ri_proc_wf G (ri_demand_target G T d) A" by (rule ri_proc_subst_source, rule graph)
  have ref: "ri_sc G (ri_demand_target G T d) A A" by (rule ri_sc.SCRef, rule a)
  have s: "ri_lts k G T S (RIADemand d) A"
    by (rule ri_boundary_lts_cong, rule step, rule pre, unfold ri_action_nctx.simps ri_action_vctx.simps, rule ref)
  show ?thesis by (rule conjI, rule s, rule conjI, rule graph, rule post)
qed


section \<open>Boundary Prescribed Matching\<close>

(* Source theory: RI_Boundary_Prescribed_Matching (v1.1.0). Original body follows. *)

text \<open>A selected external coordinate is a resource index together
  with its original displayed binder, subject and payload. These
  hypotheses describe a supplied occurrence matching, not a theorem
  that such a matching exists after arbitrary source SC.\<close>
lemma ri_boundary_prescribed_indices:
  assumes sub: "E \<subseteq> ri_resources k e"
    and bi: "inj_on b E" and im: "b ` E = dom delta"
    and sel: "\<And>r. r \<in> E \<Longrightarrow> delta (b r) = Some (ri_rho e r)"
    and vp: "\<And>r. r \<in> E \<Longrightarrow> nu (b r) = v r"
    and ft: "finite (dom T)" and fresh: "dom delta \<inter> insert x (dom T) = {}"
  shows "\<exists>z. inj_on z (ri_resources k e) \<and>
    z ` ri_resources k e \<inter> insert x (dom T) = {} \<and>
    (\<forall>r\<in>E. z r = b r) \<and>
    ri_demand_restrict (ri_canonical_demand k e z) (z ` E) = delta \<and>
    (\<forall>y\<in>dom delta. (v \<circ> inv_into (ri_resources k e) z) y = nu y)"
proof -
  have fin: "finite (insert x (dom T))" using ft by simp
  have fr: "b ` E \<inter> insert x (dom T) = {}" unfolding im by (rule fresh)
  obtain z where zi: "inj_on z (ri_resources k e)"
    and zf: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and ze: "\<forall>r\<in>E. z r = b r"
    using ri_boundary_extend_indices[OF ri_resources_finite fin sub bi fr] by (elim exE conjE)
  have ziE: "z ` E = b ` E" by (rule image_cong, rule refl, rule bspec, rule ze, assumption)
  have zd: "z ` E = dom delta" by (rule trans, rule ziE, rule im)
  have eq: "ri_demand_restrict (ri_canonical_demand k e z) (z ` E) = delta"
  proof (rule ext)
    fix y
    show "ri_demand_restrict (ri_canonical_demand k e z) (z ` E) y = delta y"
    proof (cases "y \<in> z ` E")
      case True
      obtain r where r: "r \<in> E" and y: "y = z r" using True by (elim imageE) auto
      have z: "z r = b r" by (rule bspec, rule ze, rule r)
      have rr: "r \<in> ri_resources k e" using r sub by blast
      have lhs: "ri_demand_restrict (ri_canonical_demand k e z) (z ` E) y = Some (ri_rho e r)"
      proof -
        have at: "ri_demand_restrict (ri_canonical_demand k e z) (z ` E) y = ri_canonical_demand k e z y"
          by (rule ri_demand_restrict_at, rule True)
        show ?thesis by (rule trans, rule at, unfold y, rule ri_canonical_demand_at, rule zi, rule rr)
      qed
      have rhs: "delta y = Some (ri_rho e r)" unfolding y z by (rule sel, rule r)
      show ?thesis by (rule trans, rule lhs, rule sym, rule rhs)
    next
      case False
      have notin: "y \<notin> dom delta" by (fact False[unfolded zd])
      have none: "delta y = None" using notin by (cases "delta y") (simp_all add: dom_def)
      show ?thesis by (simp only: ri_demand_restrict_def False if_False none)
    qed
  qed
  have vals: "\<forall>y\<in>dom delta. (v \<circ> inv_into (ri_resources k e) z) y = nu y"
  proof (rule ballI)
    fix y assume y: "y \<in> dom delta"
    obtain r where r: "r \<in> E" and yr: "y = z r" using y[unfolded zd[symmetric]] by (elim imageE) auto
    have rr: "r \<in> ri_resources k e" using r sub by blast
    have zz: "z r = b r" by (rule bspec, rule ze, rule r)
    have lhs: "(v \<circ> inv_into (ri_resources k e) z) y = v r"
      unfolding yr by (rule ri_boundary_payload_at, rule zi, rule rr)
    have rhs: "nu y = v r" unfolding yr zz by (rule vp, rule r)
    show "(v \<circ> inv_into (ri_resources k e) z) y = nu y" by (rule trans, rule lhs, rule sym, rule rhs)
  qed
  show ?thesis by (rule exI[where x=z], rule conjI, rule zi, rule conjI, rule zf,
    rule conjI, rule ze, rule conjI, rule eq, rule vals)
qed

lemma ri_boundary_partition_coordinate:
  assumes inj: "inj_on z A" and sub: "J \<subseteq> A"
  shows "z ` A - z ` J = z ` (A - J)"
  using inj sub unfolding inj_on_def by blast

text \<open>Reconstruct the prescribed external label (not merely a
  canonical alpha-equivalent label) and instantiate it using the
  prescribed external assignment. The selected internal resource list
  is the complement of the supplied external occurrence matching.
  The freshness condition includes the local input binder; elimination
  of that extra presentation condition by alpha refresh is a later step.\<close>
theorem ri_boundary_exposed_prescribed:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes en: "ri_provider_enum k e rs"
    and pay: "ri_payload_resources G T k e v"
    and dim: "ri_input_dim G e D" and x: "x \<notin> dom T"
    and recv: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e v)) P R"
    and di: "distinct is" and proper: "set is \<subset> ri_resources k e"
    and sc: "ri_sc G T Q (RIPPar (ri_provider_list e v is) Q')"
    and bi: "inj_on b (ri_resources k e - set is)"
    and im: "b ` (ri_resources k e - set is) = dom delta"
    and sel: "\<And>r. r \<in> ri_resources k e - set is \<Longrightarrow> delta (b r) = Some (ri_rho e r)"
    and vp: "\<And>r. r \<in> ri_resources k e - set is \<Longrightarrow> nu (b r) = v r"
    and fresh: "dom delta \<inter> insert x (dom T) = {}"
  shows "\<exists>A. ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand delta) A \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A (RIPPar R Q')"
proof -
  let ?E = "ri_resources k e - set is"
  have sub: "?E \<subseteq> ri_resources k e" by blast
  have dst: "ri_proc_wf G T R" by (rule ri_proc_subst_target, rule recv)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], rule dst)
  have indices: "\<exists>z. inj_on z (ri_resources k e) \<and>
    z ` ri_resources k e \<inter> insert x (dom T) = {} \<and>
    (\<forall>r\<in>?E. z r = b r) \<and>
    ri_demand_restrict (ri_canonical_demand k e z) (z ` ?E) = delta \<and>
    (\<forall>y\<in>dom delta. (v \<circ> inv_into (ri_resources k e) z) y = nu y)"
  proof (rule ri_boundary_prescribed_indices[where b=b])
    show "?E \<subseteq> ri_resources k e" by (rule sub)
    show "inj_on b ?E" by (rule bi)
    show "b ` ?E = dom delta" by (rule im)
    fix r assume r: "r \<in> ?E"
    show "delta (b r) = Some (ri_rho e r)" by (rule sel[OF r])
  next
    fix r assume r: "r \<in> ?E"
    show "nu (b r) = v r" by (rule vp[OF r])
  next
    show "finite (dom T)" by (rule ft)
    show "dom delta \<inter> insert x (dom T) = {}" by (rule fresh)
  qed
  from indices obtain z where zi: "inj_on z (ri_resources k e)"
    and zf: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and ze: "\<forall>r\<in>?E. z r = b r"
    and eq: "ri_demand_restrict (ri_canonical_demand k e z) (z ` ?E) = delta"
    and vals: "\<forall>y\<in>dom delta. (v \<circ> inv_into (ri_resources k e) z) y = nu y"
    by (elim exE conjE)
  let ?d = "ri_canonical_demand k e z"
  let ?u = "v \<circ> inv_into (ri_resources k e) z"
  let ?b = "ri_demand_restrict ?d (dom ?d - set (map z is))"
  let ?es = "filter (\<lambda>r. r \<notin> set is) rs"
  have isub: "set is \<subseteq> ri_resources k e" by (rule ri_completion_proper_subset, rule proper)
  have idx: "dom ?d - set (map z is) = z ` ?E"
    by (simp only: ri_canonical_demand_dom set_map ri_boundary_partition_coordinate[OF zi isub])
  have label: "?b = delta" by (fact eq[folded idx])
  obtain A where step: "ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand ?b) A"
    and g: "ri_proc_subst G (ri_demand_target G T ?b) G T id (ri_demand_subst (dom ?b) ?u) A (RIPPar R Q')"
    using ri_boundary_exposed_vsync[OF en pay dim x recv zi zf di proper sc refl refl refl refl]
    by (elim exE conjE)
  have map: "ri_demand_subst (dom delta) ?u = ri_demand_subst (dom delta) nu"
    by (rule ri_demand_subst_on_agree, rule bspec, rule vals, assumption)
  have step': "ri_lts k G T (RIPPar (RIPVIn e x P) Q) (RIADemand delta) A" by (fact step[unfolded label])
  have g': "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?u) A (RIPPar R Q')"
    by (fact g[unfolded label])
  show ?thesis by (rule exI[where x=A], rule conjI, rule step', rule g'[unfolded map])
qed


text \<open>Consumer of an exposure in which the external providers have
  already been removed from the process presentation. The source and
  target SC witnesses must be supplied for that very presentation.
  This statement intentionally does not derive the source witness from
  an unmarked reduction or equate arbitrary occurrences by their terms.\<close>
theorem ri_boundary_exposed_path:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes path: "ri_act_wf G T C H U"
    and ok: "ri_demand_ok G T delta" and assignment: "ri_demand_assignment G T delta nu"
    and en: "ri_provider_enum k e rs"
    and pay: "ri_payload_resources H U k e v"
    and dim: "ri_input_dim H e D" and x: "x \<notin> dom U"
    and recv: "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P R"
    and di: "distinct is" and proper: "set is \<subset> ri_resources k e"
    and sc: "ri_sc H U Q (RIPPar (ri_provider_list e v is) Q')"
    and bi: "inj_on b (ri_resources k e - set is)"
    and im: "b ` (ri_resources k e - set is) = dom delta"
    and sel: "\<And>r. r \<in> ri_resources k e - set is \<Longrightarrow> delta (b r) = Some (ri_rho e r)"
    and vp: "\<And>r. r \<in> ri_resources k e - set is \<Longrightarrow> nu (b r) = v r"
    and fresh: "dom delta \<inter> insert x (dom U) = {}"
    and pre: "ri_sc G T S (ri_act_plug C (RIPPar (RIPVIn e x P) Q))"
    and post: "ri_sc G T (ri_act_plug C (RIPPar R Q')) V"
  shows "\<exists>B W. ri_lts k G T S (RIADemand delta) B \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) B W \<and>
    ri_sc G T W V"
proof -
  have exposed: "\<exists>A. ri_lts k H U (RIPPar (RIPVIn e x P) Q) (RIADemand delta) A \<and>
    ri_proc_subst H (ri_demand_target H U delta) H U id (ri_demand_subst (dom delta) nu) A (RIPPar R Q')"
  proof (rule ri_boundary_exposed_prescribed[where b=b])
    show "ri_provider_enum k e rs" by (rule en)
    show "ri_payload_resources H U k e v" by (rule pay)
    show "ri_input_dim H e D" by (rule dim)
    show "x \<notin> dom U" by (rule x)
    show "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P R" by (rule recv)
    show "distinct is" by (rule di)
    show "set is \<subset> ri_resources k e" by (rule proper)
    show "ri_sc H U Q (RIPPar (ri_provider_list e v is) Q')" by (rule sc)
    show "inj_on b (ri_resources k e - set is)" by (rule bi)
    show "b ` (ri_resources k e - set is) = dom delta" by (rule im)
    fix r assume r: "r \<in> ri_resources k e - set is"
    show "delta (b r) = Some (ri_rho e r)" by (rule sel[OF r])
  next
    fix r assume r: "r \<in> ri_resources k e - set is"
    show "nu (b r) = v r" by (rule vp[OF r])
  next
    show "dom delta \<inter> insert x (dom U) = {}" by (rule fresh)
  qed
  from exposed obtain A where st: "ri_lts k H U (RIPPar (RIPVIn e x P) Q) (RIADemand delta) A"
    and graph: "ri_proc_subst H (ri_demand_target H U delta) H U id (ri_demand_subst (dom delta) nu) A (RIPPar R Q')"
    by (elim exE conjE)
  note lift = ri_boundary_active_lift[OF path ok assignment st graph]
  note facts = ri_boundary_endpoint_cong[OF lift[THEN conjunct1] lift[THEN conjunct2] pre post]
  show ?thesis by (rule exI[where x="ri_act_plug C A"], rule exI[where x="ri_act_plug C (RIPPar R Q')"], rule facts)
qed

end
