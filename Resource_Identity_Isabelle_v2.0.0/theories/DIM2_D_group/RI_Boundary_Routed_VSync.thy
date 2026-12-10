theory RI_Boundary_Routed_VSync
  imports RI_Boundary_Demand_Semantics
begin

section \<open>Boundary List Cuts\<close>

(* Source theory: RI_Boundary_List_Cuts (v1.1.0). Original body follows. *)

text \<open>Mask by resource identity, not by equality of the output terms.
The list skeleton is retained until the residual SC has been obtained.\<close>
definition ri_boundary_mask :: "('i \<Rightarrow> 'd::fs ri_proc) \<Rightarrow> 'i set \<Rightarrow> 'i \<Rightarrow> 'd ri_proc" where
  "ri_boundary_mask F J r = (if r \<in> J then RIPZero else F r)"

lemma ri_boundary_list_agree:
  fixes F B :: "'i \<Rightarrow> 'd::fs ri_proc"
  assumes eq: "\<forall>r\<in>set rs. F r = B r"
  shows "ri_test_list F rs = ri_test_list B rs"
  using eq by (induction rs) auto

lemma ri_boundary_mask_empty:
  "ri_boundary_mask F {} = F"
  unfolding ri_boundary_mask_def by (rule ext) simp

lemma ri_boundary_mask_list_wf:
  fixes F :: "'i \<Rightarrow> 'd::{fs,ab_group_add} ri_proc"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf: "\<forall>r\<in>set rs. ri_proc_wf G T (F r)"
  shows "ri_proc_wf G T (ri_test_list (ri_boundary_mask F J) rs)"
proof (rule ri_test_list_wf[where B="set rs", OF fg ft])
  show "\<forall>r\<in>set rs. ri_proc_wf G T (ri_boundary_mask F J r)"
  proof (rule ballI)
    fix r assume r: "r \<in> set rs"
    show "ri_proc_wf G T (ri_boundary_mask F J r)"
    proof (cases "r \<in> J")
      case True
      show ?thesis unfolding ri_boundary_mask_def by (simp only: True if_True, rule ri_proc_wf.WFZero[OF fg ft])
    next
      case False
      show ?thesis unfolding ri_boundary_mask_def by (simp only: False if_False, rule bspec[OF wf r])
    qed
  qed
  show "set rs \<subseteq> set rs" by (rule subset_refl)
qed

lemma ri_boundary_mask_cut:
  fixes subj :: "'i \<Rightarrow> ri_name" and val :: "'i \<Rightarrow> ri_value_expression"
    and G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf: "\<forall>r\<in>set rs. ri_proc_wf G T (RIPVOut (subj r) (val r))"
    and di: "distinct rs" and i: "i < length rs" and no: "rs ! i \<notin> J"
  shows "ri_boundary_cut G T
    (ri_test_list (ri_boundary_mask (\<lambda>r. RIPVOut (subj r) (val r)) J) rs)
    (ri_provider_address i)
    (ri_test_list (ri_boundary_mask (\<lambda>r. RIPVOut (subj r) (val r)) (insert (rs ! i) J)) rs)"
  using wf di i no
proof (induction rs arbitrary: i)
  case Nil
  show ?case using Nil.prems(3) by simp
next
  case (Cons r rs)
  let ?F = "(\<lambda>r. RIPVOut (subj r) (val r)) :: 'i \<Rightarrow> 'd ri_proc"
  have w: "ri_proc_wf G T (?F r)" using Cons.prems(1) by simp
  have wt: "\<forall>s\<in>set rs. ri_proc_wf G T (?F s)" using Cons.prems(1) by simp
  have dt: "distinct rs" and nr: "r \<notin> set rs" using Cons.prems(2) by simp_all
  show ?case
  proof (cases i)
    case 0
    have nj: "r \<notin> J" using Cons.prems(4) by (simp add: 0)
    have tail: "ri_proc_wf G T (ri_test_list (ri_boundary_mask ?F J) rs)" by (rule ri_boundary_mask_list_wf[OF fg ft wt])
    have cut: "ri_boundary_cut G T (RIPPar (?F r) (ri_test_list (ri_boundary_mask ?F J) rs)) [RIBLeft]
      (RIPPar RIPZero (ri_test_list (ri_boundary_mask ?F J) rs))"
      by (rule ri_boundary_cut_left[OF ri_boundary_cut_root[OF w] tail])
    have agree: "\<forall>s\<in>set rs. ri_boundary_mask ?F (insert r J) s = ri_boundary_mask ?F J s"
      using nr unfolding ri_boundary_mask_def by auto
    have tl: "ri_test_list (ri_boundary_mask ?F (insert r J)) rs = ri_test_list (ri_boundary_mask ?F J) rs"
      by (rule ri_boundary_list_agree[OF agree])
    have hd: "ri_boundary_mask ?F J r = ?F r" unfolding ri_boundary_mask_def using nj by simp
    have zero: "ri_boundary_mask ?F (insert r J) r = RIPZero" unfolding ri_boundary_mask_def by simp
    show ?thesis unfolding 0 by (simp only: nth_Cons_0 ri_test_list.simps ri_provider_address.simps hd zero tl, rule cut)
  next
    case (Suc k)
    have k: "k < length rs" using Cons.prems(3) by (simp add: Suc)
    have nk: "rs ! k \<notin> J" using Cons.prems(4) by (simp add: Suc)
    have neq: "rs ! k \<noteq> r" using nth_mem[OF k] nr by auto
    have head: "ri_proc_wf G T (ri_boundary_mask ?F J r)"
      unfolding ri_boundary_mask_def by (cases "r \<in> J") (simp_all add: w ri_proc_wf.WFZero[OF fg ft])
    have sub: "ri_boundary_cut G T (ri_test_list (ri_boundary_mask ?F J) rs) (ri_provider_address k)
      (ri_test_list (ri_boundary_mask ?F (insert (rs ! k) J)) rs)"
      by (rule Cons.IH[OF wt dt k nk])
    have hd: "ri_boundary_mask ?F (insert (rs ! k) J) r = ri_boundary_mask ?F J r"
      unfolding ri_boundary_mask_def using neq by auto
    show ?thesis unfolding Suc
      by (simp only: nth_Cons_Suc ri_test_list.simps ri_provider_address.simps hd, rule ri_boundary_cut_right[OF sub head])
  qed
qed

lemma ri_boundary_mask_cuts:
  fixes subj :: "'i \<Rightarrow> ri_name" and val :: "'i \<Rightarrow> ri_value_expression"
    and G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf: "\<forall>r\<in>set rs. ri_proc_wf G T (RIPVOut (subj r) (val r))"
    and di: "distinct rs" and bound: "\<forall>i\<in>set js. i < length rs"
    and dis: "distinct (map ((!) rs) js)" and no: "set (map ((!) rs) js) \<inter> J = {}"
  shows "ri_boundary_cuts G T
    (ri_test_list (ri_boundary_mask (\<lambda>r. RIPVOut (subj r) (val r)) J) rs)
    (map ri_provider_address js)
    (ri_test_list (ri_boundary_mask (\<lambda>r. RIPVOut (subj r) (val r)) (J \<union> set (map ((!) rs) js))) rs)"
  using bound dis no
proof (induction js arbitrary: J)
  case Nil
  show ?case by (simp only: list.map list.set Un_empty_right, rule ri_boundary_cuts.BCNil, rule ri_boundary_mask_list_wf[OF fg ft wf])
next
  case (Cons i js)
  let ?F = "(\<lambda>r. RIPVOut (subj r) (val r)) :: 'i \<Rightarrow> 'd ri_proc"
  have i: "i < length rs" using Cons.prems(1) by simp
  have no: "rs ! i \<notin> J" using Cons.prems(3) by simp
  have b: "\<forall>j\<in>set js. j < length rs" using Cons.prems(1) by simp
  have d: "distinct (map ((!) rs) js)" using Cons.prems(2) by simp
  have n: "set (map ((!) rs) js) \<inter> insert (rs ! i) J = {}" using Cons.prems(2,3) by auto
  have cut: "ri_boundary_cut G T (ri_test_list (ri_boundary_mask ?F J) rs) (ri_provider_address i)
    (ri_test_list (ri_boundary_mask ?F (insert (rs ! i) J)) rs)" by (rule ri_boundary_mask_cut[OF fg ft wf di i no])
  have tail: "ri_boundary_cuts G T (ri_test_list (ri_boundary_mask ?F (insert (rs ! i) J)) rs)
    (map ri_provider_address js) (ri_test_list (ri_boundary_mask ?F (insert (rs ! i) J \<union> set (map ((!) rs) js))) rs)"
    by (rule Cons.IH[OF b d n])
  have eq: "insert (rs ! i) J \<union> set (map ((!) rs) js) = J \<union> set (map ((!) rs) (i # js))" by auto
  have all_cuts: "ri_boundary_cuts G T (ri_test_list (ri_boundary_mask ?F J) rs)
    (ri_provider_address i # map ri_provider_address js)
    (ri_test_list (ri_boundary_mask ?F (J \<union> set (map ((!) rs) (i # js)))) rs)"
    by (rule ri_boundary_cuts.BCCons[OF cut tail[unfolded eq]])
  show ?case using all_cuts by (simp only: list.map)
qed

lemma ri_boundary_mask_filter:
  fixes F :: "'i \<Rightarrow> 'd::{fs,ab_group_add} ri_proc"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf: "\<forall>r\<in>set rs. ri_proc_wf G T (F r)"
  shows "ri_sc G T (ri_test_list (ri_boundary_mask F J) rs) (ri_test_list F (filter (\<lambda>r. r \<notin> J) rs))"
  using wf
proof (induction rs)
  case Nil
  show ?case by (simp only: ri_test_list.simps filter.simps, rule ri_sc.SCRef, rule ri_proc_wf.WFZero[OF fg ft])
next
  case (Cons r rs)
  have w: "ri_proc_wf G T (F r)" using Cons.prems by simp
  have wt: "\<forall>s\<in>set rs. ri_proc_wf G T (F s)" using Cons.prems by simp
  note tail = Cons.IH[OF wt]
  show ?case
  proof (cases "r \<in> J")
    case True
    have z: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero[OF fg ft])
    have v: "ri_proc_wf G T (ri_test_list F (filter (\<lambda>r. r \<notin> J) rs))" by (rule ri_sc_target[OF tail])
    have a: "ri_sc G T (RIPPar RIPZero (ri_test_list (ri_boundary_mask F J) rs)) (RIPPar RIPZero (ri_test_list F (filter (\<lambda>r. r \<notin> J) rs)))"
      by (rule ri_sc_par_right[OF z tail])
    have b: "ri_sc G T (RIPPar RIPZero (ri_test_list F (filter (\<lambda>r. r \<notin> J) rs))) (ri_test_list F (filter (\<lambda>r. r \<notin> J) rs))"
      by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf[OF z v], rule ri_sc_par_unit[OF v])
    have hd: "ri_boundary_mask F J r = RIPZero" unfolding ri_boundary_mask_def using True by simp
    have f: "filter (\<lambda>r. r \<notin> J) (r # rs) = filter (\<lambda>r. r \<notin> J) rs" using True by simp
    show ?thesis by (simp only: ri_test_list.simps f hd, rule ri_sc.SCTrans[OF a b])
  next
    case False
    have hd: "ri_boundary_mask F J r = F r" unfolding ri_boundary_mask_def using False by simp
    have f: "filter (\<lambda>r. r \<notin> J) (r # rs) = r # filter (\<lambda>r. r \<notin> J) rs" using False by simp
    show ?thesis by (simp only: ri_test_list.simps f hd, rule ri_sc_par_right[OF w tail])
  qed
qed


section \<open>Boundary Exposure Cuts\<close>

(* Source theory: RI_Boundary_Exposure_Cuts (v1.1.0). Original body follows. *)

lemma ri_boundary_address_append:
  "ri_active_address (C @ E) = ri_active_address C @ ri_active_address E"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH)
qed

lemma ri_boundary_cut_plug:
  assumes ctx: "ri_act_wf G T C H U" and cut: "ri_boundary_cut H U P i A"
  shows "ri_boundary_cut G T (ri_act_plug C P) (ri_active_address C @ i) (ri_act_plug C A)"
proof -
  obtain E I V a v where e: "ri_act_wf H U E I V" and out: "ri_proc_wf I V (RIPVOut a v)"
    and p: "P = ri_act_plug E (RIPVOut a v)" and i: "i = ri_active_address E"
    and q: "A = ri_act_plug E RIPZero" using cut unfolding ri_boundary_cut_def by (elim exE conjE)
  have c: "ri_act_wf G T (C @ E) I V" by (rule ri_act_append[OF ctx e])
  have pp: "ri_act_plug C P = ri_act_plug (C @ E) (RIPVOut a v)" unfolding p ri_act_plug_append by (rule refl)
  have qq: "ri_act_plug C A = ri_act_plug (C @ E) RIPZero" unfolding q ri_act_plug_append by (rule refl)
  have addr: "ri_active_address C @ i = ri_active_address (C @ E)" unfolding i ri_boundary_address_append by (rule refl)
  show ?thesis unfolding ri_boundary_cut_def
    by (rule exI[where x="C @ E"], rule exI[where x=I], rule exI[where x=V], rule exI[where x=a], rule exI[where x=v],
        rule conjI, rule c, rule conjI, rule out, rule conjI, rule pp, rule conjI, rule addr, rule qq)
qed

lemma ri_boundary_cuts_plug:
  assumes ctx: "ri_act_wf G T C H U" and cut: "ri_boundary_cuts H U P ps A"
  shows "ri_boundary_cuts G T (ri_act_plug C P) (map (\<lambda>i. ri_active_address C @ i) ps) (ri_act_plug C A)"
  using cut
proof (induction ps arbitrary: P A)
  case Nil
  have eq: "P = A" by (rule ri_boundary_cuts_nil_inv[OF Nil.prems])
  have wf: "ri_proc_wf H U A" by (rule ri_boundary_cuts_typed[OF Nil.prems])
  show ?case unfolding eq list.map by (rule ri_boundary_cuts.BCNil, rule ri_act_plug_wf[OF ctx wf])
next
  case (Cons i ps)
  obtain B where l: "ri_boundary_cut H U P i B" and r: "ri_boundary_cuts H U B ps A"
    using ri_boundary_cuts_cons_inv[OF Cons.prems] by (elim exE conjE)
  have lift: "ri_boundary_cut G T (ri_act_plug C P) (ri_active_address C @ i) (ri_act_plug C B)"
    by (rule ri_boundary_cut_plug[OF ctx l])
  have tail: "ri_boundary_cuts G T (ri_act_plug C B) (map (\<lambda>i. ri_active_address C @ i) ps) (ri_act_plug C A)"
    by (rule Cons.IH[OF r])
  show ?case by (simp only: list.map, rule ri_boundary_cuts.BCCons[OF lift tail])
qed

lemma ri_boundary_cuts_left:
  assumes h: "ri_boundary_cuts G T P ps A" and w: "ri_proc_wf G T Q"
  shows "ri_boundary_cuts G T (RIPPar P Q) (map ((#) RIBLeft) ps) (RIPPar A Q)"
  using h
proof (induction ps arbitrary: P A)
  case Nil
  have eq: "P = A" by (rule ri_boundary_cuts_nil_inv[OF Nil.prems])
  have wf: "ri_proc_wf G T A" by (rule ri_boundary_cuts_typed[OF Nil.prems])
  note fin = ri_proc_wf_finite[OF w]
  show ?case unfolding eq list.map by (rule ri_boundary_cuts.BCNil, rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] wf w])
next
  case (Cons i ps)
  obtain B where l: "ri_boundary_cut G T P i B" and r: "ri_boundary_cuts G T B ps A"
    using ri_boundary_cuts_cons_inv[OF Cons.prems] by (elim exE conjE)
  have lift: "ri_boundary_cut G T (RIPPar P Q) (RIBLeft # i) (RIPPar B Q)"
    by (rule ri_boundary_cut_left[OF l w])
  have tail: "ri_boundary_cuts G T (RIPPar B Q) (map ((#) RIBLeft) ps) (RIPPar A Q)"
    by (rule Cons.IH[OF r])
  show ?case by (simp only: list.map, rule ri_boundary_cuts.BCCons[OF lift tail])
qed

text \<open>Lift the pointwise slot equations to whole lists explicitly.
The slot constants can occur unapplied as arguments of map, so their
pointwise definitions alone need not rewrite that occurrence.\<close>
lemma ri_boundary_slot_map:
  "map ri_boundary_slot js = map ((#) RIBLeft) (map ri_provider_address js)"
proof -
  have fun_eq: "ri_boundary_slot = ((#) RIBLeft) \<circ> ri_provider_address"
    by (rule ext, simp only: comp_apply ri_boundary_slot_def)
  show ?thesis unfolding fun_eq map_map by (rule refl)
qed

lemma ri_boundary_vsync_slot_map:
  "map (ri_vsync_slot C) js = map (\<lambda>i. ri_active_address C @ i) (map ri_boundary_slot js)"
proof -
  have fun_eq: "ri_vsync_slot C = ((@) (ri_active_address C)) \<circ> ri_boundary_slot"
    by (rule ext, simp only: comp_apply ri_vsync_slot_def)
  show ?thesis unfolding fun_eq map_map by (rule refl)
qed

lemma ri_boundary_nth_enum:
  "map ((!) xs) [0..<length xs] = xs"
proof (rule nth_equalityI)
  show "length (map ((!) xs) [0..<length xs]) = length xs" by simp
  fix i assume i: "i < length (map ((!) xs) [0..<length xs])"
  have b: "i < length xs" using i by simp
  show "map ((!) xs) [0..<length xs] ! i = xs ! i" using b by simp
qed

lemma ri_boundary_filter_none:
  assumes sub: "set rs \<subseteq> J"
  shows "filter (\<lambda>r. r \<notin> J) rs = []"
  using sub by (induction rs) auto

lemma ri_boundary_all_mask_zero:
  fixes F :: "'i \<Rightarrow> 'd::{fs,ab_group_add} ri_proc"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and wf: "\<forall>r\<in>set rs. ri_proc_wf G T (F r)"
  shows "ri_sc G T (ri_test_list (ri_boundary_mask F (set rs)) rs) RIPZero"
proof -
  have f: "filter (\<lambda>r. r \<notin> set rs) rs = []" by (rule ri_boundary_filter_none, rule subset_refl)
  note sc = ri_boundary_mask_filter[OF fg ft wf, where J="set rs"]
  show ?thesis by (fact sc[unfolded f ri_test_list.simps])
qed

text \<open>The external providers are cut at their displayed addresses,
not by searching the source for matching output terms.\<close>
lemma ri_boundary_external_cuts:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and pay: "ri_demand_assignment G T d nu"
    and dz: "distinct zs" and sz: "set zs = dom d" and w: "ri_proc_wf G T S"
  shows "\<exists>A. ri_boundary_cuts G T (RIPPar (ri_demand_providers d nu zs) S)
      (map ri_boundary_slot [0..<length zs]) A \<and> ri_sc G T A S"
proof -
  let ?F = "(\<lambda>z. RIPVOut (the (d z)) (nu z)) :: ri_vvar \<Rightarrow> 'd ri_proc"
  let ?Z = "ri_test_list (ri_boundary_mask ?F (set zs)) zs"
  have wf: "\<forall>z\<in>set zs. ri_proc_wf G T (?F z)"
    by (rule ballI, rule ri_demand_provider_wf[OF fg ft pay], unfold sz, assumption)
  have idx: "\<forall>i\<in>set [0..<length zs]. i < length zs" by simp
  have di: "distinct (map ((!) zs) [0..<length zs])" unfolding ri_boundary_nth_enum by (rule dz)
  have no: "set (map ((!) zs) [0..<length zs]) \<inter> {} = {}" by simp
  have raw: "ri_boundary_cuts G T (ri_test_list (ri_boundary_mask ?F {}) zs) (map ri_provider_address [0..<length zs])
    (ri_test_list (ri_boundary_mask ?F ({} \<union> set (map ((!) zs) [0..<length zs]))) zs)"
    by (rule ri_boundary_mask_cuts[OF fg ft wf dz idx di no])
  have inner: "ri_boundary_cuts G T (ri_demand_providers d nu zs) (map ri_provider_address [0..<length zs]) ?Z"
    using raw by (simp only: ri_boundary_mask_empty ri_boundary_nth_enum Un_empty_left ri_demand_providers_def)
  have whole: "ri_boundary_cuts G T (RIPPar (ri_demand_providers d nu zs) S) (map ri_boundary_slot [0..<length zs]) (RIPPar ?Z S)"
    unfolding ri_boundary_slot_map by (rule ri_boundary_cuts_left, rule inner, rule w)
  have zero: "ri_sc G T ?Z RIPZero" by (rule ri_boundary_all_mask_zero[OF fg ft wf])
  have mid: "ri_sc G T (RIPPar ?Z S) (RIPPar RIPZero S)" by (rule ri_sc_par_left[OF zero w])
  have z: "ri_proc_wf G T RIPZero" by (rule ri_sc_target[OF zero])
  have sc: "ri_sc G T (RIPPar ?Z S) S"
    by (rule ri_sc.SCTrans, rule mid, rule ri_sc.SCTrans, rule ri_sc_par_comm_wf[OF z w], rule ri_sc_par_unit[OF w])
  show ?thesis by (rule exI[where x="RIPPar ?Z S"], rule conjI, rule whole, rule sc)
qed

text \<open>Remove exactly the chosen slots of a fixed primitive.  The
remaining provider list is the filter of the original resource enumeration.\<close>
lemma ri_boundary_leaf_cuts:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and en: "ri_provider_enum k e rs"
    and pay: "ri_payload_resources H U k e v"
    and w: "ri_proc_wf H U (RIPVIn e x P)"
    and idx: "\<forall>i\<in>set js. i < length rs" and dis: "distinct (map ((!) rs) js)"
  shows "\<exists>B. ri_boundary_cuts G T (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)))
      (map (ri_vsync_slot C) js) B \<and>
    ri_sc G T B (ri_act_plug C (RIPPar (RIPVIn e x P) (ri_provider_list e v (filter (\<lambda>r. r \<notin> set (map ((!) rs) js)) rs))))"
proof -
  let ?F = "(\<lambda>r. RIPVOut (ri_rho e r) (v r)) :: ri_role set \<Rightarrow> 'd ri_proc"
  let ?J = "set (map ((!) rs) js)"
  let ?Z = "ri_test_list (ri_boundary_mask ?F ?J) rs"
  let ?I = "filter (\<lambda>r. r \<notin> ?J) rs"
  have dr: "distinct rs" and sr: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by auto
  note fin = ri_act_hole_finite[OF ctx]
  have fg: "finite (dom H)" by (rule fin[THEN conjunct1])
  have ft: "finite (dom U)" by (rule fin[THEN conjunct2])
  have wf: "\<forall>r\<in>set rs. ri_proc_wf H U (?F r)"
    by (rule ballI, rule ri_provider_output_wf[OF fg ft pay], unfold sr, assumption)
  have no: "?J \<inter> {} = {}" by simp
  have raw: "ri_boundary_cuts H U (ri_test_list (ri_boundary_mask ?F {}) rs) (map ri_provider_address js)
      (ri_test_list (ri_boundary_mask ?F ({} \<union> ?J)) rs)"
    by (rule ri_boundary_mask_cuts[OF fg ft wf dr idx dis no])
  have inner: "ri_boundary_cuts H U (ri_provider_list e v rs) (map ri_provider_address js) ?Z"
    using raw by (simp only: ri_boundary_mask_empty Un_empty_left ri_provider_list_as_test)
  have leaf: "ri_boundary_cuts H U (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)) (map ri_boundary_slot js) (RIPPar ?Z (RIPVIn e x P))"
    unfolding ri_boundary_slot_map by (rule ri_boundary_cuts_left, rule inner, rule w)
  have whole: "ri_boundary_cuts G T (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)))
      (map (ri_vsync_slot C) js) (ri_act_plug C (RIPPar ?Z (RIPVIn e x P)))"
    unfolding ri_boundary_vsync_slot_map by (rule ri_boundary_cuts_plug, rule ctx, rule leaf)
  have filtered: "ri_sc H U ?Z (ri_provider_list e v ?I)"
    unfolding ri_provider_list_as_test by (rule ri_boundary_mask_filter[OF fg ft wf])
  have wfI: "ri_proc_wf H U (ri_provider_list e v ?I)" by (rule ri_sc_target[OF filtered])
  have a: "ri_sc H U (RIPPar ?Z (RIPVIn e x P)) (RIPPar (ri_provider_list e v ?I) (RIPVIn e x P))"
    by (rule ri_sc_par_left[OF filtered w])
  have b: "ri_sc H U (RIPPar (ri_provider_list e v ?I) (RIPVIn e x P)) (RIPPar (RIPVIn e x P) (ri_provider_list e v ?I))"
    by (rule ri_sc_par_comm_wf[OF wfI w])
  have sc: "ri_sc G T (ri_act_plug C (RIPPar ?Z (RIPVIn e x P)))
      (ri_act_plug C (RIPPar (RIPVIn e x P) (ri_provider_list e v ?I)))"
    by (rule ri_act_plug_sc[OF ctx ri_sc.SCTrans[OF a b]])
  show ?thesis by (rule exI[where x="ri_act_plug C (RIPPar ?Z (RIPVIn e x P))"], rule conjI, rule whole, rule sc)
qed


section \<open>Boundary Slot Matching\<close>

(* Source theory: RI_Boundary_Slot_Matching (v1.1.0). Original body follows. *)

text \<open>Normalize the numeric enumeration once, without relying on
simp to identify an interval with a bounded comprehension.\<close>
lemma ri_boundary_nat_interval:
  "{0..<n} = {i. i < n}" for n :: nat
  by (rule set_eqI) (simp add: atLeastLessThan_iff)

lemma ri_boundary_enum_set:
  "set [0..<n] = {i. i < n}" for n :: nat
  by (simp only: set_upt ri_boundary_nat_interval)

lemma ri_boundary_nth_inj:
  assumes d: "distinct xs"
  shows "inj_on ((!) xs) {i. i < length xs}"
  using d unfolding inj_on_def distinct_conv_nth by auto

lemma ri_boundary_slot_pairs:
  assumes at: "\<forall>i<length zs. (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M"
  shows "distinct (map (\<lambda>i. (ri_boundary_slot i, ri_vsync_slot C (f i))) [0..<length zs])"
    and "set (map (\<lambda>i. (ri_boundary_slot i, ri_vsync_slot C (f i))) [0..<length zs]) \<subseteq> M"
proof -
  have inj: "inj_on (\<lambda>i. (ri_boundary_slot i, ri_vsync_slot C (f i))) (set [0..<length zs])"
  proof (rule inj_onI)
    fix i j assume i: "i \<in> set [0..<length zs]" and j: "j \<in> set [0..<length zs]"
      and eq: "(ri_boundary_slot i, ri_vsync_slot C (f i)) = (ri_boundary_slot j, ri_vsync_slot C (f j))"
    have e: "ri_boundary_slot i = ri_boundary_slot j" using eq by simp
    show "i = j" by (rule inj_onD[OF ri_boundary_slot_inj e i j])
  qed
  show "distinct (map (\<lambda>i. (ri_boundary_slot i, ri_vsync_slot C (f i))) [0..<length zs])"
    using inj by (simp add: distinct_map)
  show "set (map (\<lambda>i. (ri_boundary_slot i, ri_vsync_slot C (f i))) [0..<length zs]) \<subseteq> M" using at by auto
qed

text \<open>Decode a selected slot injection to a prescribed binder on
exactly the selected resource set.  Inverse maps are only used on images
where they have a proved inverse law.  No choice by payload equality.\<close>
lemma ri_boundary_decode_matching:
  assumes dz: "distinct zs" and sz: "set zs = dom delta" and dr: "distinct rs"
    and fi: "inj_on f {i. i < length zs}"
    and bound: "\<forall>i<length zs. f i < length rs"
    and subjects: "\<forall>i<length zs. the (delta (zs ! i)) = ri_rho e (rs ! f i)"
    and sem: "\<forall>i<length zs. \<exists>D. G (the (delta (zs ! i))) = Some (RIValueKind D) \<and> ri_value_eq T D (nu (zs ! i)) (v (rs ! f i))"
    and js_def: "js = map f [0..<length zs]"
    and E_def: "E = set (map ((!) rs) js)"
  shows "\<exists>b u. inj_on b E \<and> b ` E = dom delta \<and>
    (\<forall>r\<in>E. delta (b r) = Some (ri_rho e r) \<and> u (b r) = v r) \<and>
    (\<forall>z a D. delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)) \<and>
    ri_demand_assignment G T delta u \<and> distinct (map ((!) rs) js) \<and> (\<forall>j\<in>set js. j < length rs)"
proof -
  let ?I = "{i. i < length zs}"
  let ?g = "\<lambda>i. rs ! f i"
  let ?h = "((!) zs)"
  let ?b = "\<lambda>r. ?h (inv_into ?I ?g r)"
  let ?u = "\<lambda>z. v (?g (inv_into ?I ?h z))"
  have gi: "inj_on ?g ?I"
  proof (rule inj_onI)
    fix i j assume i: "i \<in> ?I" and j: "j \<in> ?I" and eq: "?g i = ?g j"
    have bi: "f i \<in> {i. i < length rs}" using bound i by simp
    have bj: "f j \<in> {i. i < length rs}" using bound j by simp
    have fij: "f i = f j" by (rule inj_onD[OF ri_boundary_nth_inj[OF dr] eq bi bj])
    show "i = j" by (rule inj_onD[OF fi fij i j])
  qed
  have hi: "inj_on ?h ?I" by (rule ri_boundary_nth_inj[OF dz])
  have image_g: "E = ?g ` ?I"
    unfolding E_def js_def by (simp only: set_map ri_boundary_enum_set image_image)
  have image_h: "?h ` ?I = dom delta"
  proof -
    have eq: "set (map ?h [0..<length zs]) = set zs" unfolding ri_boundary_nth_enum by (rule refl)
    have image_h0: "?h ` ?I = set zs"
      by (fact eq[unfolded set_map ri_boundary_enum_set])
    show ?thesis by (rule trans[OF image_h0 sz])
  qed
  have b_at: "\<And>i. i \<in> ?I \<Longrightarrow> ?b (?g i) = ?h i"
    by (simp only: inv_into_f_f[OF gi])
  have u_at: "\<And>i. i \<in> ?I \<Longrightarrow> ?u (?h i) = v (?g i)"
    by (simp only: inv_into_f_f[OF hi])
  have bi: "inj_on ?b E"
  proof (rule inj_onI)
    fix r s assume r: "r \<in> E" and s: "s \<in> E" and eq: "?b r = ?b s"
    obtain i where i: "i \<in> ?I" and ri: "r = ?g i" using r unfolding image_g by (elim imageE) auto
    obtain j where j: "j \<in> ?I" and sj: "s = ?g j" using s unfolding image_g by (elim imageE) auto
    have e: "?h i = ?h j" by (fact eq[unfolded ri sj b_at[OF i] b_at[OF j]])
    have ij: "i = j" by (rule inj_onD[OF hi e i j])
    show "r = s" unfolding ri sj ij by (rule refl)
  qed
  have im: "?b ` E = dom delta"
  proof -
    have eq: "(\<lambda>i. ?b (?g i)) ` ?I = ?h ` ?I" by (rule image_cong, rule refl, rule b_at, assumption)
    show ?thesis unfolding image_g image_image by (rule trans[OF eq image_h])
  qed
  have match: "\<forall>r\<in>E. delta (?b r) = Some (ri_rho e r) \<and> ?u (?b r) = v r"
  proof (rule ballI)
    fix r assume r: "r \<in> E"
    obtain i where i: "i \<in> ?I" and ri: "r = ?g i" using r unfolding image_g by (elim imageE) auto
    have mem0: "?h i \<in> ?h ` ?I" by (rule imageI[OF i])
    have mem: "?h i \<in> dom delta" by (fact mem0[unfolded image_h])
    obtain a where a: "delta (?h i) = Some a" using mem by (cases "delta (?h i)") (auto simp: dom_def)
    have s: "the (delta (?h i)) = ri_rho e (?g i)" using subjects i by simp
    have at: "delta (?h i) = Some (ri_rho e (?g i))" using a s by simp
    show "delta (?b r) = Some (ri_rho e r) \<and> ?u (?b r) = v r"
      unfolding ri b_at[OF i] u_at[OF i] by (rule conjI, rule at, rule refl)
  qed
  have semantic: "\<forall>z a D. delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (?u z)"
  proof (intro allI impI)
    fix z a D assume at: "delta z = Some a" and dec: "G a = Some (RIValueKind D)"
    have mem: "z \<in> dom delta" using at by (simp add: dom_def)
    obtain i where i: "i \<in> ?I" and z: "z = ?h i" using mem unfolding image_h[symmetric] by (elim imageE) auto
    obtain F where d: "G (the (delta (?h i))) = Some (RIValueKind F)" and ev: "ri_value_eq T F (nu (?h i)) (v (?g i))"
      using sem i by auto
    have eq: "F = D" using d dec at unfolding z by simp
    show "ri_value_eq T D (nu z) (?u z)" unfolding z u_at[OF i] by (fact ev[unfolded eq])
  qed
  have assignment: "ri_demand_assignment G T delta ?u"
  proof (unfold ri_demand_assignment_def, intro allI impI)
    fix z a assume at: "delta z = Some a"
    have mem: "z \<in> dom delta" using at by (simp add: dom_def)
    obtain i where i: "i \<in> ?I" and z: "z = ?h i" using mem unfolding image_h[symmetric] by (elim imageE) auto
    obtain D where d: "G (the (delta (?h i))) = Some (RIValueKind D)" and ev: "ri_value_eq T D (nu (?h i)) (v (?g i))" using sem i by auto
    have dec: "G a = Some (RIValueKind D)" using d at unfolding z by simp
    have adm: "ri_value_adm T (?u z) D" unfolding z u_at[OF i] by (rule ev[unfolded ri_value_eq_def, THEN conjunct2, THEN conjunct1])
    show "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T (?u z) D" by (rule exI[where x=D], rule conjI, rule dec, rule adm)
  qed
  have enum_distinct: "distinct [0..<length zs]" by simp
  have enum_inj: "inj_on ?g (set [0..<length zs])"
    unfolding ri_boundary_enum_set by (rule gi)
  have d: "distinct (map ((!) rs) js)"
    unfolding js_def map_map comp_def
    by (simp only: distinct_map enum_distinct enum_inj simp_thms)
  have b: "\<forall>j\<in>set js. j < length rs" unfolding js_def using bound by auto
  show ?thesis by (rule exI[where x="?b"], rule exI[where x="?u"], rule conjI, rule bi, rule conjI, rule im,
      rule conjI, rule match, rule conjI, rule semantic, rule conjI, rule assignment, rule conjI, rule d, rule b)
qed


section \<open>Boundary Routed VSync\<close>

(* Source theory: RI_Boundary_Routed_VSync (v1.1.0). Original body follows. *)

text \<open>Boundary decomposition for a fixed routed exposure of a V-Sync.
The displayed providers must all be consumed by that exposure, as
witnessed by the actual pre-SC route.  The provider enumeration and
receive graph of the leaf are never changed.  The only additional
presentation condition is freshness of the chosen local input binder.
This is not yet a derivation-indexed normalization theorem for arbitrary
nested RedCong/Act proofs.\<close>
theorem ri_boundary_routed_vsync:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ctx: "ri_act_wf G T C H U"
    and ok: "ri_demand_ok G T delta" and pay: "ri_demand_assignment G T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta" and ne: "dom delta \<noteq> {}"
    and en: "ri_provider_enum k e rs" and vp: "ri_payload_resources H U k e v"
    and dim: "ri_input_dim H e D" and x: "x \<notin> dom U"
    and recv: "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P R"
    and fresh: "dom delta \<inter> insert x (dom U) = {}"
    and route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
      (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) c M"
    and cover: "\<And>i. i < length zs \<Longrightarrow>
      ri_route_at M (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}"
    and post: "ri_sc G T (ri_act_plug C R) V"
  shows "\<exists>A W. ri_lts k G T S (RIADemand delta) A \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A W \<and>
    ri_sc G T W V"
proof -
  have transfer: "\<exists>f. inj_on f {i. i < length zs} \<and>
    (\<forall>i<length zs. f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M \<and>
      the (delta (zs ! i)) = ri_rho e (rs ! f i) \<and>
      (\<exists>D. G (the (delta (zs ! i))) = Some (RIValueKind D) \<and> ri_value_eq T D (nu (zs ! i)) (v (rs ! f i))))"
  proof (rule ri_boundary_slot_typed_transfer[OF route])
    fix i assume i: "i < length zs"
    show "ri_route_at M (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}" by (rule cover[OF i])
  qed
  from transfer obtain f where fi: "inj_on f {i. i < length zs}" and point: "\<forall>i<length zs.
    f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M \<and>
    the (delta (zs ! i)) = ri_rho e (rs ! f i) \<and>
    (\<exists>D. G (the (delta (zs ! i))) = Some (RIValueKind D) \<and> ri_value_eq T D (nu (zs ! i)) (v (rs ! f i)))"
    by (elim exE conjE)
  let ?js = "map f [0..<length zs]"
  let ?E = "set (map ((!) rs) ?js)"
  let ?is = "filter (\<lambda>r. r \<notin> ?E) rs"
  let ?ps = "map (\<lambda>i. (ri_boundary_slot i, ri_vsync_slot C (f i))) [0..<length zs]"
  have bound: "\<forall>i<length zs. f i < length rs" using point by auto
  have pairs: "\<forall>i<length zs. (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M" using point by auto
  have subjects: "\<forall>i<length zs. the (delta (zs ! i)) = ri_rho e (rs ! f i)" using point by auto
  have sem: "\<forall>i<length zs. \<exists>D. G (the (delta (zs ! i))) = Some (RIValueKind D) \<and> ri_value_eq T D (nu (zs ! i)) (v (rs ! f i))" using point by auto
  have dr: "distinct rs" and sr: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by auto
  have decoded: "\<exists>b u. inj_on b ?E \<and> b ` ?E = dom delta \<and>
    (\<forall>r\<in>?E. delta (b r) = Some (ri_rho e r) \<and> u (b r) = v r) \<and>
    (\<forall>z a D. delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)) \<and>
    ri_demand_assignment G T delta u \<and> distinct (map ((!) rs) ?js) \<and> (\<forall>j\<in>set ?js. j < length rs)"
    by (rule ri_boundary_decode_matching[OF dz sz dr fi bound subjects sem refl refl])
  from decoded obtain b u where bi: "inj_on b ?E" and im: "b ` ?E = dom delta"
    and sel: "\<forall>r\<in>?E. delta (b r) = Some (ri_rho e r) \<and> u (b r) = v r"
    and match_semantics: "\<forall>z a D. delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)"
    and assn: "ri_demand_assignment G T delta u" and dj: "distinct (map ((!) rs) ?js)"
    and idx: "\<forall>j\<in>set ?js. j < length rs" by (elim exE conjE)
  have subE: "?E \<subseteq> ri_resources k e"
  proof (rule subsetI)
    fix r assume r: "r \<in> ?E"
    have image_E: "?E = ((!) rs) ` set ?js" by (rule set_map)
    have im_r: "r \<in> ((!) rs) ` set ?js" by (fact r[unfolded image_E])
    obtain j where j: "j \<in> set ?js" and rj: "r = rs ! j" using im_r by (elim imageE) auto
    have j': "j < length rs" by (rule bspec[OF idx j])
    show "r \<in> ri_resources k e" unfolding rj sr[symmetric] by (rule nth_mem[OF j'])
  qed
  have E_ne: "?E \<noteq> {}"
  proof (rule notI)
    assume empty: "?E = {}"
    have empty_image: "b ` ?E = {}" unfolding empty by (rule image_empty)
    have empty_dom: "dom delta = {}" by (rule trans[OF im[symmetric] empty_image])
    show False using ne empty_dom by contradiction
  qed
  have setI: "set ?is = ri_resources k e - ?E" using sr by auto
  have ei: "ri_resources k e - set ?is = ?E" unfolding setI using subE by auto
  have incl: "set ?is \<subseteq> ri_resources k e"
    unfolding setI by (rule Diff_subset)
  have neq: "set ?is \<noteq> ri_resources k e"
  proof (rule notI)
    assume equal: "set ?is = ri_resources k e"
    have self_diff: "ri_resources k e - ri_resources k e = {}"
      by simp
    have empty_diff: "ri_resources k e - set ?is = {}"
      unfolding equal by (fact self_diff)
    have empty_E: "?E = {}"
      by (rule trans[OF ei[symmetric] empty_diff])
    show False using E_ne empty_E by contradiction
  qed
  have proper: "set ?is \<subset> ri_resources k e"
    by (rule psubsetI, rule incl, rule neq)
  have di: "distinct ?is" using dr by simp
  note fin = ri_act_outer_finite[OF ctx]
  note src = ri_sc_source[OF ri_sc_route_forget[OF route]]
  have ws: "ri_proc_wf G T S" by (rule ri_completion_wf_par_components[OF src, THEN conjunct2])
  have leaf: "ri_prim k H U (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)) R"
    by (rule ri_prim.VSync[OF en vp dim x recv])
  have vin: "ri_proc_wf H U (RIPVIn e x P)"
    by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_prim_typed[OF leaf, THEN conjunct1])
  obtain L where l: "ri_boundary_cuts G T (RIPPar (ri_demand_providers delta nu zs) S)
      (map ri_boundary_slot [0..<length zs]) L" and ls: "ri_sc G T L S"
    using ri_boundary_external_cuts[OF fin[THEN conjunct1] fin[THEN conjunct2] pay dz sz ws] by (elim exE conjE)
  obtain B where r: "ri_boundary_cuts G T (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)))
      (map (ri_vsync_slot C) ?js) B" and bs: "ri_sc G T B (ri_act_plug C (RIPPar (RIPVIn e x P) (ri_provider_list e v ?is)))"
    using ri_boundary_leaf_cuts[OF ctx en vp vin idx dj] by (elim exE conjE)
  have fst_eq: "map fst ?ps = map ri_boundary_slot [0..<length zs]" by (simp add: map_map comp_def)
  have snd_eq: "map snd ?ps = map (ri_vsync_slot C) ?js" by (simp add: map_map comp_def)
  have l': "ri_boundary_cuts G T (RIPPar (ri_demand_providers delta nu zs) S) (map fst ?ps) L"
    unfolding fst_eq by (rule l)
  have r': "ri_boundary_cuts G T (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) (map snd ?ps) B"
    unfolding snd_eq by (rule r)
  note ps = ri_boundary_slot_pairs[OF pairs]
  have res: "ri_sc G T L B" by (rule ri_sc_cuts_residual[OF route ps(1) ps(2) l' r'])
  have pre: "ri_sc G T S (ri_act_plug C (RIPPar (RIPVIn e x P) (ri_provider_list e v ?is)))"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym[OF ls], rule ri_sc.SCTrans[OF res bs])
  have wi: "ri_proc_wf H U (ri_provider_list e v ?is)"
  proof (rule ri_provider_list_wf[OF ri_act_hole_finite[OF ctx, THEN conjunct1] ri_act_hole_finite[OF ctx, THEN conjunct2] vp])
    show "set ?is \<subseteq> ri_resources k e" unfolding setI by auto
  qed
  have local_sc: "ri_sc H U (ri_provider_list e v ?is) (RIPPar (ri_provider_list e v ?is) RIPZero)"
    by (rule ri_sc.SCSym, rule ri_sc_par_unit[OF wi])
  have wr: "ri_proc_wf H U R" by (rule ri_proc_subst_target[OF recv])
  have post': "ri_sc G T (ri_act_plug C (RIPPar R RIPZero)) V"
    by (rule ri_sc.SCTrans, rule ri_act_plug_sc[OF ctx ri_sc_par_unit[OF wr]], rule post)
  have exact: "\<exists>A W. ri_lts k G T S (RIADemand delta) A \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) u) A W \<and> ri_sc G T W V"
  proof (rule ri_boundary_exposed_path[where b=b and rs=rs and v=v and e=e and x=x and P=P and R=R and Q="ri_provider_list e v ?is" and Q'="RIPZero"])
    show "ri_act_wf G T C H U" by (rule ctx)
    show "ri_demand_ok G T delta" by (rule ok)
    show "ri_demand_assignment G T delta u" by (rule assn)
    show "ri_provider_enum k e rs" by (rule en)
    show "ri_payload_resources H U k e v" by (rule vp)
    show "ri_input_dim H e D" by (rule dim)
    show "x \<notin> dom U" by (rule x)
    show "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P R" by (rule recv)
    show "distinct ?is" by (rule di)
    show "set ?is \<subset> ri_resources k e" by (rule proper)
    show "ri_sc H U (ri_provider_list e v ?is) (RIPPar (ri_provider_list e v ?is) RIPZero)" by (rule local_sc)
    show "inj_on b (ri_resources k e - set ?is)" unfolding ei by (rule bi)
    show "b ` (ri_resources k e - set ?is) = dom delta" unfolding ei by (rule im)
    fix r assume r: "r \<in> ri_resources k e - set ?is"
    have r': "r \<in> ?E" by (fact r[unfolded ei])
    show "delta (b r) = Some (ri_rho e r)" by (rule bspec[OF sel r', THEN conjunct1])
  next
    fix r assume r: "r \<in> ri_resources k e - set ?is"
    have r': "r \<in> ?E" by (fact r[unfolded ei])
    show "u (b r) = v r" by (rule bspec[OF sel r', THEN conjunct2])
  next
    show "dom delta \<inter> insert x (dom U) = {}" by (rule fresh)
    show "ri_sc G T S (ri_act_plug C (RIPPar (RIPVIn e x P) (ri_provider_list e v ?is)))" by (rule pre)
    show "ri_sc G T (ri_act_plug C (RIPPar R RIPZero)) V" by (rule post')
  qed
  from exact obtain A W where step: "ri_lts k G T S (RIADemand delta) A"
    and graph: "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) u) A W" and endsc: "ri_sc G T W V"
    by (elim exE conjE)
  have repl: "\<exists>Z. ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A Z \<and> ri_sc G T Z W"
  proof (rule ri_boundary_demand_replace[OF ok pay graph])
    fix z a D assume at: "delta z = Some a" and dec: "G a = Some (RIValueKind D)"
    have sem_z: "\<forall>a D. delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)"
      by (rule spec[where x=z], fact match_semantics)
    have sem_a: "\<forall>D. delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)"
      by (rule spec[where x=a], rule sem_z)
    have sem_D: "delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)"
      by (rule spec[where x=D], rule sem_a)
    have sem_dec: "G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)"
      by (rule mp, rule sem_D, rule at)
    show "ri_value_eq T D (nu z) (u z)"
      by (rule mp, rule sem_dec, rule dec)
  qed
  from repl obtain Z where z: "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A Z"
    and zw: "ri_sc G T Z W" by (elim exE conjE)
  show ?thesis by (rule exI[where x=A], rule exI[where x=Z], rule conjI, rule step, rule conjI, rule z, rule ri_sc.SCTrans[OF zw endsc])
qed

end
