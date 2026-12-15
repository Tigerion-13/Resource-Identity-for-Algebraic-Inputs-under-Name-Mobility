theory RI_One_Shot_Test_Matching
  imports RI_Integer_Test_Payload
begin

section \<open>Test Provider Partition\<close>

(* Source theory: RI_Test_Provider_Partition (v1.1.0). Original body follows. *)

text \<open>Generic indexed parallel composition. Indices, not process equality,
  control multiplicity. In particular, equal output processes at two
  distinct indices remain two parallel components.\<close>
fun ri_test_list :: "('idx \<Rightarrow> 'd::fs ri_proc) \<Rightarrow> 'idx list \<Rightarrow> 'd ri_proc" where
  "ri_test_list F [] = RIPZero"
| "ri_test_list F (r # rs) = RIPPar (F r) (ri_test_list F rs)"

lemma ri_test_output_wf:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "\<forall>r\<in>B. ri_proc_wf G T (F r)" and mem: "r \<in> B"
  shows "ri_proc_wf G T (F r)"
  by (rule bspec[OF pay mem])

lemma ri_test_list_wf:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "\<forall>r\<in>B. ri_proc_wf G T (F r)" and sub: "set rs \<subseteq> B"
  shows "ri_proc_wf G T (ri_test_list F rs)"
  using sub
proof (induction rs)
  case Nil
  show ?case unfolding ri_test_list.simps by (rule ri_proc_wf.WFZero[OF fg ft])
next
  case (Cons r rs)
  have mem: "r \<in> B" using Cons.prems by simp
  have tail: "set rs \<subseteq> B" using Cons.prems by simp
  have w: "ri_proc_wf G T (F r)" by (rule bspec[OF pay mem])
  show ?case unfolding ri_test_list.simps
    by (rule ri_proc_wf.WFPar[OF fg ft w Cons.IH[OF tail]])
qed

lemma ri_test_list_pull:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "(\<forall>r\<in>B. ri_proc_wf G T (F r))"
    and sub: "set (xs @ r # ys) \<subseteq> B"
  shows "ri_sc G T (ri_test_list F (xs @ r # ys))
    (RIPPar (F r) (ri_test_list F (xs @ ys)))"
  using sub
proof (induction xs)
  case Nil
  have sub0: "set (r # ys) \<subseteq> B" using Nil.prems by simp
  have wf: "ri_proc_wf G T (ri_test_list F (r # ys))"
    by (rule ri_test_list_wf[where F=F and B=B, OF fg ft pay sub0])
  show ?case using ri_sc.SCRef[OF wf] by (simp only: append_Nil ri_test_list.simps)
next
  case (Cons a xs)
  have ar: "a \<in> B" using Cons.prems by simp
  have rr: "r \<in> B" using Cons.prems by simp
  have tail: "set (xs @ r # ys) \<subseteq> B" using Cons.prems by simp
  have rest: "set (xs @ ys) \<subseteq> B" using Cons.prems by auto
  let ?A = "F a"
  let ?R = "F r"
  let ?S = "ri_test_list F (xs @ ys)"
  have a: "ri_proc_wf G T ?A" by (rule ri_test_output_wf[where F=F and B=B, OF fg ft pay ar])
  have r: "ri_proc_wf G T ?R" by (rule ri_test_output_wf[where F=F and B=B, OF fg ft pay rr])
  have s: "ri_proc_wf G T ?S" by (rule ri_test_list_wf[where F=F and B=B, OF fg ft pay rest])
  have inner: "ri_sc G T (ri_test_list F (xs @ r # ys)) (RIPPar ?R ?S)"
    by (rule Cons.IH[OF tail])
  have l: "ri_sc G T (RIPPar ?A (ri_test_list F (xs @ r # ys))) (RIPPar ?A (RIPPar ?R ?S))"
    by (rule ri_sc_par_right[OF a inner])
  have m: "ri_sc G T (RIPPar ?A (RIPPar ?R ?S)) (RIPPar ?R (RIPPar ?A ?S))"
    by (rule ri_sc_par_swap_heads[OF a r s])
  have out: "ri_sc G T (RIPPar ?A (ri_test_list F (xs @ r # ys))) (RIPPar ?R (RIPPar ?A ?S))"
    by (rule ri_sc.SCTrans[OF l m])
  show ?case using out by (simp only: append_Cons ri_test_list.simps)
qed

text \<open>Induct on the first list, retaining arbitrary second list.
  Distinctness is essential for removing exactly one selected index.\<close>
lemma ri_test_list_order:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "(\<forall>r\<in>B. ri_proc_wf G T (F r))"
    and d: "distinct rs" and d': "distinct ss"
    and eq: "set rs = set ss" and sub: "set rs \<subseteq> B"
  shows "ri_sc G T (ri_test_list F rs) (ri_test_list F ss)"
  using d d' eq sub
proof (induction rs arbitrary: ss)
  case Nil
  have eq0: "ss = []" using Nil.prems(3) by simp
  have z: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero[OF fg ft])
  show ?case unfolding eq0 ri_test_list.simps by (rule ri_sc.SCRef[OF z])
next
  case (Cons r rs)
  have mem0: "r \<in> set (r # rs)" by simp
  have mem: "r \<in> set ss" by (rule mem0[unfolded Cons.prems(3)])
  obtain xs ys where shape: "ss = xs @ r # ys" using split_list[OF mem] by (elim exE)
  have nr: "r \<notin> set rs" and dr: "distinct rs" using Cons.prems(1) by simp_all
  have ds: "distinct (xs @ ys)" and ns: "r \<notin> set (xs @ ys)"
    using Cons.prems(2) unfolding shape by (auto simp: distinct_append)
  have sets: "set rs = set (xs @ ys)"
    using Cons.prems(3) nr ns unfolding shape by auto
  have subr: "set rs \<subseteq> B" using Cons.prems(4) by simp
  have rr: "r \<in> B" using Cons.prems(4) by simp
  have subs0: "set ss \<subseteq> B"
    by (rule Cons.prems(4)[unfolded Cons.prems(3)])
  have subs: "set (xs @ r # ys) \<subseteq> B"
    by (rule subs0[unfolded shape])
  have rec: "ri_sc G T (ri_test_list F rs) (ri_test_list F (xs @ ys))"
    by (rule Cons.IH[OF dr ds sets subr])
  let ?R = "F r"
  have r: "ri_proc_wf G T ?R" by (rule ri_test_output_wf[where F=F and B=B, OF fg ft pay rr])
  have l: "ri_sc G T (RIPPar ?R (ri_test_list F rs)) (RIPPar ?R (ri_test_list F (xs @ ys)))"
    by (rule ri_sc_par_right[OF r rec])
  have pull: "ri_sc G T (ri_test_list F (xs @ r # ys)) (RIPPar ?R (ri_test_list F (xs @ ys)))"
    by (rule ri_test_list_pull[where F=F and B=B, OF fg ft pay subs])
  have out: "ri_sc G T (RIPPar ?R (ri_test_list F rs)) (ri_test_list F (xs @ r # ys))"
    by (rule ri_sc.SCTrans[OF l ri_sc.SCSym[OF pull]])
  show ?case unfolding shape ri_test_list.simps by (rule out)
qed


lemma ri_test_list_append:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "\<forall>r\<in>B. ri_proc_wf G T (F r)"
    and sub: "set (xs @ ys) \<subseteq> B"
  shows "ri_sc G T (ri_test_list F (xs @ ys))
    (RIPPar (ri_test_list F xs) (ri_test_list F ys))"
  using sub
proof (induction xs)
  case Nil
  have sub: "set ys \<subseteq> B" using Nil.prems by simp
  have w: "ri_proc_wf G T (ri_test_list F ys)"
    by (rule ri_test_list_wf[where F=F and B=B, OF fg ft pay sub])
  have z: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero[OF fg ft])
  have unit: "ri_sc G T (ri_test_list F ys) (RIPPar (ri_test_list F ys) RIPZero)"
    by (rule ri_sc.SCSym, rule ri_sc_par_unit[OF w])
  have comm: "ri_sc G T (RIPPar (ri_test_list F ys) RIPZero) (RIPPar RIPZero (ri_test_list F ys))"
    by (rule ri_sc_par_comm_wf[OF w z])
  show ?case unfolding append_Nil ri_test_list.simps by (rule ri_sc.SCTrans[OF unit comm])
next
  case (Cons r xs)
  have mem: "r \<in> B" using Cons.prems by simp
  have tail: "set (xs @ ys) \<subseteq> B" using Cons.prems by simp
  have sx: "set xs \<subseteq> B" using tail by auto
  have sy: "set ys \<subseteq> B" using tail by auto
  have w: "ri_proc_wf G T (F r)" by (rule bspec[OF pay mem])
  have x: "ri_proc_wf G T (ri_test_list F xs)" by (rule ri_test_list_wf[where F=F and B=B, OF fg ft pay sx])
  have y: "ri_proc_wf G T (ri_test_list F ys)" by (rule ri_test_list_wf[where F=F and B=B, OF fg ft pay sy])
  have l: "ri_sc G T (RIPPar (F r) (ri_test_list F (xs @ ys)))
    (RIPPar (F r) (RIPPar (ri_test_list F xs) (ri_test_list F ys)))"
    by (rule ri_sc_par_right[OF w Cons.IH[OF tail]])
  have m: "ri_sc G T (RIPPar (F r) (RIPPar (ri_test_list F xs) (ri_test_list F ys)))
    (RIPPar (RIPPar (F r) (ri_test_list F xs)) (ri_test_list F ys))"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf[OF w x y])
  show ?case unfolding append_Cons ri_test_list.simps by (rule ri_sc.SCTrans[OF l m])
qed

lemma ri_selected_provider_list:
  assumes inc: "\<forall>r\<in>set rs. subj (i r) = ri_rho e r"
  shows "ri_test_list (\<lambda>idx. RIPVOut (subj idx) (RI_C (of_int (z idx)))) (map i rs) =
    ri_provider_list e (\<lambda>r. RI_C (of_int (z (i r)))) rs"
  using inc by (induction rs) (simp_all add: ri_test_list.simps ri_provider_list.simps)

text \<open>The original enumeration is rearranged into selected indices and
  the exact complement. Distinctness is not inferred from output equality.\<close>
lemma ri_test_partition:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "\<forall>r\<in>B. ri_proc_wf G T (F r)"
    and en: "distinct os" "set os = B"
    and sel: "distinct xs" "set xs \<subseteq> B"
    and rem: "ys = filter (\<lambda>idx. idx \<notin> set xs) os"
  shows "ri_sc G T (ri_test_list F os) (RIPPar (ri_test_list F xs) (ri_test_list F ys))"
    and "distinct ys" and "set ys = B - set xs"
proof -
  have dy: "distinct ys" unfolding rem using en(1) by simp
  have sy0: "set ys = set os - set xs"
    unfolding rem by auto
  have sy: "set ys = B - set xs"
    using sy0 by (simp only: en(2))
  have d: "distinct (xs @ ys)" using sel(1) dy sy by (auto simp: distinct_append)
  have s: "set (xs @ ys) = B" using sel(2) sy by auto
  have sb: "set os \<subseteq> B" unfolding en(2) by (rule subset_refl)
  have sb': "set (xs @ ys) \<subseteq> B" unfolding s by (rule subset_refl)
  have eq: "set os = set (xs @ ys)" unfolding en(2) s by (rule refl)
  have l: "ri_sc G T (ri_test_list F os) (ri_test_list F (xs @ ys))"
    by (rule ri_test_list_order[where F=F and B=B, OF fg ft pay en(1) d eq sb])
  have r: "ri_sc G T (ri_test_list F (xs @ ys)) (RIPPar (ri_test_list F xs) (ri_test_list F ys))"
    by (rule ri_test_list_append[where F=F and B=B, OF fg ft pay sb'])
  show "ri_sc G T (ri_test_list F os) (RIPPar (ri_test_list F xs) (ri_test_list F ys))"
    by (rule ri_sc.SCTrans[OF l r])
  show "distinct ys" by (fact dy)
  show "set ys = B - set xs" by (fact sy)
qed


section \<open>Test Success Guard\<close>

(* Source theory: RI_Test_Success_Guard (v1.1.0). Original body follows. *)

text \<open>Exact value of a closed aggregate, independently of the closing
  substitution. The success guard is the actual FV157 guard, not a new
  transition rule.\<close>
lemma ri_test_closed_subst_eval:
  assumes cl: "ri_expr_vars v = {}"
  shows "ri_closed_eval (ri_subst_expr t id v) = ri_closed_eval v"
  unfolding ri_closed_subst_eval
  by (rule ri_closed_eval_independent, rule cl)

lemma ri_test_closed_guard_true:
  assumes cl: "ri_expr_vars v = {}"
    and ev: "ri_closed_eval v = of_int c"
  shows "ri_vverdict T (ri_veq_atom v (RI_C (of_int c))) = RITrue"
proof (rule ri_vverdict_true_iff[THEN iffD2])
  show "\<forall>t. ri_typed_vsubst T Map.empty t \<longrightarrow>
    ri_vsat t (ri_veq_atom v (RI_C (of_int c)))"
  proof (intro allI impI)
    fix t :: "ri_vvar \<Rightarrow> ri_value_expression"
    assume "ri_typed_vsubst T Map.empty t"
    have l: "ri_closed_eval (ri_subst_expr t id v) = of_int c"
      by (rule trans, rule ri_test_closed_subst_eval[OF cl], rule ev)
    have r: "ri_closed_eval (ri_subst_expr t id (RI_C (of_int c))) = of_int c"
      by (simp only: ri_subst_expr.simps id_apply ri_closed_eval_def ri_eval.simps)
    have eq: "ri_closed_eval (ri_subst_expr t id v) =
      ri_closed_eval (ri_subst_expr t id (RI_C (of_int c)))"
      by (rule trans[OF l r[symmetric]])
    show "ri_vsat t (ri_veq_atom v (RI_C (of_int c)))"
      unfolding ri_vsat_atoms(1) by (fact eq)
  qed
qed

lemma ri_test_closed_guard_true_iff:
  assumes cl: "ri_expr_vars v = {}" and ft: "finite (dom T)"
  shows "ri_vverdict T (ri_veq_atom v (RI_C (of_int c))) = RITrue
    \<longleftrightarrow> ri_closed_eval v = of_int c"
proof (rule iffI)
  assume tr: "ri_vverdict T (ri_veq_atom v (RI_C (of_int c))) = RITrue"
  have all: "\<forall>t. ri_typed_vsubst T Map.empty t \<longrightarrow>
    ri_vsat t (ri_veq_atom v (RI_C (of_int c)))"
    by (rule ri_vverdict_true_iff[THEN iffD1], rule tr)
  let ?t = "\<lambda>x::ri_vvar. RI_C (0::real)"
  have typed: "ri_typed_vsubst T Map.empty ?t"
    by (rule ri_literal_closing[OF ft])
  note point = all[THEN spec[where x="?t"]]
  have sat: "ri_vsat ?t (ri_veq_atom v (RI_C (of_int c)))"
    by (rule mp[OF point typed])
  have l: "ri_closed_eval (ri_subst_expr ?t id v) = ri_closed_eval v"
    by (rule ri_test_closed_subst_eval[OF cl])
  have r: "ri_closed_eval (ri_subst_expr ?t id (RI_C (of_int c))) = of_int c"
    by (simp only: ri_subst_expr.simps id_apply ri_closed_eval_def ri_eval.simps)
  have eq: "ri_closed_eval (ri_subst_expr ?t id v) =
      ri_closed_eval (ri_subst_expr ?t id (RI_C (of_int c)))"
    by (fact sat[unfolded ri_vsat_atoms(1)])
  show "ri_closed_eval v = of_int c" by (rule eq[unfolded l r])
next
  assume ev: "ri_closed_eval v = of_int c"
  show "ri_vverdict T (ri_veq_atom v (RI_C (of_int c))) = RITrue"
    by (rule ri_test_closed_guard_true[OF cl ev])
qed

lemma ri_test_eq_guard_wf:
  assumes a: "ri_value_adm T v D"
  shows "ri_vcond_wf T (ri_veq_atom v (RI_C (of_int c)))"
proof -
  have b: "ri_value_adm T (RI_C (of_int c)) D" by (rule ri_value_adm.Lit)
  show ?thesis unfolding ri_vcond_wf_rules ri_vatom_wf.simps
    by (rule exI[where x=D], rule conjI[OF a b])
qed

lemma ri_test_guard_subst:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and fr: "x \<notin> dom T" and a: "ri_value_adm T v D"
    and suc: "G s = Some (RIValueKind E)"
  shows "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v))
    (RIPVGuard (ri_veq_atom (RI_X x) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))
    (RIPVGuard (ri_veq_atom v (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
proof -
  let ?U = "T(x := Some D)"
  let ?t = "RI_X(x := v)"
  have nm: "ri_typed_map G G id" by (rule ri_typed_map_id[OF fg])
  have vm: "ri_typed_vsubst ?U T ?t" by (rule ri_value_receive_map[OF ft fr a])
  have pair: "ri_subst_pair G ?U G T id ?t" unfolding ri_subst_pair_def
    by (rule conjI[OF nm vm])
  have vx: "ri_value_adm ?U (RI_X x) D" by (rule ri_value_adm.Var, simp)
  have cond: "ri_vcond_wf ?U (ri_veq_atom (RI_X x) (RI_C (of_int c)))"
    by (rule ri_test_eq_guard_wf[OF vx])
  have zero: "ri_value_adm ?U (RI_C 0) E" by (rule ri_value_adm.Lit)
  have out: "ri_proc_subst G ?U G T id ?t (RIPVOut s (RI_C 0))
      (RIPVOut (id s) (ri_subst_expr ?t id (RI_C 0)))"
    by (rule ri_proc_subst.PSVOut, rule pair, rule suc, rule zero)
  have step: "ri_proc_subst G ?U G T id ?t
      (RIPVGuard (ri_veq_atom (RI_X x) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))
      (RIPVGuard (ri_vcond_subst ?t (ri_veq_atom (RI_X x) (RI_C (of_int c))))
        (RIPVOut (id s) (ri_subst_expr ?t id (RI_C 0))))"
    by (rule ri_proc_subst.PSVGuard, rule pair, rule cond, rule out)
  have guard_eq: "ri_vcond_subst ?t (ri_veq_atom (RI_X x) (RI_C (of_int c))) =
      ri_veq_atom v (RI_C (of_int c))"
    by (simp only: ri_vcond_subst_def ri_guard_map.simps ri_vatom_subst.simps
        ri_subst_expr.simps fun_upd_same id_apply)
  have value_eq: "ri_subst_expr ?t id (RI_C (0::real) :: ri_value_expression) = RI_C 0"
    by (simp only: ri_subst_expr.simps id_apply)
  have name_eq: "id s = s" by (rule id_apply)
  from step show ?thesis by (simp only: guard_eq value_eq name_eq)
qed

text \<open>Local reflection for the selected integer payload. This is not
  the converse of operational adequacy: it assumes the actual matching
  has already been extracted from a reduction.\<close>
lemma ri_selected_guard_reflects_model:
  assumes inj: "inj_on i (ri_resources k e)"
    and img: "i ` ri_resources k e \<subseteq> Os"
    and inc: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    and ft: "finite (dom T)"
    and tr: "ri_vverdict T (ri_veq_atom
       (ri_aggregate k e (\<lambda>r. RI_C (of_int (z (i r))))) (RI_C (of_int c))) = RITrue"
  shows "ri_input_models k e Os subj z c"
proof -
  let ?v = "ri_aggregate k e (\<lambda>r. RI_C (of_int (z (i r))))"
  have cl0: "ri_expr_vars (ri_aggregate k e (\<lambda>r. RI_C (of_int ((z \<circ> i) r)))) = {}"
    by (rule ri_integer_aggregate_closed)
  have cl: "ri_expr_vars ?v = {}" by (fact cl0[unfolded comp_apply])
  have ev: "ri_closed_eval ?v = of_int c"
    by (rule ri_test_closed_guard_true_iff[OF cl ft, THEN iffD1], rule tr)
  have val0: "ri_closed_eval (ri_aggregate k e (\<lambda>r. RI_C (of_int ((z \<circ> i) r)))) =
      of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
    by (rule ri_integer_aggregate_eval[where z="z \<circ> i" and k=k and e=e])
  have val: "ri_closed_eval ?v = of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
    using val0 by (simp only: comp_apply)
  have eq: "of_int (ri_eval (z \<circ> i) (ri_res_expr k e)) = (of_int c :: real)"
    by (rule trans[OF val[symmetric] ev])
  have result: "ri_eval (z \<circ> i) (ri_res_expr k e) = c" using eq by simp
  show ?thesis by (rule ri_pres_modelsI[where i=i], rule inj, rule img, rule inc, rule result)
qed


section \<open>One Shot Forward\<close>

(* Source theory: RI_One_Shot_Forward (v1.1.0). Original body follows. *)

text \<open>FV157 Sec. Presentation Isomorphism and One-Shot Tests:
  integer provider list, a single algebraic input, equality guard and
  fresh success output. The chosen enumeration is a representation of
  the finite identifier set, not a restriction on available matchings.\<close>
definition ri_one_shot :: "('idx \<Rightarrow> ri_name) \<Rightarrow> ('idx \<Rightarrow> int) \<Rightarrow> 'idx list \<Rightarrow>
    ri_input \<Rightarrow> ri_vvar \<Rightarrow> int \<Rightarrow> ri_name \<Rightarrow> 'd::fs ri_proc" where
  "ri_one_shot subj z os e x c s =
    RIPPar (ri_test_list (\<lambda>idx. RIPVOut (subj idx) (RI_C (of_int (z idx)))) os)
      (RIPVIn e x (RIPVGuard (ri_veq_atom (RI_X x) (RI_C (of_int c))) (RIPVOut s (RI_C 0))))"

lemma ri_test_integer_outputs_wf:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dec: "\<forall>idx\<in>Os. \<exists>E. G (subj idx) = Some (RIValueKind E)"
  shows "\<forall>idx\<in>Os. ri_proc_wf G T (RIPVOut (subj idx) (RI_C (of_int (z idx))))"
proof (rule ballI)
  fix idx assume mem: "idx \<in> Os"
  from bspec[OF dec mem] obtain E where d: "G (subj idx) = Some (RIValueKind E)"
    by (elim exE)
  show "ri_proc_wf G T (RIPVOut (subj idx) (RI_C (of_int (z idx))))"
    by (rule ri_proc_wf.WFVOut[where D=E], rule fg, rule ft, rule d, rule ri_value_adm.Lit)
qed

lemma ri_test_parallel_success_barb:
  assumes w: "ri_proc_wf G T L" and idx: "ri_output_on s L"
    and r: "ri_proc_wf G T R"
  shows "ri_barb G T (RIPPar R L) s"
proof -
  note fin = ri_proc_wf_finite[OF w]
  have f: "s \<in> ri_proc_names L" by (rule ri_output_names[OF idx])
  have mem: "s \<in> dom G" by (rule subsetD[OF ri_proc_wf_names[OF w] f])
  have hole: "ri_act_wf G T [] G T"
    by (rule ri_act_wf.AHole[OF fin[THEN conjunct1] fin[THEN conjunct2]])
  have ctx: "ri_act_wf G T [RIAParR R] G T" by (rule ri_act_wf.ARight[OF r hole])
  have pw: "ri_proc_wf G T (RIPPar R L)"
    by (rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] r w])
  have sc: "ri_sc G T (RIPPar R L) (ri_act_plug [RIAParR R] L)"
    unfolding ri_act_plug.simps by (rule ri_sc.SCRef[OF pw])
  have fn: "s \<in> ri_proc_names (ri_act_plug [RIAParR R] L)"
    unfolding ri_act_plug.simps ri_names_par using f by simp
  show ?thesis
    by (rule ri_barbI[where A="[RIAParR R]" and H=G and U=T and L=L],
        rule mem, rule ctx, rule w, rule idx, rule sc, rule fn)
qed

text \<open>Actual two-step successful path for an arbitrary matching and
  arbitrary enumeration of the providers. The final state includes all
  and only unused provider identifiers, and the success output.\<close>
lemma ri_one_shot_selected_path:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx" and z :: "'idx \<Rightarrow> int"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
    and suc: "G s = Some (RIValueKind E)"
    and dec: "\<forall>idx\<in>Os. \<exists>F. G (subj idx) = Some (RIValueKind F)"
    and en: "distinct os" "set os = Os"
    and inj: "inj_on i (ri_resources k e)"
    and img: "i ` ri_resources k e \<subseteq> Os"
    and inc: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    and ev: "ri_eval (z \<circ> i) (ri_res_expr k e) = c"
    and rem0: "ys = filter (\<lambda>idx. idx \<notin> i ` ri_resources k e) os"
  shows "\<exists>M. ri_red k G T (ri_one_shot subj z os e x c s) M \<and>
    ri_red k G T M (RIPPar (ri_test_list (\<lambda>idx. RIPVOut (subj idx) (RI_C (of_int (z idx)))) ys)
       (RIPVOut s (RI_C 0)))"
proof -
  let ?F = "\<lambda>idx. RIPVOut (subj idx) (RI_C (of_int (z idx))) :: 'd ri_proc"
  let ?u = "\<lambda>r. RI_C (of_int (z (i r))) :: ri_value_expression"
  let ?v = "ri_aggregate k e ?u"
  let ?L = "RIPVOut s (RI_C 0) :: 'd ri_proc"
  let ?P = "RIPVGuard (ri_veq_atom (RI_X x) (RI_C (of_int c))) ?L"
  let ?Q = "RIPVGuard (ri_veq_atom ?v (RI_C (of_int c))) ?L"
  let ?I = "RIPVIn e x ?P"
  let ?B = "ri_test_list ?F ys"
  obtain rs where re: "ri_provider_enum k e rs"
    using ri_provider_enum_exists[of k e] by (elim exE)
  have dr: "distinct rs" and sr: "set rs = ri_resources k e"
    using re unfolding ri_provider_enum_def by auto
  let ?xs = "map i rs"
  have dx: "distinct ?xs" using dr inj unfolding sr[symmetric]
    by (simp add: distinct_map)
  have sx: "set ?xs = i ` ri_resources k e" by (simp only: set_map sr)
  have sub: "set ?xs \<subseteq> Os" unfolding sx by (fact img)
  have rem: "ys = filter (\<lambda>idx. idx \<notin> set ?xs) os" unfolding rem0 sx by (rule refl)
  have typed: "\<forall>idx\<in>Os. ri_proc_wf G T (?F idx)"
    by (rule ri_test_integer_outputs_wf[where z=z and subj=subj], rule fg, rule ft, rule dec)
  have split: "ri_sc G T (ri_test_list ?F os) (RIPPar (ri_test_list ?F ?xs) ?B)"
    by (rule ri_test_partition(1)[where F="?F" and B=Os and xs="?xs" and ys=ys],
        rule fg, rule ft, rule typed, rule en(1), rule en(2), rule dx, rule sub, rule rem)
  have inc': "\<forall>r\<in>set rs. subj (i r) = ri_rho e r" unfolding sr by (fact inc)
  have selected: "ri_test_list ?F ?xs = ri_provider_list e ?u rs"
    by (rule ri_selected_provider_list[where i=i and subj=subj and z=z and e=e], rule inc')
  let ?A = "ri_provider_list e ?u rs"
  have part: "ri_sc G T (ri_test_list ?F os) (RIPPar ?A ?B)" by (fact split[unfolded selected])
  have pay0: "ri_payload_resources G T k e (\<lambda>r. RI_C (of_int ((z \<circ> i) r)))"
    by (rule ri_integer_resource_payload, rule dim)
  have pay: "ri_payload_resources G T k e ?u" by (fact pay0[unfolded comp_apply])
  have adm: "ri_value_adm T ?v D" by (rule ri_aggregate_adm[OF dim pay])
  have substep: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ?v)) ?P ?Q"
    by (rule ri_test_guard_subst, rule fg, rule ft, rule fr, rule adm, rule suc)
  have prim: "ri_prim k G T (RIPPar ?A ?I) ?Q"
    by (rule ri_prim.VSync, rule re, rule pay, rule dim, rule fr, rule substep)
  have wa: "ri_proc_wf G T ?A" by (rule ri_provider_wf[OF fg ft pay re])
  have wbsub: "set ys \<subseteq> Os" unfolding rem0 en(2)[symmetric] by simp
  have wb: "ri_proc_wf G T ?B"
    by (rule ri_test_list_wf[where F="?F" and B=Os], rule fg, rule ft, rule typed, rule wbsub)
  have wi: "ri_proc_wf G T ?I"
    by (rule ri_proc_wf.WFVIn, rule fg, rule ft, rule dim, rule fr,
        rule ri_proc_subst_source[OF substep])
  have l: "ri_sc G T (ri_one_shot subj z os e x c s) (RIPPar (RIPPar ?A ?B) ?I)"
    unfolding ri_one_shot_def by (rule ri_sc_par_left[OF part wi])
  have m: "ri_sc G T (RIPPar (RIPPar ?A ?B) ?I) (RIPPar ?A (RIPPar ?B ?I))"
    by (rule ri_sc_par_assoc_wf[OF wa wb wi])
  have n: "ri_sc G T (RIPPar ?A (RIPPar ?B ?I)) (RIPPar ?B (RIPPar ?A ?I))"
    by (rule ri_sc_par_swap_heads[OF wa wb wi])
  have pre: "ri_sc G T (ri_one_shot subj z os e x c s) (RIPPar ?B (RIPPar ?A ?I))"
    by (rule ri_sc.SCTrans[OF l ri_sc.SCTrans[OF m n]])
  have one: "ri_red k G T (RIPPar ?B (RIPPar ?A ?I)) (RIPPar ?B ?Q)"
    by (rule ri_red.ActRight, rule wb, rule ri_red.Prim, rule prim)
  have first: "ri_red k G T (ri_one_shot subj z os e x c s) (RIPPar ?B ?Q)"
    by (rule ri_red.RedCong, rule pre, rule one, rule ri_sc.SCRef, rule ri_red_subject[OF one])
  have v0: "ri_closed_eval (ri_aggregate k e (\<lambda>r. RI_C (of_int ((z \<circ> i) r)))) =
      of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
    by (rule ri_integer_aggregate_eval[where z="z \<circ> i" and k=k and e=e])
  have v: "ri_closed_eval ?v = of_int c"
    using v0 by (simp only: comp_apply ev)
  have cl0: "ri_expr_vars (ri_aggregate k e (\<lambda>r. RI_C (of_int ((z \<circ> i) r)))) = {}"
    by (rule ri_integer_aggregate_closed)
  have cl: "ri_expr_vars ?v = {}" by (fact cl0[unfolded comp_apply])
  have tr: "ri_vverdict T (ri_veq_atom ?v (RI_C (of_int c))) = RITrue"
    by (rule ri_test_closed_guard_true[OF cl v])
  have gw: "ri_vcond_wf T (ri_veq_atom ?v (RI_C (of_int c)))"
    by (rule ri_test_eq_guard_wf[OF adm])
  have lw: "ri_proc_wf G T ?L"
    by (rule ri_proc_wf.WFVOut[where D=E], rule fg, rule ft, rule suc, rule ri_value_adm.Lit)
  have second: "ri_red k G T (RIPPar ?B ?Q) (RIPPar ?B ?L)"
    by (rule ri_red.ActRight, rule wb, rule ri_red.Prim,
        rule ri_prim.VGTrue, rule gw, rule lw, rule tr)
  show ?thesis by (rule exI[where x="RIPPar ?B ?Q"], rule conjI[OF first second])
qed

text \<open>Operational adequacy, forward direction. We state it over a
  well-typed public environment (possibly with irrelevant declarations).
  The explicit freshness premises recover the original FV157 test setup.\<close>
lemma ri_one_shot_adequacy_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx" and z :: "'idx \<Rightarrow> int"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
    and suc: "G s = Some (RIValueKind E)"
    and fresh_input: "s \<notin> ri_input_names e"
    and fresh_providers: "s \<notin> subj ` Os"
    and dec: "\<forall>idx\<in>Os. \<exists>F. G (subj idx) = Some (RIValueKind F)"
    and en: "distinct os" "set os = Os"
    and model: "ri_input_models k e Os subj z c"
  shows "ri_weak_barb k G T (ri_one_shot subj z os e x c s) s"
proof -
  from model obtain i where inj: "inj_on i (ri_resources k e)"
    and img: "i ` ri_resources k e \<subseteq> Os"
    and inc: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    and ev: "ri_eval (z \<circ> i) (ri_res_expr k e) = c"
    unfolding ri_pres_models_def by (elim exE conjE)
  let ?ys = "filter (\<lambda>idx. idx \<notin> i ` ri_resources k e) os"
  let ?F = "\<lambda>idx. RIPVOut (subj idx) (RI_C (of_int (z idx))) :: 'd ri_proc"
  let ?L = "RIPVOut s (RI_C 0) :: 'd ri_proc"
  let ?B = "ri_test_list ?F ?ys"
  let ?P = "ri_one_shot subj z os e x c s :: 'd ri_proc"
  have path0: "\<exists>M. ri_red k G T ?P M \<and> ri_red k G T M (RIPPar ?B ?L)"
    by (rule ri_one_shot_selected_path[where i=i and D=D and E=E and Os=Os and ys="?ys"],
        rule fg, rule ft, rule dim, rule fr, rule suc, rule dec, rule en(1), rule en(2),
        rule inj, rule img, rule inc, rule ev, rule refl)
  from path0 obtain M where first: "ri_red k G T ?P M" and second: "ri_red k G T M (RIPPar ?B ?L)"
    by (elim exE conjE)
  have path1: "ri_red_star k G T ?P M"
    by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, rule first)
  have path: "ri_red_star k G T ?P (RIPPar ?B ?L)"
    by (rule rtranclp.rtrancl_into_rtrancl[OF path1 second])
  have typed: "\<forall>idx\<in>Os. ri_proc_wf G T (?F idx)"
    by (rule ri_test_integer_outputs_wf[where z=z and subj=subj], rule fg, rule ft, rule dec)
  have sub: "set ?ys \<subseteq> Os" unfolding en(2)[symmetric] by simp
  have wb: "ri_proc_wf G T ?B"
    by (rule ri_test_list_wf[where F="?F" and B=Os], rule fg, rule ft, rule typed, rule sub)
  have wl: "ri_proc_wf G T ?L"
    by (rule ri_proc_wf.WFVOut[where D=E], rule fg, rule ft, rule suc, rule ri_value_adm.Lit)
  have out: "ri_output_on s ?L" unfolding ri_output_on_def
    by (rule disjI2, rule exI[where x="RI_C 0"], rule refl)
  have barb: "ri_barb G T (RIPPar ?B ?L) s" by (rule ri_test_parallel_success_barb[OF wl out wb])
  show ?thesis by (rule ri_weak_barbI[OF path barb])
qed


section \<open>Test Matching Recovery\<close>

(* Source theory: RI_Test_Matching_Recovery (v1.1.0). Original body follows. *)

text \<open>Combinatorial recovery from a multiset of observed provider
  signatures. The input lists enumerate distinct resource and provider
  identifiers, but their signatures need not be distinct. No occurrence
  is selected twice. This lemma does not assert that arbitrary reduction
  exposure preserves the signatures; that is a separate operational
  obligation.\<close>
lemma ri_signature_matching:
  fixes F :: "'r \<Rightarrow> 'a" and J :: "'idx \<Rightarrow> 'a"
  assumes dr: "distinct rs" and ds: "distinct xs"
    and eq: "mset (map F rs) = mset (map J xs)"
  shows "\<exists>i. inj_on i (set rs) \<and> i ` set rs = set xs \<and>
      (\<forall>r\<in>set rs. J (i r) = F r)"
  using dr ds eq
proof (induction rs arbitrary: xs)
  case Nil
  have empty: "xs = []" using Nil.prems(3) by simp
  show ?case unfolding empty
    by (rule exI[where x="\<lambda>_. undefined"], simp)
next
  case (Cons r rs)
  have nr: "r \<notin> set rs" and dr: "distinct rs" using Cons.prems(1) by simp_all
  have in_mset: "F r \<in># mset (map F (r # rs))" by simp
  have in_mset': "F r \<in># mset (map J xs)" by (fact in_mset[unfolded Cons.prems(3)])
  have mem: "F r \<in> J ` set xs" using in_mset' by simp
  from mem obtain j where j: "j \<in> set xs" and sig: "J j = F r" by (elim imageE) simp
  obtain ls bs where shape: "xs = ls @ j # bs" using split_list[OF j] by (elim exE)
  let ?rest = "ls @ bs"
  have dj: "distinct ?rest" and nj: "j \<notin> set ?rest"
    using Cons.prems(2) unfolding shape by (auto simp: distinct_append)
  have left: "mset (map F (r # rs)) = {#F r#} + mset (map F rs)" by simp
  have right: "mset (map J xs) = {#J j#} + mset (map J ?rest)"
    unfolding shape by (simp add: ac_simps)
  have cancel: "{#F r#} + mset (map F rs) = {#F r#} + mset (map J ?rest)"
    by (fact Cons.prems(3)[unfolded left right sig])
  have eq: "mset (map F rs) = mset (map J ?rest)" using cancel by simp
  have rec: "\<exists>i. inj_on i (set rs) \<and> i ` set rs = set ?rest \<and>
      (\<forall>r\<in>set rs. J (i r) = F r)"
    by (rule Cons.IH[OF dr dj eq])
  from rec obtain i where ii: "inj_on i (set rs)" and im: "i ` set rs = set ?rest"
    and keep: "\<forall>r\<in>set rs. J (i r) = F r" by (elim exE conjE)
  let ?h = "i(r := j)"
  have old: "?h ` set rs = i ` set rs" using nr by (auto simp: image_iff)
  have inj: "inj_on ?h (set (r # rs))"
  proof (rule inj_onI)
    fix a b assume a: "a \<in> set (r # rs)" and b: "b \<in> set (r # rs)" and e: "?h a = ?h b"
    show "a = b"
    proof (cases "a = r")
      case True
      show ?thesis
      proof (cases "b = r")
        case True
        with \<open>a = r\<close> show ?thesis by simp
      next
        case False
        have br: "b \<in> set rs" using b False by simp
        have ib: "i b \<in> set ?rest" using im br by (auto intro: imageI)
        have eqj: "j = i b" using e \<open>a = r\<close> False by simp
        show ?thesis using ib nj eqj by simp
      qed
    next
      case False
      have ar: "a \<in> set rs" using a False by simp
      show ?thesis
      proof (cases "b = r")
        case True
        have ia: "i a \<in> set ?rest" using im ar by (auto intro: imageI)
        have eqj: "i a = j" using e \<open>a \<noteq> r\<close> True by simp
        show ?thesis using ia nj eqj by simp
      next
        case False
        have br: "b \<in> set rs" using b False by simp
        have eqi: "i a = i b" using e \<open>a \<noteq> r\<close> False by simp
        show ?thesis by (rule inj_onD[OF ii eqi ar br])
      qed
    qed
  qed
  have cons_set: "set (r # rs) = insert r (set rs)" by simp
  have img_step: "?h ` set (r # rs) = insert (?h r) (?h ` set rs)"
    by (simp only: cons_set image_insert)
  have head: "?h r = j" by (rule fun_upd_same)
  have img0: "?h ` set (r # rs) = insert j (i ` set rs)"
    using img_step by (simp only: head old)
  have img: "?h ` set (r # rs) = set xs"
    unfolding img0 im shape by auto
  have point: "\<forall>a\<in>set (r # rs). J (?h a) = F a"
    using keep sig nr by auto
  show ?case by (rule exI[where x="?h"], rule conjI, rule inj, rule conjI, rule img, rule point)
qed

text \<open>Recovery of the finite test matching after a selected provider
  multiset has been identified by subject and evaluated integer payload.
  Each resource is associated with its own recorded integer, not with a
  set of distinct values.\<close>
lemma ri_recover_integer_matching:
  fixes z :: "'idx \<Rightarrow> int" and w :: "ri_role set \<Rightarrow> int"
  assumes en: "ri_provider_enum k e rs" and ds: "distinct xs"
    and sub: "set xs \<subseteq> Os"
    and eq: "mset (map (\<lambda>r. (ri_rho e r, w r)) rs) =
       mset (map (\<lambda>idx. (subj idx, z idx)) xs)"
    and ev: "ri_eval w (ri_res_expr k e) = c"
  shows "ri_input_models k e Os subj z c"
proof -
  have dr: "distinct rs" and sr: "set rs = ri_resources k e"
    using en unfolding ri_provider_enum_def by auto
  have matches: "\<exists>i. inj_on i (set rs) \<and> i ` set rs = set xs \<and>
      (\<forall>r\<in>set rs. (subj (i r), z (i r)) = (ri_rho e r, w r))"
    by (rule ri_signature_matching[where F="\<lambda>r. (ri_rho e r, w r)" and J="\<lambda>idx. (subj idx, z idx)"],
        rule dr, rule ds, rule eq)
  from matches obtain i where inj: "inj_on i (set rs)" and img: "i ` set rs = set xs"
    and inc: "\<forall>r\<in>set rs. (subj (i r), z (i r)) = (ri_rho e r, w r)"
    by (elim exE conjE)
  have ii: "inj_on i (ri_resources k e)" by (fact inj[unfolded sr])
  have im: "i ` ri_resources k e \<subseteq> Os" unfolding img[unfolded sr] by (fact sub)
  have subjects: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    using inc unfolding sr by auto
  have vals: "ri_eval (z \<circ> i) (ri_res_expr k e) = ri_eval w (ri_res_expr k e)"
  proof (rule ri_eval_cong)
    fix r assume m: "r \<in> ri_expr_vars (ri_res_expr k e)"
    have m': "r \<in> set rs" using m unfolding ri_res_vars sr by assumption
    have pair: "(subj (i r), z (i r)) = (ri_rho e r, w r)" by (rule bspec[OF inc m'])
    show "(z \<circ> i) r = w r" using pair by simp
  qed
  have v: "ri_eval (z \<circ> i) (ri_res_expr k e) = c" by (rule trans[OF vals ev])
  show ?thesis by (rule ri_pres_modelsI[where i=i], rule ii, rule im, rule subjects, rule v)
qed

end
