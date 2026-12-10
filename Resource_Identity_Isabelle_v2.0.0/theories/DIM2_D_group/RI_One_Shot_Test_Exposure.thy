theory RI_One_Shot_Test_Exposure
  imports RI_Public_Input_SC
begin

section \<open>Exact Test Input\<close>

(* Source theory: RI_Exact_Test_Input (v1.1.0). Original body follows. *)

lemma ri_provider_input_surface:
  "ri_input_surface A (ri_provider_list e u rs :: 'd::fs ri_proc) M
   \<longleftrightarrow> M = {#}"
  by (induction rs arbitrary: M)
     (auto simp: ri_input_surface_zero_iff ri_input_surface_par_iff ri_input_surface_vout_iff)

lemma ri_integer_input_surface:
  fixes z :: "'idx \<Rightarrow> int"
  shows "ri_input_surface A
      (ri_test_list (\<lambda>j. RIPVOut (subj j) (RI_C (of_int (z j)))) os :: 'd::fs ri_proc) M
    \<longleftrightarrow> M = {#}"
  by (induction os arbitrary: M)
     (auto simp: ri_input_surface_zero_iff ri_input_surface_par_iff ri_input_surface_vout_iff)

lemma ri_one_shot_input_surface:
  fixes z :: "'idx \<Rightarrow> int"
  shows "ri_input_surface A (ri_one_shot subj z os e x c s :: 'd::fs ri_proc) M
    \<longleftrightarrow> M = {#ri_public_input A e#}"
  unfolding ri_one_shot_def
  by (auto simp: ri_input_surface_par_iff ri_integer_input_surface ri_input_surface_vin_iff)

lemma ri_sync_input_surface:
  "ri_input_surface A (RIPPar (ri_provider_list f u rs) (RIPVIn f y P)) M
   \<longleftrightarrow> M = {#ri_public_input A f#}"
  by (auto simp: ri_input_surface_par_iff ri_provider_input_surface ri_input_surface_vin_iff)

text \<open>Every exposed V-Sync of the original test has exactly its original
  input expression, not merely an isomorphic resource presentation. The
  proof concerns the actual pre-SC and Act witness, independently of the
  way in which that witness was obtained.\<close>
lemma ri_one_shot_input_identity:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sub: "A \<subseteq> dom G" and ea: "ri_input_names e \<subseteq> A"
    and ctx: "ri_act_wf G T C H U"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s)
          (ri_act_plug C (RIPPar (ri_provider_list f u rs) (RIPVIn f y P)))"
  shows "f = e"
proof -
  let ?L = "RIPPar (ri_provider_list f u rs) (RIPVIn f y P)"
  let ?M = "{#Some e#}"
  have marker: "ri_public_input A e = Some e"
    unfolding ri_public_input_def by (simp only: ea if_True)
  have initial: "ri_input_surface A (ri_one_shot subj z os e x c s :: 'd ri_proc) ?M"
    by (rule ri_one_shot_input_surface[THEN iffD2], simp only: marker)
  have whole: "ri_input_surface A (ri_act_plug C ?L) ?M"
    by (rule ri_input_surface_sc_iff[OF pre sub, THEN iffD1], rule initial)
  from ri_input_surface_plug_split[OF ctx sub whole] obtain N B where
    n: "ri_input_surface A ?L N" and eq: "?M = N+B"
    by (elim exE conjE)
  have nn: "N = {#ri_public_input A f#}"
    by (rule ri_sync_input_surface[THEN iffD1], rule n)
  have member: "ri_public_input A f \<in># N+B" unfolding nn by simp
  have singleton: "ri_public_input A f \<in># ?M"
    by (fact member[unfolded eq[symmetric]])
  have exact: "ri_public_input A f = Some e" using singleton by simp
  show ?thesis by (rule ri_public_input_some[OF exact])
qed

lemma ri_one_shot_exact_exposure:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_red k G T (ri_one_shot subj z os e x c s) Q"
    and sub: "A \<subseteq> dom G" and ea: "ri_input_names e \<subseteq> A"
  obtains C H U y P rs u D R B where
    "ri_act_wf G T C H U"
    "ri_sc G T (ri_one_shot subj z os e x c s)
       (ri_act_plug C (RIPPar (ri_provider_list e u rs) (RIPVIn e y P)))"
    "ri_provider_enum k e rs" "ri_payload_resources H U k e u"
    "ri_input_dim H e D" "y \<notin> dom U"
    "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k e u)) P R"
    "ri_sc G T (ri_act_plug C R) Q"
    "mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os) =
     mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho e r)) (ri_closed_eval (u r))) rs) + B"
proof -
  from r sub obtain C H U f y P rs u D R B where
    ctx: "ri_act_wf G T C H U"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s)
        (ri_act_plug C (RIPPar (ri_provider_list f u rs) (RIPVIn f y P)))"
    and en: "ri_provider_enum k f rs" and pay: "ri_payload_resources H U k f u"
    and dim: "ri_input_dim H f D" and fresh: "y \<notin> dom U"
    and recv: "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k f u)) P R"
    and post: "ri_sc G T (ri_act_plug C R) Q"
    and eq: "mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os) =
       mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho f r)) (ri_closed_eval (u r))) rs) + B"
    by (rule ri_one_shot_first_exposure)
  have same: "f = e" by (rule ri_one_shot_input_identity[OF sub ea ctx pre])
  show thesis
    by (rule that, rule ctx, rule pre[unfolded same], rule en[unfolded same],
        rule pay[unfolded same], rule dim[unfolded same], rule fresh,
        rule recv[unfolded same], rule post, rule eq[unfolded same])
qed


section \<open>Actual Test Aggregate\<close>

(* Source theory: RI_Actual_Test_Aggregate (v1.1.0). Original body follows. *)

text \<open>Actual exposed provider expressions may differ syntactically
  from the original literals, even containing cancelled free variables.
  Evaluation at one valuation suffices to reflect a true equality guard;
  no unjustified syntactic closedness claim is made.\<close>
lemma ri_eval_payload_cong_int:
  fixes p :: "('r,int) ri_expr" and u v :: "'r \<Rightarrow> ri_value_expression"
    and w :: "ri_vvar \<Rightarrow> real"
  assumes ag: "\<And>r. r \<in> ri_expr_vars p \<Longrightarrow> ri_eval w (u r) = ri_eval w (v r)"
  shows "ri_eval w (ri_subst_expr u of_int p) = ri_eval w (ri_subst_expr v of_int p)"
  using ag by (induction p) (auto simp: ri_eval.simps ri_subst_expr.simps ri_expr_vars.simps)

lemma ri_actual_aggregate_eval:
  fixes z :: "ri_role set \<Rightarrow> int" and u :: "ri_role set \<Rightarrow> ri_value_expression"
  assumes ev: "\<forall>r\<in>ri_resources k e. ri_closed_eval (u r) = of_int (z r)"
  shows "ri_closed_eval (ri_aggregate k e u) = of_int (ri_eval z (ri_res_expr k e))"
proof -
  let ?v = "\<lambda>r. RI_C (of_int (z r)) :: ri_value_expression"
  have same: "ri_closed_eval (ri_aggregate k e u) = ri_closed_eval (ri_aggregate k e ?v)"
    unfolding ri_closed_eval_def ri_aggregate_polynomial
  proof (rule ri_eval_payload_cong_int)
    fix r assume r: "r \<in> ri_expr_vars (ri_res_expr k e)"
    have mem: "r \<in> ri_resources k e" by (fact r[unfolded ri_res_vars])
    have point: "ri_closed_eval (u r) = of_int (z r)" by (rule bspec[OF ev mem])
    show "ri_eval (\<lambda>_. 0) (u r) = ri_eval (\<lambda>_. 0) (?v r)"
      using point by (simp only: ri_closed_eval_def ri_eval.simps)
  qed
  show ?thesis by (rule trans, rule same, rule ri_integer_aggregate_eval)
qed

text \<open>Combined certificate for an arbitrary actual first step. Both
  invariants refer to the same C,H,U,y,P,rs,u,D,R, not two independently
  chosen exposures. The original input and the actual aggregate are now
  tied to an injection into the original provider identifiers.\<close>
lemma ri_one_shot_matched_exposure:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_red k G T (ri_one_shot subj z os e x c s) Q"
    and sub: "A \<subseteq> dom G" and ea: "ri_input_names e \<subseteq> A"
    and ds: "distinct os" and pub: "\<forall>j\<in>set os. subj j \<in> A"
  obtains C H U y P rs u D R i where
    "ri_act_wf G T C H U"
    "ri_sc G T (ri_one_shot subj z os e x c s)
      (ri_act_plug C (RIPPar (ri_provider_list e u rs) (RIPVIn e y P)))"
    "ri_provider_enum k e rs" "ri_payload_resources H U k e u"
    "ri_input_dim H e D" "y \<notin> dom U"
    "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k e u)) P R"
    "ri_sc G T (ri_act_plug C R) Q"
    "inj_on i (ri_resources k e)" "i ` ri_resources k e \<subseteq> set os"
    "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    "\<forall>r\<in>ri_resources k e. ri_closed_eval (u r) = of_int (z (i r))"
    "ri_closed_eval (ri_aggregate k e u) = of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
proof -
  from r sub ea obtain C H U y P rs u D R B where
    ctx: "ri_act_wf G T C H U"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s)
      (ri_act_plug C (RIPPar (ri_provider_list e u rs) (RIPVIn e y P)))"
    and en: "ri_provider_enum k e rs" and pay: "ri_payload_resources H U k e u"
    and dim: "ri_input_dim H e D" and fresh: "y \<notin> dom U"
    and recv: "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k e u)) P R"
    and post: "ri_sc G T (ri_act_plug C R) Q"
    and eq: "mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os) =
     mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho e r)) (ri_closed_eval (u r))) rs) + B"
    by (rule ri_one_shot_exact_exposure)
  from ri_exposed_provider_matching[OF en ds pub eq] obtain i where
    inj: "inj_on i (ri_resources k e)" and img: "i ` ri_resources k e \<subseteq> set os"
    and both: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r \<and>
      ri_closed_eval (u r) = of_int (z (i r))" by (elim exE conjE)
  have inc: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    by (rule ballI, rule bspec[OF both, THEN conjunct1], assumption)
  have val: "\<forall>r\<in>ri_resources k e. ri_closed_eval (u r) = of_int (z (i r))"
    by (rule ballI, rule bspec[OF both, THEN conjunct2], assumption)
  have val0: "\<forall>r\<in>ri_resources k e. ri_closed_eval (u r) = of_int ((z \<circ> i) r)"
    by (simp only: comp_apply, fact val)
  have agg: "ri_closed_eval (ri_aggregate k e u) = of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
    by (rule ri_actual_aggregate_eval[where z="z \<circ> i"], rule val0)
  show thesis by (rule that, rule ctx, rule pre, rule en, rule pay, rule dim, rule fresh,
      rule recv, rule post, rule inj, rule img, rule inc, rule val, rule agg)
qed

lemma ri_true_guard_zero_reflection:
  assumes ft: "finite (dom T)"
    and tr: "ri_vverdict T (ri_veq_atom v (RI_C (of_int c))) = RITrue"
  shows "ri_closed_eval v = of_int c"
proof -
  let ?t = "\<lambda>x::ri_vvar. RI_C (0::real)"
  have all: "\<forall>t. ri_typed_vsubst T Map.empty t \<longrightarrow>
      ri_vsat t (ri_veq_atom v (RI_C (of_int c)))"
    by (rule ri_vverdict_true_iff[THEN iffD1], rule tr)
  have typed: "ri_typed_vsubst T Map.empty ?t" by (rule ri_literal_closing[OF ft])
  note point = all[THEN spec[where x="?t"]]
  have sat: "ri_vsat ?t (ri_veq_atom v (RI_C (of_int c)))"
    by (rule mp[OF point typed])
  have truth: "ri_vtruth (\<lambda>_. 0) (ri_veq_atom v (RI_C (of_int c)))"
    by (fact sat[unfolded ri_literal_sat])
  show ?thesis using truth
    by (simp only: ri_vtruth_def ri_guard_eval.simps ri_vatom_truth.simps if_False ri_eval.simps ri_closed_eval_def)
qed

text \<open>For the actual payload and matching, a true canonical guard
  already implies the original test model. The remaining obligation is
  to derive this guard's truth from an arbitrary successful suffix.\<close>
lemma ri_actual_guard_reflects_model:
  fixes z :: "'idx \<Rightarrow> int"
  assumes inj: "inj_on i (ri_resources k e)" and img: "i ` ri_resources k e \<subseteq> Os"
    and inc: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    and agg: "ri_closed_eval (ri_aggregate k e u) = of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
    and ft: "finite (dom T)"
    and tr: "ri_vverdict T (ri_veq_atom (ri_aggregate k e u) (RI_C (of_int c))) = RITrue"
  shows "ri_input_models k e Os subj z c"
proof -
  have ev: "ri_closed_eval (ri_aggregate k e u) = of_int c"
    by (rule ri_true_guard_zero_reflection[OF ft tr])
  have eq: "of_int (ri_eval (z \<circ> i) (ri_res_expr k e)) = (of_int c :: real)"
    by (rule trans[OF agg[symmetric] ev])
  have result: "ri_eval (z \<circ> i) (ri_res_expr k e) = c" using eq by simp
  show ?thesis by (rule ri_pres_modelsI[where i=i], rule inj, rule img, rule inc, rule result)
qed

text \<open>Transport of the canonical continuation across the actual
  receive substitution. This is a local SC-transport result, not an
  assertion that arbitrary source SC has already supplied its premise.\<close>
lemma ri_actual_receiver_sc:
  assumes sc: "ri_sc H (U(y := Some D)) P
      (RIPVGuard (ri_veq_atom (RI_X y) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
    and recv: "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := v)) P R"
    and fh: "finite (dom H)" and fu: "finite (dom U)" and fresh: "y \<notin> dom U"
    and adm: "ri_value_adm U v D" and suc: "H s = Some (RIValueKind E)"
  shows "ri_sc H U R (RIPVGuard (ri_veq_atom v (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
proof -
  have canonical: "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := v))
      (RIPVGuard (ri_veq_atom (RI_X y) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))
      (RIPVGuard (ri_veq_atom v (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
    by (rule ri_test_guard_subst[OF fh fu fresh adm suc])
  show ?thesis by (rule ri_sc_subst[OF sc recv canonical])
qed

lemma ri_actual_aggregate_closed_empty:
  assumes ctx: "ri_act_wf G (Map.empty :: 'd::{fs,ab_group_add} ri_vctx) C H U"
    and dim: "ri_input_dim H e D" and pay: "ri_payload_resources H U k e u"
  shows "ri_expr_vars (ri_aggregate k e u) = {}"
proof -
  have adm: "ri_value_adm U (ri_aggregate k e u) D"
    by (rule ri_aggregate_adm[OF dim pay])
  have sub: "ri_expr_vars (ri_aggregate k e u) \<subseteq> dom U"
    by (rule ri_value_vars_declared[OF adm])
  have empty: "U = Map.empty" by (rule ri_act_same_values[OF ctx, symmetric])
  show ?thesis using sub unfolding empty by simp
qed

lemma ri_actual_receiver_sc_from_exposure:
  assumes ctx: "ri_act_wf G T C H U"
    and dim: "ri_input_dim H e D" and pay: "ri_payload_resources H U k e u"
    and fresh: "y \<notin> dom U" and suc: "G s = Some (RIValueKind E)"
    and sc: "ri_sc H (U(y := Some D)) P
      (RIPVGuard (ri_veq_atom (RI_X y) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
    and recv: "ri_proc_subst H (U(y := Some D)) H U id
      (RI_X(y := ri_aggregate k e u)) P R"
  shows "ri_sc H U R (RIPVGuard (ri_veq_atom (ri_aggregate k e u) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
proof -
  note fin = ri_act_hole_finite[OF ctx]
  have hs: "H s = Some (RIValueKind E)"
    by (rule ri_ctx_extends_at, rule ri_act_name_extension[OF ctx], rule suc)
  have adm: "ri_value_adm U (ri_aggregate k e u) D"
    by (rule ri_aggregate_adm[OF dim pay])
  show ?thesis by (rule ri_actual_receiver_sc, rule sc, rule recv,
      rule fin[THEN conjunct1], rule fin[THEN conjunct2], rule fresh, rule adm, rule hs)
qed

end
