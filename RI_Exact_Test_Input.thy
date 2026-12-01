theory RI_Exact_Test_Input
  imports RI_Public_Input_SC
begin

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
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::fs ri_nctx"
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
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::fs ri_nctx"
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

end
