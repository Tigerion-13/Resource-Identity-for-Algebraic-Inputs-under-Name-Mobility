theory DIM2_Process_Substitution_Checks
  imports DIM2_Static_Checks RI_Process_Substitution_Typing
begin

text \<open>Replay the original process typing, scope, and substitution facts.
  This stage stops at existence and typing, before uniqueness and composition.
  No result-typing premise is added to the original substitution relation.\<close>

lemmas dim2_process_replay = ri_proc_wf_finite ri_proc_wf_perm_forward
  ri_proc_wf_perm_iff ri_proc_wf_support ri_proc_wf_names ri_proc_wf_vars
  ri_proc_subst_source ri_proc_subst_target ri_proc_subst_total
  ri_proc_subst_total_typed ri_proc_name_receive ri_proc_value_receive
  ri_name_receive_map ri_value_receive_map ri_proc_nin_alpha ri_proc_vin_alpha

text \<open>Specialize the actual nominal process and substitution calculus
  to the one-element semantic grade carrier. All grade quantification in
  this specialization is over the singleton, not a subset of a larger group.\<close>

lemma dim2_empty_process_subst_total:
  fixes G H :: "dim2_empty_grade ri_nctx"
    and T U :: "dim2_empty_grade ri_vctx"
    and P :: "dim2_empty_grade ri_proc"
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "\<exists>Q. ri_proc_subst G T H U g s P Q \<and> ri_proc_wf H U Q"
  by (rule ri_proc_subst_total_typed; rule wf pair)

lemma dim2_empty_value_lookup:
  fixes T :: "dim2_empty_grade ri_vctx"
  assumes "T x = Some D"
  shows "D = ri_dim_one"
  by (rule dim2_empty_dim_all)

lemma dim2_empty_private_annotation:
  fixes P :: "dim2_empty_grade ri_proc"
  shows "RIPNew a K P = RIPNew a RINameKind P \<or>
    RIPNew a K P = RIPNew a (RIValueKind ri_dim_one) P"
proof -
  have k: "K = RINameKind \<or> K = RIValueKind ri_dim_one"
    by (rule dim2_empty_kind_all)
  from k show ?thesis by (elim disjE) simp_all
qed

text \<open>A name-receiving map can merge a fresh binder with an already
  declared name. This is not an injective renaming requirement.\<close>
lemma dim2_receive_map_noninjective:
  fixes G :: "'d ri_nctx"
  assumes fin: "finite (dom G)" and fr: "a \<notin> dom G" and dec: "G b = Some K"
  shows "ri_typed_map (G(a := Some K)) G (id(a := b)) \<and>
    \<not> inj_on (id(a := b)) (dom (G(a := Some K)))"
proof -
  have ne: "a \<noteq> b" using fr dec by (auto simp: dom_def)
  have aa: "a \<in> dom (G(a := Some K))" by simp
  have bb: "b \<in> dom (G(a := Some K))" using dec by (auto simp: dom_def)
  have eq: "(id(a := b)) a = (id(a := b)) b" by simp
  have notinj: "\<not> inj_on (id(a := b)) (dom (G(a := Some K)))"
  proof
    assume inj: "inj_on (id(a := b)) (dom (G(a := Some K)))"
    have "a = b" by (rule inj_onD[OF inj eq aa bb])
    with ne show False by contradiction
  qed
  have m: "ri_typed_map (G(a := Some K)) G (id(a := b))"
  proof (rule ri_name_receive_map[where G=G and a=a and b=b and K=K])
    show "finite (dom G)" by (rule fin)
    show "a \<notin> dom G" by (rule fr)
    show "G b = Some K" by (rule dec)
  qed
  show ?thesis by (rule conjI[OF m notinj])
qed

declare [[show_sorts = true]]
thm dim2_process_replay

ML \<open>
  val dim2_b1b_facts = @{thms dim2_process_replay dim2_empty_process_subst_total
    dim2_empty_value_lookup dim2_empty_private_annotation dim2_receive_map_noninjective};
  val dim2_b1b_oracles = Thm_Deps.all_oracles dim2_b1b_facts;
  val _ = if null dim2_b1b_oracles then
    writeln ("DIM2 B1b selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_b1b_facts))
    else error "DIM2 B1b selected-fact oracle audit failed";
\<close>

end
