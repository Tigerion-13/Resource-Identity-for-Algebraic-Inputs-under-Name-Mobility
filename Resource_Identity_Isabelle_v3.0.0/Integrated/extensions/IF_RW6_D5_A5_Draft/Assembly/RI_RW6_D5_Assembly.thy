theory RI_RW6_D5_Assembly
  imports "RI_RW6_D5_Chain.RI_RW6_D5_Chain"
begin

text \<open>Lift local derivations to the actual parent inputs. No invocation of
  occurrence completeness is permitted; A6 must supply the local derivations.\<close>

lemma rw5_flat_local_eq:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim"
    and e :: ri_input and b :: bool
    and Q :: "(bool list \<times> ri_input) \<Rightarrow> ri_input"
  assumes ty: "ri_input_dim G e D"
    and eqs: "\<forall>z\<in>set (rw4_flat b e). \<exists>A. rw6_eq G (snd z) (Q z) A"
  shows "rw6_eq G e (rw4_list_input b (map Q (rw4_flat b e))) D"
proof -
  let ?xs = "rw4_flat b e"
  let ?L = "rw4_list_input b (map snd ?xs)"
  let ?R = "rw4_list_input b (map Q ?xs)"
  have flat: "rw6_eq G e ?L D" by (rule rw4_flatten_eq[where b=b, OF ty])
  have lt: "ri_input_dim G ?L D" by (rule conjunct2[OF rw6_eq_typed[OF flat]])
  have ne: "?xs \<noteq> []" by (rule rw4_flat_nonempty)
  have step: "rw6_eq G ?L ?R D"
  proof (rule rw5_index_list_cong[where G=G and D=D and b=b and P=snd and Q=Q and xs="?xs"])
    show "?xs \<noteq> []" by (fact ne)
    show "ri_input_dim G ?L D" by (fact lt)
    show "\<forall>z\<in>set ?xs. \<exists>A. rw6_eq G (snd z) (Q z) A" by (fact eqs)
  qed
  show ?thesis by (rule rw6_eq.Trans[OF flat step])
qed

lemma rw5_aligned_sum_assembly:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim" and e f :: ri_input
    and k :: "(bool list \<times> ri_input) \<Rightarrow> (bool list \<times> ri_input)"
  assumes te: "ri_input_dim G e D" and tf: "ri_input_dim G f D"
    and bij: "bij_betw k (set (rw4_flat True e)) (set (rw4_flat True f))"
    and eqs: "\<forall>z\<in>set (rw4_flat True e). \<exists>A. rw6_eq G (snd z) (snd (k z)) A"
  shows "rw6_eq G e f D"
proof -
  let ?xs = "rw4_flat True e"
  let ?Q = "\<lambda>z. snd (k z)"
  let ?R = "rw4_list_input True (map ?Q ?xs)"
  have step: "rw6_eq G e ?R D"
  proof (rule rw5_flat_local_eq[where G=G and D=D and e=e and b=True and Q="?Q"])
    show "ri_input_dim G e D" by (fact te)
    show "\<forall>z\<in>set ?xs. \<exists>A. rw6_eq G (snd z) (?Q z) A" by (fact eqs)
  qed
  have reorder: "rw6_eq G f (rw4_list_input True (map snd (map k ?xs))) D"
  proof (rule rw5_reorder_target[where G=G and D=D and e=e and f=f and k=k and b=True])
    show "bij_betw k (set ?xs) (set (rw4_flat True f))" by (fact bij)
    show "ri_input_dim G f D" by (fact tf)
  qed
  have mapped: "map snd (map k ?xs) = map ?Q ?xs" by (simp only: map_map comp_def)
  have reverse_eq: "rw6_eq G ?R f D" by (rule rw6_eq.Sym[OF reorder[unfolded mapped]])
  show ?thesis by (rule rw6_eq.Trans[OF step reverse_eq])
qed

lemma rw5_aligned_product_assembly:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim" and e f :: ri_input
    and k :: "(bool list \<times> ri_input) \<Rightarrow> (bool list \<times> ri_input)"
    and eps :: "(bool list \<times> ri_input) \<Rightarrow> int"
  assumes te: "ri_input_dim G e D" and tf: "ri_input_dim G f D"
    and bij: "bij_betw k (set (rw4_flat False e)) (set (rw4_flat False f))"
    and unit: "\<forall>z\<in>set (rw4_flat False e). eps z=1 \<or> eps z= -1"
    and even: "(\<Prod>z\<in>set (rw4_flat False e). eps z)=1"
    and eqs: "\<forall>z\<in>set (rw4_flat False e). \<exists>A.
         rw6_eq G (snd z) (rw4_sign (eps z= -1) (snd (k z))) A"
  shows "rw6_eq G e f D"
proof -
  let ?xs = "rw4_flat False e"
  let ?Q = "\<lambda>z. snd (k z)"
  let ?S = "\<lambda>z. rw4_sign (eps z= -1) (?Q z)"
  let ?R = "rw4_list_input False (map ?Q ?xs)"
  let ?T = "rw4_list_input False (map ?S ?xs)"
  have step: "rw6_eq G e ?T D"
  proof (rule rw5_flat_local_eq[where G=G and D=D and e=e and b=False and Q="?S"])
    show "ri_input_dim G e D" by (fact te)
    show "\<forall>z\<in>set ?xs. \<exists>A. rw6_eq G (snd z) (?S z) A" by (fact eqs)
  qed
  have reorder: "rw6_eq G f (rw4_list_input False (map snd (map k ?xs))) D"
  proof (rule rw5_reorder_target[where G=G and D=D and e=e and f=f and k=k and b=False])
    show "bij_betw k (set ?xs) (set (rw4_flat False f))" by (fact bij)
    show "ri_input_dim G f D" by (fact tf)
  qed
  have mapped: "map snd (map k ?xs) = map ?Q ?xs" by (simp only: map_map comp_def)
  have target: "rw6_eq G f ?R D" by (fact reorder[unfolded mapped])
  have rt: "ri_input_dim G ?R D" by (rule conjunct2[OF rw6_eq_typed[OF target]])
  have ne: "?xs \<noteq> []" by (rule rw4_flat_nonempty)
  have dist: "distinct ?xs" by (rule rw5_flat_distinct)
  have cancel: "rw6_eq G ?T ?R D"
  proof (rule rw5_index_list_even_signs[where G=G and D=D and Q="?Q" and xs="?xs" and eps=eps])
    show "?xs \<noteq> []" by (fact ne)
    show "distinct ?xs" by (fact dist)
    show "\<forall>z\<in>set ?xs. eps z=1 \<or> eps z= -1" by (fact unit)
    show "(\<Prod>z\<in>set ?xs. eps z)=1" by (fact even)
    show "ri_input_dim G ?R D" by (fact rt)
  qed
  have joined: "rw6_eq G e ?R D" by (rule rw6_eq.Trans[OF step cancel])
  have reverse_eq: "rw6_eq G ?R f D" by (rule rw6_eq.Sym[OF target])
  show ?thesis by (rule rw6_eq.Trans[OF joined reverse_eq])
qed

end
