theory RI_RW6_D5_Descent
  imports "RI_RW6_D5_Assembly.RI_RW6_D5_Assembly"
begin

text \<open>All induction hypotheses in this theory are explicit conditional
  premises, on strictly fewer roles, not assumptions of global completeness.
  The actual factor addresses are retained throughout.\<close>

lemma rw5_large_factor_smaller:
  fixes b :: bool and e :: ri_input and z :: "bool list \<times> ri_input"
  assumes many: "1 < length (rw4_flat b e)"
    and mem: "z \<in> set (rw4_flat b e)"
  shows "card (ri_roles (snd z)) < card (ri_roles e)"
proof -
  let ?ps = "map fst (rw4_flat b e)"
  have distinct_paths: "distinct ?ps" by (rule rw4_flat_distinct_paths)
  have size_paths: "card (set ?ps) = length ?ps"
    by (rule distinct_card[OF distinct_paths])
  have len_paths: "length ?ps = length (rw4_flat b e)" by (rule length_map)
  have large_paths: "1 < card (set ?ps)" unfolding size_paths len_paths by (fact many)
  have witness: "\<exists>w\<in>set (rw4_flat b e). fst z \<noteq> fst w"
  proof (rule ccontr)
    assume not_witness: "\<not> (\<exists>w\<in>set (rw4_flat b e). fst z \<noteq> fst w)"
    have sub: "set ?ps \<subseteq> {fst z}"
    proof (rule subsetI)
      fix r assume rmem: "r \<in> set ?ps"
      have rimage: "r \<in> fst ` set (rw4_flat b e)" using rmem by (simp only: set_map)
      from rimage obtain v where vmem: "v \<in> set (rw4_flat b e)" and rv: "r = fst v"
        by (elim imageE) (rule that; assumption)
      have same: "fst z = fst v"
      proof (rule ccontr)
        assume different: "fst z \<noteq> fst v"
        have exists_w: "\<exists>w\<in>set (rw4_flat b e). fst z \<noteq> fst w"
          by (rule bexI[where x=v], fact different, fact vmem)
        show False by (rule notE[OF not_witness exists_w])
      qed
      show "r \<in> {fst z}" unfolding rv same by (rule singletonI)
    qed
    have bound: "card (set ?ps) \<le> card {fst z}"
    proof (rule card_mono)
      show "finite {fst z}" by simp
      show "set ?ps \<subseteq> {fst z}" by (fact sub)
    qed
    have small_paths: "card (set ?ps) \<le> 1" using bound by simp
    from small_paths large_paths show False by arith
  qed
  from witness obtain w where wmem: "w \<in> set (rw4_flat b e)" and diff: "fst z \<noteq> fst w"
    by (elim bexE) (rule that; assumption)
  obtain p t where zp: "z=(p,t)" by (rule that[of "fst z" "snd z"]) (cases z, simp)
  obtain q u where wq: "w=(q,u)" by (rule that[of "fst w" "snd w"]) (cases w, simp)
  have pt: "(p,t) \<in> set (rw4_flat b e)" by (fact mem[unfolded zp])
  have qu: "(q,u) \<in> set (rw4_flat b e)" by (fact wmem[unfolded wq])
  have pq: "p \<noteq> q" by (fact diff[unfolded zp wq fst_conv])
  show ?thesis unfolding zp snd_conv by (rule rw4_factor_smaller[OF pt qu pq])
qed

lemma rw5_matched_local_descent:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim"
    and e f :: ri_input and b c :: bool
    and z w :: "bool list \<times> ri_input"
  assumes te: "ri_input_dim G e D" and tf: "ri_input_dim G f D"
    and many: "1 < length (rw4_flat b e)"
    and mem: "z \<in> set (rw4_flat b e)"
    and target: "w \<in> set (rw4_flat b f)"
    and iso: "rw3_role_iso (snd z) (rw4_sign c (snd w))"
    and smaller: "\<And>t u A. card (ri_roles t) < card (ri_roles e) \<Longrightarrow>
      ri_input_dim G t A \<Longrightarrow> ri_input_dim G u A \<Longrightarrow>
      rw3_role_iso t u \<Longrightarrow> rw6_eq G t u A"
  shows "\<exists>A. rw6_eq G (snd z) (rw4_sign c (snd w)) A"
proof -
  obtain A :: "'g ri_dim" where tz: "ri_input_dim G (snd z) A"
    and uw: "ri_input_dim G (snd w) A"
    and sw: "ri_input_dim G (rw4_sign c (snd w)) A"
    and ad: "b \<longrightarrow> A=D \<and> A=D"
  proof (rule rw5_matched_factor_grade[where G=G and D=D and E=D and c=c and b=b
        and z=z and w=w and e=e and f=f])
    show "ri_input_dim G e D" by (fact te)
    show "ri_input_dim G f D" by (fact tf)
    show "z \<in> set (rw4_flat b e)" by (fact mem)
    show "w \<in> set (rw4_flat b f)" by (fact target)
    show "rw3_role_iso (snd z) (rw4_sign c (snd w))" by (fact iso)
  qed (rule that; assumption)
  have lt: "card (ri_roles (snd z)) < card (ri_roles e)"
    by (rule rw5_large_factor_smaller[where b=b, OF many mem])
  have derived: "rw6_eq G (snd z) (rw4_sign c (snd w)) A"
    by (rule smaller[OF lt tz sw iso])
  show ?thesis by (rule exI[where x=A], fact derived)
qed

lemma rw5_nnf_composite_step:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim"
    and e f :: ri_input and b :: bool
  assumes te: "ri_input_dim G e D" and tf: "ri_input_dim G f D"
    and en: "rw3_nnf e" and fnnf: "rw3_nnf f"
    and iso: "rw3_role_iso e f"
    and many: "1 < length (rw4_flat b e)"
    and smaller: "\<And>t u A. card (ri_roles t) < card (ri_roles e) \<Longrightarrow>
      ri_input_dim G t A \<Longrightarrow> ri_input_dim G u A \<Longrightarrow>
      rw3_role_iso t u \<Longrightarrow> rw6_eq G t u A"
  shows "rw6_eq G e f D"
proof -
  obtain h :: "bool list \<Rightarrow> bool list" where hb: "bij_betw h (ri_roles e) (ri_roles f)"
    and inc: "\<forall>r\<in>ri_roles e. ri_incidence f (h r)=ri_incidence e r"
    and poly_eq: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
    using iso unfolding ri_pres_iso_def by (elim exE conjE) (rule that; assumption)
  have hinj: "inj_on h (ri_roles e)" by (rule conjunct1[OF hb[unfolded bij_betw_def]])
  obtain k :: "(bool list \<times> ri_input) \<Rightarrow> (bool list \<times> ri_input)"
    where kb: "bij_betw k (set (rw4_flat b e)) (set (rw4_flat b f))"
    and align: "\<forall>z\<in>set (rw4_flat b e). h ` rw5_block z = rw5_block (k z)"
    by (rule rw5_aligned_factor_bij[where e=e and f=f and h=h and b=b, OF en fnnf hinj poly_eq])
      (rule that; assumption)
  have image_eq: "k ` set (rw4_flat b e) = set (rw4_flat b f)"
    by (rule conjunct2[OF kb[unfolded bij_betw_def]])
  have target_mem: "k z \<in> set (rw4_flat b f)" if mem: "z \<in> set (rw4_flat b e)" for z
  proof -
    have hit: "k z \<in> k ` set (rw4_flat b e)" by (rule imageI[OF mem])
    show ?thesis by (fact hit[unfolded image_eq])
  qed
  have local_derivation: "\<exists>A. rw6_eq G (snd z) (rw4_sign c (snd (k z))) A"
    if mem: "z \<in> set (rw4_flat b e)" and local_iso: "rw3_role_iso (snd z) (rw4_sign c (snd (k z)))"
    for z :: "bool list \<times> ri_input" and c :: bool
  proof (rule rw5_matched_local_descent[where G=G and D=D and e=e and f=f and b=b and c=c and z=z and w="k z"])
    show "ri_input_dim G e D" by (fact te)
    show "ri_input_dim G f D" by (fact tf)
    show "1 < length (rw4_flat b e)" by (fact many)
    show "z \<in> set (rw4_flat b e)" by (fact mem)
    show "k z \<in> set (rw4_flat b f)" by (rule target_mem[OF mem])
    show "rw3_role_iso (snd z) (rw4_sign c (snd (k z)))" by (fact local_iso)
    fix t u :: ri_input and A :: "'g ri_dim"
    assume lt: "card (ri_roles t) < card (ri_roles e)" and tt: "ri_input_dim G t A"
      and ut: "ri_input_dim G u A" and tu: "rw3_role_iso t u"
    show "rw6_eq G t u A" by (rule smaller[OF lt tt ut tu])
  qed
  show ?thesis
  proof (cases b)
    case True
    have sum_bij: "bij_betw k (set (rw4_flat True e)) (set (rw4_flat True f))" using kb by (simp only: True)
    have sum_align: "\<forall>z\<in>set (rw4_flat True e). h ` rw5_block z = rw5_block (k z)" using align by (simp only: True)
    have eqs: "\<forall>z\<in>set (rw4_flat True e). \<exists>A. rw6_eq G (snd z) (snd (k z)) A"
    proof (rule ballI)
      fix z assume zm: "z \<in> set (rw4_flat True e)"
      have liso: "rw3_role_iso (snd z) (snd (k z))"
      proof (rule rw5_aligned_sum_local[where e=e and f=f and h=h and k=k and z=z])
        show "bij_betw k (set (rw4_flat True e)) (set (rw4_flat True f))" by (fact sum_bij)
        show "\<forall>z\<in>set (rw4_flat True e). h ` rw5_block z = rw5_block (k z)" by (fact sum_align)
        show "inj_on h (ri_roles e)" by (fact hinj)
        show "\<forall>r\<in>ri_roles e. ri_incidence f (h r)=ri_incidence e r" by (fact inc)
        show "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)" by (fact poly_eq)
        show "z \<in> set (rw4_flat True e)" by (fact zm)
      qed
      have zmb: "z \<in> set (rw4_flat b e)" using zm by (simp only: True)
      have siso: "rw3_role_iso (snd z) (rw4_sign False (snd (k z)))"
        unfolding rw4_sign.simps by (fact liso)
      have derived: "\<exists>A. rw6_eq G (snd z) (rw4_sign False (snd (k z))) A"
        by (rule local_derivation[where z=z and c=False, OF zmb siso])
      show "\<exists>A. rw6_eq G (snd z) (snd (k z)) A" by (fact derived[unfolded rw4_sign.simps])
    qed
    show ?thesis
    proof (rule rw5_aligned_sum_assembly[where G=G and D=D and e=e and f=f and k=k])
      show "ri_input_dim G e D" by (fact te)
      show "ri_input_dim G f D" by (fact tf)
      show "bij_betw k (set (rw4_flat True e)) (set (rw4_flat True f))" by (fact sum_bij)
      show "\<forall>z\<in>set (rw4_flat True e). \<exists>A. rw6_eq G (snd z) (snd (k z)) A" by (fact eqs)
    qed
  next
    case False
    have mul_bij: "bij_betw k (set (rw4_flat False e)) (set (rw4_flat False f))" using kb by (simp only: False)
    have mul_align: "\<forall>z\<in>set (rw4_flat False e). h ` rw5_block z = rw5_block (k z)" using align by (simp only: False)
    obtain eps :: "(bool list \<times> ri_input) \<Rightarrow> int" where
      unit: "\<forall>z\<in>set (rw4_flat False e). eps z=1 \<or> eps z= -1"
      and parity: "(\<Prod>z\<in>set (rw4_flat False e). eps z)=1"
      and local_isos: "\<forall>z\<in>set (rw4_flat False e). rw3_role_iso (snd z) (rw4_sign (eps z= -1) (snd (k z)))"
      by (rule rw5_aligned_product_local[where e=e and f=f and h=h and k=k, OF mul_bij mul_align hinj inc poly_eq])
        (rule that; assumption)
    have eqs: "\<forall>z\<in>set (rw4_flat False e). \<exists>A. rw6_eq G (snd z) (rw4_sign (eps z= -1) (snd (k z))) A"
    proof (rule ballI)
      fix z assume zm: "z \<in> set (rw4_flat False e)"
      have zmb: "z \<in> set (rw4_flat b e)" using zm by (simp only: False)
      have liso: "rw3_role_iso (snd z) (rw4_sign (eps z= -1) (snd (k z)))" by (rule bspec[OF local_isos zm])
      show "\<exists>A. rw6_eq G (snd z) (rw4_sign (eps z= -1) (snd (k z))) A"
        by (rule local_derivation[where z=z and c="eps z= -1", OF zmb liso])
    qed
    show ?thesis
    proof (rule rw5_aligned_product_assembly[where G=G and D=D and e=e and f=f and k=k and eps=eps])
      show "ri_input_dim G e D" by (fact te)
      show "ri_input_dim G f D" by (fact tf)
      show "bij_betw k (set (rw4_flat False e)) (set (rw4_flat False f))" by (fact mul_bij)
      show "\<forall>z\<in>set (rw4_flat False e). eps z=1 \<or> eps z= -1" by (fact unit)
      show "(\<Prod>z\<in>set (rw4_flat False e). eps z)=1" by (fact parity)
      show "\<forall>z\<in>set (rw4_flat False e). \<exists>A. rw6_eq G (snd z) (rw4_sign (eps z= -1) (snd (k z))) A" by (fact eqs)
    qed
  qed
qed

end
