theory RI_RW6_D5_Ordering
  imports "RI_RW6_D5_Matching.RI_RW6_D5_Matching"
begin

text \<open>Order actual path-tagged factors, not their possibly repeated input
  values. Projection to input values happens only after multiset equality.\<close>

lemma rw5_flat_distinct: "distinct (rw4_flat b e)"
  using rw4_flat_distinct_paths[of b e] by (simp add: distinct_map)

lemma rw5_factor_order:
  assumes bij: "bij_betw k (set (rw4_flat b e)) (set (rw4_flat b f))"
  shows "mset (map k (rw4_flat b e)) = mset (rw4_flat b f)"
proof -
  let ?xs = "rw4_flat b e"
  let ?ys = "rw4_flat b f"
  have inj: "inj_on k (set ?xs)"
    by (rule conjunct1[OF bij[unfolded bij_betw_def]])
  have img: "k ` set ?xs = set ?ys"
    by (rule conjunct2[OF bij[unfolded bij_betw_def]])
  have dx: "distinct ?xs" by (rule rw5_flat_distinct)
  have dm: "distinct (map k ?xs)" using dx inj by (simp add: distinct_map)
  have dy: "distinct ?ys" by (rule rw5_flat_distinct)
  have sets: "set (map k ?xs) = set ?ys" by (simp only: set_map img)
  show ?thesis by (rule iffD1[OF set_eq_iff_mset_eq_distinct[OF dm dy] sets])
qed

lemma rw5_aligned_order:
  assumes e: "rw3_nnf e" and f: "rw3_nnf f"
    and inj: "inj_on h (ri_roles e)"
    and eq: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
  obtains k where
    "bij_betw k (set (rw4_flat b e)) (set (rw4_flat b f))"
    "\<forall>z\<in>set (rw4_flat b e). h ` rw5_block z = rw5_block (k z)"
    "mset (map k (rw4_flat b e)) = mset (rw4_flat b f)"
    "length (rw4_flat b e) = length (rw4_flat b f)"
proof -
  obtain k where bij: "bij_betw k (set (rw4_flat b e)) (set (rw4_flat b f))"
    and align: "\<forall>z\<in>set (rw4_flat b e). h ` rw5_block z = rw5_block (k z)"
    by (rule rw5_aligned_factor_bij[where b=b, OF e f inj eq]) (rule that; assumption)
  have ms: "mset (map k (rw4_flat b e)) = mset (rw4_flat b f)"
    by (rule rw5_factor_order[OF bij])
  have len0: "length (map k (rw4_flat b e)) = length (rw4_flat b f)"
    by (rule mset_eq_length[OF ms])
  have len: "length (rw4_flat b e) = length (rw4_flat b f)"
    by (fact len0[unfolded length_map])
  show thesis by (rule that[OF bij align ms len])
qed

lemma rw5_indexed_blocks:
  assumes bij: "bij_betw k (set (rw4_flat b e)) (set (rw4_flat b f))"
    and align: "\<forall>z\<in>set (rw4_flat b e). h ` rw5_block z = rw5_block (k z)"
    and i: "i < length (rw4_flat b e)"
  shows "(rw4_flat b e)!i \<in> set (rw4_flat b e)"
    and "(map k (rw4_flat b e))!i \<in> set (rw4_flat b f)"
    and "h ` rw5_block ((rw4_flat b e)!i) = rw5_block ((map k (rw4_flat b e))!i)"
proof -
  let ?xs = "rw4_flat b e"
  let ?ys = "rw4_flat b f"
  have mem: "?xs!i \<in> set ?xs" by (rule nth_mem[OF i])
  show "?xs!i \<in> set ?xs" by (fact mem)
  have img: "k ` set ?xs = set ?ys"
    by (rule conjunct2[OF bij[unfolded bij_betw_def]])
  have hit: "k (?xs!i) \<in> k ` set ?xs" by (rule imageI[OF mem])
  have nth: "(map k ?xs)!i = k (?xs!i)" by (rule nth_map[OF i])
  show "(map k ?xs)!i \<in> set ?ys" unfolding nth
    by (fact hit[unfolded img])
  show "h ` rw5_block (?xs!i) = rw5_block ((map k ?xs)!i)"
    unfolding nth by (rule bspec[OF align mem])
qed

lemma rw5_reorder_target:
  assumes bij: "bij_betw k (set (rw4_flat b e)) (set (rw4_flat b f))"
    and ty: "ri_input_dim G f D"
  shows "rw6_eq G f (rw4_list_input b (map snd (map k (rw4_flat b e)))) D"
proof -
  let ?xs = "map snd (rw4_flat b f)"
  let ?ys = "map snd (map k (rw4_flat b e))"
  have flat: "rw6_eq G f (rw4_list_input b ?xs) D" by (rule rw4_flatten_eq[OF ty])
  have ty0: "ri_input_dim G (rw4_list_input b ?xs) D"
    by (rule conjunct2[OF rw6_eq_typed[OF flat]])
  have ne: "?xs \<noteq> []" by (simp add: rw4_flat_nonempty)
  have ms: "mset (map k (rw4_flat b e)) = mset (rw4_flat b f)"
    by (rule rw5_factor_order[OF bij])
  have mapped: "image_mset snd (mset (rw4_flat b f)) = image_mset snd (mset (map k (rw4_flat b e)))"
    by (rule arg_cong[OF ms[symmetric]])
  have ms': "mset ?xs = mset ?ys" by (simp only: mset_map mapped)
  have perm: "rw6_eq G (rw4_list_input b ?xs) (rw4_list_input b ?ys) D"
    by (rule rw4_list_permutation[OF ne ms' ty0])
  show ?thesis by (rule rw6_eq.Trans[OF flat perm])
qed

end
