theory RI_RW6_D5_Coefficients
  imports "RI_RW6_D5_Coordinates.RI_RW6_D5_Coordinates"
begin

text \<open>Use a single aligned order for both polynomial chains. Multiplicity
  is preserved before applying commutativity of integer sum and product.\<close>

lemma rw5_chain_eval:
  "ri_eval v (rw5_poly_chain b p ps) =
    (if b then sum_list (map (ri_eval v) (p#ps)) else prod_list (map (ri_eval v) (p#ps)))"
  by (cases b) (simp_all add: rw4_schain_eval rw4_pchain_eval)

lemma rw5_chain_poly_permute:
  assumes ms: "mset (p#ps) = mset (q#qs)"
  shows "ri_poly_eq (rw5_poly_chain b p ps) (rw5_poly_chain b q qs)"
  unfolding rw6_int_poly_eval_iff
proof (rule allI)
  fix v
  have mm: "mset (map (ri_eval v) (p#ps)) = mset (map (ri_eval v) (q#qs))"
    by (simp only: mset_map ms)
  have s0: "sum_mset (mset (map (ri_eval v) (p#ps))) = sum_mset (mset (map (ri_eval v) (q#qs)))"
    by (rule arg_cong[OF mm])
  have s: "sum_list (map (ri_eval v) (p#ps)) = sum_list (map (ri_eval v) (q#qs))"
    by (fact s0[unfolded sum_mset_sum_list])
  have t0: "prod_mset (mset (map (ri_eval v) (p#ps))) = prod_mset (mset (map (ri_eval v) (q#qs)))"
    by (rule arg_cong[OF mm])
  have t: "prod_list (map (ri_eval v) (p#ps)) = prod_list (map (ri_eval v) (q#qs))"
    by (fact t0[unfolded prod_mset_prod_list])
  show "ri_eval v (rw5_poly_chain b p ps) = ri_eval v (rw5_poly_chain b q qs)"
    by (simp only: rw5_chain_eval s t)
qed

lemma rw5_factor_chain_poly:
  assumes order: "rw4_flat b e=i#idxs"
  shows "ri_poly_eq (ri_reindex g (ri_occ_expr e))
    (rw5_poly_chain b (rw5_factor_poly g i) (map (rw5_factor_poly g) idxs))"
proof -
  have ps: "rw4_factor_polys b g e = rw5_factor_poly g i # map (rw5_factor_poly g) idxs"
    unfolding rw4_factor_polys_def order by simp
  show ?thesis unfolding rw6_int_poly_eval_iff
  proof (rule allI)
    fix v
    have ev: "ri_eval v (ri_reindex g (ri_occ_expr e)) =
      (if b then sum_list (map (ri_eval v) (rw4_factor_polys b g e))
       else prod_list (map (ri_eval v) (rw4_factor_polys b g e)))"
      by (rule rw4_flat_eval)
    show "ri_eval v (ri_reindex g (ri_occ_expr e)) =
      ri_eval v (rw5_poly_chain b (rw5_factor_poly g i) (map (rw5_factor_poly g) idxs))"
      unfolding rw5_chain_eval by (fact ev[unfolded ps])
  qed
qed

lemma rw5_aligned_chain_data:
  assumes order: "rw4_flat b e=i#idxs"
    and bij: "bij_betw k (set (rw4_flat b e)) (set (rw4_flat b f))"
    and align: "\<forall>z\<in>set (rw4_flat b e). h ` rw5_block z = rw5_block (k z)"
    and inj: "inj_on h (ri_roles e)"
    and eq: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
  shows "distinct (i#idxs)"
    and "rw3_linear (rw5_poly_chain b (rw5_factor_poly h i) (map (rw5_factor_poly h) idxs))"
    and "rw3_linear (rw5_poly_chain b ((rw5_factor_poly id \<circ> k) i) (map (rw5_factor_poly id \<circ> k) idxs))"
    and "\<forall>z\<in>set (i#idxs). ri_expr_vars (rw5_factor_poly h z)=ri_expr_vars ((rw5_factor_poly id \<circ> k) z)"
    and "ri_poly_eq (rw5_poly_chain b (rw5_factor_poly h i) (map (rw5_factor_poly h) idxs))
          (rw5_poly_chain b ((rw5_factor_poly id \<circ> k) i) (map (rw5_factor_poly id \<circ> k) idxs))"
proof -
  let ?I = "set (i#idxs)"
  let ?P = "rw5_factor_poly h"
  let ?Q = "rw5_factor_poly id \<circ> k"
  let ?L = "rw5_poly_chain b (?P i) (map ?P idxs)"
  let ?R = "rw5_poly_chain b (?Q i) (map ?Q idxs)"
  have d: "distinct (i#idxs)" by (fact rw5_flat_distinct[of b e, unfolded order])
  show "distinct (i#idxs)" by (fact d)
  have ki: "inj_on k ?I" by (rule conjunct1[OF bij[unfolded order bij_betw_def]])
  have ki_img: "k ` ?I=set (rw4_flat b f)" by (rule conjunct2[OF bij[unfolded order bij_betw_def]])
  have mem: "z \<in> set (rw4_flat b e)" if "z \<in> ?I" for z by (fact that[folded order])
  have target: "k z \<in> set (rw4_flat b f)" if "z \<in> ?I" for z
  proof -
    have hit: "k z \<in> k ` ?I" by (rule imageI[OF that])
    show ?thesis by (fact hit[unfolded ki_img])
  qed
  have idinj: "inj_on id (ri_roles f)" by (simp add: inj_on_def)
  have pl: "\<forall>z\<in>?I. rw3_linear (?P z)"
  proof (rule ballI)
    fix z assume z: "z \<in> ?I"
    show "rw3_linear (?P z)" by (rule rw5_factor_linear[OF mem[OF z] inj])
  qed
  have ql: "\<forall>z\<in>?I. rw3_linear (?Q z)"
  proof (rule ballI)
    fix z assume z: "z \<in> ?I"
    have lin: "rw3_linear (rw5_factor_poly id (k z))"
      by (rule rw5_factor_linear[OF target[OF z] idinj])
    show "rw3_linear (?Q z)"
      using lin by (simp only: comp_apply)
  qed
  have pd: "\<forall>x\<in>?I. \<forall>y\<in>?I. x\<noteq>y \<longrightarrow> ri_expr_vars (?P x) \<inter> ri_expr_vars (?P y) = {}"
  proof (intro ballI impI)
    fix x y assume x: "x \<in> ?I" and y: "y \<in> ?I" and ne: "x\<noteq>y"
    show "ri_expr_vars (?P x) \<inter> ri_expr_vars (?P y) = {}"
      by (rule rw5_factor_separate[OF mem[OF x] mem[OF y] ne inj])
  qed
  have qd: "\<forall>x\<in>?I. \<forall>y\<in>?I. x\<noteq>y \<longrightarrow> ri_expr_vars (?Q x) \<inter> ri_expr_vars (?Q y) = {}"
  proof (intro ballI impI)
    fix x y assume x: "x \<in> ?I" and y: "y \<in> ?I" and ne: "x\<noteq>y"
    have kn: "k x\<noteq>k y"
    proof
      assume same: "k x=k y"
      show False by (rule notE[OF ne inj_onD[OF ki same x y]])
    qed
    have sep: "ri_expr_vars (rw5_factor_poly id (k x)) \<inter>
        ri_expr_vars (rw5_factor_poly id (k y)) = {}"
      by (rule rw5_factor_separate[OF target[OF x] target[OF y] kn idinj])
    show "ri_expr_vars (?Q x) \<inter> ri_expr_vars (?Q y) = {}"
      using sep by (simp only: comp_apply)
  qed
  show "rw3_linear ?L" by (rule rw5_chain_linear[where b=b and P="?P", OF d pl pd])
  show "rw3_linear ?R" by (rule rw5_chain_linear[where b=b and P="?Q", OF d ql qd])
  show "\<forall>z\<in>?I. ri_expr_vars (?P z)=ri_expr_vars (?Q z)"
  proof (rule ballI)
    fix z assume z: "z \<in> ?I"
    have az: "h ` rw5_block z = rw5_block (k z)" by (rule bspec[OF align mem[OF z]])
    have vp: "ri_expr_vars (?P z)=h ` rw5_block z" by (rule rw5_factor_vars)
    have vq0: "ri_expr_vars (rw5_factor_poly id (k z))=id ` rw5_block (k z)" by (rule rw5_factor_vars)
    have vq: "ri_expr_vars (?Q z)=rw5_block (k z)" unfolding comp_apply using vq0 by simp
    show "ri_expr_vars (?P z)=ri_expr_vars (?Q z)" by (rule trans[OF vp trans[OF az vq[symmetric]]])
  qed
  have left: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) ?L" by (rule rw5_factor_chain_poly[OF order])
  have ms: "mset (map k (i#idxs)) = mset (rw4_flat b f)" by (fact rw5_factor_order[OF bij, unfolded order])
  have ms_image: "image_mset (rw5_factor_poly id) (mset (map k (i#idxs))) =
      image_mset (rw5_factor_poly id) (mset (rw4_flat b f))"
    by (rule arg_cong[OF ms])
  have ms': "mset (map (rw5_factor_poly id) (map k (i#idxs))) = mset (rw4_factor_polys b id f)"
    unfolding rw4_factor_polys_def mset_map
    by (fact ms_image[unfolded mset_map])
  have mm: "mset (map ?Q (i#idxs)) = mset (rw4_factor_polys b id f)" by (fact ms'[unfolded map_map])
  obtain j js where ord: "rw4_flat b f=j#js" using rw4_flat_nonempty[of b f] by (cases "rw4_flat b f") auto
  have fl: "rw4_factor_polys b id f = rw5_factor_poly id j # map (rw5_factor_poly id) js"
    unfolding rw4_factor_polys_def ord by simp
  have perm: "mset (?Q i#map ?Q idxs) = mset (rw5_factor_poly id j#map (rw5_factor_poly id) js)"
    using mm by (simp only: list.map fl)
  let ?T = "rw5_poly_chain b (rw5_factor_poly id j) (map (rw5_factor_poly id) js)"
  have right: "ri_poly_eq (ri_reindex id (ri_occ_expr f)) ?T" by (rule rw5_factor_chain_poly[OF ord])
  have reorder: "ri_poly_eq ?R ?T" by (rule rw5_chain_poly_permute[OF perm])
  show "ri_poly_eq ?L ?R" unfolding rw6_int_poly_eval_iff
  proof (rule allI)
    fix v
    have l: "ri_eval v (ri_reindex h (ri_occ_expr e)) = ri_eval v ?L"
      by (rule spec[OF left[unfolded rw6_int_poly_eval_iff]])
    have mid: "ri_eval v (ri_reindex h (ri_occ_expr e)) = ri_eval v (ri_occ_expr f)"
      by (rule spec[OF eq[unfolded rw6_int_poly_eval_iff]])
    have r: "ri_eval v (ri_reindex id (ri_occ_expr f)) = ri_eval v ?T"
      by (rule spec[OF right[unfolded rw6_int_poly_eval_iff]])
    have rid: "ri_eval v (ri_reindex id (ri_occ_expr f)) = ri_eval v (ri_occ_expr f)"
      by (simp add: ri_eval_reindex)
    have rr: "ri_eval v ?R = ri_eval v ?T" by (rule spec[OF reorder[unfolded rw6_int_poly_eval_iff]])
    show "ri_eval v ?L = ri_eval v ?R"
      by (rule trans[OF l[symmetric] trans[OF mid trans[OF rid[symmetric] trans[OF r rr[symmetric]]]]])
  qed
qed

lemma rw5_aligned_sum_coeffs:
  assumes bij: "bij_betw k (set (rw4_flat True e)) (set (rw4_flat True f))"
    and align: "\<forall>z\<in>set (rw4_flat True e). h ` rw5_block z = rw5_block (k z)"
    and inj: "inj_on h (ri_roles e)"
    and eq: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
    and mem: "z \<in> set (rw4_flat True e)"
  shows "ri_poly_eq (rw5_factor_poly h z) (rw5_factor_poly id (k z))"
proof -
  obtain i idxs where ord: "rw4_flat True e=i#idxs" using rw4_flat_nonempty[of True e] by (cases "rw4_flat True e") auto
  let ?P = "rw5_factor_poly h"
  let ?Q = "rw5_factor_poly id \<circ> k"
  note data = rw5_aligned_chain_data[OF ord bij align inj eq, unfolded if_True]
  have z: "z \<in> set (i#idxs)" by (fact mem[unfolded ord])
  have sp: "set (?P i#map ?P idxs) = ?P ` set (i#idxs)" by simp
  have sq: "set (?Q i#map ?Q idxs) = ?Q ` set (i#idxs)" by simp
  have p: "?P z \<in> set (?P i#map ?P idxs)" unfolding sp by (rule imageI[OF z])
  have q: "?Q z \<in> set (?Q i#map ?Q idxs)" unfolding sq by (rule imageI[OF z])
  have vars: "ri_expr_vars (?P z) = ri_expr_vars (?Q z)" by (rule bspec[OF data(4) z])
  have local_eq: "ri_poly_eq (?P z) (?Q z)"
    by (rule rw4_aligned_sum_factor[OF data(2,3) p q vars data(5)])
  show ?thesis using local_eq by (simp only: comp_apply)
qed

lemma rw5_aligned_product_coeffs:
  assumes bij: "bij_betw k (set (rw4_flat False e)) (set (rw4_flat False f))"
    and align: "\<forall>z\<in>set (rw4_flat False e). h ` rw5_block z = rw5_block (k z)"
    and inj: "inj_on h (ri_roles e)"
    and eq: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
  shows "\<exists>eps. (\<forall>z\<in>set (rw4_flat False e). eps z=1 \<or> eps z= -1) \<and>
    (\<Prod>z\<in>set (rw4_flat False e). eps z)=1 \<and>
    (\<forall>z\<in>set (rw4_flat False e). \<forall>m. ri_coeff (rw5_factor_poly h z) m = eps z * ri_coeff (rw5_factor_poly id (k z)) m)"
proof -
  obtain i idxs where ord: "rw4_flat False e=i#idxs" using rw4_flat_nonempty[of False e] by (cases "rw4_flat False e") auto
  let ?P = "rw5_factor_poly h"
  let ?Q = "rw5_factor_poly id \<circ> k"
  note data = rw5_aligned_chain_data[OF ord bij align inj eq, unfolded if_False]
  have signs: "\<exists>eps. (\<forall>z\<in>set (i#idxs). eps z=1 \<or> eps z= -1) \<and>
    (\<Prod>z\<in>set (i#idxs). eps z)=1 \<and>
    (\<forall>z\<in>set (i#idxs). \<forall>m. ri_coeff (?P z) m = eps z * ri_coeff (?Q z) m)"
  proof (rule rw4_aligned_product_signs[where P="?P" and Q="?Q", OF data(1,2,3)])
    fix z assume z: "z \<in> set (i#idxs)"
    show "ri_expr_vars (?P z)=ri_expr_vars (?Q z)" by (rule bspec[OF data(4) z])
  next
    show "ri_poly_eq (rw4_pchain (?P i) (map ?P idxs)) (rw4_pchain (?Q i) (map ?Q idxs))" by (fact data(5))
  qed
  from signs obtain eps where unit: "\<forall>z\<in>set (i#idxs). eps z=1 \<or> eps z= -1"
    and parity: "(\<Prod>z\<in>set (i#idxs). eps z)=1"
    and coeff: "\<forall>z\<in>set (i#idxs). \<forall>m. ri_coeff (?P z) m = eps z * ri_coeff (?Q z) m"
    by (elim exE conjE) (rule that; assumption)
  have coeff': "\<forall>z\<in>set (i#idxs). \<forall>m.
      ri_coeff (rw5_factor_poly h z) m = eps z * ri_coeff (rw5_factor_poly id (k z)) m"
  proof (intro ballI allI)
    fix z m assume z: "z \<in> set (i#idxs)"
    have c: "ri_coeff (?P z) m = eps z * ri_coeff (?Q z) m"
      by (rule spec[OF bspec[OF coeff z]])
    show "ri_coeff (rw5_factor_poly h z) m = eps z * ri_coeff (rw5_factor_poly id (k z)) m"
      unfolding comp_apply by (fact c[unfolded comp_apply])
  qed
  show ?thesis unfolding ord
  proof (rule exI[where x=eps], intro conjI)
    show "\<forall>z\<in>set (i#idxs). eps z=1 \<or> eps z= -1" by (fact unit)
    show "(\<Prod>z\<in>set (i#idxs). eps z)=1" by (fact parity)
    show "\<forall>z\<in>set (i#idxs). \<forall>m.
      ri_coeff (rw5_factor_poly h z) m = eps z * ri_coeff (rw5_factor_poly id (k z)) m"
      by (fact coeff')
  qed
qed

end
