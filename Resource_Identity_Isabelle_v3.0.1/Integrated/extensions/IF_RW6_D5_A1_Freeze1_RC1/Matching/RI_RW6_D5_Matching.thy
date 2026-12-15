theory RI_RW6_D5_Matching
  imports "RI_RW6_D4_Induction.RI_RW6_D4_Induction"
begin

text \<open>First composite-completeness slice: the global correspondence of actual
  flattened factors, before ordering or transporting coefficients. No new
  algebraic equation schemas and no new mathematical constants.\<close>

abbreviation rw5_block :: "(bool list \<times> ri_input) \<Rightarrow> bool list set" where
  "rw5_block \<equiv> (\<lambda>(p,t). (\<lambda>r. p@r) ` ri_roles t)"

lemma rw5_block_subset:
  assumes mem: "B \<in> rw4_blocks b e"
  shows "B \<subseteq> ri_roles e"
proof -
  have img: "B \<in> rw5_block ` set (rw4_flat b e)"
    by (fact mem[unfolded rw4_blocks_as_image])
  from img obtain z where z: "z \<in> set (rw4_flat b e)" and bz: "B=rw5_block z"
    by (elim imageE) (rule that; assumption)
  obtain p t where zpt: "z=(p,t)"
    by (rule that[of "fst z" "snd z"]) (cases z, simp)
  have pt: "(p,t) \<in> set (rw4_flat b e)" by (fact z[unfolded zpt])
  have be: "B=(\<lambda>r. p@r) ` ri_roles t" by (fact bz[unfolded zpt case_prod_conv])
  show ?thesis
  proof (rule subsetI)
    fix x assume x: "x \<in> B"
    from x[unfolded be] obtain r where r: "r \<in> ri_roles t" and xr: "x=p@r"
      by (elim imageE) (rule that; assumption)
    show "x \<in> ri_roles e" unfolding xr
      by (rule conjunct1[OF rw4_flat_incidence[OF pt r]])
  qed
qed

lemma rw5_block_bij:
  "bij_betw rw5_block (set (rw4_flat b e)) (rw4_blocks b e)"
proof -
  have paths: "distinct (map fst (rw4_flat b e))" by (rule rw4_flat_distinct_paths)
  have fst_inj: "inj_on fst (set (rw4_flat b e))"
    using paths by (simp add: distinct_map)
  have inj: "inj_on rw5_block (set (rw4_flat b e))"
  proof (rule inj_onI)
    fix x y
    assume x: "x \<in> set (rw4_flat b e)" and y: "y \<in> set (rw4_flat b e)"
      and eq: "rw5_block x=rw5_block y"
    obtain p t where xp: "x=(p,t)"
      by (rule that[of "fst x" "snd x"]) (cases x, simp)
    obtain q u where yq: "y=(q,u)"
      by (rule that[of "fst y" "snd y"]) (cases y, simp)
    have pt: "(p,t) \<in> set (rw4_flat b e)" by (fact x[unfolded xp])
    have qu: "(q,u) \<in> set (rw4_flat b e)" by (fact y[unfolded yq])
    have blocks: "(\<lambda>r. p@r) ` ri_roles t = (\<lambda>r. q@r) ` ri_roles u"
      by (fact eq[unfolded xp yq case_prod_conv])
    have pq: "p=q"
    proof (rule ccontr)
      assume neq: "p\<noteq>q"
      have empty: "(\<lambda>r. p@r) ` ri_roles t \<inter> (\<lambda>r. q@r) ` ri_roles u = {}"
        by (rule rw4_flat_disjoint[OF pt qu neq])
      have ne: "(\<lambda>r. p@r) ` ri_roles t \<noteq> {}" by (rule rw4_role_block_nonempty)
      from empty ne show False unfolding blocks by simp
    qed
    have fst_eq: "fst x=fst y" unfolding xp yq pq by simp
    show "x=y" by (rule inj_onD[OF fst_inj fst_eq x y])
  qed
  have img: "rw5_block ` set (rw4_flat b e) = rw4_blocks b e"
    by (rule rw4_blocks_as_image[symmetric])
  show ?thesis unfolding bij_betw_def by (rule conjI[OF inj img])
qed

lemma rw5_image_inj:
  assumes inj: "inj_on h V" and sub: "\<And>A. A \<in> P \<Longrightarrow> A \<subseteq> V"
  shows "inj_on (image h) P"
proof -
  have incl: "A \<subseteq> B" if a: "A \<in> P" and b: "B \<in> P" and eq: "h ` A = h ` B" for A B
  proof (rule subsetI)
    fix x assume x: "x \<in> A"
    have hx: "h x \<in> h ` A" by (rule imageI[OF x])
    have hit: "h x \<in> h ` B" by (fact hx[unfolded eq])
    from hit obtain y where y: "y \<in> B" and xy: "h x=h y"
      by (elim imageE) (rule that; assumption)
    have xv: "x \<in> V" by (rule subsetD[OF sub[OF a] x])
    have yv: "y \<in> V" by (rule subsetD[OF sub[OF b] y])
    have same: "x=y" by (rule inj_onD[OF inj xy xv yv])
    show "x \<in> B" unfolding same by (fact y)
  qed
  show ?thesis
  proof (rule inj_onI)
    fix A B assume a: "A \<in> P" and b: "B \<in> P" and eq: "h ` A=h ` B"
    show "A=B" by (rule equalityI[OF incl[OF a b eq] incl[OF b a eq[symmetric]]])
  qed
qed

lemma rw5_aligned_factor_bij:
  assumes e: "rw3_nnf e" and f: "rw3_nnf f"
    and inj: "inj_on h (ri_roles e)"
    and eq: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
  obtains k where "bij_betw k (set (rw4_flat b e)) (set (rw4_flat b f))"
    "\<forall>z\<in>set (rw4_flat b e). h ` rw5_block z = rw5_block (k z)"
proof -
  let ?A = "set (rw4_flat b e)"
  let ?B = "set (rw4_flat b f)"
  let ?F = "rw5_block"
  let ?k = "inv_into ?B ?F \<circ> (image h \<circ> ?F)"
  have ae: "bij_betw ?F ?A (rw4_blocks b e)" by (rule rw5_block_bij)
  have bf: "bij_betw ?F ?B (rw4_blocks b f)" by (rule rw5_block_bij)
  have sub: "C \<subseteq> ri_roles e" if "C \<in> rw4_blocks b e" for C
    by (rule rw5_block_subset[OF that])
  have hi: "inj_on (image h) (rw4_blocks b e)"
  proof (rule rw5_image_inj[OF inj])
    fix C assume C: "C \<in> rw4_blocks b e"
    show "C \<subseteq> ri_roles e" by (rule sub[OF C])
  qed
  have he: "image h ` rw4_blocks b e = rw4_blocks b f"
    by (rule rw4_aligned_blocks[OF e f inj eq])
  have hb: "bij_betw (image h) (rw4_blocks b e) (rw4_blocks b f)"
    unfolding bij_betw_def by (rule conjI[OF hi he])
  have ab: "bij_betw (image h \<circ> ?F) ?A (rw4_blocks b f)"
    by (rule bij_betw_trans[OF ae hb])
  have fb: "bij_betw (inv_into ?B ?F) (rw4_blocks b f) ?B"
    by (rule bij_betw_inv_into[OF bf])
  have kb: "bij_betw ?k ?A ?B" by (rule bij_betw_trans[OF ab fb])
  have align: "\<forall>z\<in>?A. h ` ?F z = ?F (?k z)"
  proof (rule ballI)
    fix z assume z: "z \<in> ?A"
    have ab_img: "(image h \<circ> ?F) ` ?A = rw4_blocks b f"
      by (rule conjunct2[OF ab[unfolded bij_betw_def]])
    have bf_img: "?F ` ?B = rw4_blocks b f"
      by (rule conjunct2[OF bf[unfolded bij_betw_def]])
    have hit: "(image h \<circ> ?F) z \<in> (image h \<circ> ?F) ` ?A"
      by (rule imageI[OF z])
    have hit': "(image h \<circ> ?F) z \<in> ?F ` ?B"
      by (fact hit[unfolded ab_img bf_img[symmetric]])
    have inv: "?F (inv_into ?B ?F ((image h \<circ> ?F) z)) = (image h \<circ> ?F) z"
      by (rule f_inv_into_f[OF hit'])
    show "h ` ?F z = ?F (?k z)"
      unfolding comp_apply
      by (fact inv[symmetric, unfolded comp_apply])
  qed
  show thesis by (rule that[OF kb align])
qed

end
