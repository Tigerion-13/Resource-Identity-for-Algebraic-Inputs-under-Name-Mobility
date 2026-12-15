theory RI_RW6_D5_Local
  imports "RI_RW6_D5_Transport.RI_RW6_D5_Transport"
begin

text \<open>Restrict the same parent role map at every matched factor. Retain
  one global sign assignment in the product case. Typing is established
  independently in a common context, including the grade of signed inputs.\<close>

lemma rw5_matched_local_iso:
  fixes z :: "bool list \<times> ri_input" and k :: "(bool list \<times> ri_input) \<Rightarrow> (bool list \<times> ri_input)"
    and h :: "bool list \<Rightarrow> bool list" and eps :: int
    and e f :: ri_input and b :: bool
  assumes mem: "z \<in> set (rw4_flat b e)"
    and target: "k z \<in> set (rw4_flat b f)"
    and block: "h ` rw5_block z = rw5_block (k z)"
    and inj: "inj_on h (ri_roles e)"
    and inc: "\<forall>r\<in>ri_roles e. ri_incidence f (h r)=ri_incidence e r"
    and sign: "eps=1 \<or> eps= -1"
    and coeff: "\<And>m. ri_coeff (rw5_factor_poly h z) m = eps * ri_coeff (rw5_factor_poly id (k z)) m"
  shows "rw3_role_iso (snd z) (rw4_sign (eps= -1) (snd (k z)))"
proof -
  obtain p t where zpt: "z=(p,t)" by (rule that[of "fst z" "snd z"]) (cases z, simp)
  obtain q u where kqu: "k z=(q,u)" by (rule that[of "fst (k z)" "snd (k z)"]) (cases "k z", simp)
  have pt: "(p,t) \<in> set (rw4_flat b e)" by (fact mem[unfolded zpt])
  have qu: "(q,u) \<in> set (rw4_flat b f)" by (fact target[unfolded kqu])
  have bl: "h ` ((\<lambda>r. p@r) ` ri_roles t) = (\<lambda>r. q@r) ` ri_roles u"
    by (fact block[unfolded kqu, unfolded zpt case_prod_conv])
  let ?ell = "drop (length q) \<circ> h \<circ> (\<lambda>r. p@r)"
  have lb: "bij_betw ?ell (ri_roles t) (ri_roles u)"
    by (rule rw4_restricted_role_bij(1)[OF pt qu inj inc bl])
  have li: "\<forall>r\<in>ri_roles t. ri_incidence u (?ell r)=ri_incidence t r"
    by (rule rw4_restricted_role_bij(2)[OF pt qu inj inc bl])
  have lp: "\<forall>r\<in>ri_roles t. q@?ell r=h (p@r)"
    by (rule rw4_restricted_role_bij(3)[OF pt qu inj inc bl])
  have cc: "ri_coeff (rw5_factor_poly h (p,t)) m = eps * ri_coeff (rw5_factor_poly id (q,u)) m" for m
    by (fact coeff[of m, unfolded kqu, unfolded zpt])
  have iso: "rw3_role_iso t (rw4_sign (eps= -1) u)"
  proof (rule rw5_local_signed_iso[where ell="?ell" and p=p and q=q and h=h and eps=eps, OF lb li lp sign])
    fix m :: "bool list multiset"
    show "ri_coeff (rw5_factor_poly h (p,t)) m = eps * ri_coeff (rw5_factor_poly id (q,u)) m"
      by (fact cc[of m])
  qed
  have final_iso: "rw3_role_iso (snd (p,t)) (rw4_sign (eps= -1) (snd (q,u)))"
    unfolding snd_conv by (fact iso)
  show ?thesis
  proof -
    have step: "rw3_role_iso (snd z) (rw4_sign (eps= -1) (snd (q,u)))"
      unfolding zpt by (fact final_iso)
    show ?thesis unfolding kqu by (fact step)
  qed
qed

lemma rw5_aligned_sum_local:
  fixes e f :: ri_input and h :: "bool list \<Rightarrow> bool list"
    and k :: "(bool list \<times> ri_input) \<Rightarrow> (bool list \<times> ri_input)"
    and z :: "bool list \<times> ri_input"
  assumes bij: "bij_betw k (set (rw4_flat True e)) (set (rw4_flat True f))"
    and align: "\<forall>z\<in>set (rw4_flat True e). h ` rw5_block z = rw5_block (k z)"
    and inj: "inj_on h (ri_roles e)"
    and inc: "\<forall>r\<in>ri_roles e. ri_incidence f (h r)=ri_incidence e r"
    and eq: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
    and mem: "z \<in> set (rw4_flat True e)"
  shows "rw3_role_iso (snd z) (snd (k z))"
proof -
  have hit: "k z \<in> k ` set (rw4_flat True e)" by (rule imageI[OF mem])
  have img: "k ` set (rw4_flat True e) = set (rw4_flat True f)"
    by (rule conjunct2[OF bij[unfolded bij_betw_def]])
  have target: "k z \<in> set (rw4_flat True f)" by (fact hit[unfolded img])
  have block: "h ` rw5_block z = rw5_block (k z)" by (rule bspec[OF align mem])
  have pe: "ri_poly_eq (rw5_factor_poly h z) (rw5_factor_poly id (k z))"
    by (rule rw5_aligned_sum_coeffs[OF bij align inj eq mem])
  have coeff: "ri_coeff (rw5_factor_poly h z) m = (1::int) * ri_coeff (rw5_factor_poly id (k z)) m" for m
  proof -
    have same: "ri_coeff (rw5_factor_poly h z) m = ri_coeff (rw5_factor_poly id (k z)) m"
      by (rule spec[OF pe[unfolded ri_poly_eq_def]])
    show ?thesis using same by simp
  qed
  have unit: "(1::int)=1 \<or> 1= -1" by (rule disjI1, rule refl)
  have iso: "rw3_role_iso (snd z) (rw4_sign ((1::int)= -1) (snd (k z)))"
  proof (rule rw5_matched_local_iso[where z=z and k=k and h=h
        and e=e and f=f and b=True and eps="1::int"])
    show "z \<in> set (rw4_flat True e)" by (fact mem)
    show "k z \<in> set (rw4_flat True f)" by (fact target)
    show "h ` rw5_block z = rw5_block (k z)" by (fact block)
    show "inj_on h (ri_roles e)" by (fact inj)
    show "\<forall>r\<in>ri_roles e. ri_incidence f (h r)=ri_incidence e r"
      by (fact inc)
    show "(1::int)=1 \<or> 1= -1" by (fact unit)
    fix m :: "bool list multiset"
    show "ri_coeff (rw5_factor_poly h z) m = (1::int) * ri_coeff (rw5_factor_poly id (k z)) m"
      by (fact coeff[of m])
  qed
  have pos: "((1::int)= -1)=False" by simp
  show ?thesis by (fact iso[unfolded pos rw4_sign.simps])
qed

lemma rw5_aligned_product_local:
  fixes e f :: ri_input and h :: "bool list \<Rightarrow> bool list"
    and k :: "(bool list \<times> ri_input) \<Rightarrow> (bool list \<times> ri_input)"
  assumes bij: "bij_betw k (set (rw4_flat False e)) (set (rw4_flat False f))"
    and align: "\<forall>z\<in>set (rw4_flat False e). h ` rw5_block z = rw5_block (k z)"
    and inj: "inj_on h (ri_roles e)"
    and inc: "\<forall>r\<in>ri_roles e. ri_incidence f (h r)=ri_incidence e r"
    and eq: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
  obtains eps :: "(bool list \<times> ri_input) \<Rightarrow> int" where
    "\<forall>z\<in>set (rw4_flat False e). eps z=1 \<or> eps z= -1"
    "(\<Prod>z\<in>set (rw4_flat False e). eps z)=1"
    "\<forall>z\<in>set (rw4_flat False e). rw3_role_iso (snd z) (rw4_sign (eps z= -1) (snd (k z)))"
proof -
  let ?I = "set (rw4_flat False e)"
  have signs: "\<exists>eps. (\<forall>z\<in>?I. eps z=1 \<or> eps z= -1) \<and>
    (\<Prod>z\<in>?I. eps z)=1 \<and>
    (\<forall>z\<in>?I. \<forall>m. ri_coeff (rw5_factor_poly h z) m = eps z * ri_coeff (rw5_factor_poly id (k z)) m)"
    by (rule rw5_aligned_product_coeffs[OF bij align inj eq])
  from signs obtain eps where unit: "\<forall>z\<in>?I. eps z=1 \<or> eps z= -1"
    and parity: "(\<Prod>z\<in>?I. eps z)=1"
    and coeff: "\<forall>z\<in>?I. \<forall>m. ri_coeff (rw5_factor_poly h z) m = eps z * ri_coeff (rw5_factor_poly id (k z)) m"
    by (elim exE conjE) (rule that; assumption)
  have iso: "\<forall>z\<in>?I. rw3_role_iso (snd z) (rw4_sign (eps z= -1) (snd (k z)))"
  proof (rule ballI)
    fix z assume z: "z \<in> ?I"
    have hit: "k z \<in> k ` ?I" by (rule imageI[OF z])
    have img: "k ` ?I = set (rw4_flat False f)"
      by (rule conjunct2[OF bij[unfolded bij_betw_def]])
    have target: "k z \<in> set (rw4_flat False f)" by (fact hit[unfolded img])
    have block: "h ` rw5_block z = rw5_block (k z)" by (rule bspec[OF align z])
    have uz: "eps z=1 \<or> eps z= -1" by (rule bspec[OF unit z])
    have cz: "ri_coeff (rw5_factor_poly h z) m = eps z * ri_coeff (rw5_factor_poly id (k z)) m" for m
      by (rule spec[OF bspec[OF coeff z]])
    show "rw3_role_iso (snd z) (rw4_sign (eps z= -1) (snd (k z)))"
    proof (rule rw5_matched_local_iso[where z=z and k=k and h=h
          and e=e and f=f and b=False and eps="eps z"])
      show "z \<in> set (rw4_flat False e)" by (fact z)
      show "k z \<in> set (rw4_flat False f)" by (fact target)
      show "h ` rw5_block z = rw5_block (k z)" by (fact block)
      show "inj_on h (ri_roles e)" by (fact inj)
      show "\<forall>r\<in>ri_roles e. ri_incidence f (h r)=ri_incidence e r"
        by (fact inc)
      show "eps z=1 \<or> eps z= -1" by (fact uz)
      fix m :: "bool list multiset"
      show "ri_coeff (rw5_factor_poly h z) m = eps z * ri_coeff (rw5_factor_poly id (k z)) m"
        by (fact cz[of m])
    qed
  qed
  show thesis by (rule that[OF unit parity iso])
qed

lemma rw5_matched_factor_grade:
  fixes G :: "ri_name \<Rightarrow> 'g::ab_group_add ri_kind option"
    and D E :: "'g ri_dim" and c b :: bool
    and z w :: "bool list \<times> ri_input" and e f :: ri_input
  assumes te: "ri_input_dim G e D" and tf: "ri_input_dim G f E"
    and mem: "z \<in> set (rw4_flat b e)" and target: "w \<in> set (rw4_flat b f)"
    and iso: "rw3_role_iso (snd z) (rw4_sign c (snd w))"
  obtains A :: "'g ri_dim" where
    "ri_input_dim G (snd z) A" "ri_input_dim G (snd w) A"
    "ri_input_dim G (rw4_sign c (snd w)) A" "b \<longrightarrow> A=D \<and> A=E"
proof -
  obtain p t where zpt: "z=(p,t)" by (rule that[of "fst z" "snd z"]) (cases z, simp)
  obtain q u where wqu: "w=(q,u)" by (rule that[of "fst w" "snd w"]) (cases w, simp)
  have pt: "(p,t) \<in> set (rw4_flat b e)" by (fact mem[unfolded zpt])
  have qu: "(q,u) \<in> set (rw4_flat b f)" by (fact target[unfolded wqu])
  from rw4_flat_factor_typed[OF te pt] obtain A where ta: "ri_input_dim G t A" and ad: "b \<longrightarrow> A=D"
    by (elim exE conjE) (rule that; assumption)
  from rw4_flat_factor_typed[OF tf qu] obtain B where ub: "ri_input_dim G u B" and be: "b \<longrightarrow> B=E"
    by (elim exE conjE) (rule that; assumption)
  have local_iso: "rw3_role_iso t (rw4_sign c u)" by (fact iso[unfolded zpt wqu snd_conv])
  have grade: "A=B" by (rule rw4_signed_factor_grade[OF ta ub local_iso])
  have ua: "ri_input_dim G u A" by (fact ub[folded grade])
  have sa: "ri_input_dim G (rw4_sign c u) A" by (rule rw4_sign_typed[OF ua])
  have dim: "b \<longrightarrow> A=D \<and> A=E"
  proof (rule impI)
    assume bb: "b"
    have ae: "A=E" by (rule trans[OF grade mp[OF be bb]])
    show "A=D \<and> A=E" by (rule conjI[OF mp[OF ad bb] ae])
  qed
  have tz: "ri_input_dim G (snd z) A" unfolding zpt snd_conv by (fact ta)
  have uw: "ri_input_dim G (snd w) A" unfolding wqu snd_conv by (fact ua)
  have sw: "ri_input_dim G (rw4_sign c (snd w)) A" unfolding wqu snd_conv by (fact sa)
  show thesis by (rule that[OF tz uw sw dim])
qed

end
