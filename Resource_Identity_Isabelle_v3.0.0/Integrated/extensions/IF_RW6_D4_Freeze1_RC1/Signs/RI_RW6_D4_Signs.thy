theory RI_RW6_D4_Signs
  imports "RI_RW6_D4_Factors.RI_RW6_D4_Factors"
begin

fun rw4_sign :: "bool \<Rightarrow> ri_input \<Rightarrow> ri_input" where
  "rw4_sign True x = RINeg x"
| "rw4_sign False x = x"

lemma rw4_sign_typed:
  assumes "ri_input_dim G x D"
  shows "ri_input_dim G (rw4_sign b x) D"
  using assms by (cases b) (auto intro: ri_input_dim.Neg)

lemma rw4_sign_product:
  assumes x: "ri_input_dim G x D" and y: "ri_input_dim G y E"
  shows "rw6_eq G (RIMul (rw4_sign a x) (rw4_sign b y)) (rw4_sign (a\<noteq>b) (RIMul x y)) (ri_dim_mul D E)"
  using rw3_typed_pair_signs[OF x y] rw6_eq.Sym[OF rw3_typed_negmul[OF x y]]
    rw3_typed_negmul_right[OF x y] rw6_eq.Refl[OF ri_input_dim.Mul[OF x y]]
  by (cases a; cases b) simp_all

fun rw4_parity :: "bool list \<Rightarrow> bool" where
  "rw4_parity [] = False"
| "rw4_parity (b#bs) = (b\<noteq>rw4_parity bs)"

lemma rw4_chain_signs:
  assumes t: "ri_input_dim G (rw4_chain False x (map snd xs)) D"
  shows "rw6_eq G (rw4_chain False (rw4_sign a x) (map (\<lambda>(b,y). rw4_sign b y) xs))
    (rw4_sign (a\<noteq>rw4_parity (map fst xs)) (rw4_chain False x (map snd xs))) D"
  using t
proof (induction xs arbitrary: x a D)
  case Nil
  have ty: "ri_input_dim G x D" using Nil.prems by simp
  show ?case using rw6_eq.Refl[OF rw4_sign_typed[OF ty, of a]] by simp
next
  case (Cons c xs)
  obtain b y where c: "c=(b,y)" by (cases c) auto
  let ?r = "rw4_chain False y (map snd xs)"
  let ?s = "rw4_chain False (rw4_sign b y) (map (\<lambda>(b,y). rw4_sign b y) xs)"
  let ?p = "b\<noteq>rw4_parity (map fst xs)"
  have ty: "ri_input_dim G (RIMul x ?r) D" using Cons.prems unfolding c by simp
  obtain A B where ax: "ri_input_dim G x A" and br: "ri_input_dim G ?r B" and dim: "D=ri_dim_mul A B"
    using ty by (cases rule: ri_input_dim.cases) auto
  have ih: "rw6_eq G ?s (rw4_sign ?p ?r) B" by (rule Cons.IH[OF br])
  have lx: "ri_input_dim G (rw4_sign a x) A" by (rule rw4_sign_typed[OF ax])
  have step: "rw6_eq G (RIMul (rw4_sign a x) ?s) (RIMul (rw4_sign a x) (rw4_sign ?p ?r)) (ri_dim_mul A B)"
    by (rule rw6_eq.Mul[OF rw6_eq.Refl[OF lx] ih])
  have finish: "rw6_eq G (RIMul (rw4_sign a x) (rw4_sign ?p ?r)) (rw4_sign (a\<noteq>?p) (RIMul x ?r)) (ri_dim_mul A B)"
    by (rule rw4_sign_product[OF ax br])
  show ?case using rw6_eq.Trans[OF step finish] by (simp only: c dim list.map fst_conv snd_conv case_prod_conv rw4_chain.simps rw4_op.simps rw4_parity.simps)
qed

lemma rw4_parity_prod:
  "(prod_list (map (\<lambda>b. if b then (-1::int) else 1) bs) = 1) = (\<not>rw4_parity bs)"
proof -
  have "prod_list (map (\<lambda>b. if b then (-1::int) else 1) bs) = (if rw4_parity bs then -1 else 1)"
    by (induction bs) auto
  then show ?thesis by auto
qed

lemma rw4_chain_even_signs:
  assumes t: "ri_input_dim G (rw4_chain False x (map snd xs)) D"
    and even: "prod_list (map (\<lambda>b. if b then (-1::int) else 1) (a#map fst xs))=1"
  shows "rw6_eq G (rw4_chain False (rw4_sign a x) (map (\<lambda>(b,y). rw4_sign b y) xs))
    (rw4_chain False x (map snd xs)) D"
proof -
  have par: "\<not>rw4_parity (a#map fst xs)"
    by (rule iffD1[OF rw4_parity_prod even])
  have zero: "rw4_parity (a#map fst xs)=False" using par by simp
  have no: "(a\<noteq>rw4_parity (map fst xs))=False"
    by (fact zero[unfolded rw4_parity.simps])
  have step: "rw6_eq G
    (rw4_chain False (rw4_sign a x) (map (\<lambda>(b,y). rw4_sign b y) xs))
    (rw4_sign (a\<noteq>rw4_parity (map fst xs)) (rw4_chain False x (map snd xs))) D"
    by (rule rw4_chain_signs[OF t])
  show ?thesis by (fact step[unfolded no rw4_sign.simps])
qed


lemma rw4_signed_factor_iso:
  assumes bij: "bij_betw k (ri_roles t) (ri_roles u)"
    and inc: "\<forall>r\<in>ri_roles t. ri_incidence u (k r)=ri_incidence t r"
    and sign: "(eps::int)=1 \<or> eps= -1"
    and coeff: "\<And>m. ri_coeff (ri_reindex k (ri_occ_expr t)) m = eps * ri_coeff (ri_occ_expr u) m"
  shows "rw3_role_iso t (rw4_sign (eps= -1) u)"
proof (rule ri_pres_isoI[where h=k])
  have roles: "ri_roles (rw4_sign b u) = ri_roles u" for b
    by (cases b) (simp_all only: rw4_sign.simps ri_roles_Neg)
  show "bij_betw k (ri_roles t) (ri_roles (rw4_sign (eps= -1) u))"
    unfolding roles by (fact bij)
  have incidence: "ri_incidence (rw4_sign b u) r = ri_incidence u r" for b r
    by (cases b) (simp_all only: rw4_sign.simps ri_incidence_Neg)
  show "\<forall>r\<in>ri_roles t. ri_incidence (rw4_sign (eps= -1) u) (k r)=ri_incidence t r"
    unfolding incidence by (fact inc)
  show "ri_poly_eq (ri_reindex k (ri_occ_expr t)) (ri_occ_expr (rw4_sign (eps= -1) u))"
    unfolding ri_poly_eq_def
  proof (rule allI)
    fix m
    from sign show "ri_coeff (ri_reindex k (ri_occ_expr t)) m = ri_coeff (ri_occ_expr (rw4_sign (eps= -1) u)) m"
    proof (rule disjE)
      assume e: "eps=1"
      show ?thesis unfolding e by (simp add: coeff[of m, unfolded e])
    next
      assume e: "eps= -1"
      show ?thesis unfolding e by (simp add: ri_occ_Neg coeff[of m, unfolded e])
    qed
  qed
qed

lemma rw4_signed_factor_grade:
  assumes de: "ri_input_dim G t D" and df: "ri_input_dim G u E"
    and iso: "rw3_role_iso t (rw4_sign b u)"
  shows "D=E"
  by (rule rw3_iso_preserves_grade[OF de rw4_sign_typed[OF df, where b=b] iso])

end
