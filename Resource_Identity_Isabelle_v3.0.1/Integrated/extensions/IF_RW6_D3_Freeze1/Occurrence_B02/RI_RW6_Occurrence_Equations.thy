theory RI_RW6_Occurrence_Equations
  imports "RI_RW6_D2_Sharing.RI_RW6_Sharing"
begin

inductive rw6_schema :: "ri_input \<Rightarrow> ri_input \<Rightarrow> bool" where
  AddAssoc: "rw6_schema (RIAdd (RIAdd x y) z) (RIAdd x (RIAdd y z))"
| AddComm: "rw6_schema (RIAdd x y) (RIAdd y x)"
| MulAssoc: "rw6_schema (RIMul (RIMul x y) z) (RIMul x (RIMul y z))"
| MulComm: "rw6_schema (RIMul x y) (RIMul y x)"
| NegNeg: "rw6_schema (RINeg (RINeg x)) x"
| NegAdd: "rw6_schema (RINeg (RIAdd x y)) (RIAdd (RINeg x) (RINeg y))"
| NegMul: "rw6_schema (RINeg (RIMul x y)) (RIMul (RINeg x) y)"

inductive rw6_eq :: "'d::ab_group_add ri_nctx \<Rightarrow> ri_input \<Rightarrow> ri_input \<Rightarrow> 'd ri_dim \<Rightarrow> bool" where
  Ax: "rw6_schema e f \<Longrightarrow> ri_input_dim G e D \<Longrightarrow> ri_input_dim G f D \<Longrightarrow> rw6_eq G e f D"
| Refl: "ri_input_dim G e D \<Longrightarrow> rw6_eq G e e D"
| Sym: "rw6_eq G e f D \<Longrightarrow> rw6_eq G f e D"
| Trans: "rw6_eq G e f D \<Longrightarrow> rw6_eq G f g D \<Longrightarrow> rw6_eq G e g D"
| Add: "rw6_eq G e e' D \<Longrightarrow> rw6_eq G f f' D \<Longrightarrow> rw6_eq G (RIAdd e f) (RIAdd e' f') D"
| Mul: "rw6_eq G e e' D \<Longrightarrow> rw6_eq G f f' E \<Longrightarrow> rw6_eq G (RIMul e f) (RIMul e' f') (ri_dim_mul D E)"
| Neg: "rw6_eq G e e' D \<Longrightarrow> rw6_eq G (RINeg e) (RINeg e') D"

lemma rw6_eq_typed:
  assumes "rw6_eq G e f D"
  shows "ri_input_dim G e D \<and> ri_input_dim G f D"
  using assms by (induction rule: rw6_eq.induct) (auto intro: ri_input_dim.intros)

lemma rw6_occ_leaf_variable_set:
  "ri_expr_vars (ri_occ_expr e) = ri_roles e"
  by (rule ri_occ_vars)

text \<open>Transport uses actual role and resource presentations. No new
  observational semantics and no weakening to name-polynomial equality.\<close>

abbreviation rw3_role_iso where
  "rw3_role_iso e f \<equiv> ri_pres_iso (ri_roles e) (ri_incidence e) (ri_occ_expr e)
    (ri_roles f) (ri_incidence f) (ri_occ_expr f)"

lemma rw3_pres_trans:
  fixes p :: "('a,int) ri_expr" and q :: "('b,int) ri_expr" and r :: "('c,int) ri_expr"
  assumes "ri_pres_iso A a p B b q" "ri_pres_iso B b q C c r"
  shows "ri_pres_iso A a p C c r"
proof -
  obtain h where hb: "bij_betw h A B" and hi: "\<forall>x\<in>A. b (h x)=a x" and hp: "ri_poly_eq (ri_reindex h p) q"
    using assms(1) unfolding ri_pres_iso_def by (elim exE conjE)
  obtain k where kb: "bij_betw k B C" and ki: "\<forall>x\<in>B. c (k x)=b x" and kp: "ri_poly_eq (ri_reindex k q) r"
    using assms(2) unfolding ri_pres_iso_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_pres_isoI[where h="k \<circ> h"])
    show "bij_betw (k \<circ> h) A C" by (rule bij_betw_trans[OF hb kb])
    show "\<forall>x\<in>A. c ((k \<circ> h) x)=a x"
    proof (rule ballI)
      fix x assume x: "x \<in> A"
      have hx: "h x \<in> B" using hb x unfolding bij_betw_def by auto
      show "c ((k \<circ> h) x)=a x" using bspec[OF hi x] bspec[OF ki hx] by (simp only: comp_apply)
    qed
    have hkp: "ri_poly_eq (ri_reindex (k \<circ> h) p) (ri_reindex k q)"
      using rw6_int_poly_reindex_preserves[OF hp, of k] by (simp only: ri_reindex_comp)
    show "ri_poly_eq (ri_reindex (k \<circ> h) p) r"
      using hkp kp unfolding rw6_int_poly_eval_iff by auto
  qed
qed

lemma rw3_role_resource:
  "ri_pres_iso (ri_roles e) (ri_incidence e) (ri_occ_expr e)
    (ri_resources Occurrence e) (ri_rho e) (ri_res_expr Occurrence e)"
proof (rule ri_pres_isoI[where h="ri_mu Occurrence e"])
  show "bij_betw (ri_mu Occurrence e) (ri_roles e) (ri_resources Occurrence e)" by (rule ri_occ_bij)
  show "\<forall>x\<in>ri_roles e. ri_rho e (ri_mu Occurrence e x)=ri_incidence e x"
    by (rule ballI, rule ri_rho_mu)
  show "ri_poly_eq (ri_reindex (ri_mu Occurrence e) (ri_occ_expr e)) (ri_res_expr Occurrence e)"
    unfolding ri_res_expr_def ri_poly_eq_def by simp
qed

lemma rw3_resource_role:
  "ri_pres_iso (ri_resources Occurrence e) (ri_rho e) (ri_res_expr Occurrence e)
    (ri_roles e) (ri_incidence e) (ri_occ_expr e)"
  by (rule ri_pres_iso_sym[OF rw3_role_resource]) (simp only: ri_occ_vars subset_refl)

lemma rw3_role_iso_iff:
  "rw3_role_iso e f \<longleftrightarrow> ri_input_iso Occurrence e Occurrence f"
proof
  assume iso: "rw3_role_iso e f"
  show "ri_input_iso Occurrence e Occurrence f"
    by (rule rw3_pres_trans[OF rw3_resource_role rw3_pres_trans[OF iso rw3_role_resource]])
next
  assume iso: "ri_input_iso Occurrence e Occurrence f"
  show "rw3_role_iso e f"
    by (rule rw3_pres_trans[OF rw3_role_resource rw3_pres_trans[OF iso rw3_resource_role]])
qed

lemma rw3_bij_inverse:
  assumes left: "\<And>x. x \<in> A \<Longrightarrow> f x \<in> B"
    and right: "\<And>y. y \<in> B \<Longrightarrow> g y \<in> A"
    and invl: "\<And>x. x \<in> A \<Longrightarrow> g (f x)=x"
    and invr: "\<And>y. y \<in> B \<Longrightarrow> f (g y)=y"
  shows "bij_betw f A B"
proof -
  have inj: "inj_on f A"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> A" and y: "y \<in> A" and eq: "f x=f y"
    have "g (f x)=g (f y)" by (simp only: eq)
    then show "x=y" by (simp only: invl[OF x] invl[OF y])
  qed
  have img: "f ` A=B"
  proof (rule equalityI)
    show "f ` A \<subseteq> B" using left by auto
  next
    show "B \<subseteq> f ` A"
    proof (rule subsetI)
      fix y assume y: "y \<in> B"
      have "f (g y) \<in> f ` A" by (rule imageI[OF right[OF y]])
      then show "y \<in> f ` A" by (simp only: invr[OF y])
    qed
  qed
  show ?thesis unfolding bij_betw_def by (rule conjI[OF inj img])
qed

fun rw3_swap :: "bool list \<Rightarrow> bool list" where
  "rw3_swap [] = []"
| "rw3_swap (b#p) = ((\<not>b)#p)"
fun rw3_assoc :: "bool list \<Rightarrow> bool list" where
  "rw3_assoc [] = []"
| "rw3_assoc [False] = []"
| "rw3_assoc (False#False#p) = False#p"
| "rw3_assoc (False#True#p) = True#False#p"
| "rw3_assoc (True#p) = True#True#p"
fun rw3_unassoc :: "bool list \<Rightarrow> bool list" where
  "rw3_unassoc [] = []"
| "rw3_unassoc [True] = []"
| "rw3_unassoc (False#p) = False#False#p"
| "rw3_unassoc (True#False#p) = False#True#p"
| "rw3_unassoc (True#True#p) = True#p"

lemma rw3_swap_bij:
  "bij_betw rw3_swap (Cons False ` A \<union> Cons True ` B) (Cons False ` B \<union> Cons True ` A)"
  by (rule rw3_bij_inverse[where g=rw3_swap]) auto

lemma rw3_assoc_bij:
  "bij_betw rw3_assoc (Cons False ` (Cons False ` A \<union> Cons True ` B) \<union> Cons True ` C)
    (Cons False ` A \<union> Cons True ` (Cons False ` B \<union> Cons True ` C))"
  by (rule rw3_bij_inverse[where g=rw3_unassoc]) auto

lemma rw3_schema_add_assoc: "rw3_role_iso (RIAdd (RIAdd x y) z) (RIAdd x (RIAdd y z))"
proof (rule ri_pres_isoI[where h=rw3_assoc])
  show "bij_betw rw3_assoc (ri_roles (RIAdd (RIAdd x y) z)) (ri_roles (RIAdd x (RIAdd y z)))"
    by (simp only: ri_roles_Add) (rule rw3_assoc_bij)
  show "\<forall>r\<in>ri_roles (RIAdd (RIAdd x y) z). ri_incidence (RIAdd x (RIAdd y z)) (rw3_assoc r)=ri_incidence (RIAdd (RIAdd x y) z) r"
    by (auto simp: ri_roles_Add ri_incidence_Add_left ri_incidence_Add_right)
  show "ri_poly_eq (ri_reindex rw3_assoc (ri_occ_expr (RIAdd (RIAdd x y) z))) (ri_occ_expr (RIAdd x (RIAdd y z)))"
    by (simp add: rw6_int_poly_eval_iff ri_eval_reindex comp_def add.assoc)
qed
lemma rw3_schema_mul_assoc: "rw3_role_iso (RIMul (RIMul x y) z) (RIMul x (RIMul y z))"
proof (rule ri_pres_isoI[where h=rw3_assoc])
  show "bij_betw rw3_assoc (ri_roles (RIMul (RIMul x y) z)) (ri_roles (RIMul x (RIMul y z)))"
    by (simp only: ri_roles_Mul) (rule rw3_assoc_bij)
  show "\<forall>r\<in>ri_roles (RIMul (RIMul x y) z). ri_incidence (RIMul x (RIMul y z)) (rw3_assoc r)=ri_incidence (RIMul (RIMul x y) z) r"
    by (auto simp: ri_roles_Mul ri_incidence_Mul_left ri_incidence_Mul_right)
  show "ri_poly_eq (ri_reindex rw3_assoc (ri_occ_expr (RIMul (RIMul x y) z))) (ri_occ_expr (RIMul x (RIMul y z)))"
    by (simp add: rw6_int_poly_eval_iff ri_eval_reindex comp_def mult.assoc)
qed
lemma rw3_schema_add_comm: "rw3_role_iso (RIAdd x y) (RIAdd y x)"
proof (rule ri_pres_isoI[where h=rw3_swap])
  show "bij_betw rw3_swap (ri_roles (RIAdd x y)) (ri_roles (RIAdd y x))"
    by (simp only: ri_roles_Add) (rule rw3_swap_bij)
  show "\<forall>r\<in>ri_roles (RIAdd x y). ri_incidence (RIAdd y x) (rw3_swap r)=ri_incidence (RIAdd x y) r"
    by (auto simp: ri_roles_Add ri_incidence_Add_left ri_incidence_Add_right)
  show "ri_poly_eq (ri_reindex rw3_swap (ri_occ_expr (RIAdd x y))) (ri_occ_expr (RIAdd y x))"
    by (simp add: rw6_int_poly_eval_iff ri_eval_reindex comp_def add.commute)
qed
lemma rw3_schema_mul_comm: "rw3_role_iso (RIMul x y) (RIMul y x)"
proof (rule ri_pres_isoI[where h=rw3_swap])
  show "bij_betw rw3_swap (ri_roles (RIMul x y)) (ri_roles (RIMul y x))"
    by (simp only: ri_roles_Mul) (rule rw3_swap_bij)
  show "\<forall>r\<in>ri_roles (RIMul x y). ri_incidence (RIMul y x) (rw3_swap r)=ri_incidence (RIMul x y) r"
    by (auto simp: ri_roles_Mul ri_incidence_Mul_left ri_incidence_Mul_right)
  show "ri_poly_eq (ri_reindex rw3_swap (ri_occ_expr (RIMul x y))) (ri_occ_expr (RIMul y x))"
    by (simp add: rw6_int_poly_eval_iff ri_eval_reindex comp_def mult.commute)
qed
lemma rw3_schema_neg_neg: "rw3_role_iso (RINeg (RINeg x)) x"
  by (rule ri_pres_isoI[where h=id]) (simp_all add: bij_betw_def ri_incidence_Neg rw6_int_poly_eval_iff)
lemma rw3_schema_neg_add: "rw3_role_iso (RINeg (RIAdd x y)) (RIAdd (RINeg x) (RINeg y))"
  by (rule ri_pres_isoI[where h=id])
     (auto simp: bij_betw_def ri_incidence_Neg ri_incidence_Add_left ri_incidence_Add_right rw6_int_poly_eval_iff ri_eval_reindex comp_def)
lemma rw3_schema_neg_mul: "rw3_role_iso (RINeg (RIMul x y)) (RIMul (RINeg x) y)"
  by (rule ri_pres_isoI[where h=id])
     (auto simp: bij_betw_def ri_incidence_Neg ri_incidence_Mul_left ri_incidence_Mul_right rw6_int_poly_eval_iff ri_eval_reindex comp_def)
lemma rw3_schema_sound:
  assumes "rw6_schema e f"
  shows "rw3_role_iso e f"
  using assms
proof (cases rule: rw6_schema.cases)
  case AddAssoc
  show ?thesis unfolding AddAssoc by (rule rw3_schema_add_assoc)
next
  case AddComm
  show ?thesis unfolding AddComm by (rule rw3_schema_add_comm)
next
  case MulAssoc
  show ?thesis unfolding MulAssoc by (rule rw3_schema_mul_assoc)
next
  case MulComm
  show ?thesis unfolding MulComm by (rule rw3_schema_mul_comm)
next
  case NegNeg
  show ?thesis unfolding NegNeg by (rule rw3_schema_neg_neg)
next
  case NegAdd
  show ?thesis unfolding NegAdd by (rule rw3_schema_neg_add)
next
  case NegMul
  show ?thesis unfolding NegMul by (rule rw3_schema_neg_mul)
qed

fun rw3_glue :: "(bool list \<Rightarrow> bool list) \<Rightarrow> (bool list \<Rightarrow> bool list) \<Rightarrow> bool list \<Rightarrow> bool list" where
  "rw3_glue h k [] = []"
| "rw3_glue h k (False#p) = False#h p"
| "rw3_glue h k (True#p) = True#k p"
lemma rw3_glue_bij:
  assumes h: "bij_betw h A B" and k: "bij_betw k C D"
  shows "bij_betw (rw3_glue h k) (Cons False ` A \<union> Cons True ` C) (Cons False ` B \<union> Cons True ` D)"
proof -
  let ?g = "rw3_glue (inv_into A h) (inv_into C k)"
  have hi: "inj_on h A" and hm: "h ` A=B" using h unfolding bij_betw_def by auto
  have ki: "inj_on k C" and km: "k ` C=D" using k unfolding bij_betw_def by auto
  have hb: "bij_betw (inv_into A h) B A" by (rule bij_betw_inv_into[OF h])
  have kb: "bij_betw (inv_into C k) D C" by (rule bij_betw_inv_into[OF k])
  have him: "inv_into A h ` B=A" and kim: "inv_into C k ` D=C" using hb kb unfolding bij_betw_def by auto
  have forward_image: "rw3_glue h k ` (Cons False ` A \<union> Cons True ` C) = Cons False ` B \<union> Cons True ` D"
  proof -
    have l: "rw3_glue h k ` (Cons False ` A) = Cons False ` (h ` A)"
      by (simp only: image_image comp_def rw3_glue.simps)
    have r: "rw3_glue h k ` (Cons True ` C) = Cons True ` (k ` C)"
      by (simp only: image_image comp_def rw3_glue.simps)
    show ?thesis by (simp only: image_Un l r hm km)
  qed
  have backward_image: "?g ` (Cons False ` B \<union> Cons True ` D) = Cons False ` A \<union> Cons True ` C"
  proof -
    have l: "?g ` (Cons False ` B) = Cons False ` (inv_into A h ` B)"
      by (simp only: image_image comp_def rw3_glue.simps)
    have r: "?g ` (Cons True ` D) = Cons True ` (inv_into C k ` D)"
      by (simp only: image_image comp_def rw3_glue.simps)
    show ?thesis by (simp only: image_Un l r him kim)
  qed
  show ?thesis
  proof (rule rw3_bij_inverse[where g="?g"])
    fix x assume x: "x \<in> Cons False ` A \<union> Cons True ` C"
    have "rw3_glue h k x \<in> rw3_glue h k ` (Cons False ` A \<union> Cons True ` C)"
      by (rule imageI[OF x])
    then show "rw3_glue h k x \<in> Cons False ` B \<union> Cons True ` D"
      by (simp only: forward_image)
  next
    fix y assume y: "y \<in> Cons False ` B \<union> Cons True ` D"
    have "?g y \<in> ?g ` (Cons False ` B \<union> Cons True ` D)"
      by (rule imageI[OF y])
    then show "?g y \<in> Cons False ` A \<union> Cons True ` C"
      by (simp only: backward_image)
  next
    fix x assume x: "x \<in> Cons False ` A \<union> Cons True ` C"
    from x show "?g (rw3_glue h k x)=x"
    proof (elim UnE imageE)
      fix p assume eq: "x = False#p" and p: "p \<in> A"
      have inv: "inv_into A h (h p) = p" by (rule inv_into_f_f[OF hi p])
      show ?thesis by (simp only: eq rw3_glue.simps inv)
    next
      fix p assume eq: "x = True#p" and p: "p \<in> C"
      have inv: "inv_into C k (k p) = p" by (rule inv_into_f_f[OF ki p])
      show ?thesis by (simp only: eq rw3_glue.simps inv)
    qed
  next
    fix y assume y: "y \<in> Cons False ` B \<union> Cons True ` D"
    from y show "rw3_glue h k (?g y)=y"
    proof (elim UnE imageE)
      fix p assume eq: "y = False#p" and p: "p \<in> B"
      have mem: "p \<in> h ` A" using p by (simp only: hm)
      have inv: "h (inv_into A h p) = p" by (rule f_inv_into_f[OF mem])
      show ?thesis by (simp only: eq rw3_glue.simps inv)
    next
      fix p assume eq: "y = True#p" and p: "p \<in> D"
      have mem: "p \<in> k ` C" using p by (simp only: km)
      have inv: "k (inv_into C k p) = p" by (rule f_inv_into_f[OF mem])
      show ?thesis by (simp only: eq rw3_glue.simps inv)
    qed
  qed
qed

lemma rw3_role_iso_Add:
  assumes "rw3_role_iso e e'" "rw3_role_iso f f'"
  shows "rw3_role_iso (RIAdd e f) (RIAdd e' f')"
proof -
  obtain h where hb: "bij_betw h (ri_roles e) (ri_roles e')" and hi: "\<forall>x\<in>ri_roles e. ri_incidence e' (h x)=ri_incidence e x" and hp: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr e')"
    using assms(1) unfolding ri_pres_iso_def by (elim exE conjE)
  obtain k where kb: "bij_betw k (ri_roles f) (ri_roles f')" and ki: "\<forall>x\<in>ri_roles f. ri_incidence f' (k x)=ri_incidence f x" and kp: "ri_poly_eq (ri_reindex k (ri_occ_expr f)) (ri_occ_expr f')"
    using assms(2) unfolding ri_pres_iso_def by (elim exE conjE)
  have hm: "h ` ri_roles e=ri_roles e'" and km: "k ` ri_roles f=ri_roles f'" using hb kb unfolding bij_betw_def by auto
  show ?thesis
  proof (rule ri_pres_isoI[where h="rw3_glue h k"])
    show "bij_betw (rw3_glue h k) (ri_roles (RIAdd e f)) (ri_roles (RIAdd e' f'))"
      by (simp only: ri_roles_Add) (rule rw3_glue_bij[OF hb kb])
    show "\<forall>r\<in>ri_roles (RIAdd e f). ri_incidence (RIAdd e' f') (rw3_glue h k r)=ri_incidence (RIAdd e f) r"
    proof (rule ballI)
      fix r assume r: "r \<in> ri_roles (RIAdd e f)"
      have split: "r \<in> Cons False ` ri_roles e \<union> Cons True ` ri_roles f"
        using r by (simp only: ri_roles_Add)
      from split show "ri_incidence (RIAdd e' f') (rw3_glue h k r)=ri_incidence (RIAdd e f) r"
      proof (elim UnE imageE)
        fix p assume rp: "r = False#p" and p: "p \<in> ri_roles e"
        have im: "h p \<in> h ` ri_roles e" by (rule imageI[OF p])
        have hp': "h p \<in> ri_roles e'" using im by (simp only: hm)
        have inc: "ri_incidence e' (h p)=ri_incidence e p" by (rule bspec[OF hi p])
        show ?thesis by (simp only: rp rw3_glue.simps ri_incidence_Add_left[OF p] ri_incidence_Add_left[OF hp'] inc)
      next
        fix p assume rp: "r = True#p" and p: "p \<in> ri_roles f"
        have im: "k p \<in> k ` ri_roles f" by (rule imageI[OF p])
        have kp': "k p \<in> ri_roles f'" using im by (simp only: km)
        have inc: "ri_incidence f' (k p)=ri_incidence f p" by (rule bspec[OF ki p])
        show ?thesis by (simp only: rp rw3_glue.simps ri_incidence_Add_right[OF p] ri_incidence_Add_right[OF kp'] inc)
      qed
    qed
    have he: "\<And>u. ri_eval (u \<circ> h) (ri_occ_expr e)=ri_eval u (ri_occ_expr e')" using hp unfolding rw6_int_poly_eval_iff ri_eval_reindex by (rule spec)
    have ke: "\<And>u. ri_eval (u \<circ> k) (ri_occ_expr f)=ri_eval u (ri_occ_expr f')" using kp unfolding rw6_int_poly_eval_iff ri_eval_reindex by (rule spec)
    show "ri_poly_eq (ri_reindex (rw3_glue h k) (ri_occ_expr (RIAdd e f))) (ri_occ_expr (RIAdd e' f'))"
      unfolding rw6_int_poly_eval_iff
    proof (rule allI)
      fix u :: "bool list \<Rightarrow> int"
      have le: "ri_eval (\<lambda>p. u (False#h p)) (ri_occ_expr e)=ri_eval (\<lambda>p. u (False#p)) (ri_occ_expr e')"
        by (fact he[of "\<lambda>p. u (False#p)", unfolded comp_def])
      have re: "ri_eval (\<lambda>p. u (True#k p)) (ri_occ_expr f)=ri_eval (\<lambda>p. u (True#p)) (ri_occ_expr f')"
        by (fact ke[of "\<lambda>p. u (True#p)", unfolded comp_def])
      show "ri_eval u (ri_reindex (rw3_glue h k) (ri_occ_expr (RIAdd e f))) = ri_eval u (ri_occ_expr (RIAdd e' f'))"
        by (simp add: ri_eval_reindex comp_def le re)
    qed
  qed
qed

lemma rw3_role_iso_Mul:
  assumes "rw3_role_iso e e'" "rw3_role_iso f f'"
  shows "rw3_role_iso (RIMul e f) (RIMul e' f')"
proof -
  obtain h where hb: "bij_betw h (ri_roles e) (ri_roles e')" and hi: "\<forall>x\<in>ri_roles e. ri_incidence e' (h x)=ri_incidence e x" and hp: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr e')"
    using assms(1) unfolding ri_pres_iso_def by (elim exE conjE)
  obtain k where kb: "bij_betw k (ri_roles f) (ri_roles f')" and ki: "\<forall>x\<in>ri_roles f. ri_incidence f' (k x)=ri_incidence f x" and kp: "ri_poly_eq (ri_reindex k (ri_occ_expr f)) (ri_occ_expr f')"
    using assms(2) unfolding ri_pres_iso_def by (elim exE conjE)
  have hm: "h ` ri_roles e=ri_roles e'" and km: "k ` ri_roles f=ri_roles f'" using hb kb unfolding bij_betw_def by auto
  show ?thesis
  proof (rule ri_pres_isoI[where h="rw3_glue h k"])
    show "bij_betw (rw3_glue h k) (ri_roles (RIMul e f)) (ri_roles (RIMul e' f'))"
      by (simp only: ri_roles_Mul) (rule rw3_glue_bij[OF hb kb])
    show "\<forall>r\<in>ri_roles (RIMul e f). ri_incidence (RIMul e' f') (rw3_glue h k r)=ri_incidence (RIMul e f) r"
    proof (rule ballI)
      fix r assume r: "r \<in> ri_roles (RIMul e f)"
      have split: "r \<in> Cons False ` ri_roles e \<union> Cons True ` ri_roles f"
        using r by (simp only: ri_roles_Mul)
      from split show "ri_incidence (RIMul e' f') (rw3_glue h k r)=ri_incidence (RIMul e f) r"
      proof (elim UnE imageE)
        fix p assume rp: "r = False#p" and p: "p \<in> ri_roles e"
        have im: "h p \<in> h ` ri_roles e" by (rule imageI[OF p])
        have hp': "h p \<in> ri_roles e'" using im by (simp only: hm)
        have inc: "ri_incidence e' (h p)=ri_incidence e p" by (rule bspec[OF hi p])
        show ?thesis by (simp only: rp rw3_glue.simps ri_incidence_Mul_left[OF p] ri_incidence_Mul_left[OF hp'] inc)
      next
        fix p assume rp: "r = True#p" and p: "p \<in> ri_roles f"
        have im: "k p \<in> k ` ri_roles f" by (rule imageI[OF p])
        have kp': "k p \<in> ri_roles f'" using im by (simp only: km)
        have inc: "ri_incidence f' (k p)=ri_incidence f p" by (rule bspec[OF ki p])
        show ?thesis by (simp only: rp rw3_glue.simps ri_incidence_Mul_right[OF p] ri_incidence_Mul_right[OF kp'] inc)
      qed
    qed
    have he: "\<And>u. ri_eval (u \<circ> h) (ri_occ_expr e)=ri_eval u (ri_occ_expr e')" using hp unfolding rw6_int_poly_eval_iff ri_eval_reindex by (rule spec)
    have ke: "\<And>u. ri_eval (u \<circ> k) (ri_occ_expr f)=ri_eval u (ri_occ_expr f')" using kp unfolding rw6_int_poly_eval_iff ri_eval_reindex by (rule spec)
    show "ri_poly_eq (ri_reindex (rw3_glue h k) (ri_occ_expr (RIMul e f))) (ri_occ_expr (RIMul e' f'))"
      unfolding rw6_int_poly_eval_iff
    proof (rule allI)
      fix u :: "bool list \<Rightarrow> int"
      have le: "ri_eval (\<lambda>p. u (False#h p)) (ri_occ_expr e)=ri_eval (\<lambda>p. u (False#p)) (ri_occ_expr e')"
        by (fact he[of "\<lambda>p. u (False#p)", unfolded comp_def])
      have re: "ri_eval (\<lambda>p. u (True#k p)) (ri_occ_expr f)=ri_eval (\<lambda>p. u (True#p)) (ri_occ_expr f')"
        by (fact ke[of "\<lambda>p. u (True#p)", unfolded comp_def])
      show "ri_eval u (ri_reindex (rw3_glue h k) (ri_occ_expr (RIMul e f))) = ri_eval u (ri_occ_expr (RIMul e' f'))"
        by (simp add: ri_eval_reindex comp_def le re)
    qed
  qed
qed

lemma rw3_role_iso_Neg:
  assumes "rw3_role_iso e f"
  shows "rw3_role_iso (RINeg e) (RINeg f)"
proof -
  obtain h where hb: "bij_betw h (ri_roles e) (ri_roles f)" and hi: "\<forall>x\<in>ri_roles e. ri_incidence f (h x)=ri_incidence e x" and hp: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
    using assms unfolding ri_pres_iso_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_pres_isoI[where h=h])
    show "bij_betw h (ri_roles (RINeg e)) (ri_roles (RINeg f))" by (simp only: ri_roles_Neg hb)
    show "\<forall>x\<in>ri_roles (RINeg e). ri_incidence (RINeg f) (h x)=ri_incidence (RINeg e) x"
      unfolding ri_roles_Neg ri_incidence_Neg by (fact hi)
    have he: "\<And>u. ri_eval (u \<circ> h) (ri_occ_expr e)=ri_eval u (ri_occ_expr f)"
      using hp unfolding rw6_int_poly_eval_iff ri_eval_reindex by (rule spec)
    show "ri_poly_eq (ri_reindex h (ri_occ_expr (RINeg e))) (ri_occ_expr (RINeg f))"
      unfolding rw6_int_poly_eval_iff
    proof (rule allI)
      fix u :: "bool list \<Rightarrow> int"
      show "ri_eval u (ri_reindex h (ri_occ_expr (RINeg e))) = ri_eval u (ri_occ_expr (RINeg f))"
        by (simp only: ri_occ_Neg ri_reindex.simps ri_eval.simps ri_eval_reindex he)
    qed
  qed
qed

lemma rw3_eq_role_sound:
  assumes "rw6_eq G e f D"
  shows "rw3_role_iso e f"
  using assms
proof (induction rule: rw6_eq.induct)
  case Ax
  show ?case by (rule rw3_schema_sound[OF Ax.hyps(1)])
next
  case Refl
  show ?case by (rule ri_pres_iso_refl)
next
  case Sym
  show ?case by (rule ri_pres_iso_sym[OF Sym.IH]) (simp only: ri_occ_vars subset_refl)
next
  case Trans
  show ?case by (rule rw3_pres_trans[OF Trans.IH])
next
  case Add
  show ?case by (rule rw3_role_iso_Add[OF Add.IH])
next
  case Mul
  show ?case by (rule rw3_role_iso_Mul[OF Mul.IH])
next
  case Neg
  show ?case by (rule rw3_role_iso_Neg[OF Neg.IH])
qed

lemma rw3_equations_sound:
  assumes "rw6_eq G e f D"
  shows "ri_input_iso Occurrence e Occurrence f"
  by (rule rw3_role_iso_iff[THEN iffD1], rule rw3_eq_role_sound[OF assms])

lemma rw3_equations_sound_t2:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and eq: "rw6_eq G e f D"
  shows "ri_input_ewbc Occurrence G e f D \<and> ri_input_sbc Occurrence G e f D \<and> ri_input_wbc Occurrence G e f D"
proof -
  have types: "ri_input_dim G e D \<and> ri_input_dim G f D" by (rule rw6_eq_typed[OF eq])
  note de = conjunct1[OF types]
  note df = conjunct2[OF types]
  note t1 = ri_paper_finite_input_full_abstraction(1)[OF fg de df, where k=Occurrence]
  note t2 = ri_paper_finite_input_full_abstraction(2)[OF fg de df, where k=Occurrence]
  note t3 = ri_paper_finite_input_full_abstraction(3)[OF fg de df, where k=Occurrence]
  have iso: "ri_input_iso Occurrence e Occurrence f" by (rule rw3_equations_sound[OF eq])
  have ew: "ri_input_ewbc Occurrence G e f D" by (rule t1[THEN iffD2, OF iso])
  have sb: "ri_input_sbc Occurrence G e f D" by (rule t2[THEN iffD1, OF iso])
  have wb: "ri_input_wbc Occurrence G e f D" by (rule t3[THEN iffD1, OF sb])
  show ?thesis by (rule conjI[OF ew conjI[OF sb wb]])
qed

end
