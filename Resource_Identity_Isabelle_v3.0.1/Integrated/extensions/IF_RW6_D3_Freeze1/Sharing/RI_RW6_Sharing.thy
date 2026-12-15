theory RI_RW6_Sharing
  imports "IF9C_R16.RI_IF9C_R16_Paper_Interface"
begin

text \<open>D2-Fix2 extension candidate, not yet kernel checked. The imported RI constants are not redeclared.
The preflight and audit sessions must succeed against the authenticated active tree.\<close>

thm ri_paper_finite_one_shot_separation ri_paper_finite_input_full_abstraction ri_paper_root_full_abstraction

(* A01: the resource carrier, not polynomial support. *)
lemma rw6_sharing_role_incidence:
  assumes "p \<in> ri_roles e"
  shows "ri_rho e (ri_mu Sharing e p) = ri_incidence e p"
  by (rule ri_rho_mu[OF assms])

lemma rw6_sharing_incidence_well_defined:
  assumes "p \<in> ri_roles e" "q \<in> ri_roles e"
      "ri_mu Sharing e p = ri_mu Sharing e q"
  shows "ri_incidence e p = ri_incidence e q"
proof -
  have p: "ri_rho e (ri_mu Sharing e p) = ri_incidence e p"
    by (rule ri_rho_mu[OF assms(1)])
  have q: "ri_rho e (ri_mu Sharing e q) = ri_incidence e q"
    by (rule ri_rho_mu[OF assms(2)])
  have same: "ri_rho e (ri_mu Sharing e p) = ri_rho e (ri_mu Sharing e q)"
    by (simp only: assms(3))
  show ?thesis by (rule trans[OF p[symmetric] trans[OF same q]])
qed

lemma rw6_sharing_carrier:
  "bij_betw (ri_rho e) (ri_resources Sharing e) (ri_input_names e)"
  by (rule ri_sharing_bij)

lemma rw6_sharing_unique_on:
  assumes "h ` ri_resources Sharing e \<subseteq> ri_resources Sharing f"
    and "g ` ri_resources Sharing e \<subseteq> ri_resources Sharing f"
    and "\<forall>r\<in>ri_resources Sharing e. ri_rho f (h r) = ri_rho e r"
    and "\<forall>r\<in>ri_resources Sharing e. ri_rho f (g r) = ri_rho e r"
    and "r \<in> ri_resources Sharing e"
  shows "h r = g r"
proof -
  have inj: "inj_on (ri_rho f) (ri_resources Sharing f)"
    by (rule conjunct1[OF rw6_sharing_carrier[of f, unfolded bij_betw_def]])
  have hr: "h r \<in> ri_resources Sharing f"
    by (rule subsetD[OF assms(1) imageI[OF assms(5)]])
  have gr: "g r \<in> ri_resources Sharing f"
    by (rule subsetD[OF assms(2) imageI[OF assms(5)]])
  have he: "ri_rho f (h r) = ri_rho e r"
    by (rule bspec[OF assms(3,5)])
  have ge: "ri_rho f (g r) = ri_rho e r"
    by (rule bspec[OF assms(4,5)])
  have eq: "ri_rho f (h r) = ri_rho f (g r)"
    by (rule trans[OF he ge[symmetric]])
  show ?thesis by (rule inj_onD[OF inj eq hr gr])
qed

lemma rw6_sharing_bijection_witness:
  assumes names: "ri_input_names e = ri_input_names f"
  shows "bij_betw (inv_into (ri_resources Sharing f) (ri_rho f) \<circ> ri_rho e)
      (ri_resources Sharing e) (ri_resources Sharing f)"
    and "r \<in> ri_resources Sharing e \<Longrightarrow>
      ri_rho f ((inv_into (ri_resources Sharing f) (ri_rho f) \<circ> ri_rho e) r) = ri_rho e r"
proof -
  have be: "bij_betw (ri_rho e) (ri_resources Sharing e) (ri_input_names f)"
    using rw6_sharing_carrier[of e] names by simp
  have bf: "bij_betw (ri_rho f) (ri_resources Sharing f) (ri_input_names f)"
    by (rule rw6_sharing_carrier)
  have bi: "bij_betw (inv_into (ri_resources Sharing f) (ri_rho f)) (ri_input_names f) (ri_resources Sharing f)"
    by (rule bij_betw_inv_into[OF bf])
  show "bij_betw (inv_into (ri_resources Sharing f) (ri_rho f) \<circ> ri_rho e)
      (ri_resources Sharing e) (ri_resources Sharing f)"
    by (rule bij_betw_trans[OF be bi])
  assume r: "r \<in> ri_resources Sharing e"
  have eim: "ri_rho e ` ri_resources Sharing e = ri_input_names f"
    by (rule conjunct2[OF be[unfolded bij_betw_def]])
  have fim: "ri_rho f ` ri_resources Sharing f = ri_input_names f"
    by (rule conjunct2[OF bf[unfolded bij_betw_def]])
  have er: "ri_rho e r \<in> ri_rho e ` ri_resources Sharing e" by (rule imageI[OF r])
  have fr: "ri_rho e r \<in> ri_rho f ` ri_resources Sharing f"
    using er by (simp only: eim fim)
  show "ri_rho f ((inv_into (ri_resources Sharing f) (ri_rho f) \<circ> ri_rho e) r) = ri_rho e r"
    unfolding comp_apply by (rule f_inv_into_f[OF fr])
qed

definition rw6_name_poly :: "ri_input \<Rightarrow> (ri_name,int) ri_expr" where
  "rw6_name_poly e = ri_reindex (ri_incidence e) (ri_occ_expr e)"

lemma rw6_name_poly_reindex:
  "ri_reindex (ri_rho e) (ri_res_expr Sharing e) = rw6_name_poly e"
  unfolding ri_res_expr_def rw6_name_poly_def ri_reindex_comp
proof (rule ri_reindex_cong)
  fix r assume r: "r \<in> ri_expr_vars (ri_occ_expr e)"
  have role: "r \<in> ri_roles e" using r by (simp only: ri_occ_vars)
  show "(ri_rho e \<circ> ri_mu Sharing e) r = ri_incidence e r"
    unfolding comp_apply by (rule ri_rho_mu[OF role])
qed

lemma rw6_name_poly_vars:
  "ri_expr_vars (rw6_name_poly e) = ri_input_names e"
  by (simp only: rw6_name_poly_def ri_reindex_vars ri_occ_vars ri_input_names_def)

(* A02: use the actual coefficient equality and integer evaluation reflection. *)
lemma rw6_int_poly_eval_iff:
  fixes p q :: "('a,int) ri_expr"
  shows "ri_poly_eq p q \<longleftrightarrow> (\<forall>u. ri_eval u p = ri_eval u q)"
  by (rule ri_poly_eq_eval_iff)

lemma rw6_eval_on_domain:
  fixes p q :: "('a,int) ri_expr"
  assumes "ri_expr_vars p \<subseteq> A" "ri_expr_vars q \<subseteq> A"
    and "\<forall>a\<in>A. u a = v a"
  shows "ri_eval u p = ri_eval v p" "ri_eval u q = ri_eval v q"
proof -
  show "ri_eval u p = ri_eval v p"
  proof (rule ri_eval_cong)
    fix a assume a: "a \<in> ri_expr_vars p"
    show "u a = v a" by (rule bspec[OF assms(3) subsetD[OF assms(1) a]])
  qed
  show "ri_eval u q = ri_eval v q"
  proof (rule ri_eval_cong)
    fix a assume a: "a \<in> ri_expr_vars q"
    show "u a = v a" by (rule bspec[OF assms(3) subsetD[OF assms(2) a]])
  qed
qed

lemma rw6_int_poly_eval_on_set_iff:
  fixes p q :: "('a,int) ri_expr"
  assumes p: "ri_expr_vars p \<subseteq> A" and q: "ri_expr_vars q \<subseteq> A"
  shows "ri_poly_eq p q \<longleftrightarrow>
    (\<forall>u. ri_eval (\<lambda>a. if a\<in>A then u a else 0) p =
          ri_eval (\<lambda>a. if a\<in>A then u a else 0) q)"
proof
  assume eq: "ri_poly_eq p q"
  show "\<forall>u. ri_eval (\<lambda>a. if a\<in>A then u a else 0) p =
          ri_eval (\<lambda>a. if a\<in>A then u a else 0) q"
    by (intro allI) (rule spec[OF rw6_int_poly_eval_iff[THEN iffD1, OF eq]])
next
  assume eq: "\<forall>u. ri_eval (\<lambda>a. if a\<in>A then u a else 0) p =
          ri_eval (\<lambda>a. if a\<in>A then u a else 0) q"
  show "ri_poly_eq p q" unfolding rw6_int_poly_eval_iff
  proof (intro allI)
    fix u :: "'a \<Rightarrow> int"
    let ?v = "\<lambda>a. if a\<in>A then u a else 0"
    have agree: "\<forall>a\<in>A. u a = ?v a" by (intro ballI) (simp only: if_True)
    have ep: "ri_eval u p = ri_eval ?v p" by (rule rw6_eval_on_domain(1)[OF p q agree])
    have eq': "ri_eval ?v p = ri_eval ?v q" by (rule spec[OF eq])
    have eq'': "ri_eval u q = ri_eval ?v q" by (rule rw6_eval_on_domain(2)[OF p q agree])
    show "ri_eval u p = ri_eval u q" by (rule trans[OF ep trans[OF eq' eq''[symmetric]]])
  qed
qed

lemma rw6_int_poly_eval_finite_map_iff:
  fixes p q :: "('a,int) ri_expr"
  assumes p: "ri_expr_vars p \<subseteq> A" and q: "ri_expr_vars q \<subseteq> A"
  shows "ri_poly_eq p q \<longleftrightarrow>
    (\<forall>m :: 'a \<Rightarrow> int option. dom m = A \<longrightarrow>
      ri_eval (\<lambda>a. case m a of None \<Rightarrow> 0 | Some i \<Rightarrow> i) p =
      ri_eval (\<lambda>a. case m a of None \<Rightarrow> 0 | Some i \<Rightarrow> i) q)"
proof
  assume eq: "ri_poly_eq p q"
  show "\<forall>m :: 'a \<Rightarrow> int option. dom m = A \<longrightarrow>
      ri_eval (\<lambda>a. case m a of None \<Rightarrow> 0 | Some i \<Rightarrow> i) p =
      ri_eval (\<lambda>a. case m a of None \<Rightarrow> 0 | Some i \<Rightarrow> i) q"
    by (intro allI impI) (rule spec[OF rw6_int_poly_eval_iff[THEN iffD1, OF eq]])
next
  assume eq: "\<forall>m :: 'a \<Rightarrow> int option. dom m = A \<longrightarrow>
      ri_eval (\<lambda>a. case m a of None \<Rightarrow> 0 | Some i \<Rightarrow> i) p =
      ri_eval (\<lambda>a. case m a of None \<Rightarrow> 0 | Some i \<Rightarrow> i) q"
  show "ri_poly_eq p q"
    unfolding rw6_int_poly_eval_on_set_iff[OF p q]
  proof (intro allI)
    fix u :: "'a \<Rightarrow> int"
    let ?m = "\<lambda>a. if a \<in> A then Some (u a) else None"
    have dom: "dom ?m = A" by (auto simp: dom_def)
    have ev: "ri_eval (\<lambda>a. case ?m a of None \<Rightarrow> 0 | Some i \<Rightarrow> i) p =
      ri_eval (\<lambda>a. case ?m a of None \<Rightarrow> 0 | Some i \<Rightarrow> i) q"
      by (rule mp[OF spec[OF eq] dom])
    have fn: "(\<lambda>a. case ?m a of None \<Rightarrow> 0 | Some i \<Rightarrow> i) =
      (\<lambda>a. if a \<in> A then u a else 0)" by (rule ext) (simp split: if_splits)
    show "ri_eval (\<lambda>a. if a\<in>A then u a else 0) p =
          ri_eval (\<lambda>a. if a\<in>A then u a else 0) q" using ev unfolding fn .
  qed
qed

lemma rw6_int_poly_reindex_preserves:
  fixes p q :: "('a,int) ri_expr" and g :: "'a \<Rightarrow> 'b"
  assumes "ri_poly_eq p q"
  shows "ri_poly_eq (ri_reindex g p) (ri_reindex g q)"
  unfolding rw6_int_poly_eval_iff ri_eval_reindex
  by (rule allI) (rule spec[OF rw6_int_poly_eval_iff[THEN iffD1, OF assms]])

lemma rw6_int_poly_reindex_reflects:
  fixes p q :: "('a,int) ri_expr" and g :: "'a \<Rightarrow> 'b"
  assumes p: "ri_expr_vars p \<subseteq> A" and q: "ri_expr_vars q \<subseteq> A"
      and inj: "inj_on g A"
      and eq: "ri_poly_eq (ri_reindex g p) (ri_reindex g q)"
  shows "ri_poly_eq p q"
proof -
  show ?thesis unfolding rw6_int_poly_eval_iff
  proof (intro allI)
    fix u :: "'a \<Rightarrow> int"
    let ?v = "u \<circ> inv_into A g"
    have ev: "ri_eval (?v \<circ> g) p = ri_eval (?v \<circ> g) q"
    proof -
      have "ri_eval ?v (ri_reindex g p) = ri_eval ?v (ri_reindex g q)"
        by (rule spec[OF rw6_int_poly_eval_iff[THEN iffD1, OF eq]])
      then show "ri_eval (?v \<circ> g) p = ri_eval (?v \<circ> g) q" by (simp only: ri_eval_reindex)
    qed
    have agree: "\<forall>a\<in>A. u a = (?v \<circ> g) a"
    proof (rule ballI)
      fix a assume a: "a \<in> A"
      have inv: "inv_into A g (g a) = a" by (rule inv_into_f_f[OF inj a])
      show "u a = (?v \<circ> g) a" by (simp only: comp_apply inv)
    qed
    have ep: "ri_eval u p = ri_eval (?v \<circ> g) p"
      by (rule rw6_eval_on_domain(1)[OF p q agree])
    have eq': "ri_eval u q = ri_eval (?v \<circ> g) q"
      by (rule rw6_eval_on_domain(2)[OF p q agree])
    show "ri_eval u p = ri_eval u q" by (rule trans[OF ep trans[OF ev eq'[symmetric]]])
  qed
qed

lemma rw6_eval_name_poly:
  "ri_eval u (rw6_name_poly e) = ri_eval (u \<circ> ri_rho e) (ri_res_expr Sharing e)"
  by (simp only: rw6_name_poly_reindex[symmetric] ri_eval_reindex)

(* A03: algebraic bridge with explicit witness in the reverse direction. *)
lemma rw6_sharing_iso_iff_names_poly:
  "ri_input_iso Sharing e Sharing f \<longleftrightarrow>
     ri_input_names e = ri_input_names f \<and> ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)"
proof
  assume iso: "ri_input_iso Sharing e Sharing f"
  then obtain h where b: "bij_betw h (ri_resources Sharing e) (ri_resources Sharing f)"
    and inc: "\<forall>r\<in>ri_resources Sharing e. ri_rho f (h r) = ri_rho e r"
    and eq: "ri_poly_eq (ri_reindex h (ri_res_expr Sharing e)) (ri_res_expr Sharing f)"
    unfolding ri_pres_iso_def by (elim exE conjE) (rule that; assumption)
  have him: "h ` ri_resources Sharing e = ri_resources Sharing f"
    by (rule conjunct2[OF b[unfolded bij_betw_def]])
  have eim: "ri_rho e ` ri_resources Sharing e = ri_input_names e"
    by (rule conjunct2[OF rw6_sharing_carrier[of e, unfolded bij_betw_def]])
  have fim: "ri_rho f ` ri_resources Sharing f = ri_input_names f"
    by (rule conjunct2[OF rw6_sharing_carrier[of f, unfolded bij_betw_def]])
  have images: "(ri_rho f \<circ> h) ` ri_resources Sharing e = ri_rho e ` ri_resources Sharing e"
  proof (rule image_cong[OF refl])
    fix r assume r: "r \<in> ri_resources Sharing e"
    show "(ri_rho f \<circ> h) r = ri_rho e r"
      unfolding comp_apply by (rule bspec[OF inc r])
  qed
  have names: "ri_input_names e = ri_input_names f"
  proof -
    have "ri_input_names e = ri_rho e ` ri_resources Sharing e" by (rule eim[symmetric])
    also have "... = (ri_rho f \<circ> h) ` ri_resources Sharing e" by (rule images[symmetric])
    also have "... = ri_rho f ` (h ` ri_resources Sharing e)" by (simp only: image_image comp_def)
    also have "... = ri_rho f ` ri_resources Sharing f" by (simp only: him)
    also have "... = ri_input_names f" by (rule fim)
    finally show ?thesis .
  qed
  have peq: "ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)"
    unfolding rw6_int_poly_eval_iff
  proof (intro allI)
    fix u :: "ri_name \<Rightarrow> int"
    have same: "ri_eval (u \<circ> ri_rho e) (ri_res_expr Sharing e) =
        ri_eval ((u \<circ> ri_rho f) \<circ> h) (ri_res_expr Sharing e)"
    proof (rule ri_eval_cong)
      fix r assume "r \<in> ri_expr_vars (ri_res_expr Sharing e)"
      then have r: "r \<in> ri_resources Sharing e" by (simp only: ri_res_vars)
      have ir: "ri_rho f (h r) = ri_rho e r" by (rule bspec[OF inc r])
      show "(u \<circ> ri_rho e) r = ((u \<circ> ri_rho f) \<circ> h) r"
        by (simp only: comp_apply ir)
    qed
    have ev: "ri_eval (u \<circ> ri_rho f) (ri_reindex h (ri_res_expr Sharing e)) =
        ri_eval (u \<circ> ri_rho f) (ri_res_expr Sharing f)"
      by (rule spec[OF rw6_int_poly_eval_iff[THEN iffD1, OF eq]])
    show "ri_eval u (rw6_name_poly e) = ri_eval u (rw6_name_poly f)"
      unfolding rw6_eval_name_poly
      by (rule trans[OF same ev[unfolded ri_eval_reindex]])
  qed
  show "ri_input_names e = ri_input_names f \<and> ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)"
    by (rule conjI[OF names peq])
next
  assume rhs: "ri_input_names e = ri_input_names f \<and> ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)"
  have names: "ri_input_names e = ri_input_names f" by (rule conjunct1[OF rhs])
  have peq: "ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)" by (rule conjunct2[OF rhs])
  let ?R = "ri_resources Sharing e"
  let ?S = "ri_resources Sharing f"
  let ?i = "inv_into ?S (ri_rho f)"
  let ?h = "?i \<circ> ri_rho e"
  have bf: "bij_betw (ri_rho f) ?S (ri_input_names f)" by (rule rw6_sharing_carrier)
  have bh: "bij_betw ?h ?R ?S" by (rule rw6_sharing_bijection_witness(1)[OF names])
  have inc: "ri_rho f (?h r) = ri_rho e r" if "r \<in> ?R" for r
    by (rule rw6_sharing_bijection_witness(2)[OF names that])
  have eq: "ri_poly_eq (ri_reindex ?h (ri_res_expr Sharing e)) (ri_res_expr Sharing f)"
    unfolding rw6_int_poly_eval_iff
  proof (intro allI)
    fix w :: "ri_role set \<Rightarrow> int"
    let ?u = "w \<circ> ?i"
    have re: "ri_eval w (ri_reindex ?h (ri_res_expr Sharing e)) = ri_eval ?u (rw6_name_poly e)"
    proof -
      have comp: "w \<circ> (?i \<circ> ri_rho e) = (w \<circ> ?i) \<circ> ri_rho e"
        by (rule ext) (simp only: comp_apply)
      show "ri_eval w (ri_reindex ?h (ri_res_expr Sharing e)) = ri_eval ?u (rw6_name_poly e)"
        by (simp only: rw6_eval_name_poly ri_eval_reindex comp)
    qed
    have rf: "ri_eval ?u (rw6_name_poly f) = ri_eval w (ri_res_expr Sharing f)"
      unfolding rw6_eval_name_poly
    proof (rule ri_eval_cong)
      fix r assume "r \<in> ri_expr_vars (ri_res_expr Sharing f)"
      then have r: "r \<in> ?S" by (simp only: ri_res_vars)
      have inj: "inj_on (ri_rho f) ?S" by (rule conjunct1[OF bf[unfolded bij_betw_def]])
      show "(?u \<circ> ri_rho f) r = w r"
        by (simp only: comp_apply inv_into_f_f[OF inj r])
    qed
    have mid: "ri_eval ?u (rw6_name_poly e) = ri_eval ?u (rw6_name_poly f)"
      by (rule spec[OF rw6_int_poly_eval_iff[THEN iffD1, OF peq]])
    show "ri_eval w (ri_reindex ?h (ri_res_expr Sharing e)) = ri_eval w (ri_res_expr Sharing f)"
      by (rule trans[OF re trans[OF mid rf]])
  qed
  show "ri_input_iso Sharing e Sharing f"
    unfolding ri_pres_iso_def
  proof (rule exI[where x="?h"], rule conjI[OF bh], rule conjI)
    show "\<forall>r\<in>?R. ri_rho f (?h r) = ri_rho e r" by (rule ballI) (rule inc)
    show "ri_poly_eq (ri_reindex ?h (ri_res_expr Sharing e)) (ri_res_expr Sharing f)" by (rule eq)
  qed
qed

(* The actual recorded T2 interface, with its finite typing premises. *)
theorem rw6_input_equiv_sh_iff_names_poly:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
  shows "ri_input_ewbc Sharing G e f D \<longleftrightarrow> (ri_input_names e = ri_input_names f \<and> ri_poly_eq (rw6_name_poly e) (rw6_name_poly f))"
    and "ri_input_sbc Sharing G e f D \<longleftrightarrow> (ri_input_names e = ri_input_names f \<and> ri_poly_eq (rw6_name_poly e) (rw6_name_poly f))"
    and "ri_input_wbc Sharing G e f D \<longleftrightarrow> (ri_input_names e = ri_input_names f \<and> ri_poly_eq (rw6_name_poly e) (rw6_name_poly f))"
proof -
  note t1 = ri_finite_input_full_abstraction(1)[OF fg de df, where k=Sharing]
  note t2 = ri_finite_input_full_abstraction(2)[OF fg de df, where k=Sharing]
  note t3 = ri_finite_input_full_abstraction(3)[OF fg de df, where k=Sharing]
  note iso = rw6_sharing_iso_iff_names_poly[of e f]
  show "ri_input_ewbc Sharing G e f D \<longleftrightarrow> (ri_input_names e = ri_input_names f \<and> ri_poly_eq (rw6_name_poly e) (rw6_name_poly f))"
    by (rule trans[OF t1 iso])
  show sbc: "ri_input_sbc Sharing G e f D \<longleftrightarrow> (ri_input_names e = ri_input_names f \<and> ri_poly_eq (rw6_name_poly e) (rw6_name_poly f))"
    by (rule trans[OF t2[symmetric] iso])
  show "ri_input_wbc Sharing G e f D \<longleftrightarrow> (ri_input_names e = ri_input_names f \<and> ri_poly_eq (rw6_name_poly e) (rw6_name_poly f))"
    by (rule trans[OF t3[symmetric] sbc])
qed

(* A04: actual input constructors, no alternative calculus. *)
lemma rw6_name_poly_leaf [simp]: "rw6_name_poly (RILeaf a) = RI_X a"
  by (simp only: rw6_name_poly_def ri_occ_Leaf ri_reindex.simps ri_incidence_Leaf)
lemma rw6_name_poly_neg [simp]: "rw6_name_poly (RINeg e) = RI_Minus (rw6_name_poly e)"
proof -
  have inc: "ri_incidence (RINeg e) = ri_incidence e"
    by (rule ext) (rule ri_incidence_Neg)
  show ?thesis by (simp only: rw6_name_poly_def ri_occ_Neg ri_reindex.simps inc)
qed
lemma rw6_name_poly_add [simp]:
  "rw6_name_poly (RIAdd e f) = RI_Plus (rw6_name_poly e) (rw6_name_poly f)"
  unfolding rw6_name_poly_def ri_occ_Add ri_reindex.simps ri_reindex_comp
proof (rule arg_cong2[where f=RI_Plus])
  show "ri_reindex (ri_incidence (RIAdd e f) \<circ> Cons False) (ri_occ_expr e) =
        ri_reindex (ri_incidence e) (ri_occ_expr e)"
  proof (rule ri_reindex_cong)
    fix r assume r: "r \<in> ri_expr_vars (ri_occ_expr e)"
    have role: "r \<in> ri_roles e" using r by (simp only: ri_occ_vars)
    show "(ri_incidence (RIAdd e f) \<circ> Cons False) r = ri_incidence e r"
      unfolding comp_apply by (rule ri_incidence_Add_left[OF role])
  qed
  show "ri_reindex (ri_incidence (RIAdd e f) \<circ> Cons True) (ri_occ_expr f) =
        ri_reindex (ri_incidence f) (ri_occ_expr f)"
  proof (rule ri_reindex_cong)
    fix r assume r: "r \<in> ri_expr_vars (ri_occ_expr f)"
    have role: "r \<in> ri_roles f" using r by (simp only: ri_occ_vars)
    show "(ri_incidence (RIAdd e f) \<circ> Cons True) r = ri_incidence f r"
      unfolding comp_apply by (rule ri_incidence_Add_right[OF role])
  qed
qed
lemma rw6_name_poly_mul [simp]:
  "rw6_name_poly (RIMul e f) = RI_Times (rw6_name_poly e) (rw6_name_poly f)"
  unfolding rw6_name_poly_def ri_occ_Mul ri_reindex.simps ri_reindex_comp
proof (rule arg_cong2[where f=RI_Times])
  show "ri_reindex (ri_incidence (RIMul e f) \<circ> Cons False) (ri_occ_expr e) =
        ri_reindex (ri_incidence e) (ri_occ_expr e)"
  proof (rule ri_reindex_cong)
    fix r assume r: "r \<in> ri_expr_vars (ri_occ_expr e)"
    have role: "r \<in> ri_roles e" using r by (simp only: ri_occ_vars)
    show "(ri_incidence (RIMul e f) \<circ> Cons False) r = ri_incidence e r"
      unfolding comp_apply by (rule ri_incidence_Mul_left[OF role])
  qed
  show "ri_reindex (ri_incidence (RIMul e f) \<circ> Cons True) (ri_occ_expr f) =
        ri_reindex (ri_incidence f) (ri_occ_expr f)"
  proof (rule ri_reindex_cong)
    fix r assume r: "r \<in> ri_expr_vars (ri_occ_expr f)"
    have role: "r \<in> ri_roles f" using r by (simp only: ri_occ_vars)
    show "(ri_incidence (RIMul e f) \<circ> Cons True) r = ri_incidence f r"
      unfolding comp_apply by (rule ri_incidence_Mul_right[OF role])
  qed
qed

definition rw6_zero_pad :: "ri_input \<Rightarrow> ri_name \<Rightarrow> ri_input" where
  "rw6_zero_pad e a = RIAdd e (RIAdd (RILeaf a) (RINeg (RILeaf a)))"
lemma rw6_zero_pad_poly:
  "ri_poly_eq (rw6_name_poly (rw6_zero_pad e a)) (rw6_name_poly e)"
  by (simp add: rw6_zero_pad_def rw6_int_poly_eval_iff)
lemma rw6_zero_pad_names:
  "ri_input_names (rw6_zero_pad e a) = ri_input_names e \<union> {a}"
  by (simp only: rw6_name_poly_vars[symmetric] rw6_zero_pad_def rw6_name_poly_add rw6_name_poly_neg rw6_name_poly_leaf ri_expr_vars.simps; auto)
lemma rw6_zero_pad_typed:
  assumes "ri_input_dim G e D" "G a = Some (RIValueKind D)"
  shows "ri_input_dim G (rw6_zero_pad e a) D"
proof -
  have a: "ri_input_dim G (RILeaf a) D" by (rule ri_input_dim.Leaf) (rule assms(2))
  have na: "ri_input_dim G (RINeg (RILeaf a)) D" by (rule ri_input_dim.Neg[OF a])
  show ?thesis unfolding rw6_zero_pad_def
    by (rule ri_input_dim.Add[OF assms(1) ri_input_dim.Add[OF a na]])
qed
lemma rw6_zero_pad_iso_iff:
  "ri_input_iso Sharing (rw6_zero_pad e a) Sharing e \<longleftrightarrow> a \<in> ri_input_names e"
  unfolding rw6_sharing_iso_iff_names_poly rw6_zero_pad_names
  by (simp only: rw6_zero_pad_poly simp_thms; auto)
lemma rw6_distinct_zero_inputs:
  assumes "a \<noteq> b"
  shows "\<not> ri_input_iso Sharing (RIAdd (RILeaf a) (RINeg (RILeaf a))) Sharing
                                  (RIAdd (RILeaf b) (RINeg (RILeaf b)))"
proof (rule notI)
  assume iso: "ri_input_iso Sharing (RIAdd (RILeaf a) (RINeg (RILeaf a))) Sharing
                                  (RIAdd (RILeaf b) (RINeg (RILeaf b)))"
  have names: "ri_input_names (RIAdd (RILeaf a) (RINeg (RILeaf a))) =
               ri_input_names (RIAdd (RILeaf b) (RINeg (RILeaf b)))"
    by (rule conjunct1[OF rw6_sharing_iso_iff_names_poly[THEN iffD1, OF iso]])
  have "{a} = {b}" using names by (simp add: rw6_name_poly_vars[symmetric])
  then have "a = b" by simp
  show False by (rule notE[OF assms `a = b`])
qed

fun rw6_pad_list :: "ri_input \<Rightarrow> ri_name list \<Rightarrow> ri_input" where
  "rw6_pad_list e [] = e"
| "rw6_pad_list e (a#xs) = rw6_zero_pad (rw6_pad_list e xs) a"
lemma rw6_pad_list_names:
  "ri_input_names (rw6_pad_list e xs) = ri_input_names e \<union> set xs"
  by (induction xs) (auto simp: rw6_zero_pad_names)
lemma rw6_pad_list_poly:
  "ri_poly_eq (rw6_name_poly (rw6_pad_list e xs)) (rw6_name_poly e)"
  unfolding rw6_int_poly_eval_iff
  by (induction xs) (simp_all add: rw6_zero_pad_def)
lemma rw6_pad_list_typed:
  assumes "ri_input_dim G e D" "\<forall>a\<in>set xs. G a = Some (RIValueKind D)"
  shows "ri_input_dim G (rw6_pad_list e xs) D"
  using assms
proof (induction xs)
  case Nil
  show ?case using Nil.prems(1) by (simp only: rw6_pad_list.simps)
next
  case (Cons a xs)
  have tail: "\<forall>b\<in>set xs. G b = Some (RIValueKind D)"
    using Cons.prems(2) by simp
  have head: "G a = Some (RIValueKind D)" using Cons.prems(2) by simp
  have ty: "ri_input_dim G (rw6_pad_list e xs) D"
    by (rule Cons.IH[OF Cons.prems(1) tail])
  show ?case unfolding rw6_pad_list.simps by (rule rw6_zero_pad_typed[OF ty head])
qed
lemma rw6_pad_list_iso_iff:
  "ri_input_iso Sharing (rw6_pad_list e xs) Sharing e \<longleftrightarrow> set xs \<subseteq> ri_input_names e"
  unfolding rw6_sharing_iso_iff_names_poly rw6_pad_list_names
  by (simp only: rw6_pad_list_poly simp_thms; auto)


lemma rw6_zero_input_poly:
  "ri_poly_eq (rw6_name_poly (RIAdd (RILeaf a) (RINeg (RILeaf a)))) (RI_C 0)"
  by (simp add: rw6_int_poly_eval_iff)

lemma rw6_zero_pad_ewbc_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and e: "ri_input_dim G e D" and a: "G a = Some (RIValueKind D)"
  shows "ri_input_ewbc Sharing G (rw6_zero_pad e a) e D \<longleftrightarrow> a \<in> ri_input_names e"
  by (rule trans[OF ri_finite_input_full_abstraction(1)[OF fg rw6_zero_pad_typed[OF e a] e, where k=Sharing]
    rw6_zero_pad_iso_iff[of e a]])

lemma rw6_distinct_zero_inputs_ewbc:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and a: "G a = Some (RIValueKind D)"
      and b: "G b = Some (RIValueKind D)" and ne: "a \<noteq> b"
  shows "\<not> ri_input_ewbc Sharing G (RIAdd (RILeaf a) (RINeg (RILeaf a)))
                                    (RIAdd (RILeaf b) (RINeg (RILeaf b))) D"
proof -
  have da: "ri_input_dim G (RILeaf a) D" by (rule ri_input_dim.Leaf) (rule a)
  have db: "ri_input_dim G (RILeaf b) D" by (rule ri_input_dim.Leaf) (rule b)
  have ea: "ri_input_dim G (RIAdd (RILeaf a) (RINeg (RILeaf a))) D"
    by (rule ri_input_dim.Add[OF da ri_input_dim.Neg[OF da]])
  have eb: "ri_input_dim G (RIAdd (RILeaf b) (RINeg (RILeaf b))) D"
    by (rule ri_input_dim.Add[OF db ri_input_dim.Neg[OF db]])
  show ?thesis
  proof (rule notI)
    assume ew: "ri_input_ewbc Sharing G (RIAdd (RILeaf a) (RINeg (RILeaf a)))
                                    (RIAdd (RILeaf b) (RINeg (RILeaf b))) D"
    have iso: "ri_input_iso Sharing (RIAdd (RILeaf a) (RINeg (RILeaf a))) Sharing
                                    (RIAdd (RILeaf b) (RINeg (RILeaf b)))"
      by (rule ri_finite_input_full_abstraction(1)[OF fg ea eb, where k=Sharing, THEN iffD1, OF ew])
    show False by (rule notE[OF rw6_distinct_zero_inputs[OF ne] iso])
  qed
qed

lemma rw6_pad_list_ewbc_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and e: "ri_input_dim G e D"
      and xs: "\<forall>a\<in>set xs. G a = Some (RIValueKind D)"
  shows "ri_input_ewbc Sharing G (rw6_pad_list e xs) e D \<longleftrightarrow> set xs \<subseteq> ri_input_names e"
  by (rule trans[OF ri_finite_input_full_abstraction(1)[OF fg rw6_pad_list_typed[OF e xs] e, where k=Sharing]
    rw6_pad_list_iso_iff[of e xs]])

lemma rw6_finite_pad_exists:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fin: "finite B" and e: "ri_input_dim G e D"
      and B: "\<forall>a\<in>B. G a = Some (RIValueKind D)"
  shows "\<exists>f. ri_input_dim G f D \<and> ri_input_names f = ri_input_names e \<union> B \<and>
              ri_poly_eq (rw6_name_poly f) (rw6_name_poly e)"
proof -
  obtain xs where xs: "set xs = B" using finite_list[OF fin] by (elim exE) (rule that; assumption)
  have ty: "ri_input_dim G (rw6_pad_list e xs) D"
    by (rule rw6_pad_list_typed[OF e]) (use B xs in simp)
  have names: "ri_input_names (rw6_pad_list e xs) = ri_input_names e \<union> B"
    using rw6_pad_list_names[of e xs] by (simp only: xs)
  show ?thesis by (rule exI[where x="rw6_pad_list e xs"], rule conjI[OF ty],
    rule conjI[OF names rw6_pad_list_poly[of e xs]])
qed

end
