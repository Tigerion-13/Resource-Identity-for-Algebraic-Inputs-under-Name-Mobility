theory RI_Presentation_Tests
  imports RI_Value_Equality
begin

section \<open>Finite Resource Maps\<close>

(* Source theory: RI_Finite_Resource_Maps (v1.1.0). Original body follows. *)

text \<open>Finite carriers do not imply finiteness of the HOL type of total
  functions. Fix the otherwise irrelevant off-carrier coordinates before
  taking an image of a set of candidate resource bijections.\<close>

definition ri_finite_maps :: "'a set \<Rightarrow> 'b set \<Rightarrow> ('a \<Rightarrow> 'b) set" where
  "ri_finite_maps A B = {h. h ` A \<subseteq> B \<and> (\<forall>x. x \<notin> A \<longrightarrow> h x = undefined)}"

lemma ri_finite_maps_finite:
  fixes A :: "'a set" and B :: "'b set"
  assumes fa: "finite A" and fb: "finite B"
  shows "finite (ri_finite_maps A B)"
  using fa
proof (induction A rule: finite_induct)
  case empty
  have sub: "ri_finite_maps ({} :: 'a set) B \<subseteq> {\<lambda>_. undefined}"
  proof (rule subsetI)
    fix h assume h: "h \<in> ri_finite_maps ({} :: 'a set) B"
    have eq: "h = (\<lambda>_. undefined)"
    proof (rule ext)
      fix x
      show "h x = undefined" using h unfolding ri_finite_maps_def by simp
    qed
    show "h \<in> {\<lambda>_. undefined}" by (simp add: eq)
  qed
  show ?case by (rule finite_subset[OF sub]) simp
next
  case (insert a A)
  let ?F = "(\<lambda>(b,h). h(a := b)) ` (B \<times> ri_finite_maps A B)"
  have fin: "finite ?F" using fb insert.IH by simp
  have sub: "ri_finite_maps (insert a A) B \<subseteq> ?F"
  proof (rule subsetI)
    fix h assume h: "h \<in> ri_finite_maps (insert a A) B"
    have hb: "h a \<in> B" using h unfolding ri_finite_maps_def by auto
    have off: "h x = undefined" if "x \<notin> insert a A" for x
      using h that unfolding ri_finite_maps_def by auto
    have img: "h x \<in> B" if "x \<in> A" for x
      using h that unfolding ri_finite_maps_def by auto
    let ?g = "h(a := undefined)"
    have g: "?g \<in> ri_finite_maps A B"
      unfolding ri_finite_maps_def
    proof (rule CollectI, rule conjI)
      show "?g ` A \<subseteq> B" using insert.hyps(2) img by auto
      show "\<forall>x. x \<notin> A \<longrightarrow> ?g x = undefined"
      proof (intro allI impI)
        fix x assume x: "x \<notin> A"
        show "?g x = undefined"
        proof (cases "x = a")
          case True then show ?thesis by simp
        next
          case False
          have nx: "x \<notin> insert a A" using x False by simp
          show ?thesis using off[OF nx] False by simp
        qed
      qed
    qed
    have pair: "(h a, ?g) \<in> B \<times> ri_finite_maps A B"
      by (rule SigmaI, rule hb, rule g)
    have mem: "(\<lambda>(b,h). h(a := b)) (h a, ?g) \<in> ?F"
      by (rule imageI, rule pair)
    have restore: "(?g(a := h a)) = h"
      by (rule ext) (simp add: fun_upd_apply)
    show "h \<in> ?F" using mem by (simp only: case_prod_conv restore)
  qed
  show ?case by (rule finite_subset[OF sub fin])
qed

lemma ri_finite_maps_normalize:
  assumes img: "h ` A \<subseteq> B"
  shows "(\<lambda>x. if x \<in> A then h x else undefined) \<in> ri_finite_maps A B"
  unfolding ri_finite_maps_def using img by auto

lemma ri_bij_normalize:
  assumes b: "bij_betw h A B"
  shows "bij_betw (\<lambda>x. if x \<in> A then h x else undefined) A B"
proof -
  let ?g = "\<lambda>x. if x \<in> A then h x else undefined"
  have inj: "inj_on h A" using b unfolding bij_betw_def by (rule conjunct1)
  have img: "h ` A = B" using b unfolding bij_betw_def by (rule conjunct2)
  have inj': "inj_on ?g A"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> A" and y: "y \<in> A" and eq: "?g x = ?g y"
    have same: "h x = h y" using eq x y by simp
    show "x = y" by (rule inj_onD[OF inj same x y])
  qed
  have eq: "?g ` A = h ` A"
    by (rule image_cong[OF refl]) simp
  have img': "?g ` A = B" by (rule trans[OF eq img])
  show ?thesis unfolding bij_betw_def by (rule conjI[OF inj' img'])
qed

lemma ri_injection_card_bound:
  assumes fb: "finite B" and inj: "inj_on h A" and img: "h ` A \<subseteq> B"
  shows "card A \<le> card B"
proof -
  have eq: "card (h ` A) = card A" by (rule card_image[OF inj])
  have le: "card (h ` A) \<le> card B" by (rule card_mono[OF fb img])
  show ?thesis using le by (simp only: eq)
qed

lemma ri_equal_card_injection_bij:
  assumes fb: "finite B" and inj: "inj_on h A" and img: "h ` A \<subseteq> B"
    and card: "card A = card B"
  shows "bij_betw h A B"
proof -
  have eq: "card (h ` A) = card A" by (rule card_image[OF inj])
  have same: "card (h ` A) = card B" by (rule trans[OF eq card])
  have onto: "h ` A = B" by (rule card_subset_eq[OF fb img same])
  show ?thesis unfolding bij_betw_def by (rule conjI[OF inj onto])
qed


section \<open>Presentation Tests\<close>

(* Source theory: RI_Presentation_Tests (v1.1.0). Original body follows. *)

text \<open>FV157, Presentation Isomorphism and One-Shot Tests.  The
  carrier is explicit and is not the support of the coefficient map.
  Provider identifiers have an independent, arbitrary HOL type.  A base
  A is represented by a set of names; typed input instantiation supplies
  the common interface and dimension separately.\<close>

definition ri_pres_iso where
  "ri_pres_iso R rho p S sig q \<longleftrightarrow>
    (\<exists>h. bij_betw h R S \<and> (\<forall>r\<in>R. sig (h r) = rho r) \<and>
       ri_poly_eq (ri_reindex h p) q)"

definition ri_test_valid where
  "ri_test_valid A Os subj \<longleftrightarrow> finite Os \<and> Os \<noteq> {} \<and> subj ` Os \<subseteq> A"

definition ri_pres_models where
  "ri_pres_models R rho (p :: ('r,int) ri_expr) Os subj z c \<longleftrightarrow>
    (\<exists>i. inj_on i R \<and> i ` R \<subseteq> Os \<and>
      (\<forall>r\<in>R. subj (i r) = rho r) \<and> ri_eval (z \<circ> i) p = c)"

abbreviation ri_input_iso where
  "ri_input_iso k e j f \<equiv>
    ri_pres_iso (ri_resources k e) (ri_rho e) (ri_res_expr k e)
      (ri_resources j f) (ri_rho f) (ri_res_expr j f)"

abbreviation ri_input_models where
  "ri_input_models k e \<equiv>
    ri_pres_models (ri_resources k e) (ri_rho e) (ri_res_expr k e)"

lemma ri_pres_isoI:
  assumes b: "bij_betw h R S" and inc: "\<forall>r\<in>R. sig (h r) = rho r"
    and eq: "ri_poly_eq (ri_reindex h p) q"
  shows "ri_pres_iso R rho p S sig q"
  unfolding ri_pres_iso_def
  by (rule exI[where x=h], rule conjI, rule b, rule conjI, rule inc, rule eq)

lemma ri_pres_modelsI:
  assumes inj: "inj_on i R" and img: "i ` R \<subseteq> Os"
    and inc: "\<forall>r\<in>R. subj (i r) = rho r"
    and ev: "ri_eval (z \<circ> i) p = c"
  shows "ri_pres_models R rho p Os subj z c"
  unfolding ri_pres_models_def
  by (rule exI[where x=i], rule conjI, rule inj, rule conjI, rule img,
      rule conjI, rule inc, rule ev)

lemma ri_pres_models_self:
  "ri_pres_models R rho p R rho u (ri_eval u p)"
proof (rule ri_pres_modelsI[where i=id])
  show "inj_on id R" by simp
  show "id ` R \<subseteq> R" by simp
  show "\<forall>r\<in>R. rho (id r) = rho r" by simp
  show "ri_eval (u \<circ> id) p = ri_eval u p" by simp
qed

lemma ri_pres_iso_refl:
  "ri_pres_iso R rho p R rho p"
proof (rule ri_pres_isoI[where h=id])
  show "bij_betw id R R" by (simp add: bij_betw_def)
  show "\<forall>r\<in>R. rho (id r) = rho r" by simp
  show "ri_poly_eq (ri_reindex id p) p" by simp
qed

lemma ri_pres_iso_sym:
  assumes iso: "ri_pres_iso R rho p S sig q"
    and pv: "ri_expr_vars p \<subseteq> R"
  shows "ri_pres_iso S sig q R rho p"
proof -
  from iso obtain h where b: "bij_betw h R S"
    and inc: "\<forall>r\<in>R. sig (h r) = rho r"
    and eq: "ri_poly_eq (ri_reindex h p) q"
    unfolding ri_pres_iso_def by (elim exE conjE)
  let ?g = "inv_into R h"
  have inj: "inj_on h R" using b unfolding bij_betw_def by (rule conjunct1)
  have img: "h ` R = S" using b unfolding bij_betw_def by (rule conjunct2)
  have gb: "bij_betw ?g S R" by (rule bij_betw_inv_into, rule b)
  have ginc: "\<forall>s\<in>S. rho (?g s) = sig s"
  proof (rule ballI)
    fix s assume s: "s \<in> S"
    have mem: "s \<in> h ` R" using s by (simp only: img)
    have gr: "?g s \<in> R" by (rule inv_into_into, rule mem)
    have hg: "h (?g s) = s" by (rule f_inv_into_f, rule mem)
    have at: "sig (h (?g s)) = rho (?g s)" by (rule bspec[OF inc gr])
    show "rho (?g s) = sig s" by (rule at[unfolded hg, symmetric])
  qed
  have cancel: "ri_reindex (?g \<circ> h) p = p"
  proof -
    have "ri_reindex (?g \<circ> h) p = ri_reindex id p"
    proof (rule ri_reindex_cong)
      fix r assume r: "r \<in> ri_expr_vars p"
      have mem: "r \<in> R" by (rule subsetD[OF pv r])
      have "?g (h r) = r" by (rule inv_into_f_f, rule inj, rule mem)
      then show "(?g \<circ> h) r = id r" by (simp only: comp_apply id_apply)
    qed
    then show ?thesis by (simp only: ri_reindex_id)
  qed
  have lift: "ri_poly_eq (ri_reindex ?g (ri_reindex h p)) (ri_reindex ?g q)"
    by (rule ri_poly_eq_reindex, rule eq)
  have reduced: "ri_poly_eq p (ri_reindex ?g q)"
    by (fact lift[unfolded ri_reindex_comp cancel])
  have geq: "ri_poly_eq (ri_reindex ?g q) p" by (rule ri_poly_eq_sym, rule reduced)
  show ?thesis by (rule ri_pres_isoI[where h="?g"], rule gb, rule ginc, rule geq)
qed

lemma ri_pres_models_pullback:
  assumes iso: "ri_pres_iso R rho p S sig q"
    and model: "ri_pres_models S sig q Os subj z c"
  shows "ri_pres_models R rho p Os subj z c"
proof -
  from iso obtain h where b: "bij_betw h R S"
    and inc: "\<forall>r\<in>R. sig (h r) = rho r"
    and eq: "ri_poly_eq (ri_reindex h p) q"
    unfolding ri_pres_iso_def by (elim exE conjE)
  from model obtain i where ii: "inj_on i S" and im: "i ` S \<subseteq> Os"
    and si: "\<forall>s\<in>S. subj (i s) = sig s" and ev: "ri_eval (z \<circ> i) q = c"
    unfolding ri_pres_models_def by (elim exE conjE)
  have hi: "inj_on h R" using b unfolding bij_betw_def by (rule conjunct1)
  have hm: "h ` R = S" using b unfolding bij_betw_def by (rule conjunct2)
  have into: "h r \<in> S" if r: "r \<in> R" for r
  proof -
    have "h r \<in> h ` R" by (rule imageI, rule r)
    then show ?thesis by (simp only: hm)
  qed
  have inj: "inj_on (i \<circ> h) R"
  proof (rule inj_onI)
    fix r t assume r: "r \<in> R" and t: "t \<in> R" and same: "(i \<circ> h) r = (i \<circ> h) t"
    have same': "i (h r) = i (h t)" by (fact same[unfolded comp_apply])
    have eqh: "h r = h t"
      by (rule inj_onD[OF ii same' into[OF r] into[OF t]])
    show "r = t" by (rule inj_onD[OF hi eqh r t])
  qed
  have img: "(i \<circ> h) ` R \<subseteq> Os"
  proof (rule subsetI)
    fix o0 assume mem: "o0 \<in> (i \<circ> h) ` R"
    from mem obtain r where r: "r \<in> R" and o0: "o0 = (i \<circ> h) r"
      by (elim imageE) simp
    have hs: "h r \<in> S" by (rule into[OF r])
    have inside: "i (h r) \<in> i ` S" by (rule imageI, rule hs)
    have os: "i (h r) \<in> Os" by (rule subsetD[OF im inside])
    show "o0 \<in> Os" unfolding o0 comp_apply by (fact os)
  qed
  have subj: "\<forall>r\<in>R. subj ((i \<circ> h) r) = rho r"
  proof (rule ballI)
    fix r assume r: "r \<in> R"
    have l: "subj (i (h r)) = sig (h r)" by (rule bspec[OF si into[OF r]])
    have rr: "sig (h r) = rho r" by (rule bspec[OF inc r])
    show "subj ((i \<circ> h) r) = rho r" unfolding comp_apply by (rule trans[OF l rr])
  qed
  have poly: "ri_eval (z \<circ> i) (ri_reindex h p) = ri_eval (z \<circ> i) q"
    by (rule ri_poly_eq_eval, rule eq)
  have val: "ri_eval (z \<circ> (i \<circ> h)) p = c"
  proof -
    have "ri_eval (z \<circ> (i \<circ> h)) p = ri_eval (z \<circ> i) (ri_reindex h p)"
      by (simp only: ri_eval_reindex comp_assoc)
    also have "... = ri_eval (z \<circ> i) q" by (fact poly)
    also have "... = c" by (fact ev)
    finally show ?thesis .
  qed
  show ?thesis by (rule ri_pres_modelsI[where i="i \<circ> h"], rule inj, rule img, rule subj, rule val)
qed

lemma ri_pres_iso_models_iff:
  assumes iso: "ri_pres_iso R rho p S sig q" and pv: "ri_expr_vars p \<subseteq> R"
  shows "ri_pres_models R rho p Os subj z c \<longleftrightarrow> ri_pres_models S sig q Os subj z c"
proof
  assume l: "ri_pres_models R rho p Os subj z c"
  have sym: "ri_pres_iso S sig q R rho p" by (rule ri_pres_iso_sym[OF iso pv])
  show "ri_pres_models S sig q Os subj z c" by (rule ri_pres_models_pullback[OF sym l])
next
  assume r: "ri_pres_models S sig q Os subj z c"
  show "ri_pres_models R rho p Os subj z c" by (rule ri_pres_models_pullback[OF iso r])
qed

lemma ri_input_iso_models_iff:
  assumes iso: "ri_input_iso k e j f"
  shows "ri_input_models k e Os subj z c \<longleftrightarrow> ri_input_models j f Os subj z c"
proof -
  have vars: "ri_expr_vars (ri_res_expr k e) \<subseteq> ri_resources k e"
    by (simp only: ri_res_vars subset_refl)
  show ?thesis by (rule ri_pres_iso_models_iff[OF iso vars])
qed

end
