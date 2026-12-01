theory RI_Public_Input_Surface
  imports RI_Test_Selected_Matching
begin

text \<open>Track exact public input expressions at the active spine. Inputs
  mentioning a nonpublic name are counted by None, not erased. The existing
  output surface remains independent; both observations can be applied to
  the very same actual primitive exposure.\<close>

lemma ri_input_names_join:
  "snd ` ri_join t u = snd ` t \<union> snd ` u"
  unfolding ri_join_def ri_prefix_def by force

lemma ri_public_input_names_simps:
  "ri_input_names (RILeaf a) = {a}"
  "ri_input_names (RIAdd e f) = ri_input_names e \<union> ri_input_names f"
  "ri_input_names (RIMul e f) = ri_input_names e \<union> ri_input_names f"
  "ri_input_names (RINeg e) = ri_input_names e"
  unfolding ri_input_names_table by (simp_all only: ri_table_Leaf ri_table_Add ri_table_Mul ri_table_Neg ri_input_names_join image_insert image_empty snd_conv)

lemma ri_public_input_fixed:
  assumes fixed: "\<forall>a\<in>A. p \<bullet> a = a" and sub: "ri_input_names e \<subseteq> A"
  shows "p \<bullet> e = e"
  using sub
  by (nominal_induct e rule: ri_input.strong_induct)
     (auto simp: ri_public_input_names_simps ri_input.perm_simps intro: bspec[OF fixed])

lemma ri_public_input_subset_perm:
  assumes fixed: "\<forall>a\<in>A. p \<bullet> a = a"
  shows "ri_input_names (p \<bullet> e) \<subseteq> A \<longleftrightarrow> ri_input_names e \<subseteq> A"
proof -
  have names: "ri_input_names (p \<bullet> e) = (\<lambda>a. p \<bullet> a) ` ri_input_names e"
    by (rule ri_names_mobility[where g="\<lambda>a. p \<bullet> a", unfolded ri_rename_permutation])
  have mem: "p \<bullet> a \<in> A \<longleftrightarrow> a \<in> A" for a :: ri_name
  proof -
    have h: "ri_test_subject A (p \<bullet> a) = ri_test_subject A a"
      by (rule ri_test_subject_perm[OF fixed])
    show ?thesis using h unfolding ri_test_subject_def by (auto split: if_splits)
  qed
  show ?thesis unfolding names using mem by auto
qed

definition ri_public_input where
  "ri_public_input A e = (if ri_input_names e \<subseteq> A then Some e else None)"

lemma ri_public_input_perm:
  assumes fixed: "\<forall>a\<in>A. p \<bullet> a = a"
  shows "ri_public_input A (p \<bullet> e) = ri_public_input A e"
proof (cases "ri_input_names e \<subseteq> A")
  case True
  have eq: "p \<bullet> e = e" by (rule ri_public_input_fixed[OF fixed True])
  show ?thesis by (simp only: eq)
next
  case False
  have out: "\<not> ri_input_names (p \<bullet> e) \<subseteq> A"
  proof (rule notI)
    assume inside: "ri_input_names (p \<bullet> e) \<subseteq> A"
    have original: "ri_input_names e \<subseteq> A"
      by (rule ri_public_input_subset_perm[OF fixed, THEN iffD1], rule inside)
    show False by (rule notE, rule False, rule original)
  qed
  show ?thesis unfolding ri_public_input_def by (simp only: False out if_False)
qed

lemma ri_public_input_some:
  "ri_public_input A f = Some e \<Longrightarrow> f = e"
  unfolding ri_public_input_def by (auto split: if_splits)

inductive ri_input_surface :: "ri_name set \<Rightarrow> 'd::fs ri_proc \<Rightarrow> ri_input option multiset \<Rightarrow> bool" where
  FZero: "ri_input_surface A RIPZero {#}"
| FPar: "ri_input_surface A P M \<Longrightarrow> ri_input_surface A Q N \<Longrightarrow>
    ri_input_surface A (RIPPar P Q) (M + N)"
| FNew: "a \<notin> A \<Longrightarrow> ri_input_surface A P M \<Longrightarrow>
    ri_input_surface A (RIPNew a K P) M"
| FRep: "ri_input_surface A (RIPRep P) {#}"
| FNIn: "ri_input_surface A (RIPNIn a n K P) {#}"
| FNOut: "ri_input_surface A (RIPNOut a n) {#}"
| FVIn: "ri_input_surface A (RIPVIn e x P) {#ri_public_input A e#}"
| FVOut: "ri_input_surface A (RIPVOut a v) {#}"
| FNG: "ri_input_surface A (RIPNGuard c P) {#}"
| FVG: "ri_input_surface A (RIPVGuard c P) {#}"

lemma ri_input_surface_fixed_perm:
  assumes f: "ri_input_surface A P M" and fixed: "\<forall>a\<in>A. p \<bullet> a = a"
  shows "ri_input_surface A (p \<bullet> P) M"
  using f fixed
proof (induction rule: ri_input_surface.induct)
  case FZero
  show ?case unfolding ri_proc.perm_simps by (rule ri_input_surface.FZero)
next
  case FPar
  show ?case unfolding ri_proc.perm_simps by (rule ri_input_surface.FPar, rule FPar.IH(1)[OF FPar.prems], rule FPar.IH(2)[OF FPar.prems])
next
  case (FNew a A P M K)
  have sub: "ri_test_subject A (p \<bullet> a) = ri_test_subject A a" by (rule ri_test_subject_perm[OF FNew.prems])
  have out: "p \<bullet> a \<notin> A" using sub FNew.hyps(1) unfolding ri_test_subject_def by (auto split: if_splits)
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_input_surface.FNew, rule out, rule FNew.IH[OF FNew.prems])
next
  case FRep
  show ?case unfolding ri_proc.perm_simps by (rule ri_input_surface.FRep)
next
  case FNIn
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_input_surface.FNIn)
next
  case FNOut
  show ?case unfolding ri_proc.perm_simps by (rule ri_input_surface.FNOut)
next
  case (FVIn A e x P)
  have h: "ri_input_surface A (RIPVIn (p \<bullet> e) (p \<bullet> x) (p \<bullet> P))
      {#ri_public_input A (p \<bullet> e)#}"
    by (rule ri_input_surface.FVIn)
  show ?case unfolding ri_proc.perm_simps
    by (fact h[unfolded ri_public_input_perm[OF FVIn.prems]])
next
  case FVOut
  show ?case unfolding ri_proc.perm_simps by (rule ri_input_surface.FVOut)
next
  case FNG
  show ?case unfolding ri_proc.perm_simps by (rule ri_input_surface.FNG)
next
  case FVG
  show ?case unfolding ri_proc.perm_simps by (rule ri_input_surface.FVG)
qed

text \<open>Inverting a restriction uses the actual representative of the
  derivation, then aligns it with the requested representative. It does
  not identify alpha-equivalent binder coordinates syntactically.\<close>
lemma ri_input_surface_new_raw:
  assumes f: "ri_input_surface A S M"
  shows "(\<exists>a K P. S = RIPNew a K P) \<longrightarrow>
    (\<exists>b L Q. S = RIPNew b L Q \<and> b \<notin> A \<and> ri_input_surface A Q M)"
  using f
proof (induction rule: ri_input_surface.induct)
  case FZero
  show ?case by simp
next
  case FPar
  show ?case by simp
next
  case (FNew a A P M K)
  show ?case by (rule impI, rule exI[where x=a], rule exI[where x=K],
      rule exI[where x=P], rule conjI, rule refl, rule conjI, rule FNew.hyps(1), rule FNew.hyps(2))
next
  case FRep
  show ?case by simp
next
  case FNIn
  show ?case by simp
next
  case FNOut
  show ?case by simp
next
  case FVIn
  show ?case by simp
next
  case FVOut
  show ?case by simp
next
  case FNG
  show ?case by simp
next
  case FVG
  show ?case by simp
qed

lemma ri_input_surface_new_at:
  assumes f: "ri_input_surface A (RIPNew a K P) M" and a: "a \<notin> A"
  shows "ri_input_surface A P M"
proof -
  have shape: "\<exists>b L Q. RIPNew a K P = RIPNew b L Q"
    by (rule exI[where x=a], rule exI[where x=K], rule exI[where x=P], rule refl)
  have w: "\<exists>b L Q. RIPNew a K P = RIPNew b L Q \<and> b \<notin> A \<and> ri_input_surface A Q M"
    by (rule mp, rule ri_input_surface_new_raw, rule f, rule shape)
  from w obtain b L Q where eq: "RIPNew a K P = RIPNew b L Q"
    and b: "b \<notin> A" and q: "ri_input_surface A Q M" by (elim exE conjE)
  show ?thesis
  proof (cases "a = b")
    case True
    have body: "P = Q" using eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    show ?thesis unfolding body by (fact q)
  next
    case False
    have fr: "atom a \<sharp> RIPNew a K P" by (simp add: fresh_def ri_proc_supp_new)
    have fr': "atom a \<sharp> RIPNew b L Q" by (fact fr[unfolded eq])
    have fq: "atom a \<sharp> Q" using fr' False by (auto simp: fresh_def ri_proc_supp_new)
    let ?p = "(atom b \<rightleftharpoons> atom a)"
    have alpha: "RIPNew b L Q = RIPNew a L (?p \<bullet> Q)"
      by (rule ri_proc_new_alpha, rule fq)
    have same: "RIPNew a K P = RIPNew a L (?p \<bullet> Q)" by (rule trans[OF eq alpha])
    have body: "?p \<bullet> Q = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
    have fixed: "\<forall>n\<in>A. ?p \<bullet> n = n"
    proof (rule ballI)
      fix n assume n: "n \<in> A"
      have bn: "atom b \<noteq> atom n" using b n by auto
      have an: "atom a \<noteq> atom n" using a n by auto
      show "?p \<bullet> n = n" by (rule ri_swap_fix_atom[OF bn an])
    qed
    have moved: "ri_input_surface A (?p \<bullet> Q) M"
      by (rule ri_input_surface_fixed_perm, rule q, rule fixed)
    show ?thesis by (fact moved[unfolded body])
  qed
qed

lemma ri_input_surface_new_iff:
  assumes a: "a \<notin> A"
  shows "ri_input_surface A (RIPNew a K P) M \<longleftrightarrow> ri_input_surface A P M"
  by (rule iffI, rule ri_input_surface_new_at, assumption, rule a, rule ri_input_surface.FNew, rule a, assumption)

lemma ri_input_surface_zero_iff:
  "ri_input_surface A RIPZero M \<longleftrightarrow> M = {#}"
proof (rule iffI)
  assume h: "ri_input_surface A RIPZero M"
  show "M = {#}" using h by (cases rule: ri_input_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#}"
  show "ri_input_surface A RIPZero M" unfolding h by (rule ri_input_surface.FZero)
qed

lemma ri_input_surface_rep_iff:
  "ri_input_surface A (RIPRep P) M \<longleftrightarrow> M = {#}"
proof (rule iffI)
  assume h: "ri_input_surface A (RIPRep P) M"
  show "M = {#}" using h by (cases rule: ri_input_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#}"
  show "ri_input_surface A (RIPRep P) M" unfolding h by (rule ri_input_surface.FRep)
qed

lemma ri_input_surface_nin_iff:
  "ri_input_surface A (RIPNIn a n K P) M \<longleftrightarrow> M = {#}"
proof (rule iffI)
  assume h: "ri_input_surface A (RIPNIn a n K P) M"
  show "M = {#}" using h by (cases rule: ri_input_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#}"
  show "ri_input_surface A (RIPNIn a n K P) M" unfolding h by (rule ri_input_surface.FNIn)
qed

lemma ri_input_surface_nout_iff:
  "ri_input_surface A (RIPNOut a n) M \<longleftrightarrow> M = {#}"
proof (rule iffI)
  assume h: "ri_input_surface A (RIPNOut a n) M"
  show "M = {#}" using h by (cases rule: ri_input_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#}"
  show "ri_input_surface A (RIPNOut a n) M" unfolding h by (rule ri_input_surface.FNOut)
qed

lemma ri_input_surface_vin_iff:
  "ri_input_surface A (RIPVIn e x P) M \<longleftrightarrow> M = {#ri_public_input A e#}"
proof (rule iffI)
  assume h: "ri_input_surface A (RIPVIn e x P) M"
  show "M = {#ri_public_input A e#}" using h by (cases rule: ri_input_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#ri_public_input A e#}"
  show "ri_input_surface A (RIPVIn e x P) M" unfolding h by (rule ri_input_surface.FVIn)
qed

lemma ri_input_surface_vout_iff:
  "ri_input_surface A (RIPVOut a v) M \<longleftrightarrow> M = {#}"
proof (rule iffI)
  assume h: "ri_input_surface A (RIPVOut a v) M"
  show "M = {#}" using h by (cases rule: ri_input_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#}"
  show "ri_input_surface A (RIPVOut a v) M" unfolding h by (rule ri_input_surface.FVOut)
qed

lemma ri_input_surface_ng_iff:
  "ri_input_surface A (RIPNGuard c P) M \<longleftrightarrow> M = {#}"
proof (rule iffI)
  assume h: "ri_input_surface A (RIPNGuard c P) M"
  show "M = {#}" using h by (cases rule: ri_input_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#}"
  show "ri_input_surface A (RIPNGuard c P) M" unfolding h by (rule ri_input_surface.FNG)
qed

lemma ri_input_surface_vg_iff:
  "ri_input_surface A (RIPVGuard c P) M \<longleftrightarrow> M = {#}"
proof (rule iffI)
  assume h: "ri_input_surface A (RIPVGuard c P) M"
  show "M = {#}" using h by (cases rule: ri_input_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#}"
  show "ri_input_surface A (RIPVGuard c P) M" unfolding h by (rule ri_input_surface.FVG)
qed

lemma ri_input_surface_par_iff:
  "ri_input_surface A (RIPPar P Q) M \<longleftrightarrow>
    (\<exists>L R. ri_input_surface A P L \<and> ri_input_surface A Q R \<and> M = L + R)"
proof (rule iffI)
  assume h: "ri_input_surface A (RIPPar P Q) M"
  show "\<exists>L R. ri_input_surface A P L \<and> ri_input_surface A Q R \<and> M = L + R"
    using h by (cases rule: ri_input_surface.cases) auto
next
  assume h: "\<exists>L R. ri_input_surface A P L \<and> ri_input_surface A Q R \<and> M = L + R"
  from h obtain L R where l: "ri_input_surface A P L" and r: "ri_input_surface A Q R" and m: "M = L + R"
    by (elim exE conjE)
  show "ri_input_surface A (RIPPar P Q) M" unfolding m by (rule ri_input_surface.FPar[OF l r])
qed

lemma ri_input_surface_total:
  assumes w: "ri_proc_wf G T P" and sub: "A \<subseteq> dom G"
  shows "\<exists>M. ri_input_surface A P M"
  using w sub
proof (induction rule: ri_proc_wf.induct)
  case WFZero
  show ?case by (rule exI[where x="{#}"], rule ri_input_surface.FZero)
next
  case (WFPar G T P Q)
  obtain L where l: "ri_input_surface A P L" using WFPar.IH(1)[OF WFPar.prems] by (elim exE)
  obtain R where r: "ri_input_surface A Q R" using WFPar.IH(2)[OF WFPar.prems] by (elim exE)
  show ?case by (rule exI[where x="L+R"], rule ri_input_surface.FPar[OF l r])
next
  case (WFNew G T n K P)
  have a: "n \<notin> A" using WFNew.prems WFNew.hyps(3) by auto
  have sub: "A \<subseteq> dom (G(n := Some K))" using WFNew.prems unfolding ri_scope_dom_update by auto
  obtain M where m: "ri_input_surface A P M" using WFNew.IH[OF sub] by (elim exE)
  show ?case by (rule exI[where x=M], rule ri_input_surface.FNew[OF a m])
next
  case WFRep
  show ?case by (rule exI[where x="{#}"], rule ri_input_surface.FRep)
next
  case WFNIn
  show ?case by (rule exI[where x="{#}"], rule ri_input_surface.FNIn)
next
  case WFNOut
  show ?case by (rule exI[where x="{#}"], rule ri_input_surface.FNOut)
next
  case WFVIn
  show ?case by (rule exI, rule ri_input_surface.FVIn)
next
  case WFVOut
  show ?case by (rule exI, rule ri_input_surface.FVOut)
next
  case WFNGuard
  show ?case by (rule exI[where x="{#}"], rule ri_input_surface.FNG)
next
  case WFVGuard
  show ?case by (rule exI[where x="{#}"], rule ri_input_surface.FVG)
qed

end
