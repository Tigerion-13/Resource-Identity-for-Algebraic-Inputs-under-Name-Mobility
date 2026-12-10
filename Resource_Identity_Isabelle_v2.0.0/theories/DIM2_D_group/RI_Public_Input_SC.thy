theory RI_Public_Input_SC
  imports RI_One_Shot_Test_Matching
begin

section \<open>Test Surface\<close>

(* Source theory: RI_Test_Surface (v1.1.0). Original body follows. *)

text \<open>A public surface records active heads, retaining multiplicity.
  Restriction coordinates are chosen outside the observed public set A.
  A private value output has a separate signature with subject None;
  it is not erased. Evaluation at the zero valuation is a semantic
  observation even when a value expression has free variables. This
  observation alone does not assert that a guard is true.\<close>
datatype ri_test_head = RITHRep | RITHNIn | RITHNOut | RITHVIn
  | RITHNG | RITHVG | RITHVOut "ri_name option" real

definition ri_test_subject where
  "ri_test_subject A a = (if a \<in> A then Some a else None)"

inductive ri_test_surface :: "ri_name set \<Rightarrow> 'd::fs ri_proc \<Rightarrow> ri_test_head multiset \<Rightarrow> bool" where
  FZero: "ri_test_surface A RIPZero {#}"
| FPar: "ri_test_surface A P M \<Longrightarrow> ri_test_surface A Q N \<Longrightarrow>
    ri_test_surface A (RIPPar P Q) (M + N)"
| FNew: "a \<notin> A \<Longrightarrow> ri_test_surface A P M \<Longrightarrow>
    ri_test_surface A (RIPNew a K P) M"
| FRep: "ri_test_surface A (RIPRep P) {#RITHRep#}"
| FNIn: "ri_test_surface A (RIPNIn a n K P) {#RITHNIn#}"
| FNOut: "ri_test_surface A (RIPNOut a n) {#RITHNOut#}"
| FVIn: "ri_test_surface A (RIPVIn e x P) {#RITHVIn#}"
| FVOut: "ri_test_surface A (RIPVOut a v) {#RITHVOut (ri_test_subject A a) (ri_closed_eval v)#}"
| FNG: "ri_test_surface A (RIPNGuard c P) {#RITHNG#}"
| FVG: "ri_test_surface A (RIPVGuard c P) {#RITHVG#}"

lemma ri_test_eval_perm:
  "ri_closed_eval (p \<bullet> v) = ri_closed_eval v"
  unfolding ri_closed_eval_def ri_value_perm_reindex ri_eval_reindex
  by (rule ri_eval_cong) (simp only: comp_apply)

lemma ri_test_subject_perm:
  assumes fixed: "\<forall>a\<in>A. p \<bullet> a = a"
  shows "ri_test_subject A (p \<bullet> b) = ri_test_subject A b"
proof (cases "b \<in> A")
  case True
  have eq: "p \<bullet> b = b" by (rule bspec[OF fixed True])
  show ?thesis by (simp only: eq)
next
  case False
  have outside: "p \<bullet> b \<notin> A"
  proof
    assume inside: "p \<bullet> b \<in> A"
    have eq: "p \<bullet> (p \<bullet> b) = p \<bullet> b" by (rule bspec[OF fixed inside])
    have inverse_eq: "(-p) \<bullet> (p \<bullet> (p \<bullet> b)) =
        (-p) \<bullet> (p \<bullet> b)"
      by (simp only: eq)
    have eq': "p \<bullet> b = b"
      using inverse_eq by (simp only: permute_minus_cancel)
    show False using False inside eq' by simp
  qed
  show ?thesis unfolding ri_test_subject_def using False outside by simp
qed

lemma ri_test_surface_fixed_perm:
  assumes f: "ri_test_surface A P M" and fixed: "\<forall>a\<in>A. p \<bullet> a = a"
  shows "ri_test_surface A (p \<bullet> P) M"
  using f fixed
proof (induction rule: ri_test_surface.induct)
  case FZero
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FZero)
next
  case FPar
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FPar, rule FPar.IH(1)[OF FPar.prems], rule FPar.IH(2)[OF FPar.prems])
next
  case (FNew a A P M K)
  have sub: "ri_test_subject A (p \<bullet> a) = ri_test_subject A a" by (rule ri_test_subject_perm[OF FNew.prems])
  have out: "p \<bullet> a \<notin> A" using sub FNew.hyps(1) unfolding ri_test_subject_def by (auto split: if_splits)
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_test_surface.FNew, rule out, rule FNew.IH[OF FNew.prems])
next
  case FRep
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FRep)
next
  case FNIn
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_test_surface.FNIn)
next
  case FNOut
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FNOut)
next
  case FVIn
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FVIn)
next
  case (FVOut A a v)
  have h: "ri_test_surface A (RIPVOut (p \<bullet> a) (p \<bullet> v))
      {#RITHVOut (ri_test_subject A (p \<bullet> a)) (ri_closed_eval (p \<bullet> v))#}"
    by (rule ri_test_surface.FVOut)
  show ?case unfolding ri_proc.perm_simps
    by (fact h[unfolded ri_test_subject_perm[OF FVOut.prems] ri_test_eval_perm])
next
  case FNG
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FNG)
next
  case FVG
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FVG)
qed

text \<open>Inverting a restriction uses the actual representative of the
  derivation, then aligns it with the requested representative. It does
  not identify alpha-equivalent binder coordinates syntactically.\<close>
lemma ri_test_surface_new_raw:
  assumes f: "ri_test_surface A S M"
  shows "(\<exists>a K P. S = RIPNew a K P) \<longrightarrow>
    (\<exists>b L Q. S = RIPNew b L Q \<and> b \<notin> A \<and> ri_test_surface A Q M)"
  using f
proof (induction rule: ri_test_surface.induct)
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

lemma ri_test_surface_new_at:
  assumes f: "ri_test_surface A (RIPNew a K P) M" and a: "a \<notin> A"
  shows "ri_test_surface A P M"
proof -
  have shape: "\<exists>b L Q. RIPNew a K P = RIPNew b L Q"
    by (rule exI[where x=a], rule exI[where x=K], rule exI[where x=P], rule refl)
  have w: "\<exists>b L Q. RIPNew a K P = RIPNew b L Q \<and> b \<notin> A \<and> ri_test_surface A Q M"
    by (rule mp, rule ri_test_surface_new_raw, rule f, rule shape)
  from w obtain b L Q where eq: "RIPNew a K P = RIPNew b L Q"
    and b: "b \<notin> A" and q: "ri_test_surface A Q M" by (elim exE conjE)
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
    have moved: "ri_test_surface A (?p \<bullet> Q) M"
      by (rule ri_test_surface_fixed_perm, rule q, rule fixed)
    show ?thesis by (fact moved[unfolded body])
  qed
qed

lemma ri_test_surface_new_iff:
  assumes a: "a \<notin> A"
  shows "ri_test_surface A (RIPNew a K P) M \<longleftrightarrow> ri_test_surface A P M"
  by (rule iffI, rule ri_test_surface_new_at, assumption, rule a, rule ri_test_surface.FNew, rule a, assumption)

lemma ri_test_surface_zero_iff:
  "ri_test_surface A RIPZero M \<longleftrightarrow> M = {#}"
proof (rule iffI)
  assume h: "ri_test_surface A RIPZero M"
  show "M = {#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#}"
  show "ri_test_surface A RIPZero M" unfolding h by (rule ri_test_surface.FZero)
qed

lemma ri_test_surface_rep_iff:
  "ri_test_surface A (RIPRep P) M \<longleftrightarrow> M = {#RITHRep#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPRep P) M"
  show "M = {#RITHRep#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHRep#}"
  show "ri_test_surface A (RIPRep P) M" unfolding h by (rule ri_test_surface.FRep)
qed

lemma ri_test_surface_nin_iff:
  "ri_test_surface A (RIPNIn a n K P) M \<longleftrightarrow> M = {#RITHNIn#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPNIn a n K P) M"
  show "M = {#RITHNIn#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHNIn#}"
  show "ri_test_surface A (RIPNIn a n K P) M" unfolding h by (rule ri_test_surface.FNIn)
qed

lemma ri_test_surface_nout_iff:
  "ri_test_surface A (RIPNOut a n) M \<longleftrightarrow> M = {#RITHNOut#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPNOut a n) M"
  show "M = {#RITHNOut#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHNOut#}"
  show "ri_test_surface A (RIPNOut a n) M" unfolding h by (rule ri_test_surface.FNOut)
qed

lemma ri_test_surface_vin_iff:
  "ri_test_surface A (RIPVIn e x P) M \<longleftrightarrow> M = {#RITHVIn#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPVIn e x P) M"
  show "M = {#RITHVIn#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHVIn#}"
  show "ri_test_surface A (RIPVIn e x P) M" unfolding h by (rule ri_test_surface.FVIn)
qed

lemma ri_test_surface_vout_iff:
  "ri_test_surface A (RIPVOut a v) M \<longleftrightarrow> M = {#RITHVOut (ri_test_subject A a) (ri_closed_eval v)#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPVOut a v) M"
  show "M = {#RITHVOut (ri_test_subject A a) (ri_closed_eval v)#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHVOut (ri_test_subject A a) (ri_closed_eval v)#}"
  show "ri_test_surface A (RIPVOut a v) M" unfolding h by (rule ri_test_surface.FVOut)
qed

lemma ri_test_surface_ng_iff:
  "ri_test_surface A (RIPNGuard c P) M \<longleftrightarrow> M = {#RITHNG#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPNGuard c P) M"
  show "M = {#RITHNG#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHNG#}"
  show "ri_test_surface A (RIPNGuard c P) M" unfolding h by (rule ri_test_surface.FNG)
qed

lemma ri_test_surface_vg_iff:
  "ri_test_surface A (RIPVGuard c P) M \<longleftrightarrow> M = {#RITHVG#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPVGuard c P) M"
  show "M = {#RITHVG#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHVG#}"
  show "ri_test_surface A (RIPVGuard c P) M" unfolding h by (rule ri_test_surface.FVG)
qed

lemma ri_test_surface_par_iff:
  "ri_test_surface A (RIPPar P Q) M \<longleftrightarrow>
    (\<exists>L R. ri_test_surface A P L \<and> ri_test_surface A Q R \<and> M = L + R)"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPPar P Q) M"
  show "\<exists>L R. ri_test_surface A P L \<and> ri_test_surface A Q R \<and> M = L + R"
    using h by (cases rule: ri_test_surface.cases) auto
next
  assume h: "\<exists>L R. ri_test_surface A P L \<and> ri_test_surface A Q R \<and> M = L + R"
  from h obtain L R where l: "ri_test_surface A P L" and r: "ri_test_surface A Q R" and m: "M = L + R"
    by (elim exE conjE)
  show "ri_test_surface A (RIPPar P Q) M" unfolding m by (rule ri_test_surface.FPar[OF l r])
qed

lemma ri_test_surface_total:
  assumes w: "ri_proc_wf G T P" and sub: "A \<subseteq> dom G"
  shows "\<exists>M. ri_test_surface A P M"
  using w sub
proof (induction rule: ri_proc_wf.induct)
  case WFZero
  show ?case by (rule exI[where x="{#}"], rule ri_test_surface.FZero)
next
  case (WFPar G T P Q)
  obtain L where l: "ri_test_surface A P L" using WFPar.IH(1)[OF WFPar.prems] by (elim exE)
  obtain R where r: "ri_test_surface A Q R" using WFPar.IH(2)[OF WFPar.prems] by (elim exE)
  show ?case by (rule exI[where x="L+R"], rule ri_test_surface.FPar[OF l r])
next
  case (WFNew G T n K P)
  have a: "n \<notin> A" using WFNew.prems WFNew.hyps(3) by auto
  have sub: "A \<subseteq> dom (G(n := Some K))" using WFNew.prems unfolding ri_scope_dom_update by auto
  obtain M where m: "ri_test_surface A P M" using WFNew.IH[OF sub] by (elim exE)
  show ?case by (rule exI[where x=M], rule ri_test_surface.FNew[OF a m])
next
  case WFRep
  show ?case by (rule exI[where x="{#RITHRep#}"], rule ri_test_surface.FRep)
next
  case WFNIn
  show ?case by (rule exI[where x="{#RITHNIn#}"], rule ri_test_surface.FNIn)
next
  case WFNOut
  show ?case by (rule exI[where x="{#RITHNOut#}"], rule ri_test_surface.FNOut)
next
  case WFVIn
  show ?case by (rule exI[where x="{#RITHVIn#}"], rule ri_test_surface.FVIn)
next
  case WFVOut
  show ?case by (rule exI, rule ri_test_surface.FVOut)
next
  case WFNGuard
  show ?case by (rule exI[where x="{#RITHNG#}"], rule ri_test_surface.FNG)
next
  case WFVGuard
  show ?case by (rule exI[where x="{#RITHVG#}"], rule ri_test_surface.FVG)
qed


section \<open>Test Surface SC\<close>

(* Source theory: RI_Test_Surface_SC (v1.1.0). Original body follows. *)

text \<open>Surface invariance is proved over the actual nineteen SC
  generators, including arbitrary intermediate terms and restrictions.
  The observation set stays fixed when the typing context grows.\<close>
lemma ri_test_surface_sc_iff:
  assumes sc: "ri_sc G T P Q" and sub: "A \<subseteq> dom G"
  shows "ri_test_surface A P M \<longleftrightarrow> ri_test_surface A Q M"
  using sc sub
proof (induction arbitrary: M rule: ri_sc.induct)
  case SCRef
  show ?case by (rule refl)
next
  case SCSym
  show ?case by (simp only: SCSym.IH[OF SCSym.prems])
next
  case SCTrans
  show ?case by (rule trans, rule SCTrans.IH(1)[OF SCTrans.prems], rule SCTrans.IH(2)[OF SCTrans.prems])
next
  case SCParUnit
  show ?case by (auto simp: ri_test_surface_par_iff ri_test_surface_zero_iff)
next
  case (SCParComm G T P Q)
  show ?case
  proof (rule iffI)
    assume h: "ri_test_surface A (RIPPar P Q) M"
    from h[unfolded ri_test_surface_par_iff] obtain L R where l: "ri_test_surface A P L" and r: "ri_test_surface A Q R" and m: "M = L+R" by (elim exE conjE)
    have e: "M = R+L" using m by (simp only: add.commute)
    show "ri_test_surface A (RIPPar Q P) M" unfolding e by (rule ri_test_surface.FPar[OF r l])
  next
    assume h: "ri_test_surface A (RIPPar Q P) M"
    from h[unfolded ri_test_surface_par_iff] obtain R L where r: "ri_test_surface A Q R" and l: "ri_test_surface A P L" and m: "M = R+L" by (elim exE conjE)
    have e: "M = L+R" using m by (simp only: add.commute)
    show "ri_test_surface A (RIPPar P Q) M" unfolding e by (rule ri_test_surface.FPar[OF l r])
  qed
next
  case (SCParAssoc G T P Q R)
  show ?case
  proof (rule iffI)
    assume h: "ri_test_surface A (RIPPar (RIPPar P Q) R) M"
    have outer: "\<exists>L Z. ri_test_surface A (RIPPar P Q) L \<and> ri_test_surface A R Z \<and> M = L+Z"
      by (rule ri_test_surface_par_iff[THEN iffD1], rule h)
    from outer obtain L Z where l: "ri_test_surface A (RIPPar P Q) L" and r: "ri_test_surface A R Z" and m: "M = L+Z" by (elim exE conjE)
    from l[unfolded ri_test_surface_par_iff] obtain X Y where p: "ri_test_surface A P X" and q: "ri_test_surface A Q Y" and m': "L = X+Y" by (elim exE conjE)
    have e: "M = X+(Y+Z)" using m by (simp only: m' add.assoc)
    show "ri_test_surface A (RIPPar P (RIPPar Q R)) M" unfolding e
      by (rule ri_test_surface.FPar, rule p, rule ri_test_surface.FPar[OF q r])
  next
    assume h: "ri_test_surface A (RIPPar P (RIPPar Q R)) M"
    have outer: "\<exists>X L. ri_test_surface A P X \<and> ri_test_surface A (RIPPar Q R) L \<and> M = X+L"
      by (rule ri_test_surface_par_iff[THEN iffD1], rule h)
    from outer obtain X L where p: "ri_test_surface A P X" and l: "ri_test_surface A (RIPPar Q R) L" and m: "M = X+L" by (elim exE conjE)
    from l[unfolded ri_test_surface_par_iff] obtain Y Z where q: "ri_test_surface A Q Y" and r: "ri_test_surface A R Z" and m': "L = Y+Z" by (elim exE conjE)
    have e: "M = (X+Y)+Z" using m by (simp only: m' add.assoc)
    show "ri_test_surface A (RIPPar (RIPPar P Q) R) M" unfolding e
      by (rule ri_test_surface.FPar, rule ri_test_surface.FPar[OF p q], rule r)
  qed
next
  case (SCNewUnit n G T K)
  have a: "n \<notin> A" using SCNewUnit.prems SCNewUnit.hyps(1) by auto
  show ?case by (simp only: ri_test_surface_new_iff[OF a])
next
  case (SCNewComm a G b T K L P)
  have a: "a \<notin> A" and b: "b \<notin> A" using SCNewComm.prems SCNewComm.hyps(1,2) by auto
  show ?case by (simp only: ri_test_surface_new_iff[OF a] ri_test_surface_new_iff[OF b])
next
  case (SCExtr a G P T K Q)
  have a: "a \<notin> A" using SCExtr.prems SCExtr.hyps(1) by auto
  show ?case by (simp only: ri_test_surface_new_iff[OF a] ri_test_surface_par_iff)
next
  case (SCAlgOut G a D T v w)
  have pe: "ri_poly_eq v w" using SCAlgOut.hyps(2) unfolding ri_value_eq_def by (elim conjE)
  have eq: "ri_closed_eval v = ri_closed_eval w" unfolding ri_closed_eval_def
    by (rule ri_poly_eq_eval, rule pe)
  show ?case by (simp only: ri_test_surface_vout_iff eq)
next
  case SCAlgNGuard
  show ?case by (simp only: ri_test_surface_ng_iff)
next
  case SCAlgVGuard
  show ?case by (simp only: ri_test_surface_vg_iff)
next
  case SCPar
  show ?case by (simp only: ri_test_surface_par_iff SCPar.IH(1)[OF SCPar.prems] SCPar.IH(2)[OF SCPar.prems])
next
  case SCRep
  show ?case by (simp only: ri_test_surface_rep_iff)
next
  case (SCNew G T a K P Q)
  have a: "a \<notin> A" using SCNew.prems SCNew.hyps(3) by auto
  have sub: "A \<subseteq> dom (G(a := Some K))" using SCNew.prems unfolding ri_scope_dom_update by auto
  show ?case by (simp only: ri_test_surface_new_iff[OF a] SCNew.IH[OF sub])
next
  case SCNIn
  show ?case by (simp only: ri_test_surface_nin_iff)
next
  case SCVIn
  show ?case by (simp only: ri_test_surface_vin_iff)
next
  case SCNGuard
  show ?case by (simp only: ri_test_surface_ng_iff)
next
  case SCVGuard
  show ?case by (simp only: ri_test_surface_vg_iff)
qed

lemma ri_test_surface_plug_split:
  assumes c: "ri_act_wf G T C H U" and sub: "A \<subseteq> dom G"
    and f: "ri_test_surface A (ri_act_plug C P) M"
  shows "\<exists>N B. ri_test_surface A P N \<and> M = N + B"
  using c sub f
proof (induction arbitrary: M rule: ri_act_wf.induct)
  case AHole
  have p: "ri_test_surface A P M" using AHole.prems(2) by (simp only: ri_act_plug.simps)
  show ?case by (rule exI[where x=M], rule exI[where x="{#}"], rule conjI, rule p, simp)
next
  case (ALeft G T C H U R)
  have h: "ri_test_surface A (RIPPar (ri_act_plug C P) R) M"
    using ALeft.prems(2) by (simp only: ri_act_plug.simps)
  from h[unfolded ri_test_surface_par_iff] obtain L S where l: "ri_test_surface A (ri_act_plug C P) L"
    and m: "M = L + S" by (elim exE conjE)
  from ALeft.IH[OF ALeft.prems(1) l] obtain N B where n: "ri_test_surface A P N" and e: "L = N + B" by (elim exE conjE)
  have eq: "M = N + (B + S)" using m e by (simp add: add.assoc)
  show ?case by (rule exI[where x=N], rule exI[where x="B+S"], rule conjI, rule n, rule eq)
next
  case (ARight G T R C H U)
  have h: "ri_test_surface A (RIPPar R (ri_act_plug C P)) M"
    using ARight.prems(2) by (simp only: ri_act_plug.simps)
  from h[unfolded ri_test_surface_par_iff] obtain S L where l: "ri_test_surface A (ri_act_plug C P) L"
    and m: "M = S + L" by (elim exE conjE)
  from ARight.IH[OF ARight.prems(1) l] obtain N B where n: "ri_test_surface A P N" and e: "L = N + B" by (elim exE conjE)
  have eq: "M = N + (B + S)" using m e by (simp add: ac_simps)
  show ?case by (rule exI[where x=N], rule exI[where x="B+S"], rule conjI, rule n, rule eq)
next
  case (ANew G T a K C H U)
  have a: "a \<notin> A" using ANew.prems(1) ANew.hyps(3) by auto
  have sub: "A \<subseteq> dom (G(a := Some K))" using ANew.prems(1) unfolding ri_scope_dom_update by auto
  have h: "ri_test_surface A (ri_act_plug C P) M"
    using ANew.prems(2) by (simp only: ri_act_plug.simps ri_test_surface_new_iff[OF a])
  show ?case by (rule ANew.IH[OF sub h])
qed

lemma ri_test_surface_red_exposure:
  assumes r: "ri_red k G T P Q" and sub: "A \<subseteq> dom G" and f: "ri_test_surface A P M"
  obtains C H U L R N B where "ri_act_wf G T C H U" "ri_prim k H U L R"
    "ri_sc G T P (ri_act_plug C L)" "ri_sc G T (ri_act_plug C R) Q"
    "ri_test_surface A L N" "M = N + B"
proof -
  from r obtain C H U L R where c: "ri_act_wf G T C H U" and p: "ri_prim k H U L R"
    and l: "ri_sc G T P (ri_act_plug C L)" and s: "ri_sc G T (ri_act_plug C R) Q"
    by (rule ri_red_single_primitive)
  have h: "ri_test_surface A (ri_act_plug C L) M"
    by (rule ri_test_surface_sc_iff[OF l sub, THEN iffD1], rule f)
  from ri_test_surface_plug_split[OF c sub h] obtain N B where n: "ri_test_surface A L N" and e: "M = N+B"
    by (elim exE conjE)
  show thesis by (rule that, rule c, rule p, rule l, rule s, rule n, rule e)
qed


section \<open>One Shot Exposure\<close>

(* Source theory: RI_One_Shot_Exposure (v1.1.0). Original body follows. *)

text \<open>Concrete multiset equations for both provider presentations.
  The head abstraction retains each parallel occurrence even when its
  subject and evaluated payload coincide with another occurrence.\<close>
lemma ri_test_provider_surface:
  "ri_test_surface A (ri_provider_list e u rs :: 'd::fs ri_proc) M \<longleftrightarrow>
    M = mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho e r)) (ri_closed_eval (u r))) rs)"
  by (induction rs arbitrary: M) (auto simp: ri_test_surface_zero_iff ri_test_surface_par_iff ri_test_surface_vout_iff)

lemma ri_test_integer_surface:
  fixes z :: "'idx \<Rightarrow> int"
  shows "ri_test_surface A (ri_test_list (\<lambda>j. RIPVOut (subj j) (RI_C (of_int (z j)))) os :: 'd::fs ri_proc) M
    \<longleftrightarrow> M = mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os)"
  by (induction os arbitrary: M) (auto simp: ri_test_surface_zero_iff ri_test_surface_par_iff ri_test_surface_vout_iff ri_closed_eval_def)

lemma ri_one_shot_surface:
  fixes z :: "'idx \<Rightarrow> int"
  shows "ri_test_surface A (ri_one_shot subj z os e x c s :: 'd::fs ri_proc) M
    \<longleftrightarrow> M = mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os) + {#RITHVIn#}"
  unfolding ri_one_shot_def
  by (auto simp: ri_test_surface_par_iff ri_test_integer_surface ri_test_surface_vin_iff)

lemma ri_test_primitive_requires_vsync:
  assumes p: "ri_prim k G T L R" and f: "ri_test_surface A L N"
    and allowed: "\<forall>h\<in>set_mset N. h = RITHVIn \<or> (\<exists>a v. h = RITHVOut a v)"
  shows "\<exists>e x P rs u D. L = RIPPar (ri_provider_list e u rs) (RIPVIn e x P) \<and>
    ri_provider_enum k e rs \<and> ri_payload_resources G T k e u \<and> ri_input_dim G e D \<and>
    x \<notin> dom T \<and> ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P R"
  using p f allowed
proof (induction rule: ri_prim.induct)
  case NCom
  show ?case using NCom.prems by (auto simp: ri_test_surface_par_iff ri_test_surface_nout_iff ri_test_surface_nin_iff)
next
  case Spawn
  show ?case using Spawn.prems by (auto simp: ri_test_surface_rep_iff)
next
  case NGTrue
  show ?case using NGTrue.prems by (auto simp: ri_test_surface_ng_iff)
next
  case NGFalse
  show ?case using NGFalse.prems by (auto simp: ri_test_surface_ng_iff)
next
  case VGTrue
  show ?case using VGTrue.prems by (auto simp: ri_test_surface_vg_iff)
next
  case VGFalse
  show ?case using VGFalse.prems by (auto simp: ri_test_surface_vg_iff)
next
  case (VSync k e rs G T u D x P Q)
  show ?case by (rule exI[where x=e], rule exI[where x=x], rule exI[where x=P],
      rule exI[where x=rs], rule exI[where x=u], rule exI[where x=D],
      rule conjI, rule refl, rule conjI, rule VSync.hyps(1), rule conjI, rule VSync.hyps(2),
      rule conjI, rule VSync.hyps(3), rule conjI, rule VSync.hyps(4), rule VSync.hyps(5))
qed

lemma ri_test_provider_head_member:
  assumes h: "h \<in># mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os)"
  shows "\<exists>a v. h = RITHVOut a v"
  using h by auto

text \<open>Every actual first reduction of a canonical test exposes a
  V-Sync, with its actual substitution and a multiset decomposition.
  This is a necessary condition, not yet the full success reflection:
  the identity of the exposed input expression and its continuation
  are not encoded in the surface head tag.\<close>
lemma ri_one_shot_first_exposure:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_red k G T (ri_one_shot subj z os e x c s) Q"
    and sub: "A \<subseteq> dom G"
  obtains C H U f y P rs u D R B where
    "ri_act_wf G T C H U"
    "ri_sc G T (ri_one_shot subj z os e x c s)
       (ri_act_plug C (RIPPar (ri_provider_list f u rs) (RIPVIn f y P)))"
    "ri_provider_enum k f rs" "ri_payload_resources H U k f u"
    "ri_input_dim H f D" "y \<notin> dom U"
    "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k f u)) P R"
    "ri_sc G T (ri_act_plug C R) Q"
    "mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os) =
     mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho f r)) (ri_closed_eval (u r))) rs) + B"
proof -
  let ?M = "mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os)"
  have front: "ri_test_surface A (ri_one_shot subj z os e x c s :: 'd ri_proc) (?M + {#RITHVIn#})"
    by (rule ri_one_shot_surface[THEN iffD2], rule refl)
  from r sub front obtain C H U L R N B where ctx: "ri_act_wf G T C H U" and prim: "ri_prim k H U L R"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s) (ri_act_plug C L)"
    and post: "ri_sc G T (ri_act_plug C R) Q"
    and n: "ri_test_surface A L N" and eq: "?M + {#RITHVIn#} = N+B"
    by (rule ri_test_surface_red_exposure)
  have allowed: "\<forall>h\<in>set_mset N. h = RITHVIn \<or> (\<exists>a v. h = RITHVOut a v)"
  proof (rule ballI)
    fix h assume h: "h \<in> set_mset N"
    have mem: "h \<in># N+B" using h by simp
    have mem': "h \<in># ?M + {#RITHVIn#}" by (fact mem[unfolded eq[symmetric]])
    show "h = RITHVIn \<or> (\<exists>a v. h = RITHVOut a v)" using mem' by auto
  qed
  from ri_test_primitive_requires_vsync[OF prim n allowed] obtain f y P rs u D where
    shape: "L = RIPPar (ri_provider_list f u rs) (RIPVIn f y P)"
    and en: "ri_provider_enum k f rs" and pay: "ri_payload_resources H U k f u"
    and dim: "ri_input_dim H f D" and fresh: "y \<notin> dom U"
    and step: "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k f u)) P R"
    by (elim exE conjE)
  let ?V = "mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho f r)) (ri_closed_eval (u r))) rs)"
  have nn: "N = ?V + {#RITHVIn#}"
    using n unfolding shape ri_test_surface_par_iff ri_test_provider_surface ri_test_surface_vin_iff by auto
  have eq': "?M + {#RITHVIn#} = (?V+B) + {#RITHVIn#}"
    using eq unfolding nn by (simp add: ac_simps)
  have cancel: "?M = ?V+B" using eq' by simp
  show thesis by (rule that, rule ctx, rule pre[unfolded shape], rule en, rule pay, rule dim, rule fresh, rule step, rule post, rule cancel)
qed


lemma ri_one_shot_no_initial_success:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fresh: "s \<notin> subj ` set os"
  shows "\<not> ri_barb G T (ri_one_shot subj z os e x c s) s"
proof
  assume barb: "ri_barb G T (ri_one_shot subj z os e x c s) s"
  from barb obtain C H U L where pub: "s \<in> dom G" and c: "ri_act_wf G T C H U"
    and w: "ri_proc_wf H U L" and out: "ri_output_on s L"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s) (ri_act_plug C L)"
    and fn: "s \<in> ri_proc_names (ri_act_plug C L)" by (rule ri_barbE)
  let ?A = "dom G"
  let ?M = "mset (map (\<lambda>j. RITHVOut (ri_test_subject ?A (subj j)) (of_int (z j))) os) + {#RITHVIn#}"
  have f: "ri_test_surface ?A (ri_one_shot subj z os e x c s :: 'd ri_proc) ?M"
    by (rule ri_one_shot_surface[THEN iffD2], rule refl)
  have sub: "?A \<subseteq> dom G" by (rule subset_refl)
  have v: "ri_test_surface ?A (ri_act_plug C L) ?M"
    by (rule ri_test_surface_sc_iff[OF pre sub, THEN iffD1], rule f)
  from ri_test_surface_plug_split[OF c sub v] obtain N B where n: "ri_test_surface ?A L N" and eq: "?M = N+B" by (elim exE conjE)
  from out show False unfolding ri_output_on_def
  proof (elim disjE exE)
    fix m assume shape: "L = RIPNOut s m"
    have nn: "N = {#RITHNOut#}" using n unfolding shape ri_test_surface_nout_iff by assumption
    have mem: "RITHNOut \<in># N+B" unfolding nn by simp
    have mem': "RITHNOut \<in># ?M" by (fact mem[unfolded eq[symmetric]])
    have in_prov: "RITHNOut \<in>#
        mset (map (\<lambda>j. RITHVOut (ri_test_subject ?A (subj j)) (of_int (z j))) os)"
      using mem' by simp
    have impossible: "\<exists>a v. RITHNOut = RITHVOut a v"
      by (rule ri_test_provider_head_member[where A="?A" and subj=subj and z=z and os=os],
          rule in_prov)
    from impossible show False by simp
  next
    fix w assume shape: "L = RIPVOut s w"
    have sub_s: "ri_test_subject ?A s = Some s" using pub unfolding ri_test_subject_def by simp
    have nn: "N = {#RITHVOut (Some s) (ri_closed_eval w)#}" using n unfolding shape ri_test_surface_vout_iff sub_s by assumption
    have mem: "RITHVOut (Some s) (ri_closed_eval w) \<in># N+B" unfolding nn by simp
    have mem': "RITHVOut (Some s) (ri_closed_eval w) \<in># ?M" by (fact mem[unfolded eq[symmetric]])
    have ex: "\<exists>j\<in>set os. ri_test_subject ?A (subj j) = Some s" using mem' by auto
    from ex obtain j where j: "j \<in> set os" and e: "ri_test_subject ?A (subj j) = Some s" by (elim bexE)
    have name: "subj j = s" using e unfolding ri_test_subject_def by (auto split: if_splits)
    show False using fresh j name by auto
  qed
qed


section \<open>Test Selected Matching\<close>

(* Source theory: RI_Test_Selected_Matching (v1.1.0). Original body follows. *)

text \<open>Recover selected original provider identifiers from an actual
  exposed multiset with a remainder. No setification of signatures is
  allowed; the recursive selection removes exactly one occurrence.\<close>
lemma ri_signature_select_list:
  fixes F :: "'r \<Rightarrow> 'a" and J :: "'idx \<Rightarrow> 'a"
  assumes ds: "distinct xs"
    and eq: "mset (map J xs) = mset (map F rs) + B"
  shows "\<exists>ys. distinct ys \<and> set ys \<subseteq> set xs \<and> mset (map J ys) = mset (map F rs)"
  using ds eq
proof (induction rs arbitrary: xs)
  case Nil
  show ?case by (rule exI[where x="[]"], simp)
next
  case (Cons r rs)
  have mem: "F r \<in># mset (map F (r#rs)) + B" by simp
  have mem': "F r \<in># mset (map J xs)" by (fact mem[unfolded Cons.prems(2)[symmetric]])
  have image: "F r \<in> J ` set xs" using mem' by simp
  from image obtain j where j: "j \<in> set xs" and sig: "J j = F r" by (elim imageE) simp
  obtain ls bs where shape: "xs = ls @ j # bs" using split_list[OF j] by (elim exE)
  let ?rest = "ls @ bs"
  have dj: "distinct ?rest" and nj: "j \<notin> set ?rest" using Cons.prems(1) unfolding shape by (auto simp: distinct_append)
  have left: "mset (map J xs) = {#J j#} + mset (map J ?rest)" unfolding shape by (simp add: ac_simps)
  have right: "mset (map F (r#rs)) + B = {#F r#} + (mset (map F rs) + B)" by (simp add: add.assoc)
  have cancel: "{#F r#} + mset (map J ?rest) = {#F r#} + (mset (map F rs) + B)"
    by (fact Cons.prems(2)[unfolded left right sig])
  have rem: "mset (map J ?rest) = mset (map F rs) + B" using cancel by simp
  from Cons.IH[OF dj rem] obtain ys where dy: "distinct ys" and sub: "set ys \<subseteq> set ?rest"
    and e: "mset (map J ys) = mset (map F rs)" by (elim exE conjE)
  have fresh: "j \<notin> set ys" using nj sub by auto
  have d: "distinct (j#ys)" using dy fresh by simp
  have s: "set (j#ys) \<subseteq> set xs" using j sub unfolding shape by auto
  have lhs: "mset (map J (j#ys)) = {#J j#} + mset (map J ys)"
    by simp
  have rhs: "mset (map F (r#rs)) = {#F r#} + mset (map F rs)"
    by simp
  have middle: "{#J j#} + mset (map J ys) = {#F r#} + mset (map F rs)"
    by (simp only: sig e)
  have em: "mset (map J (j#ys)) = mset (map F (r#rs))"
    by (rule trans, rule lhs, rule trans, rule middle, rule rhs[symmetric])
  show ?case by (rule exI[where x="j#ys"], rule conjI, rule d, rule conjI, rule s, rule em)
qed

lemma ri_signature_matching_remainder:
  fixes F :: "'r \<Rightarrow> 'a" and J :: "'idx \<Rightarrow> 'a"
  assumes dr: "distinct rs" and ds: "distinct xs"
    and eq: "mset (map J xs) = mset (map F rs) + B"
  shows "\<exists>i. inj_on i (set rs) \<and> i ` set rs \<subseteq> set xs \<and> (\<forall>r\<in>set rs. J (i r) = F r)"
proof -
  from ri_signature_select_list[OF ds eq] obtain ys where dy: "distinct ys" and sub: "set ys \<subseteq> set xs"
    and e: "mset (map J ys) = mset (map F rs)" by (elim exE conjE)
  from ri_signature_matching[OF dr dy e[symmetric]] obtain i where inj: "inj_on i (set rs)"
    and im: "i ` set rs = set ys" and sig: "\<forall>r\<in>set rs. J (i r) = F r" by (elim exE conjE)
  have s: "i ` set rs \<subseteq> set xs" unfolding im by (fact sub)
  show ?thesis by (rule exI[where x=i], rule conjI, rule inj, rule conjI, rule s, rule sig)
qed

lemma ri_exposed_provider_matching:
  fixes z :: "'idx \<Rightarrow> int"
  assumes en: "ri_provider_enum k f rs" and ds: "distinct os"
    and pub: "\<forall>j\<in>set os. subj j \<in> A"
    and eq: "mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os) =
      mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho f r)) (ri_closed_eval (u r))) rs) + B"
  shows "\<exists>i. inj_on i (ri_resources k f) \<and> i ` ri_resources k f \<subseteq> set os \<and>
    (\<forall>r\<in>ri_resources k f. subj (i r) = ri_rho f r \<and> ri_closed_eval (u r) = of_int (z (i r)))"
proof -
  have dr: "distinct rs" and sr: "set rs = ri_resources k f" using en unfolding ri_provider_enum_def by auto
  let ?F = "\<lambda>r. RITHVOut (ri_test_subject A (ri_rho f r)) (ri_closed_eval (u r))"
  let ?J = "\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))"
  have ex: "\<exists>i. inj_on i (set rs) \<and> i ` set rs \<subseteq> set os \<and> (\<forall>r\<in>set rs. ?J (i r) = ?F r)"
    by (rule ri_signature_matching_remainder[where F="?F" and J="?J" and B=B], rule dr, rule ds, rule eq)
  from ex obtain i where inj: "inj_on i (set rs)" and im: "i ` set rs \<subseteq> set os"
    and sig: "\<forall>r\<in>set rs. ?J (i r) = ?F r" by (elim exE conjE)
  have point: "\<forall>r\<in>set rs. subj (i r) = ri_rho f r \<and> ri_closed_eval (u r) = of_int (z (i r))"
  proof (rule ballI)
    fix r assume r: "r \<in> set rs"
    have mem: "i r \<in> set os" by (rule subsetD, rule im, rule imageI, rule r)
    have a: "subj (i r) \<in> A" by (rule bspec[OF pub mem])
    have h: "?J (i r) = ?F r" by (rule bspec[OF sig r])
    have names: "Some (subj (i r)) = ri_test_subject A (ri_rho f r)" using h a unfolding ri_test_subject_def by auto
    have name: "subj (i r) = ri_rho f r" using names unfolding ri_test_subject_def by (auto split: if_splits)
    have val: "ri_closed_eval (u r) = of_int (z (i r))" using h by simp
    show "subj (i r) = ri_rho f r \<and> ri_closed_eval (u r) = of_int (z (i r))" by (rule conjI[OF name val])
  qed
  show ?thesis unfolding sr[symmetric] by (rule exI[where x=i], rule conjI, rule inj, rule conjI, rule im, rule point)
qed


section \<open>Public Input Surface\<close>

(* Source theory: RI_Public_Input_Surface (v1.1.0). Original body follows. *)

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


section \<open>Public Input SC\<close>

(* Source theory: RI_Public_Input_SC (v1.1.0). Original body follows. *)

text \<open>Surface invariance is proved over the actual nineteen SC
  generators, including arbitrary intermediate terms and restrictions.
  The observation set stays fixed when the typing context grows.\<close>
lemma ri_input_surface_sc_iff:
  assumes sc: "ri_sc G T P Q" and sub: "A \<subseteq> dom G"
  shows "ri_input_surface A P M \<longleftrightarrow> ri_input_surface A Q M"
  using sc sub
proof (induction arbitrary: M rule: ri_sc.induct)
  case SCRef
  show ?case by (rule refl)
next
  case SCSym
  show ?case by (simp only: SCSym.IH[OF SCSym.prems])
next
  case SCTrans
  show ?case by (rule trans, rule SCTrans.IH(1)[OF SCTrans.prems], rule SCTrans.IH(2)[OF SCTrans.prems])
next
  case SCParUnit
  show ?case by (auto simp: ri_input_surface_par_iff ri_input_surface_zero_iff)
next
  case (SCParComm G T P Q)
  show ?case
  proof (rule iffI)
    assume h: "ri_input_surface A (RIPPar P Q) M"
    from h[unfolded ri_input_surface_par_iff] obtain L R where l: "ri_input_surface A P L" and r: "ri_input_surface A Q R" and m: "M = L+R" by (elim exE conjE)
    have e: "M = R+L" using m by (simp only: add.commute)
    show "ri_input_surface A (RIPPar Q P) M" unfolding e by (rule ri_input_surface.FPar[OF r l])
  next
    assume h: "ri_input_surface A (RIPPar Q P) M"
    from h[unfolded ri_input_surface_par_iff] obtain R L where r: "ri_input_surface A Q R" and l: "ri_input_surface A P L" and m: "M = R+L" by (elim exE conjE)
    have e: "M = L+R" using m by (simp only: add.commute)
    show "ri_input_surface A (RIPPar P Q) M" unfolding e by (rule ri_input_surface.FPar[OF l r])
  qed
next
  case (SCParAssoc G T P Q R)
  show ?case
  proof (rule iffI)
    assume h: "ri_input_surface A (RIPPar (RIPPar P Q) R) M"
    have outer: "\<exists>L Z. ri_input_surface A (RIPPar P Q) L \<and> ri_input_surface A R Z \<and> M = L+Z"
      by (rule ri_input_surface_par_iff[THEN iffD1], rule h)
    from outer obtain L Z where l: "ri_input_surface A (RIPPar P Q) L" and r: "ri_input_surface A R Z" and m: "M = L+Z" by (elim exE conjE)
    from l[unfolded ri_input_surface_par_iff] obtain X Y where p: "ri_input_surface A P X" and q: "ri_input_surface A Q Y" and m': "L = X+Y" by (elim exE conjE)
    have e: "M = X+(Y+Z)" using m by (simp only: m' add.assoc)
    show "ri_input_surface A (RIPPar P (RIPPar Q R)) M" unfolding e
      by (rule ri_input_surface.FPar, rule p, rule ri_input_surface.FPar[OF q r])
  next
    assume h: "ri_input_surface A (RIPPar P (RIPPar Q R)) M"
    have outer: "\<exists>X L. ri_input_surface A P X \<and> ri_input_surface A (RIPPar Q R) L \<and> M = X+L"
      by (rule ri_input_surface_par_iff[THEN iffD1], rule h)
    from outer obtain X L where p: "ri_input_surface A P X" and l: "ri_input_surface A (RIPPar Q R) L" and m: "M = X+L" by (elim exE conjE)
    from l[unfolded ri_input_surface_par_iff] obtain Y Z where q: "ri_input_surface A Q Y" and r: "ri_input_surface A R Z" and m': "L = Y+Z" by (elim exE conjE)
    have e: "M = (X+Y)+Z" using m by (simp only: m' add.assoc)
    show "ri_input_surface A (RIPPar (RIPPar P Q) R) M" unfolding e
      by (rule ri_input_surface.FPar, rule ri_input_surface.FPar[OF p q], rule r)
  qed
next
  case (SCNewUnit n G T K)
  have a: "n \<notin> A" using SCNewUnit.prems SCNewUnit.hyps(1) by auto
  show ?case by (simp only: ri_input_surface_new_iff[OF a])
next
  case (SCNewComm a G b T K L P)
  have a: "a \<notin> A" and b: "b \<notin> A" using SCNewComm.prems SCNewComm.hyps(1,2) by auto
  show ?case by (simp only: ri_input_surface_new_iff[OF a] ri_input_surface_new_iff[OF b])
next
  case (SCExtr a G P T K Q)
  have a: "a \<notin> A" using SCExtr.prems SCExtr.hyps(1) by auto
  show ?case by (simp only: ri_input_surface_new_iff[OF a] ri_input_surface_par_iff)
next
  case SCAlgOut
  show ?case by (simp only: ri_input_surface_vout_iff)
next
  case SCAlgNGuard
  show ?case by (simp only: ri_input_surface_ng_iff)
next
  case SCAlgVGuard
  show ?case by (simp only: ri_input_surface_vg_iff)
next
  case SCPar
  show ?case by (simp only: ri_input_surface_par_iff SCPar.IH(1)[OF SCPar.prems] SCPar.IH(2)[OF SCPar.prems])
next
  case SCRep
  show ?case by (simp only: ri_input_surface_rep_iff)
next
  case (SCNew G T a K P Q)
  have a: "a \<notin> A" using SCNew.prems SCNew.hyps(3) by auto
  have sub: "A \<subseteq> dom (G(a := Some K))" using SCNew.prems unfolding ri_scope_dom_update by auto
  show ?case by (simp only: ri_input_surface_new_iff[OF a] SCNew.IH[OF sub])
next
  case SCNIn
  show ?case by (simp only: ri_input_surface_nin_iff)
next
  case SCVIn
  show ?case by (simp only: ri_input_surface_vin_iff)
next
  case SCNGuard
  show ?case by (simp only: ri_input_surface_ng_iff)
next
  case SCVGuard
  show ?case by (simp only: ri_input_surface_vg_iff)
qed

lemma ri_input_surface_plug_split:
  assumes c: "ri_act_wf G T C H U" and sub: "A \<subseteq> dom G"
    and f: "ri_input_surface A (ri_act_plug C P) M"
  shows "\<exists>N B. ri_input_surface A P N \<and> M = N + B"
  using c sub f
proof (induction arbitrary: M rule: ri_act_wf.induct)
  case AHole
  have p: "ri_input_surface A P M" using AHole.prems(2) by (simp only: ri_act_plug.simps)
  show ?case by (rule exI[where x=M], rule exI[where x="{#}"], rule conjI, rule p, simp)
next
  case (ALeft G T C H U R)
  have h: "ri_input_surface A (RIPPar (ri_act_plug C P) R) M"
    using ALeft.prems(2) by (simp only: ri_act_plug.simps)
  from h[unfolded ri_input_surface_par_iff] obtain L S where l: "ri_input_surface A (ri_act_plug C P) L"
    and m: "M = L + S" by (elim exE conjE)
  from ALeft.IH[OF ALeft.prems(1) l] obtain N B where n: "ri_input_surface A P N" and e: "L = N + B" by (elim exE conjE)
  have eq: "M = N + (B + S)" using m e by (simp add: add.assoc)
  show ?case by (rule exI[where x=N], rule exI[where x="B+S"], rule conjI, rule n, rule eq)
next
  case (ARight G T R C H U)
  have h: "ri_input_surface A (RIPPar R (ri_act_plug C P)) M"
    using ARight.prems(2) by (simp only: ri_act_plug.simps)
  from h[unfolded ri_input_surface_par_iff] obtain S L where l: "ri_input_surface A (ri_act_plug C P) L"
    and m: "M = S + L" by (elim exE conjE)
  from ARight.IH[OF ARight.prems(1) l] obtain N B where n: "ri_input_surface A P N" and e: "L = N + B" by (elim exE conjE)
  have eq: "M = N + (B + S)" using m e by (simp add: ac_simps)
  show ?case by (rule exI[where x=N], rule exI[where x="B+S"], rule conjI, rule n, rule eq)
next
  case (ANew G T a K C H U)
  have a: "a \<notin> A" using ANew.prems(1) ANew.hyps(3) by auto
  have sub: "A \<subseteq> dom (G(a := Some K))" using ANew.prems(1) unfolding ri_scope_dom_update by auto
  have h: "ri_input_surface A (ri_act_plug C P) M"
    using ANew.prems(2) by (simp only: ri_act_plug.simps ri_input_surface_new_iff[OF a])
  show ?case by (rule ANew.IH[OF sub h])
qed

end
