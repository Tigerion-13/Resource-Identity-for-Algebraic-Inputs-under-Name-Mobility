theory RI_Process_Typing
  imports RI_Process_Syntax
begin

text \<open>FV157 P-Zero through P-VGuard. The paper ranges over finite
  partial contexts; the explicit finite premises enforce this convention
  for total HOL functions. Binder updates are disjoint extensions.
  The N-kind input channel carries an arbitrary declared kind K.\<close>

inductive ri_proc_wf :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  WFZero: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_proc_wf G T RIPZero"
| WFPar: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    ri_proc_wf G T P \<Longrightarrow> ri_proc_wf G T Q \<Longrightarrow> ri_proc_wf G T (RIPPar P Q)"
| WFRep: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    ri_proc_wf G T P \<Longrightarrow> ri_proc_wf G T (RIPRep P)"
| WFNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    ri_proc_wf (G(n := Some K)) T P \<Longrightarrow> ri_proc_wf G T (RIPNew n K P)"
| WFNIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    G a = Some RINameKind \<Longrightarrow> n \<notin> dom G \<Longrightarrow>
    ri_proc_wf (G(n := Some K)) T P \<Longrightarrow> ri_proc_wf G T (RIPNIn a n K P)"
| WFNOut: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    G a = Some RINameKind \<Longrightarrow> G n = Some K \<Longrightarrow> ri_proc_wf G T (RIPNOut a n)"
| WFVIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    ri_input_dim G e D \<Longrightarrow> x \<notin> dom T \<Longrightarrow>
    ri_proc_wf G (T(x := Some D)) P \<Longrightarrow> ri_proc_wf G T (RIPVIn e x P)"
| WFVOut: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    G a = Some (RIValueKind D) \<Longrightarrow> ri_value_adm T v D \<Longrightarrow>
    ri_proc_wf G T (RIPVOut a v)"
| WFNGuard: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    ri_ncond_wf G c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_proc_wf G T (RIPNGuard c P)"
| WFVGuard: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow>
    ri_vcond_wf T c \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow> ri_proc_wf G T (RIPVGuard c P)"

lemma ri_proc_wf_finite:
  assumes wf: "ri_proc_wf G T P"
  shows "finite (dom G) \<and> finite (dom T)"
  using wf by (cases rule: ri_proc_wf.cases) simp_all

lemma ri_ctx_decl_perm:
  fixes C :: "'a::pt \<Rightarrow> 'b::pure option"
  assumes decl: "C a = Some K"
  shows "(p \<bullet> C) (p \<bullet> a) = Some K"
proof -
  have eq: "(p \<bullet> C) (p \<bullet> a) = C a" by (rule ri_ctx_perm_at)
  show ?thesis by (rule trans[OF eq decl])
qed
lemma ri_ctx_absent_perm:
  fixes C :: "'a::pt \<Rightarrow> 'b::pure option"
  assumes absent: "a \<notin> dom C"
  shows "p \<bullet> a \<notin> dom (p \<bullet> C)"
proof -
  have eq: "(p \<bullet> C) (p \<bullet> a) = C a" by (rule ri_ctx_perm_at)
  show ?thesis using absent by (simp add: dom_def eq)
qed

lemma ri_proc_wf_perm_forward:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_proc_wf (p \<bullet> G) (p \<bullet> T) (p \<bullet> P)"
  using wf
proof (induction rule: ri_proc_wf.induct)
  case WFZero
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_proc_wf.WFZero, rule ri_ctx_perm_finite, rule WFZero.hyps(1),
        rule ri_ctx_perm_finite, rule WFZero.hyps(2))
next
  case WFPar
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_proc_wf.WFPar, rule ri_ctx_perm_finite, rule WFPar.hyps(1),
        rule ri_ctx_perm_finite, rule WFPar.hyps(2), rule WFPar.IH(1), rule WFPar.IH(2))
next
  case WFRep
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_proc_wf.WFRep, rule ri_ctx_perm_finite, rule WFRep.hyps(1),
        rule ri_ctx_perm_finite, rule WFRep.hyps(2), rule WFRep.IH)
next
  case WFNew
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_proc_wf.WFNew, rule ri_ctx_perm_finite, rule WFNew.hyps(1),
        rule ri_ctx_perm_finite, rule WFNew.hyps(2), rule ri_ctx_absent_perm, rule WFNew.hyps(3),
        rule WFNew.IH[unfolded ri_ctx_update_perm])
next
  case WFNIn
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_proc_wf.WFNIn, rule ri_ctx_perm_finite, rule WFNIn.hyps(1),
        rule ri_ctx_perm_finite, rule WFNIn.hyps(2), rule ri_ctx_decl_perm, rule WFNIn.hyps(3),
        rule ri_ctx_absent_perm, rule WFNIn.hyps(4), rule WFNIn.IH[unfolded ri_ctx_update_perm])
next
  case WFNOut
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_proc_wf.WFNOut, rule ri_ctx_perm_finite, rule WFNOut.hyps(1),
        rule ri_ctx_perm_finite, rule WFNOut.hyps(2), rule ri_ctx_decl_perm, rule WFNOut.hyps(3),
        rule ri_ctx_decl_perm, rule WFNOut.hyps(4))
next
  case WFVIn
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_proc_wf.WFVIn, rule ri_ctx_perm_finite, rule WFVIn.hyps(1),
        rule ri_ctx_perm_finite, rule WFVIn.hyps(2), rule ri_input_dim_perm_forward,
        rule WFVIn.hyps(1), rule WFVIn.hyps(3), rule ri_ctx_absent_perm, rule WFVIn.hyps(4),
        rule WFVIn.IH[unfolded ri_ctx_update_perm])
next
  case WFVOut
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_proc_wf.WFVOut, rule ri_ctx_perm_finite, rule WFVOut.hyps(1),
        rule ri_ctx_perm_finite, rule WFVOut.hyps(2), rule ri_ctx_decl_perm, rule WFVOut.hyps(3),
        rule ri_value_adm_perm_forward, rule WFVOut.hyps(2), rule WFVOut.hyps(4))
next
  case WFNGuard
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_proc_wf.WFNGuard, rule ri_ctx_perm_finite, rule WFNGuard.hyps(1),
        rule ri_ctx_perm_finite, rule WFNGuard.hyps(2), rule ri_ncond_wf_perm_forward,
        rule WFNGuard.hyps(1), rule WFNGuard.hyps(3), rule WFNGuard.IH)
next
  case WFVGuard
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_proc_wf.WFVGuard, rule ri_ctx_perm_finite, rule WFVGuard.hyps(1),
        rule ri_ctx_perm_finite, rule WFVGuard.hyps(2), rule ri_vcond_wf_perm_forward,
        rule WFVGuard.hyps(2), rule WFVGuard.hyps(3), rule WFVGuard.IH)
qed

lemma ri_proc_wf_perm_iff:
  "ri_proc_wf (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) \<longleftrightarrow> ri_proc_wf G T P"
proof (rule iffI)
  assume h: "ri_proc_wf (p \<bullet> G) (p \<bullet> T) (p \<bullet> P)"
  have inverse_step:
    "ri_proc_wf ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> P))"
    by (rule ri_proc_wf_perm_forward, rule h)
  show "ri_proc_wf G T P" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_proc_wf G T P"
  show "ri_proc_wf (p \<bullet> G) (p \<bullet> T) (p \<bullet> P)"
    by (rule ri_proc_wf_perm_forward, rule h)
qed

end
