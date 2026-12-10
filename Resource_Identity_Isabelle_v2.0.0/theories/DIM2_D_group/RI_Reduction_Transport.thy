theory RI_Reduction_Transport
  imports RI_Reduction_Exposure
begin

section \<open>Resource Equivariance\<close>

(* Source theory: RI_Resource_Equivariance (v1.1.0). Original body follows. *)

text \<open>Resource indices are sets of role paths, not names. A permutation
  leaves the actual class sets and the enumeration unchanged, in both
  disciplines. It transports their incidence and their payloads. No
  such assertion is made for a noninjective name map in Sharing.\<close>

lemma ri_perm_name_inj_on:
  "inj_on (\<lambda>a::ri_name. p \<bullet> a) S"
proof (rule inj_onI)
  fix a b :: ri_name
  assume "a \<in> S" "b \<in> S" and eq: "p \<bullet> a = p \<bullet> b"
  have "(-p) \<bullet> (p \<bullet> a) = (-p) \<bullet> (p \<bullet> b)"
    by (simp only: eq)
  then show "a = b" by (simp only: permute_minus_cancel)
qed

lemma ri_mu_perm_input:
  assumes r: "r \<in> ri_roles e"
  shows "ri_mu k (p \<bullet> e) r = ri_mu k e r"
proof -
  have h: "ri_mu k (ri_rename (\<lambda>a. p \<bullet> a) e) r = ri_mu k e r"
    by (rule ri_mu_chart, rule ri_perm_name_inj_on, rule r)
  show ?thesis by (rule h[unfolded ri_rename_permutation])
qed

lemma ri_resources_perm_input:
  "ri_resources k (p \<bullet> e) = ri_resources k e"
proof -
  have h: "ri_resources k (ri_rename (\<lambda>a. p \<bullet> a) e) = ri_resources k e"
    by (rule ri_resources_chart, rule ri_perm_name_inj_on)
  show ?thesis by (rule h[unfolded ri_rename_permutation])
qed

lemma ri_roles_perm_input:
  "ri_roles (p \<bullet> e) = ri_roles e"
  using ri_roles_mobility[where g="\<lambda>a. p \<bullet> a" and e=e]
  by (simp only: ri_rename_permutation)

lemma ri_incidence_perm_input:
  assumes r: "r \<in> ri_roles e"
  shows "ri_incidence (p \<bullet> e) r = p \<bullet> ri_incidence e r"
proof -
  have h: "ri_incidence (ri_rename (\<lambda>a. p \<bullet> a) e) r = p \<bullet> ri_incidence e r"
    by (rule ri_incidence_mobility, rule r)
  show ?thesis by (rule h[unfolded ri_rename_permutation])
qed

lemma ri_rho_perm_input:
  assumes mem: "r \<in> ri_resources k e"
  shows "ri_rho (p \<bullet> e) r = p \<bullet> ri_rho e r"
proof -
  have "r \<in> ri_mu k e ` ri_roles e" using mem by (simp only: ri_mu_image)
  then obtain t where t: "t \<in> ri_roles e" and r: "r = ri_mu k e t"
    by (elim imageE) auto
  have tp: "t \<in> ri_roles (p \<bullet> e)" unfolding ri_roles_perm_input by (rule t)
  have mu: "ri_mu k (p \<bullet> e) t = ri_mu k e t" by (rule ri_mu_perm_input, rule t)
  have lhs: "ri_rho (p \<bullet> e) r = ri_incidence (p \<bullet> e) t"
    using ri_rho_mu[OF tp, where k=k] by (simp only: mu r)
  have rhs: "ri_rho e r = ri_incidence e t"
    unfolding r by (rule ri_rho_mu, rule t)
  show ?thesis unfolding lhs rhs by (rule ri_incidence_perm_input, rule t)
qed

lemma ri_res_expr_perm_input:
  "ri_res_expr k (p \<bullet> e) = ri_res_expr k e"
proof -
  have occ: "ri_occ_expr (p \<bullet> e) = ri_occ_expr e"
    using ri_occ_rename[where g="\<lambda>a. p \<bullet> a" and e=e]
    by (simp only: ri_rename_permutation)
  show ?thesis unfolding ri_res_expr_def occ
  proof (rule ri_reindex_cong)
    fix r assume "r \<in> ri_expr_vars (ri_occ_expr e)"
    then have "r \<in> ri_roles e" by (simp only: ri_occ_vars)
    then show "ri_mu k (p \<bullet> e) r = ri_mu k e r" by (rule ri_mu_perm_input)
  qed
qed

lemma ri_payload_expr_perm:
  fixes u :: "'a \<Rightarrow> ri_value_expression"
    and E :: "('a,int) ri_expr"
  shows "ri_subst_expr (\<lambda>r. p \<bullet> u r) (of_int :: int \<Rightarrow> real) E =
    p \<bullet> ri_subst_expr u (of_int :: int \<Rightarrow> real) E"
  by (induction E) (simp_all only: ri_subst_expr.simps ri_expr_perm)

lemma ri_aggregate_perm:
  "ri_aggregate k (p \<bullet> e) (\<lambda>r. p \<bullet> u r) = p \<bullet> ri_aggregate k e u"
  unfolding ri_aggregate_polynomial ri_res_expr_perm_input
  by (rule ri_payload_expr_perm)

lemma ri_provider_enum_perm:
  "ri_provider_enum k (p \<bullet> e) rs \<longleftrightarrow> ri_provider_enum k e rs"
  unfolding ri_provider_enum_def ri_resources_perm_input by (rule refl)

lemma ri_payload_resources_perm:
  assumes ft: "finite (dom T)" and pay: "ri_payload_resources G T k e u"
  shows "ri_payload_resources (p \<bullet> G) (p \<bullet> T) k (p \<bullet> e) (\<lambda>r. p \<bullet> u r)"
proof (unfold ri_payload_resources_def, intro ballI)
  fix r assume rp: "r \<in> ri_resources k (p \<bullet> e)"
  have r: "r \<in> ri_resources k e" using rp by (simp only: ri_resources_perm_input)
  obtain D where d: "G (ri_rho e r) = Some (RIValueKind D)" and a: "ri_value_adm T (u r) D"
    using pay r unfolding ri_payload_resources_def by auto
  have rho: "ri_rho (p \<bullet> e) r = p \<bullet> ri_rho e r" by (rule ri_rho_perm_input, rule r)
  have dp: "(p \<bullet> G) (ri_rho (p \<bullet> e) r) = Some (RIValueKind D)"
    unfolding rho by (rule ri_ctx_decl_perm, rule d)
  have ap: "ri_value_adm (p \<bullet> T) (p \<bullet> u r) D"
    by (rule ri_value_adm_perm_forward, rule ft, rule a)
  show "\<exists>E. (p \<bullet> G) (ri_rho (p \<bullet> e) r) = Some (RIValueKind E) \<and>
      ri_value_adm (p \<bullet> T) (p \<bullet> u r) E"
    by (rule exI[where x=D], rule conjI, rule dp, rule ap)
qed

lemma ri_provider_list_perm:
  assumes sub: "set rs \<subseteq> ri_resources k e"
  shows "ri_provider_list (p \<bullet> e) (\<lambda>r. p \<bullet> u r) rs =
    p \<bullet> (ri_provider_list e u rs :: 'd::fs ri_proc)"
  using sub
proof (induction rs)
  case Nil
  show ?case by (simp only: ri_provider_list.simps ri_proc.perm_simps)
next
  case (Cons r rs)
  have mem: "r \<in> ri_resources k e" using Cons.prems by simp
  have tail: "set rs \<subseteq> ri_resources k e" using Cons.prems by simp
  have rho: "ri_rho (p \<bullet> e) r = p \<bullet> ri_rho e r" by (rule ri_rho_perm_input, rule mem)
  note rest = Cons.IH[OF tail]
  show ?case by (simp only: ri_provider_list.simps ri_proc.perm_simps rho rest)
qed


section \<open>Reduction Equivariance\<close>

(* Source theory: RI_Reduction_Equivariance (v1.1.0). Original body follows. *)

lemma ri_bimap_diag_id:
  "ri_bimap p p (id :: 'a::pt \<Rightarrow> 'a) = id"
proof (rule ext)
  fix y :: 'a
  show "ri_bimap p p id y = id y"
    by (simp add: ri_bimap_def)
qed

lemma ri_bimap_diag_X:
  "ri_bimap p p (RI_X :: ri_vvar \<Rightarrow> ri_value_expression) = RI_X"
proof (rule ext)
  fix y :: ri_vvar
  show "ri_bimap p p RI_X y = (RI_X y :: ri_value_expression)"
    by (simp add: ri_bimap_def)
qed

text \<open>The actual receive graph is transported, not reconstructed
  from mere existence of a well-typed result. The diagonal bimap
  preserves identity maps and commutes with both binder updates.\<close>
lemma ri_name_receive_perm:
  assumes r: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q"
  shows "ri_proc_subst ((p \<bullet> G)(p \<bullet> n := Some K)) (p \<bullet> T)
    (p \<bullet> G) (p \<bullet> T) (id(p \<bullet> n := p \<bullet> m)) RI_X (p \<bullet> P) (p \<bullet> Q)"
proof -
  note moved = ri_proc_subst_bimap[OF r, where p=p and q=p]
  show ?thesis by (rule moved[unfolded ri_ctx_update_perm ri_bimap_update ri_bimap_diag_id ri_bimap_diag_X])
qed

lemma ri_value_receive_perm:
  assumes r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P Q"
  shows "ri_proc_subst (p \<bullet> G) ((p \<bullet> T)(p \<bullet> x := Some D))
    (p \<bullet> G) (p \<bullet> T) id (RI_X(p \<bullet> x := p \<bullet> v)) (p \<bullet> P) (p \<bullet> Q)"
proof -
  note moved = ri_proc_subst_bimap[OF r, where p=p and q=p]
  show ?thesis by (rule moved[unfolded ri_ctx_update_perm ri_bimap_update ri_bimap_diag_id ri_bimap_diag_X])
qed

lemma ri_prim_vsync_perm:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes en0: "ri_provider_enum k e rs" and pay0: "ri_payload_resources G T k e u"
    and dim0: "ri_input_dim G e D" and fr0: "x \<notin> dom T"
    and r0: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q"
  shows "ri_prim k (p \<bullet> G) (p \<bullet> T)
    (p \<bullet> RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) (p \<bullet> Q)"
proof -
  have wf: "ri_proc_wf G T Q" by (rule ri_proc_subst_target, rule r0)
  note fin = ri_proc_wf_finite[OF wf]
  have en: "ri_provider_enum k (p \<bullet> e) rs"
    unfolding ri_provider_enum_perm by (rule en0)
  have sub: "set rs \<subseteq> ri_resources k e"
    using en0 unfolding ri_provider_enum_def by simp
  have prov: "ri_provider_list (p \<bullet> e) (\<lambda>r. p \<bullet> u r) rs =
      p \<bullet> (ri_provider_list e u rs :: 'd ri_proc)"
    by (rule ri_provider_list_perm, rule sub)
  have received: "ri_proc_subst (p \<bullet> G) ((p \<bullet> T)(p \<bullet> x := Some D))
      (p \<bullet> G) (p \<bullet> T) id (RI_X(p \<bullet> x := p \<bullet> ri_aggregate k e u))
      (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_value_receive_perm, rule r0)
  have step': "ri_prim k (p \<bullet> G) (p \<bullet> T)
      (RIPPar (ri_provider_list (p \<bullet> e) (\<lambda>r. p \<bullet> u r) rs)
        (RIPVIn (p \<bullet> e) (p \<bullet> x) (p \<bullet> P))) (p \<bullet> Q)"
    by (rule ri_prim.VSync, rule en,
        rule ri_payload_resources_perm, rule fin[THEN conjunct2], rule pay0,
        rule ri_input_dim_perm_forward, rule fin[THEN conjunct1], rule dim0,
        rule ri_ctx_absent_perm, rule fr0,
        unfold ri_aggregate_perm, rule received)
  show ?thesis unfolding ri_proc.perm_simps by (rule step'[unfolded prov])
qed

lemma ri_prim_perm_forward:
  assumes step: "ri_prim k G T P Q"
  shows "ri_prim k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  using step
proof (induction rule: ri_prim.induct)
  case NCom
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_prim.NCom,
        rule ri_ctx_decl_perm, rule NCom.hyps(1),
        rule ri_ctx_decl_perm, rule NCom.hyps(2),
        rule ri_ctx_absent_perm, rule NCom.hyps(3),
        rule ri_name_receive_perm, rule NCom.hyps(4))
next
  case Spawn
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_prim.Spawn, rule ri_proc_wf_perm_forward, rule Spawn.hyps)
next
  case NGTrue
  note fin = ri_proc_wf_finite[OF NGTrue.hyps(2)]
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_prim.NGTrue,
        rule ri_ncond_wf_perm_forward, rule fin[THEN conjunct1], rule NGTrue.hyps(1),
        rule ri_proc_wf_perm_forward, rule NGTrue.hyps(2),
        unfold ri_nverdict_perm, rule NGTrue.hyps(3))
next
  case NGFalse
  note fin = ri_proc_wf_finite[OF NGFalse.hyps(2)]
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_prim.NGFalse,
        rule ri_ncond_wf_perm_forward, rule fin[THEN conjunct1], rule NGFalse.hyps(1),
        rule ri_proc_wf_perm_forward, rule NGFalse.hyps(2),
        unfold ri_nverdict_perm, rule NGFalse.hyps(3))
next
  case VGTrue
  note fin = ri_proc_wf_finite[OF VGTrue.hyps(2)]
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_prim.VGTrue,
        rule ri_vcond_wf_perm_forward, rule fin[THEN conjunct2], rule VGTrue.hyps(1),
        rule ri_proc_wf_perm_forward, rule VGTrue.hyps(2),
        rule ri_vverdict_true_perm_forward, rule fin[THEN conjunct2], rule VGTrue.hyps(3))
next
  case VGFalse
  note fin = ri_proc_wf_finite[OF VGFalse.hyps(2)]
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_prim.VGFalse,
        rule ri_vcond_wf_perm_forward, rule fin[THEN conjunct2], rule VGFalse.hyps(1),
        rule ri_proc_wf_perm_forward, rule VGFalse.hyps(2),
        rule ri_vverdict_false_perm_forward, rule fin[THEN conjunct2], rule VGFalse.hyps(3))
next
  case VSync
  show ?case by (rule ri_prim_vsync_perm, rule VSync.hyps(1), rule VSync.hyps(2),
    rule VSync.hyps(3), rule VSync.hyps(4), rule VSync.hyps(5))
qed

lemma ri_prim_perm_iff:
  "ri_prim k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q) \<longleftrightarrow> ri_prim k G T P Q"
proof (rule iffI)
  assume h: "ri_prim k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  have moved: "ri_prim k ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T))
      ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> Q))"
    by (rule ri_prim_perm_forward, rule h)
  show "ri_prim k G T P Q" by (rule moved[unfolded permute_minus_cancel])
next
  assume h: "ri_prim k G T P Q"
  show "ri_prim k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_prim_perm_forward, rule h)
qed

lemma ri_red_perm_forward:
  assumes step: "ri_red k G T P Q"
  shows "ri_red k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  using step
proof (induction rule: ri_red.induct)
  case Prim
  show ?case by (rule ri_red.Prim, rule ri_prim_perm_forward, rule Prim.hyps)
next
  case ActLeft
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_red.ActLeft, rule ActLeft.IH, rule ri_proc_wf_perm_forward, rule ActLeft.hyps(2))
next
  case ActRight
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_red.ActRight, rule ri_proc_wf_perm_forward, rule ActRight.hyps(1), rule ActRight.IH)
next
  case ActNew
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_red.ActNew,
        rule ri_ctx_perm_finite, rule ActNew.hyps(1),
        rule ri_ctx_perm_finite, rule ActNew.hyps(2),
        rule ri_ctx_absent_perm, rule ActNew.hyps(3),
        rule ActNew.IH[unfolded ri_ctx_update_perm])
next
  case RedCong
  show ?case
    by (rule ri_red.RedCong, rule ri_sc_perm_forward, rule RedCong.hyps(1),
        rule RedCong.IH, rule ri_sc_perm_forward, rule RedCong.hyps(3))
qed

lemma ri_red_perm_iff:
  "ri_red k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q) \<longleftrightarrow> ri_red k G T P Q"
proof (rule iffI)
  assume h: "ri_red k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  have moved: "ri_red k ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T))
      ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> Q))"
    by (rule ri_red_perm_forward, rule h)
  show "ri_red k G T P Q" by (rule moved[unfolded permute_minus_cancel])
next
  assume h: "ri_red k G T P Q"
  show "ri_red k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_red_perm_forward, rule h)
qed

lemma ri_red_exact_perm_iff:
  "ri_red_exact k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q) \<longleftrightarrow>
    ri_red_exact k G T P Q"
  unfolding ri_red_exact_iff by (rule ri_red_perm_iff)

lemma ri_red_star_perm_forward:
  assumes r: "ri_red_star k G T P Q"
  shows "ri_red_star k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  using r
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case step
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, rule step.IH, rule ri_red_perm_forward, rule step.hyps(2))
qed

lemma ri_red_star_perm_iff:
  "ri_red_star k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q) \<longleftrightarrow> ri_red_star k G T P Q"
proof (rule iffI)
  assume h: "ri_red_star k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  have moved: "ri_red_star k ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T))
      ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> Q))"
    by (rule ri_red_star_perm_forward, rule h)
  show "ri_red_star k G T P Q" by (rule moved[unfolded permute_minus_cancel])
next
  assume h: "ri_red_star k G T P Q"
  show "ri_red_star k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_red_star_perm_forward, rule h)
qed


section \<open>Reduction Weakening\<close>

(* Source theory: RI_Reduction_Weakening (v1.1.0). Original body follows. *)

text \<open>Finite extension preserves actual endpoints. In particular a
  fresh binder in the old environment need not remain fresh in the new
  environment. We refresh before extending, using the verified alpha
  quotient and the diagonal transport of the actual receive graph.\<close>

lemma ri_ctx_extends_perm:
  fixes G H :: "'a::pt \<Rightarrow> 'b::pure option"
  assumes ext: "ri_ctx_extends G H"
  shows "ri_ctx_extends (p \<bullet> G) (p \<bullet> H)"
proof (unfold ri_ctx_extends_def, intro allI impI)
  fix a K assume d: "(p \<bullet> G) a = Some K"
  have old: "G ((-p) \<bullet> a) = Some K"
    using d by (simp add: permute_fun_def permute_pure)
  have new: "H ((-p) \<bullet> a) = Some K"
    by (rule ri_ctx_extends_at, rule ext, rule old)
  show "(p \<bullet> H) a = Some K"
    using new by (simp add: permute_fun_def permute_pure)
qed

lemma ri_name_swap_outer:
  fixes G :: "'d ri_nctx" and T :: "'d ri_vctx" and a b :: ri_name
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and a: "a \<notin> dom G" and b: "b \<notin> dom G"
  shows "(atom a \<rightleftharpoons> atom b) \<bullet> G = G"
    and "(atom a \<rightleftharpoons> atom b) \<bullet> T = T"
proof -
  show "(atom a \<rightleftharpoons> atom b) \<bullet> G = G"
    by (rule ri_swap_ctx_fixed, rule fg) (use a b in auto)
  show "(atom a \<rightleftharpoons> atom b) \<bullet> T = T"
    by (rule ri_swap_ctx_fixed, rule ft) auto
qed

lemma ri_value_swap_outer:
  fixes G :: "'d ri_nctx" and T :: "'d ri_vctx" and x y :: ri_vvar
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and x: "x \<notin> dom T" and y: "y \<notin> dom T"
  shows "(atom x \<rightleftharpoons> atom y) \<bullet> G = G"
    and "(atom x \<rightleftharpoons> atom y) \<bullet> T = T"
proof -
  show "(atom x \<rightleftharpoons> atom y) \<bullet> G = G"
    by (rule ri_swap_ctx_fixed, rule fg) auto
  show "(atom x \<rightleftharpoons> atom y) \<bullet> T = T"
    by (rule ri_swap_ctx_fixed, rule ft) (use x y in auto)
qed

lemma ri_name_swap_proc_fixed:
  fixes a b :: ri_name
  assumes wf: "ri_proc_wf G T P" and a: "a \<notin> dom G" and b: "b \<notin> dom G"
  shows "(atom a \<rightleftharpoons> atom b) \<bullet> P = P"
  by (rule ri_typed_proc_swap_fixed, rule wf) (use a b in auto)

lemma ri_value_swap_proc_fixed:
  fixes x y :: ri_vvar
  assumes wf: "ri_proc_wf G T P" and x: "x \<notin> dom T" and y: "y \<notin> dom T"
  shows "(atom x \<rightleftharpoons> atom y) \<bullet> P = P"
  by (rule ri_typed_proc_swap_fixed, rule wf) (use x y in auto)

lemma ri_name_receive_weaken:
  assumes r: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and eg: "ri_ctx_extends G H" and et: "ri_ctx_extends T U"
    and fresh: "n \<notin> dom H" and dec: "H m = Some K"
  shows "ri_proc_subst (H(n := Some K)) U H U (id(n := m)) RI_X P Q"
proof -
  have nm: "ri_typed_map (H(n := Some K)) H (id(n := m))"
    by (rule ri_name_receive_map, rule fh, rule fresh, rule dec)
  have vm: "ri_typed_vsubst U U RI_X" by (rule ri_typed_vsubst_id, rule fu)
  have pair: "ri_subst_pair (H(n := Some K)) U H U (id(n := m)) RI_X"
    unfolding ri_subst_pair_def by (rule conjI, rule nm, rule vm)
  show ?thesis
    by (rule ri_proc_subst_context_extension, rule r, rule pair,
        rule ri_ctx_extends_update_same, rule eg, rule et, rule eg, rule et,
        unfold ri_maps_agree_def, simp)
qed

lemma ri_value_receive_weaken:
  assumes r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P Q"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and eg: "ri_ctx_extends G H" and et: "ri_ctx_extends T U"
    and fresh: "x \<notin> dom U" and adm: "ri_value_adm U v D"
  shows "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := v)) P Q"
proof -
  have nm: "ri_typed_map H H id" by (rule ri_typed_map_id, rule fh)
  have vm: "ri_typed_vsubst (U(x := Some D)) U (RI_X(x := v))"
    by (rule ri_value_receive_map, rule fu, rule fresh, rule adm)
  have pair: "ri_subst_pair H (U(x := Some D)) H U id (RI_X(x := v))"
    unfolding ri_subst_pair_def by (rule conjI, rule nm, rule vm)
  show ?thesis
    by (rule ri_proc_subst_context_extension, rule r, rule pair,
        rule eg, rule ri_ctx_extends_update_same, rule et, rule eg, rule et,
        unfold ri_maps_agree_def, simp)
qed

lemma ri_payload_resources_weaken:
  assumes pay: "ri_payload_resources G T k e u"
    and eg: "ri_ctx_extends G H" and et: "ri_ctx_extends T U"
  shows "ri_payload_resources H U k e u"
proof (unfold ri_payload_resources_def, intro ballI)
  fix r assume mem: "r \<in> ri_resources k e"
  obtain D where dec: "G (ri_rho e r) = Some (RIValueKind D)" and adm: "ri_value_adm T (u r) D"
    using pay mem unfolding ri_payload_resources_def by auto
  have d: "H (ri_rho e r) = Some (RIValueKind D)"
    by (rule ri_ctx_extends_at, rule eg, rule dec)
  have v: "ri_value_adm U (u r) D" by (rule ri_value_adm_weaken, rule adm, rule et)
  show "\<exists>E. H (ri_rho e r) = Some (RIValueKind E) \<and> ri_value_adm U (u r) E"
    by (rule exI[where x=D], rule conjI, rule d, rule v)
qed

lemma ri_prim_ncom_weaken:
  assumes ch: "G a = Some RINameKind" and dec: "G m = Some K" and fr: "n \<notin> dom G"
    and r: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and eg: "ri_ctx_extends G H" and et: "ri_ctx_extends T U"
  shows "ri_prim k H U (RIPPar (RIPNOut a m) (RIPNIn a n K P)) Q"
proof -
  note typed = ri_ncom_typed[OF ch dec fr r]
  note fin = ri_proc_wf_finite[OF typed[THEN conjunct2]]
  obtain b where b: "b \<notin> dom H" using ri_subst_fresh_decl[OF fh] by (elim exE)
  have bg: "b \<notin> dom G" by (rule ri_ctx_extends_absent_small, rule eg, rule b)
  let ?p = "(atom n \<rightleftharpoons> atom b)"
  note fixed = ri_name_swap_outer[OF fin[THEN conjunct1] fin[THEN conjunct2] fr bg]
  have pb: "?p \<bullet> n = b" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have chp0: "(?p \<bullet> G) (?p \<bullet> a) = Some RINameKind"
    by (rule ri_ctx_decl_perm, rule ch)
  have chp: "G (?p \<bullet> a) = Some RINameKind" by (rule chp0[unfolded fixed])
  have decp0: "(?p \<bullet> G) (?p \<bullet> m) = Some K"
    by (rule ri_ctx_decl_perm, rule dec)
  have decp: "G (?p \<bullet> m) = Some K" by (rule decp0[unfolded fixed])
  have chh: "H (?p \<bullet> a) = Some RINameKind" by (rule ri_ctx_extends_at, rule eg, rule chp)
  have dh: "H (?p \<bullet> m) = Some K" by (rule ri_ctx_extends_at, rule eg, rule decp)
  have rp: "ri_proc_subst (G(b := Some K)) T G T (id(b := ?p \<bullet> m)) RI_X (?p \<bullet> P) (?p \<bullet> Q)"
    using ri_name_receive_perm[OF r, where p="?p"] by (simp only: fixed pb)
  have rh: "ri_proc_subst (H(b := Some K)) U H U (id(b := ?p \<bullet> m)) RI_X (?p \<bullet> P) (?p \<bullet> Q)"
    by (rule ri_name_receive_weaken, rule rp, rule fh, rule fu, rule eg, rule et, rule b, rule dh)
  have h: "ri_prim k H U (RIPPar (RIPNOut (?p \<bullet> a) (?p \<bullet> m)) (RIPNIn (?p \<bullet> a) b K (?p \<bullet> P))) (?p \<bullet> Q)"
    by (rule ri_prim.NCom, rule chh, rule dh, rule b, rule rh)
  have h': "ri_prim k H U (?p \<bullet> RIPPar (RIPNOut a m) (RIPNIn a n K P)) (?p \<bullet> Q)"
    unfolding ri_proc.perm_simps permute_pure pb by (rule h)
  have l: "?p \<bullet> RIPPar (RIPNOut a m) (RIPNIn a n K P) = RIPPar (RIPNOut a m) (RIPNIn a n K P)"
    by (rule ri_name_swap_proc_fixed, rule typed[THEN conjunct1], rule fr, rule bg)
  have q: "?p \<bullet> Q = Q" by (rule ri_name_swap_proc_fixed, rule typed[THEN conjunct2], rule fr, rule bg)
  show ?thesis by (rule h'[unfolded l q])
qed

lemma ri_prim_vsync_weaken:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes en: "ri_provider_enum k e rs" and pay: "ri_payload_resources G T k e u"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
    and r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and eg: "ri_ctx_extends G H" and et: "ri_ctx_extends T U"
  shows "ri_prim k H U (RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) Q"
proof -
  note typed = ri_vsync_typed[OF en pay dim fr r]
  note fin = ri_proc_wf_finite[OF typed[THEN conjunct2]]
  obtain y where y: "y \<notin> dom U" using ri_subst_fresh_decl[OF fu] by (elim exE)
  have yt: "y \<notin> dom T" by (rule ri_ctx_extends_absent_small, rule et, rule y)
  let ?p = "(atom x \<rightleftharpoons> atom y)"
  let ?v = "\<lambda>r. ?p \<bullet> u r"
  let ?agg = "ri_aggregate k (?p \<bullet> e) ?v"
  note fixed = ri_value_swap_outer[OF fin[THEN conjunct1] fin[THEN conjunct2] fr yt]
  have py: "?p \<bullet> x = y" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have enp: "ri_provider_enum k (?p \<bullet> e) rs"
    unfolding ri_provider_enum_perm by (rule en)
  have sub: "set rs \<subseteq> ri_resources k e" using en unfolding ri_provider_enum_def by simp
  have prov: "ri_provider_list (?p \<bullet> e) ?v rs = ?p \<bullet> (ri_provider_list e u rs :: 'd ri_proc)"
    by (rule ri_provider_list_perm, rule sub)
  have payp0: "ri_payload_resources (?p \<bullet> G) (?p \<bullet> T) k (?p \<bullet> e) ?v"
    by (rule ri_payload_resources_perm, rule fin[THEN conjunct2], rule pay)
  have payp: "ri_payload_resources G T k (?p \<bullet> e) ?v" by (rule payp0[unfolded fixed])
  have payh: "ri_payload_resources H U k (?p \<bullet> e) ?v"
    by (rule ri_payload_resources_weaken, rule payp, rule eg, rule et)
  have dimp0: "ri_input_dim (?p \<bullet> G) (?p \<bullet> e) D"
    by (rule ri_input_dim_perm_forward, rule fin[THEN conjunct1], rule dim)
  have dimp: "ri_input_dim G (?p \<bullet> e) D" by (rule dimp0[unfolded fixed])
  have dimh: "ri_input_dim H (?p \<bullet> e) D" by (rule ri_input_dim_weaken, rule dimp, rule eg)
  have adm: "ri_value_adm U ?agg D" by (rule ri_aggregate_adm, rule dimh, rule payh)
  have agg: "?agg = ?p \<bullet> ri_aggregate k e u" by (rule ri_aggregate_perm)
  have rp: "ri_proc_subst G (T(y := Some D)) G T id (RI_X(y := ?agg)) (?p \<bullet> P) (?p \<bullet> Q)"
    unfolding agg using ri_value_receive_perm[OF r, where p="?p"] by (simp only: fixed py)
  have rh: "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ?agg)) (?p \<bullet> P) (?p \<bullet> Q)"
    by (rule ri_value_receive_weaken, rule rp, rule fh, rule fu, rule eg, rule et, rule y, rule adm)
  have h: "ri_prim k H U (RIPPar (ri_provider_list (?p \<bullet> e) ?v rs) (RIPVIn (?p \<bullet> e) y (?p \<bullet> P))) (?p \<bullet> Q)"
    by (rule ri_prim.VSync, rule enp, rule payh, rule dimh, rule y, rule rh)
  have h': "ri_prim k H U (?p \<bullet> RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) (?p \<bullet> Q)"
    unfolding ri_proc.perm_simps py by (rule h[unfolded prov])
  have l: "?p \<bullet> RIPPar (ri_provider_list e u rs) (RIPVIn e x P) = RIPPar (ri_provider_list e u rs) (RIPVIn e x P)"
    by (rule ri_value_swap_proc_fixed, rule typed[THEN conjunct1], rule fr, rule yt)
  have q: "?p \<bullet> Q = Q" by (rule ri_value_swap_proc_fixed, rule typed[THEN conjunct2], rule fr, rule yt)
  show ?thesis by (rule h'[unfolded l q])
qed

lemma ri_vverdict_true_weaken:
  assumes ft: "finite (dom T)" and fu: "finite (dom U)" and et: "ri_ctx_extends T U"
    and v: "ri_vverdict T c = RITrue"
  shows "ri_vverdict U c = RITrue"
proof -
  have vs: "ri_typed_vsubst T U RI_X" by (rule ri_typed_vsubst_extension, rule ft, rule fu, rule et)
  show ?thesis using ri_vverdict_true_subst[OF v vs] by (simp only: ri_vcond_subst_identity)
qed

lemma ri_vverdict_false_weaken:
  assumes ft: "finite (dom T)" and fu: "finite (dom U)" and et: "ri_ctx_extends T U"
    and v: "ri_vverdict T c = RIFalse"
  shows "ri_vverdict U c = RIFalse"
proof -
  have vs: "ri_typed_vsubst T U RI_X" by (rule ri_typed_vsubst_extension, rule ft, rule fu, rule et)
  show ?thesis using ri_vverdict_false_subst[OF v vs] by (simp only: ri_vcond_subst_identity)
qed

lemma ri_prim_weaken:
  assumes r: "ri_prim k G T P Q"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and eg: "ri_ctx_extends G H" and et: "ri_ctx_extends T U"
  shows "ri_prim k H U P Q"
  using r eg et
proof (induction rule: ri_prim.induct)
  case NCom
  show ?case by (rule ri_prim_ncom_weaken, rule NCom.hyps(1), rule NCom.hyps(2),
    rule NCom.hyps(3), rule NCom.hyps(4), rule fh, rule fu, rule NCom.prems(1), rule NCom.prems(2))
next
  case Spawn
  show ?case by (rule ri_prim.Spawn, rule ri_proc_wf_weaken, rule Spawn.hyps,
    rule fh, rule fu, rule Spawn.prems(1), rule Spawn.prems(2))
next
  case NGTrue
  note fin = ri_proc_wf_finite[OF NGTrue.hyps(2)]
  show ?case by (rule ri_prim.NGTrue,
    rule ri_ncond_wf_weaken, rule fin[THEN conjunct1], rule fh, rule NGTrue.prems(1), rule NGTrue.hyps(1),
    rule ri_proc_wf_weaken, rule NGTrue.hyps(2), rule fh, rule fu, rule NGTrue.prems(1), rule NGTrue.prems(2),
    unfold ri_nverdict_def, rule NGTrue.hyps(3)[unfolded ri_nverdict_def])
next
  case NGFalse
  note fin = ri_proc_wf_finite[OF NGFalse.hyps(2)]
  show ?case by (rule ri_prim.NGFalse,
    rule ri_ncond_wf_weaken, rule fin[THEN conjunct1], rule fh, rule NGFalse.prems(1), rule NGFalse.hyps(1),
    rule ri_proc_wf_weaken, rule NGFalse.hyps(2), rule fh, rule fu, rule NGFalse.prems(1), rule NGFalse.prems(2),
    unfold ri_nverdict_def, rule NGFalse.hyps(3)[unfolded ri_nverdict_def])
next
  case VGTrue
  note fin = ri_proc_wf_finite[OF VGTrue.hyps(2)]
  show ?case by (rule ri_prim.VGTrue,
    rule ri_vcond_wf_weaken, rule fin[THEN conjunct2], rule fu, rule VGTrue.prems(2), rule VGTrue.hyps(1),
    rule ri_proc_wf_weaken, rule VGTrue.hyps(2), rule fh, rule fu, rule VGTrue.prems(1), rule VGTrue.prems(2), rule ri_vverdict_true_weaken, rule fin[THEN conjunct2], rule fu, rule VGTrue.prems(2), rule VGTrue.hyps(3))
next
  case VGFalse
  note fin = ri_proc_wf_finite[OF VGFalse.hyps(2)]
  show ?case by (rule ri_prim.VGFalse,
    rule ri_vcond_wf_weaken, rule fin[THEN conjunct2], rule fu, rule VGFalse.prems(2), rule VGFalse.hyps(1),
    rule ri_proc_wf_weaken, rule VGFalse.hyps(2), rule fh, rule fu, rule VGFalse.prems(1), rule VGFalse.prems(2), rule ri_vverdict_false_weaken, rule fin[THEN conjunct2], rule fu, rule VGFalse.prems(2), rule VGFalse.hyps(3))
next
  case VSync
  show ?case by (rule ri_prim_vsync_weaken, rule VSync.hyps(1), rule VSync.hyps(2), rule VSync.hyps(3),
    rule VSync.hyps(4), rule VSync.hyps(5), rule fh, rule fu, rule VSync.prems(1), rule VSync.prems(2))
qed

text \<open>Restriction case: transport the extension back, apply the
  actual induction hypothesis in that extension, then transport forward.
  This avoids requiring the old binder to remain absent in the target.\<close>
lemma ri_red_weaken_new:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "a \<notin> dom G"
    and r: "ri_red k (G(a := Some K)) T P Q"
    and IH: "\<And>J W. finite (dom J) \<Longrightarrow> finite (dom W) \<Longrightarrow>
      ri_ctx_extends (G(a := Some K)) J \<Longrightarrow> ri_ctx_extends T W \<Longrightarrow> ri_red k J W P Q"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and eg: "ri_ctx_extends G H" and et: "ri_ctx_extends T U"
  shows "ri_red k H U (RIPNew a K P) (RIPNew a K Q)"
proof -
  obtain b where b: "b \<notin> dom H" using ri_subst_fresh_decl[OF fh] by (elim exE)
  have bg: "b \<notin> dom G" by (rule ri_ctx_extends_absent_small, rule eg, rule b)
  let ?p = "(atom a \<rightleftharpoons> atom b)"
  note fixed = ri_name_swap_outer[OF fg ft fr bg]
  have pb: "?p \<bullet> a = b" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have extp: "ri_ctx_extends ((?p \<bullet> G)(?p \<bullet> a := Some K)) (H(b := Some K))"
    unfolding fixed pb by (rule ri_ctx_extends_update_same, rule eg)
  have ep: "ri_ctx_extends (?p \<bullet> (G(a := Some K))) (H(b := Some K))"
    unfolding ri_ctx_update_perm by (rule extp)
  have ep': "ri_ctx_extends (G(a := Some K)) ((-?p) \<bullet> (H(b := Some K)))"
    using ri_ctx_extends_perm[OF ep, where p="(-?p)"] by (simp only: permute_minus_cancel)
  have etp: "ri_ctx_extends (?p \<bullet> T) U" unfolding fixed by (rule et)
  have etp': "ri_ctx_extends T ((-?p) \<bullet> U)"
    using ri_ctx_extends_perm[OF etp, where p="(-?p)"] by (simp only: permute_minus_cancel)
  have f0: "finite (dom (H(b := Some K)))" by (rule ri_ctx_update_finite, rule fh)
  have f1: "finite (dom ((-?p) \<bullet> (H(b := Some K))))" by (rule ri_ctx_perm_finite, rule f0)
  have f2: "finite (dom ((-?p) \<bullet> U))" by (rule ri_ctx_perm_finite, rule fu)
  have body_step: "ri_red k ((-?p) \<bullet> (H(b := Some K))) ((-?p) \<bullet> U) P Q"
    by (rule IH, rule f1, rule f2, rule ep', rule etp')
  have moved: "ri_red k (H(b := Some K)) U (?p \<bullet> P) (?p \<bullet> Q)"
    using ri_red_perm_forward[OF body_step, where p="?p"] by simp
  have hp: "ri_red k H U (RIPNew b K (?p \<bullet> P)) (RIPNew b K (?p \<bullet> Q))"
    by (rule ri_red.ActNew, rule fh, rule fu, rule b, rule moved)
  note typed = ri_red_typed[OF r]
  have lhs: "RIPNew a K P = RIPNew b K (?p \<bullet> P)"
    by (rule ri_new_typed_alpha, rule typed[THEN conjunct1], rule bg)
  have rhs: "RIPNew a K Q = RIPNew b K (?p \<bullet> Q)"
    by (rule ri_new_typed_alpha, rule typed[THEN conjunct2], rule bg)
  show ?thesis unfolding lhs rhs by (rule hp)
qed

lemma ri_red_weaken:
  assumes r: "ri_red k G T P Q"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and eg: "ri_ctx_extends G H" and et: "ri_ctx_extends T U"
  shows "ri_red k H U P Q"
  using r fh fu eg et
proof (induction arbitrary: H U rule: ri_red.induct)
  case Prim
  show ?case by (rule ri_red.Prim, rule ri_prim_weaken, rule Prim.hyps, rule Prim.prems(1), rule Prim.prems(2), rule Prim.prems(3), rule Prim.prems(4))
next
  case ActLeft
  show ?case by (rule ri_red.ActLeft, rule ActLeft.IH, rule ActLeft.prems(1), rule ActLeft.prems(2), rule ActLeft.prems(3), rule ActLeft.prems(4),
    rule ri_proc_wf_weaken, rule ActLeft.hyps(2), rule ActLeft.prems(1), rule ActLeft.prems(2), rule ActLeft.prems(3), rule ActLeft.prems(4))
next
  case ActRight
  show ?case by (rule ri_red.ActRight,
    rule ri_proc_wf_weaken, rule ActRight.hyps(1), rule ActRight.prems(1), rule ActRight.prems(2), rule ActRight.prems(3), rule ActRight.prems(4),
    rule ActRight.IH, rule ActRight.prems(1), rule ActRight.prems(2), rule ActRight.prems(3), rule ActRight.prems(4))
next
  case (ActNew G0 T0 a0 k0 K0 P0 Q0)
  show ?case
  proof (rule ri_red_weaken_new[where G=G0 and T=T0 and a=a0 and k=k0
          and K=K0 and P=P0 and Q=Q0 and H=H and U=U])
    show "finite (dom G0)" by (rule ActNew.hyps(1))
    show "finite (dom T0)" by (rule ActNew.hyps(2))
    show "a0 \<notin> dom G0" by (rule ActNew.hyps(3))
    show "ri_red k0 (G0(a0 := Some K0)) T0 P0 Q0"
      by (rule ActNew.hyps(4))
  next
    fix J W
    assume fj: "finite (dom J)" and fw: "finite (dom W)"
      and ej: "ri_ctx_extends (G0(a0 := Some K0)) J"
      and ew: "ri_ctx_extends T0 W"
    show "ri_red k0 J W P0 Q0"
      by (rule ActNew.IH, rule fj, rule fw, rule ej, rule ew)
  next
    show "finite (dom H)" by (rule ActNew.prems(1))
    show "finite (dom U)" by (rule ActNew.prems(2))
    show "ri_ctx_extends G0 H" by (rule ActNew.prems(3))
    show "ri_ctx_extends T0 U" by (rule ActNew.prems(4))
  qed
next
  case RedCong
  show ?case by (rule ri_red.RedCong,
    rule ri_sc_weaken, rule RedCong.hyps(1), rule RedCong.prems(1), rule RedCong.prems(2), rule RedCong.prems(3), rule RedCong.prems(4),
    rule RedCong.IH, rule RedCong.prems(1), rule RedCong.prems(2), rule RedCong.prems(3), rule RedCong.prems(4),
    rule ri_sc_weaken, rule RedCong.hyps(3), rule RedCong.prems(1), rule RedCong.prems(2), rule RedCong.prems(3), rule RedCong.prems(4))
qed

lemma ri_red_exact_weaken:
  assumes r: "ri_red_exact k G T P Q"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and eg: "ri_ctx_extends G H" and et: "ri_ctx_extends T U"
  shows "ri_red_exact k H U P Q"
  unfolding ri_red_exact_iff
  by (rule ri_red_weaken, rule ri_exact_to_red, rule r, rule fh, rule fu, rule eg, rule et)

lemma ri_red_star_weaken:
  assumes r: "ri_red_star k G T P Q"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and eg: "ri_ctx_extends G H" and et: "ri_ctx_extends T U"
  shows "ri_red_star k H U P Q"
  using r
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case step
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, rule step.IH,
    rule ri_red_weaken, rule step.hyps(2), rule fh, rule fu, rule eg, rule et)
qed


section \<open>Active Equivariance\<close>

(* Source theory: RI_Active_Equivariance (v1.1.0). Original body follows. *)

text \<open>Raw active presentations carry explicit coordinates. This is
  a transport function on frame lists, not a claim that contexts are
  already alpha-quotiented nominal objects. Both interfaces are moved,
  and plugging intentionally binds the transported hole coordinates.\<close>
fun ri_act_transport :: "perm \<Rightarrow> ('d::fs ri_proc, 'd ri_kind) ri_act_frame list \<Rightarrow>
    ('d ri_proc, 'd ri_kind) ri_act_frame list" where
  "ri_act_transport p [] = []"
| "ri_act_transport p (RIAParL R # A) = RIAParL (p \<bullet> R) # ri_act_transport p A"
| "ri_act_transport p (RIAParR R # A) = RIAParR (p \<bullet> R) # ri_act_transport p A"
| "ri_act_transport p (RIANew a K # A) = RIANew (p \<bullet> a) K # ri_act_transport p A"

lemma ri_act_transport_inverse:
  "ri_act_transport (-p) (ri_act_transport p A) = A"
proof (induction A)
  case Nil
  show ?case by (simp only: ri_act_transport.simps)
next
  case (Cons f A)
  show ?case by (cases f) (simp_all only: ri_act_transport.simps permute_minus_cancel Cons.IH)
qed

lemma ri_act_plug_perm:
  "ri_act_plug (ri_act_transport p A) (p \<bullet> P) = p \<bullet> ri_act_plug A P"
proof (induction A)
  case Nil
  show ?case by (simp only: ri_act_transport.simps ri_act_plug.simps)
next
  case (Cons f A)
  show ?case by (cases f) (simp_all only: ri_act_transport.simps ri_act_plug.simps ri_proc.perm_simps permute_pure Cons.IH)
qed

lemma ri_act_wf_perm_forward:
  assumes wf: "ri_act_wf G T A H U"
  shows "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U)"
  using wf
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_transport.simps
    by (rule ri_act_wf.AHole, rule ri_ctx_perm_finite, rule AHole.hyps(1), rule ri_ctx_perm_finite, rule AHole.hyps(2))
next
  case ALeft
  show ?case unfolding ri_act_transport.simps
    by (rule ri_act_wf.ALeft, rule ALeft.IH, rule ri_proc_wf_perm_forward, rule ALeft.hyps(2))
next
  case ARight
  show ?case unfolding ri_act_transport.simps
    by (rule ri_act_wf.ARight, rule ri_proc_wf_perm_forward, rule ARight.hyps(1), rule ARight.IH)
next
  case ANew
  show ?case unfolding ri_act_transport.simps
    by (rule ri_act_wf.ANew, rule ri_ctx_perm_finite, rule ANew.hyps(1),
      rule ri_ctx_perm_finite, rule ANew.hyps(2), rule ri_ctx_absent_perm, rule ANew.hyps(3),
      rule ANew.IH[unfolded ri_ctx_update_perm])
qed

lemma ri_act_wf_perm_iff:
  "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U) \<longleftrightarrow>
    ri_act_wf G T A H U"
proof (rule iffI)
  assume h: "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U)"
  have moved: "ri_act_wf ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T))
    (ri_act_transport (-p) (ri_act_transport p A)) ((-p) \<bullet> (p \<bullet> H)) ((-p) \<bullet> (p \<bullet> U))"
    by (rule ri_act_wf_perm_forward, rule h)
  show "ri_act_wf G T A H U" by (rule moved[unfolded permute_minus_cancel ri_act_transport_inverse])
next
  assume h: "ri_act_wf G T A H U"
  show "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U)"
    by (rule ri_act_wf_perm_forward, rule h)
qed

text \<open>Transport an actual exposure record with the same active
  shape, the same resource enumeration in a V-Sync, and the transported
  hole interface, not merely a fresh existential reduction witness.\<close>
lemma ri_exposure_record_perm:
  assumes c: "ri_act_wf G T A H U" and prim: "ri_prim k H U L R"
    and pre: "ri_sc G T P (ri_act_plug A L)"
    and post: "ri_sc G T (ri_act_plug A R) Q"
  shows "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U)"
    and "ri_prim k (p \<bullet> H) (p \<bullet> U) (p \<bullet> L) (p \<bullet> R)"
    and "ri_sc (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_act_plug (ri_act_transport p A) (p \<bullet> L))"
    and "ri_sc (p \<bullet> G) (p \<bullet> T) (ri_act_plug (ri_act_transport p A) (p \<bullet> R)) (p \<bullet> Q)"
proof -
  show "ri_act_wf (p \<bullet> G) (p \<bullet> T) (ri_act_transport p A) (p \<bullet> H) (p \<bullet> U)"
    by (rule ri_act_wf_perm_forward, rule c)
  show "ri_prim k (p \<bullet> H) (p \<bullet> U) (p \<bullet> L) (p \<bullet> R)"
    by (rule ri_prim_perm_forward, rule prim)
  show "ri_sc (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_act_plug (ri_act_transport p A) (p \<bullet> L))"
    unfolding ri_act_plug_perm by (rule ri_sc_perm_forward, rule pre)
  show "ri_sc (p \<bullet> G) (p \<bullet> T) (ri_act_plug (ri_act_transport p A) (p \<bullet> R)) (p \<bullet> Q)"
    unfolding ri_act_plug_perm by (rule ri_sc_perm_forward, rule post)
qed

end
