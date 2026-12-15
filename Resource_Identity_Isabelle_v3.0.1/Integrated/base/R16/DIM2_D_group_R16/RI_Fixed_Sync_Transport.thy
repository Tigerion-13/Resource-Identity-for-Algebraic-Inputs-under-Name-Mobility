theory RI_Fixed_Sync_Transport
  imports RI_Presentation_Mobility
    RI_One_Shot_Adequacy
begin

text \<open>Fixed synchronization transport (FV157 Appendix A).  Keep the
  given resource bijection and the concrete payload assignment.  The
  transported assignment uses the inverse only on the target carrier.\<close>
lemma ri_iso_provider_list:
  assumes inc: "\<forall>r\<in>set rs. ri_rho f (h r) = ri_rho e r"
    and val: "\<forall>r\<in>set rs. w (h r) = u r"
  shows "ri_provider_list f w (map h rs) = (ri_provider_list e u rs :: 'd::fs ri_proc)"
  using inc val
proof (induction rs)
  case Nil
  show ?case by simp
next
  case (Cons r rs)
  have r: "r \<in> set (r # rs)" by simp
  have ir: "ri_rho f (h r) = ri_rho e r" by (rule bspec[OF Cons.prems(1) r])
  have vr: "w (h r) = u r" by (rule bspec[OF Cons.prems(2) r])
  have i: "\<forall>t\<in>set rs. ri_rho f (h t) = ri_rho e t"
    using Cons.prems(1) by simp
  have v: "\<forall>t\<in>set rs. w (h t) = u t"
    using Cons.prems(2) by simp
  have tail: "ri_provider_list f w (map h rs) = (ri_provider_list e u rs :: 'd ri_proc)"
    by (rule Cons.IH, rule i, rule v)
  have mapped: "map h (r # rs) = h r # map h rs" by simp
  show ?case by (simp only: mapped ri_provider_list.simps ir vr tail)
qed

lemma ri_iso_aggregate_poly:
  assumes poly: "ri_poly_eq (ri_reindex h (ri_res_expr k e)) (ri_res_expr k f)"
    and val: "\<forall>r\<in>ri_resources k e. w (h r) = u r"
  shows "ri_poly_eq (ri_aggregate k e u) (ri_aggregate k f w)"
proof -
  have agree: "ri_subst_expr (w \<circ> h) (of_int :: int \<Rightarrow> real) (ri_res_expr k e) =
      ri_subst_expr u (of_int :: int \<Rightarrow> real) (ri_res_expr k e)"
  proof (rule ri_subst_expr_agree)
    fix r assume r: "r \<in> ri_expr_vars (ri_res_expr k e)"
    have mem: "r \<in> ri_resources k e" by (fact r[unfolded ri_res_vars])
    show "(w \<circ> h) r = u r" unfolding comp_apply by (rule bspec[OF val mem])
  qed
  have eq: "ri_poly_eq
      (ri_subst_expr w (of_int :: int \<Rightarrow> real) (ri_reindex h (ri_res_expr k e)))
      (ri_subst_expr w (of_int :: int \<Rightarrow> real) (ri_res_expr k f))"
    by (rule ri_poly_eq_int_real_subst, rule poly)
  have eq': "ri_poly_eq (ri_subst_expr u (of_int :: int \<Rightarrow> real) (ri_res_expr k e))
      (ri_subst_expr w (of_int :: int \<Rightarrow> real) (ri_res_expr k f))"
    by (fact eq[unfolded ri_subst_reindex agree])
  show ?thesis unfolding ri_aggregate_polynomial by (fact eq')
qed

lemma ri_iso_payload_transport:
  fixes G :: "'d::ab_group_add ri_nctx" and T :: "'d ri_vctx"
  assumes bij: "bij_betw h (ri_resources k e) (ri_resources k f)"
    and inc: "\<forall>r\<in>ri_resources k e. ri_rho f (h r) = ri_rho e r"
    and pay: "ri_payload_resources G T k e u"
  shows "\<forall>r\<in>ri_resources k e. (u \<circ> inv_into (ri_resources k e) h) (h r) = u r"
    and "ri_payload_resources G T k f (u \<circ> inv_into (ri_resources k e) h)"
proof -
  let ?w = "u \<circ> inv_into (ri_resources k e) h"
  let ?R = "ri_resources k e"
  let ?S = "ri_resources k f"
  have inj: "inj_on h ?R" using bij unfolding bij_betw_def by (rule conjunct1)
  have im: "h ` ?R = ?S" using bij unfolding bij_betw_def by (rule conjunct2)
  have val: "\<forall>r\<in>?R. ?w (h r) = u r"
  proof (rule ballI)
    fix r assume r: "r \<in> ?R"
    have eq: "inv_into ?R h (h r) = r" by (rule inv_into_f_f, rule inj, rule r)
    show "?w (h r) = u r" unfolding comp_apply eq by (rule refl)
  qed
  show "\<forall>r\<in>?R. ?w (h r) = u r" by (fact val)
  show "ri_payload_resources G T k f ?w" unfolding ri_payload_resources_def
  proof (rule ballI)
    fix s assume s: "s \<in> ?S"
    have mem: "s \<in> h ` ?R" by (fact s[unfolded im[symmetric]])
    from mem obtain r where r: "r \<in> ?R" and sr: "s = h r" by (elim imageE) simp
    have i: "ri_rho f (h r) = ri_rho e r" by (rule bspec[OF inc r])
    have v: "?w (h r) = u r" by (rule bspec[OF val r])
    have p: "\<forall>r\<in>?R. \<exists>E. G (ri_rho e r) = Some (RIValueKind E) \<and> ri_value_adm T (u r) E"
      by (fact pay[unfolded ri_payload_resources_def])
    have at_r: "\<exists>E. G (ri_rho e r) = Some (RIValueKind E) \<and> ri_value_adm T (u r) E"
      by (rule bspec[OF p r])
    show "\<exists>E. G (ri_rho f s) = Some (RIValueKind E) \<and> ri_value_adm T (?w s) E"
      unfolding sr i v by (fact at_r)
  qed
qed

lemma ri_iso_provider_enum:
  assumes bij: "bij_betw h (ri_resources k e) (ri_resources k f)"
    and en: "ri_provider_enum k e rs"
  shows "ri_provider_enum k f (map h rs)"
proof -
  have inj: "inj_on h (ri_resources k e)" using bij unfolding bij_betw_def by (rule conjunct1)
  have im: "h ` ri_resources k e = ri_resources k f" using bij unfolding bij_betw_def by (rule conjunct2)
  have dr: "distinct rs" using en unfolding ri_provider_enum_def by (rule conjunct1)
  have sr: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by (rule conjunct2)
  have dx: "distinct (map h rs)" using dr inj unfolding sr[symmetric] by (simp add: distinct_map)
  have sx: "set (map h rs) = ri_resources k f" by (simp only: set_map sr im)
  show ?thesis unfolding ri_provider_enum_def by (rule conjI, rule dx, rule sx)
qed

text \<open>One actual primitive with exactly the original provider list,
  not only an equal provider multiset. Both derivatives retain their own
  actual receive graphs. No congruence between the derivatives is asserted
  here; that requires the value-substitution congruence theorem.\<close>
lemma ri_fixed_vsync_transport:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx"
  assumes bij: "bij_betw h (ri_resources k e) (ri_resources k f)"
    and inc: "\<forall>r\<in>ri_resources k e. ri_rho f (h r) = ri_rho e r"
    and poly: "ri_poly_eq (ri_reindex h (ri_res_expr k e)) (ri_res_expr k f)"
    and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
    and en: "ri_provider_enum k e rs" and pay: "ri_payload_resources G T k e u"
    and fr: "x \<notin> dom T"
    and recv: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q"
  shows "\<exists>w Q'.
    ri_provider_enum k f (map h rs) \<and> ri_payload_resources G T k f w \<and>
    (\<forall>r\<in>ri_resources k e. w (h r) = u r) \<and>
    ri_provider_list f w (map h rs) = (ri_provider_list e u rs :: 'd ri_proc) \<and>
    ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k f w) \<and>
    ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k f w)) P Q' \<and>
    ri_prim k G T (RIPPar (ri_provider_list e u rs) (RIPVIn f x P)) Q'"
proof -
  let ?w = "u \<circ> inv_into (ri_resources k e) h"
  have val: "\<forall>r\<in>ri_resources k e. ?w (h r) = u r"
    by (rule ri_iso_payload_transport(1)[where G=G and T=T and k=k and e=e and f=f and h=h and u=u],
        rule bij, rule inc, rule pay)
  have wp: "ri_payload_resources G T k f ?w"
    by (rule ri_iso_payload_transport(2)[where G=G and T=T and k=k and e=e and f=f and h=h and u=u],
        rule bij, rule inc, rule pay)
  have en': "ri_provider_enum k f (map h rs)" by (rule ri_iso_provider_enum[OF bij en])
  have sr: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by (rule conjunct2)
  have il: "\<forall>r\<in>set rs. ri_rho f (h r) = ri_rho e r" unfolding sr by (fact inc)
  have vl: "\<forall>r\<in>set rs. ?w (h r) = u r" unfolding sr by (fact val)
  have same: "ri_provider_list f ?w (map h rs) = (ri_provider_list e u rs :: 'd ri_proc)"
    by (rule ri_iso_provider_list, rule il, rule vl)
  have ae: "ri_value_adm T (ri_aggregate k e u) D" by (rule ri_aggregate_adm[OF de pay])
  have af: "ri_value_adm T (ri_aggregate k f ?w) D" by (rule ri_aggregate_adm[OF df wp])
  have eq: "ri_poly_eq (ri_aggregate k e u) (ri_aggregate k f ?w)"
    by (rule ri_iso_aggregate_poly, rule poly, rule val)
  have veq: "ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k f ?w)"
    unfolding ri_value_eq_def by (rule conjI, rule ae, rule conjI, rule af, rule eq)
  have wf: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_proc_subst_source[OF recv])
  have qwf: "ri_proc_wf G T Q" by (rule ri_proc_subst_target[OF recv])
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[OF qwf, THEN conjunct2])
  from ri_proc_value_receive[OF wf ft fr af] obtain Q' where
    r: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k f ?w)) P Q'"
    by (elim exE conjE)
  have step: "ri_prim k G T (RIPPar (ri_provider_list f ?w (map h rs)) (RIPVIn f x P)) Q'"
    by (rule ri_prim.VSync, rule en', rule wp, rule df, rule fr, rule r)
  have out: "ri_prim k G T (RIPPar (ri_provider_list e u rs) (RIPVIn f x P)) Q'"
    by (fact step[unfolded same])
  show ?thesis by (rule exI[where x="?w"], rule exI[where x=Q'], rule conjI, rule en',
      rule conjI, rule wp, rule conjI, rule val, rule conjI, rule same,
      rule conjI, rule veq, rule conjI, rule r, rule out)
qed

end
