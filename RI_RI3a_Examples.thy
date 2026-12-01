theory RI_RI3a_Examples
  imports RI_Process_Scope
begin

text \<open>Regression tests of lexical binding, alpha conversion, and
  typing. These use the general process definitions and lemmas.\<close>

lemma ri_nin_subject_not_bound:
  fixes a :: ri_name
  shows "a \<in> ri_proc_names (RIPNIn a a (RINameKind :: nat ri_kind) RIPZero)"
  by (simp add: ri_proc_names_def ri_proc_supp_nin ri_proc_supp_zero)

lemma ri_new_alpha_example:
  fixes a b :: ri_name
  assumes fresh: "a \<noteq> b"
  shows "RIPNew a (RINameKind :: nat ri_kind) (RIPNOut a a) =
         RIPNew b RINameKind (RIPNOut b b)"
proof -
  have fb: "atom b \<sharp> (RIPNOut a a :: nat ri_proc)"
    using fresh by (auto simp: fresh_def ri_proc_supp_nout)
  have eq:
    "RIPNew a (RINameKind :: nat ri_kind) (RIPNOut a a) =
      RIPNew b RINameKind ((atom a \<rightleftharpoons> atom b) \<bullet> RIPNOut a a)"
    by (rule ri_proc_new_alpha, rule fb)
  have moved: "(atom a \<rightleftharpoons> atom b) \<bullet> a = b"
    by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  show ?thesis using eq by (simp only: ri_proc.perm_simps moved)
qed

lemma ri_private_self_send_wf:
  "ri_proc_wf (Map.empty :: nat ri_nctx) (Map.empty :: nat ri_vctx)
    (RIPNew a RINameKind (RIPNOut a a))"
proof (rule ri_proc_wf.WFNew)
  show "finite (dom (Map.empty :: nat ri_nctx))" by simp
  show "finite (dom (Map.empty :: nat ri_vctx))" by simp
  show "a \<notin> dom (Map.empty :: nat ri_nctx)" by simp
  show "ri_proc_wf ((Map.empty :: nat ri_nctx)(a := Some RINameKind))
      (Map.empty :: nat ri_vctx) (RIPNOut a a)"
    by (rule ri_proc_wf.WFNOut[where K=RINameKind]) simp_all
qed

lemma ri_value_kind_received_on_N:
  fixes D :: "nat ri_dim"
  assumes distinct: "a \<noteq> n"
  shows "ri_proc_wf ((Map.empty :: nat ri_nctx)(a := Some RINameKind))
     (Map.empty :: nat ri_vctx)
     (RIPNIn a n (RIValueKind D) (RIPVOut n (RI_C 0)))"
proof (rule ri_proc_wf.WFNIn)
  let ?G = "(Map.empty :: nat ri_nctx)(a := Some RINameKind)"
  show "finite (dom ?G)" by simp
  show "finite (dom (Map.empty :: nat ri_vctx))" by simp
  show "?G a = Some RINameKind" by simp
  show "n \<notin> dom ?G" using distinct by auto
  show "ri_proc_wf (?G(n := Some (RIValueKind D))) (Map.empty :: nat ri_vctx)
       (RIPVOut n (RI_C 0))"
  proof (rule ri_proc_wf.WFVOut[where D=D])
    show "finite (dom (?G(n := Some (RIValueKind D))))" by simp
    show "finite (dom (Map.empty :: nat ri_vctx))" by simp
    show "(?G(n := Some (RIValueKind D))) n = Some (RIValueKind D)" by simp
    show "ri_value_adm (Map.empty :: nat ri_vctx) (RI_C 0) D" by (rule ri_value_adm.Lit)
  qed
qed

lemma ri_vin_binds_only_value:
  fixes x :: ri_vvar and a :: ri_name
  shows "supp (RIPVIn (RILeaf a) x (RIPVOut a (RI_X x)) :: nat ri_proc) = {atom a}"
  by (simp add: ri_proc_supp_vin ri_proc_supp_vout ri_input.supp supp_at_base)

end
