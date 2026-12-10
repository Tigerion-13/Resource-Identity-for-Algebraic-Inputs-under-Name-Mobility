theory RI_Regression_Reduction_Exposure
  imports RI_Reduction_Exposure
    RI_Regression_Reduction
begin

text \<open>Two different occurrence indices, with possibly identical
  subjects and payloads, survive the exchange. The theorem does not
  assume that the values at the two indices are different.\<close>
lemma ri_provider_two_occ_order:
  fixes G :: "int dim2_pure ri_nctx" and T :: "int dim2_pure ri_vctx"
  fixes a :: ri_name
  defines "e \<equiv> RIAdd (RILeaf a) (RILeaf a)"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "ri_payload_resources G T Occurrence e u"
  shows "ri_sc G T (ri_provider_list e u [{[False]}, {[True]}])
                   (ri_provider_list e u [{[True]}, {[False]}])"
proof -
  have l: "ri_provider_enum Occurrence e [{[False]}, {[True]}]"
    unfolding ri_provider_enum_def e_def ri_two_occ_resources by simp
  have r: "ri_provider_enum Occurrence e [{[True]}, {[False]}]"
    unfolding ri_provider_enum_def e_def ri_two_occ_resources
    by (simp add: insert_commute)
  show ?thesis by (rule ri_provider_enum_order[OF fg ft pay l r])
qed

text \<open>Plugging at the exact hole intentionally binds a coordinate
  that is free in the hole. A private spawn step with a parallel spectator
  exercises both restriction and parallel frames in one Act instance.\<close>
lemma ri_private_spawn_exact:
  fixes a :: ri_name
  defines "G \<equiv> Map.empty :: int dim2_pure ri_nctx"
    and "T \<equiv> Map.empty :: int dim2_pure ri_vctx"
    and "P \<equiv> RIPNOut a a :: int dim2_pure ri_proc"
  shows "ri_red_exact k G T
    (RIPNew a RINameKind (RIPPar (RIPRep P) P))
    (RIPNew a RINameKind (RIPPar (RIPPar P (RIPRep P)) P))"
    and "ri_red k G T
    (RIPNew a RINameKind (RIPPar (RIPRep P) P))
    (RIPNew a RINameKind (RIPPar (RIPPar P (RIPRep P)) P))"
proof -
  let ?H = "G(a := Some RINameKind)"
  let ?A = "[RIANew a RINameKind, RIAParL P]"
  have fg: "finite (dom G)" unfolding G_def by simp
  have ft: "finite (dom T)" unfolding T_def by simp
  have fh: "finite (dom ?H)" by (rule ri_ctx_update_finite[OF fg])
  have fr: "a \<notin> dom G" unfolding G_def by simp
  have dec: "?H a = Some RINameKind" by simp
  have p: "ri_proc_wf ?H T P" unfolding P_def
    by (rule ri_proc_wf.WFNOut[where K=RINameKind], rule fh, rule ft, rule dec, rule dec)
  have c0: "ri_act_wf ?H T [] ?H T" by (rule ri_act_wf.AHole[OF fh ft])
  have c1: "ri_act_wf ?H T [RIAParL P] ?H T" by (rule ri_act_wf.ALeft[OF c0 p])
  have c: "ri_act_wf G T ?A ?H T" by (rule ri_act_wf.ANew[OF fg ft fr c1])
  have prim: "ri_prim k ?H T (RIPRep P) (RIPPar P (RIPRep P))"
    by (rule ri_prim.Spawn[OF p])
  have hole: "ri_red_exact k ?H T (RIPRep P) (RIPPar P (RIPRep P))"
    by (rule ri_red_exact.ExactPrim[OF prim])
  have step: "ri_red_exact k G T (ri_act_plug ?A (RIPRep P)) (ri_act_plug ?A (RIPPar P (RIPRep P)))"
    by (rule ri_red_exact.ExactAct[OF c hole])
  have exact: "ri_red_exact k G T (RIPNew a RINameKind (RIPPar (RIPRep P) P))
    (RIPNew a RINameKind (RIPPar (RIPPar P (RIPRep P)) P))"
    using step by (simp only: ri_act_plug.simps)
  show "ri_red_exact k G T (RIPNew a RINameKind (RIPPar (RIPRep P) P))
    (RIPNew a RINameKind (RIPPar (RIPPar P (RIPRep P)) P))" by (rule exact)
  show "ri_red k G T (RIPNew a RINameKind (RIPPar (RIPRep P) P))
    (RIPNew a RINameKind (RIPPar (RIPPar P (RIPRep P)) P))"
    by (rule ri_exact_to_red[OF exact])
qed

end
