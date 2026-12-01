theory RI_RI3d3_Examples
  imports RI_Weak_Equivariance RI_RI3d2_Examples
begin

text \<open>A name-input binder intentionally captures a free name in the
  hole; the relation at the hole is indexed by the extended interface.\<close>
lemma ri_ctx_name_input_capture:
  fixes a n :: ri_name and G :: "nat ri_nctx" and T :: "nat ri_vctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and ch: "G a = Some RINameKind" and fr: "n \<notin> dom G"
  defines "H \<equiv> G(n := Some RINameKind)"
    and "P \<equiv> RIPNOut n n :: nat ri_proc"
  shows "ri_ctx_wf G T [RICNIn a n RINameKind] H T"
    and "ri_ewbc k G T (RIPNIn a n RINameKind (RIPPar P RIPZero)) (RIPNIn a n RINameKind P)"
    and "n \<notin> ri_proc_names (RIPNIn a n RINameKind P)"
proof -
  have fh: "finite (dom H)" unfolding H_def by (rule ri_ctx_update_finite, rule fg)
  have d: "H n = Some RINameKind" unfolding H_def by simp
  have wf: "ri_proc_wf H T P" unfolding P_def
    by (rule ri_proc_wf.WFNOut[where K=RINameKind], rule fh, rule ft, rule d, rule d)
  have hole: "ri_ctx_wf H T [] H T" by (rule ri_ctx_wf.CHole, rule fh, rule ft)
  have ctx: "ri_ctx_wf G T [RICNIn a n RINameKind] H T"
    unfolding H_def
  proof (rule ri_ctx_wf.CNIn)
    show "finite (dom G)" by (fact fg)
    show "finite (dom T)" by (fact ft)
    show "G a = Some RINameKind" by (fact ch)
    show "n \<notin> dom G" by (fact fr)
    show "ri_ctx_wf (G(n := Some RINameKind)) T [] (G(n := Some RINameKind)) T"
      by (fact hole[unfolded H_def])
  qed
  show "ri_ctx_wf G T [RICNIn a n RINameKind] H T" by (rule ctx)
  have z: "ri_proc_wf H T RIPZero" by (rule ri_proc_wf.WFZero, rule fh, rule ft)
  have both: "ri_proc_wf H T (RIPPar P RIPZero)" by (rule ri_proc_wf.WFPar, rule fh, rule ft, rule wf, rule z)
  have sc: "ri_sc H T (RIPPar P RIPZero) P" by (rule ri_sc.SCParUnit, rule both, rule wf)
  have eq: "ri_ewbc k H T (RIPPar P RIPZero) P" by (rule ri_sc_weak_equiv, rule sc)
  have out: "ri_ewbc k G T (ri_ctx_plug [RICNIn a n RINameKind] (RIPPar P RIPZero))
      (ri_ctx_plug [RICNIn a n RINameKind] P)"
    by (rule ri_weak_equiv_ctx[where k=k and ext_flag=True and G=G and T=T
          and H=H and U=T and C="[RICNIn a n RINameKind]" and P="RIPPar P RIPZero" and Q=P],
        rule eq, rule ctx)
  show "ri_ewbc k G T (RIPNIn a n RINameKind (RIPPar P RIPZero)) (RIPNIn a n RINameKind P)"
    by (rule out[unfolded ri_ctx_plug.simps])
  have ne: "n \<noteq> a" using fr ch by (auto simp: dom_def)
  show "n \<notin> ri_proc_names (RIPNIn a n RINameKind P)"
    unfolding P_def ri_names_nin ri_names_nout using ne by simp
qed

text \<open>A private output is not a public barb, even when the old binder
  coordinate is declared in a larger public environment.\<close>
lemma ri_private_output_not_barb:
  fixes G :: "nat ri_nctx" and T :: "nat ri_vctx"
  shows "\<not> ri_barb G T (RIPNew a RINameKind (RIPNOut a a)) a"
proof
  assume b: "ri_barb G T (RIPNew a RINameKind (RIPNOut a a)) a"
  have f: "a \<in> ri_proc_names (RIPNew a RINameKind (RIPNOut a a) :: nat ri_proc)"
    by (rule ri_barb_free, rule b)
  show False using f by (simp add: ri_names_new ri_names_nout)
qed

text \<open>An actual Spawn exposes an output; the path uses the primitive
  rule, not an artificial structural unfolding of replication.\<close>
lemma ri_spawn_reachable_barb:
  fixes G :: "nat ri_nctx" and T :: "nat ri_vctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and ch: "G a = Some RINameKind"
  defines "P \<equiv> RIPNOut a a :: nat ri_proc"
  shows "ri_weak_barb k G T (RIPRep P) a"
proof -
  have wf: "ri_proc_wf G T P" unfolding P_def
    by (rule ri_proc_wf.WFNOut[where K=RINameKind], rule fg, rule ft, rule ch, rule ch)
  have rep: "ri_proc_wf G T (RIPRep P)" by (rule ri_proc_wf.WFRep, rule fg, rule ft, rule wf)
  have edge: "ri_red k G T (RIPRep P) (RIPPar P (RIPRep P))"
    by (rule ri_red.Prim, rule ri_prim.Spawn, rule wf)
  have path: "ri_red_star k G T (RIPRep P) (RIPPar P (RIPRep P))"
    by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, rule edge)
  let ?A = "[RIAParL (RIPRep P)]"
  have h: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fg, rule ft)
  have c: "ri_act_wf G T ?A G T" by (rule ri_act_wf.ALeft, rule h, rule rep)
  have o: "ri_output_on a P" unfolding P_def ri_output_on_def
    by (rule disjI1, rule exI[where x=a], rule refl)
  have plugged: "ri_proc_wf G T (ri_act_plug ?A P)" by (rule ri_act_plug_wf, rule c, rule wf)
  have s: "ri_sc G T (RIPPar P (RIPRep P)) (ri_act_plug ?A P)"
    unfolding ri_act_plug.simps by (rule ri_sc.SCRef, rule plugged[unfolded ri_act_plug.simps])
  have f: "a \<in> ri_proc_names (ri_act_plug ?A P)"
    by (simp add: ri_act_plug.simps P_def ri_names_par ri_names_nout)
  have a: "a \<in> dom G" using ch by (simp add: dom_def)
  have b: "ri_barb G T (RIPPar P (RIPRep P)) a"
    by (rule ri_barbI[where A="?A" and H=G and U=T and L=P], rule a, rule c, rule wf, rule o, rule s, rule f)
  show ?thesis by (rule ri_weak_barbI, rule path, rule b)
qed

end
