theory RI_RI3d2_Examples
  imports RI_Active_Equivariance RI_RI3d1_Examples
begin

text \<open>A private Spawn in an empty environment is still the same
  step when its old binder is declared with an arbitrary kind. In
  particular this does not depend on the new declaration matching the
  old binder's kind. This exercises the actual ActNew weakening case.\<close>
lemma ri_private_spawn_extension_collision:
  fixes a :: ri_name and K :: "nat ri_kind"
  defines "G \<equiv> Map.empty :: nat ri_nctx"
    and "T \<equiv> Map.empty :: nat ri_vctx"
    and "P \<equiv> RIPNOut a a :: nat ri_proc"
  shows "ri_red k (G(a := Some K)) T
    (RIPNew a RINameKind (RIPRep P))
    (RIPNew a RINameKind (RIPPar P (RIPRep P)))"
proof -
  let ?J = "G(a := Some RINameKind)"
  let ?H = "G(a := Some K)"
  have fg: "finite (dom G)" unfolding G_def by simp
  have ft: "finite (dom T)" unfolding T_def by simp
  have fr: "a \<notin> dom G" unfolding G_def by simp
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, rule fg)
  have d: "?J a = Some RINameKind" by simp
  have wf: "ri_proc_wf ?J T P" unfolding P_def
    by (rule ri_proc_wf.WFNOut[where K=RINameKind], rule fj, rule ft, rule d, rule d)
  have r: "ri_red k ?J T (RIPRep P) (RIPPar P (RIPRep P))"
    by (rule ri_red.Prim, rule ri_prim.Spawn, rule wf)
  have old: "ri_red k G T (RIPNew a RINameKind (RIPRep P)) (RIPNew a RINameKind (RIPPar P (RIPRep P)))"
    by (rule ri_red.ActNew, rule fg, rule ft, rule fr, rule r)
  have fh: "finite (dom ?H)" by (rule ri_ctx_update_finite, rule fg)
  have eg: "ri_ctx_extends G ?H" by (rule ri_ctx_fresh_extend, rule fr)
  have et: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show ?thesis by (rule ri_red_weaken, rule old, rule fh, rule ft, rule eg, rule et)
qed

text \<open>Two sharing occurrences retain their common resource index
  under a permutation. The payload action is applied once to that
  index, even though aggregate syntax uses it twice.\<close>
lemma ri_sharing_repeated_subject_perm:
  fixes a :: ri_name
  defines "e \<equiv> RIAdd (RILeaf a) (RILeaf a)"
  shows "ri_resources Sharing (p \<bullet> e) = ri_resources Sharing e"
    and "ri_aggregate Sharing (p \<bullet> e) (\<lambda>r. p \<bullet> u r) = p \<bullet> ri_aggregate Sharing e u"
  by (rule ri_resources_perm_input, rule ri_aggregate_perm)

text \<open>Boundary of the transport theorem: an arbitrary noninjective
  name substitution can change the branch of a name guard. This is
  not a counterexample to equivariance, which uses a permutation.\<close>
lemma ri_guard_alias_verdict_change:
  fixes G H :: "nat ri_nctx" and a b :: ri_name
  assumes ne: "a \<noteq> b"
  shows "ri_nverdict G (RIGAtom (a,b)) = RIFalse"
    and "ri_nverdict H (ri_ncond_rename (\<lambda>_. a) (RIGAtom (a,b))) = RITrue"
  using ne by (simp_all add: ri_nverdict_def ri_nsat_def ri_ncond_rename_def)

end
