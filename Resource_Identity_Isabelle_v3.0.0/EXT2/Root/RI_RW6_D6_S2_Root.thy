theory RI_RW6_D6_S2_Root
  imports "RI_RW6_D6_S2_Discharge.RI_RW6_D6_S2_Discharge"
begin

lemma d6s2_root_transport_exists:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_root_nwss k G T P Q" and tm: "ri_typed_map G H g"
  shows "\<exists>A B. ri_proc_subst G T H T g RI_X P A \<and>
      ri_proc_subst G T H T g RI_X Q B \<and> ri_root_nwss k H T A B"
proof -
  have fg: "finite (dom G)" and fh: "finite (dom H)"
    using tm unfolding ri_typed_map_def by auto
  obtain p where names: "ri_name_only_perm p"
    and fresh: "dom (p \<bullet> G) \<inter> (dom G \<union> dom H) = {}"
    using d6s2_fresh_copy_typed[OF fg fh] by (elim exE conjE)
  let ?F = "p \<bullet> G"
  let ?J = "\<lambda>a. if a \<in> dom ?F then ?F a else H a"
  let ?f = "\<lambda>a::ri_name. p \<bullet> a"
  let ?r = "\<lambda>a::ri_name. if a \<in> dom H then a else g ((-p) \<bullet> a)"
  have dis: "dom ?F \<inter> dom H = {}" using fresh by auto
  have ff: "finite (dom ?F)" by (rule ri_ctx_perm_finite[OF fg])
  have dj: "dom ?J = dom ?F \<union> dom H" by (auto simp: dom_def)
  have fj: "finite (dom ?J)" using ff fh by (simp only: dj finite_Un)
  have extF: "ri_ctx_extends ?F ?J" unfolding ri_ctx_extends_def dom_def by auto
  have extH: "ri_ctx_extends H ?J" using dis unfolding ri_ctx_extends_def dom_def by auto
  have fixH: "\<forall>a\<in>dom H. ?r a = a" by simp
  have td: "ri_typed_map ?J H ?r"
  unfolding ri_typed_map_def
  proof (intro conjI allI impI)
    show "finite (dom ?J)" by (fact fj)
    show "finite (dom H)" by (fact fh)
    fix a K assume ka: "?J a = Some K"
    show "H (?r a) = Some K"
    proof (cases "a \<in> dom ?F")
      case True
      have notH: "a \<notin> dom H" using dis True by auto
      have eq: "?F a = Some K" using ka True by simp
      have orig: "G ((-p) \<bullet> a) = Some K"
      proof -
        have row: "?F (p \<bullet> ((-p) \<bullet> a)) = G ((-p) \<bullet> a)"
          by (rule ri_ctx_perm_at)
        show ?thesis using row eq by simp
      qed
      have "H (g ((-p) \<bullet> a)) = Some K" by (rule ri_typed_map_kind, fact tm, fact orig)
      then show ?thesis using notH by simp
    next
      case False
      have eq: "H a = Some K" using ka False by simp
      have mem: "a \<in> dom H" using eq unfolding dom_def by auto
      show ?thesis using eq mem by simp
    qed
  qed
  have relF: "ri_root_nwss k ?F T (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_root_nwss_name_perm, fact rel, fact names)
  have relJ: "ri_root_nwss k ?J T (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_root_nwss_ext, fact relF, fact fj, fact extF)
  have finDiff: "finite (dom ?J - dom H)" using fj by simp
  have ex: "\<exists>A B. ri_proc_subst ?J T H T ?r RI_X (p \<bullet> P) A \<and>
      ri_proc_subst ?J T H T ?r RI_X (p \<bullet> Q) B \<and> ri_root_nwss k H T A B"
  proof (rule d6s2_discharge_pair[where S="dom ?J - dom H"])
    show "finite (dom ?J - dom H)" by (fact finDiff)
    show "dom ?J - dom H = dom ?J - dom H" by (rule refl)
    show "ri_ctx_extends H ?J" by (fact extH)
    show "ri_typed_map ?J H ?r" by (fact td)
    show "\<forall>a\<in>dom H. ?r a = a" by (fact fixH)
    show "ri_root_nwss k ?J T (p \<bullet> P) (p \<bullet> Q)" by (fact relJ)
  qed
  obtain A B where pa: "ri_proc_subst ?J T H T ?r RI_X (p \<bullet> P) A"
    and qb: "ri_proc_subst ?J T H T ?r RI_X (p \<bullet> Q) B"
    and final_rel: "ri_root_nwss k H T A B" using ex by (elim exE conjE)
  have wfP: "ri_proc_wf G T P" by (rule ri_root_nwss_typed(1), fact rel)
  have wfQ: "ri_proc_wf G T Q" by (rule ri_root_nwss_typed(2), fact rel)
  have graphP: "ri_proc_subst G T ?F T ?f RI_X P (p \<bullet> P)"
    by (rule d6s2_perm_graph, fact wfP, fact names)
  have graphQ: "ri_proc_subst G T ?F T ?f RI_X Q (p \<bullet> Q)"
    by (rule d6s2_perm_graph, fact wfQ, fact names)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[OF wfP, THEN conjunct2])
  have extT: "ri_ctx_extends T T" by (simp add: ri_ctx_extends_def)
  have eP: "ri_proc_subst ?F T ?J T id RI_X (p \<bullet> P) (p \<bullet> P)"
    by (rule ri_proc_subst_extension_id, rule ri_proc_subst_target, fact graphP,
        fact fj, fact ft, fact extF, fact extT)
  have eQ: "ri_proc_subst ?F T ?J T id RI_X (p \<bullet> Q) (p \<bullet> Q)"
    by (rule ri_proc_subst_extension_id, rule ri_proc_subst_target, fact graphQ,
        fact fj, fact ft, fact extF, fact extT)
  have pj0: "ri_proc_subst G T ?J T (id \<circ> ?f) RI_X P (p \<bullet> P)"
    by (rule d6s2_name_comp, fact graphP, fact eP)
  have qj0: "ri_proc_subst G T ?J T (id \<circ> ?f) RI_X Q (p \<bullet> Q)"
    by (rule d6s2_name_comp, fact graphQ, fact eQ)
  have pj: "ri_proc_subst G T ?J T ?f RI_X P (p \<bullet> P)"
    by (fact pj0[unfolded id_comp])
  have qj: "ri_proc_subst G T ?J T ?f RI_X Q (p \<bullet> Q)"
    by (fact qj0[unfolded id_comp])
  have pg0: "ri_proc_subst G T H T (?r \<circ> ?f) RI_X P A"
    by (rule d6s2_name_comp, fact pj, fact pa)
  have qg0: "ri_proc_subst G T H T (?r \<circ> ?f) RI_X Q B"
    by (rule d6s2_name_comp, fact qj, fact qb)
  have agree: "ri_maps_agree G T (?r \<circ> ?f) RI_X g RI_X"
  unfolding ri_maps_agree_def
  proof (rule conjI)
    show "\<forall>a\<in>dom G. (?r \<circ> ?f) a = g a"
    proof (rule ballI)
      fix a assume aG: "a \<in> dom G"
      have aF: "p \<bullet> a \<in> dom ?F"
        unfolding ri_ctx_perm_dom by (rule imageI, fact aG)
      have notH: "p \<bullet> a \<notin> dom H" using aF dis by auto
      show "(?r \<circ> ?f) a = g a" using notH by simp
    qed
    show "\<forall>x\<in>dom T. RI_X x = RI_X x" by simp
  qed
  have pg: "ri_proc_subst G T H T g RI_X P A"
    by (rule ri_proc_subst_agree, fact pg0, fact agree)
  have qg: "ri_proc_subst G T H T g RI_X Q B"
    by (rule ri_proc_subst_agree, fact qg0, fact agree)
  show ?thesis by (rule exI[where x=A], rule exI[where x=B],
      rule conjI, fact pg, rule conjI, fact qg, fact final_rel)
qed

theorem d6s2_root_transport:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_root_nwss k G T P Q" and tm: "ri_typed_map G H g"
    and gp: "ri_proc_subst G T H T g RI_X P A"
    and gq: "ri_proc_subst G T H T g RI_X Q B"
  shows "ri_root_nwss k H T A B"
proof -
  obtain A0 B0 where pa: "ri_proc_subst G T H T g RI_X P A0"
    and qb: "ri_proc_subst G T H T g RI_X Q B0"
    and rr: "ri_root_nwss k H T A0 B0"
    using d6s2_root_transport_exists[OF rel tm] by (elim exE conjE)
  have a: "A0 = A" by (rule ri_proc_subst_unique, fact pa, fact gp)
  have b: "B0 = B" by (rule ri_proc_subst_unique, fact qb, fact gq)
  show ?thesis by (fact rr[unfolded a b])
qed

text \<open>SH2-D01: actual capture-avoiding substitution results, all typed
maps, either discipline; no transport of individual reductions assumed.\<close>
theorem ri_paper_ewbc_name_substitution:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx"
  assumes obs: "ri_ewbc k G T P Q"
    and typed: "ri_typed_map G H g"
    and gp: "ri_proc_subst G T H T g RI_X P A"
    and gq: "ri_proc_subst G T H T g RI_X Q B"
  shows "ri_ewbc k H T A B"
proof -
  have bridgeG: "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
    unfolding ri_root_nwss_def by (rule ri_paper_root_full_abstraction)
  have rr: "ri_root_nwss k G T P Q" by (rule bridgeG[THEN iffD1], fact obs)
  have final_rel: "ri_root_nwss k H T A B"
    by (rule d6s2_root_transport, fact rr, fact typed, fact gp, fact gq)
  have bridgeH: "ri_ewbc k H T A B \<longleftrightarrow> ri_root_nwss k H T A B"
    unfolding ri_root_nwss_def by (rule ri_paper_root_full_abstraction)
  show ?thesis by (rule bridgeH[THEN iffD2], fact final_rel)
qed

theorem d6s2_ewbc_name_substitution_exists:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx"
  assumes obs: "ri_ewbc k G T P Q" and typed: "ri_typed_map G H g"
  shows "\<exists>A B. ri_proc_subst G T H T g RI_X P A \<and>
      ri_proc_subst G T H T g RI_X Q B \<and> ri_ewbc k H T A B"
proof -
  have bridgeG: "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
    unfolding ri_root_nwss_def by (rule ri_paper_root_full_abstraction)
  have rr: "ri_root_nwss k G T P Q" by (rule bridgeG[THEN iffD1], fact obs)
  obtain A B where pa: "ri_proc_subst G T H T g RI_X P A"
    and qb: "ri_proc_subst G T H T g RI_X Q B"
    and final_rel: "ri_root_nwss k H T A B"
    using d6s2_root_transport_exists[OF rr typed] by (elim exE conjE)
  have bridgeH: "ri_ewbc k H T A B \<longleftrightarrow> ri_root_nwss k H T A B"
    unfolding ri_root_nwss_def by (rule ri_paper_root_full_abstraction)
  have new_obs: "ri_ewbc k H T A B" by (rule bridgeH[THEN iffD2], fact final_rel)
  show ?thesis by (rule exI[where x=A], rule exI[where x=B],
    rule conjI, fact pa, rule conjI, fact qb, fact new_obs)
qed

end
