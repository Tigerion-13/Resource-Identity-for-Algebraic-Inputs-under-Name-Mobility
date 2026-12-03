theory RI_RC_B_Name_Field
  imports RI_RC_B_Outer_Name RI_RC_B_Supplied_Matching
begin

text \<open>Name-output subfield, on an arbitrary common chart. The lock
  and its proof-level index do not change the semantic handle world.
  The defender's one EWBC-selected path is recorded once, before opening
  any handle, and is passed to the record-preserving outer reflection.\<close>
theorem ri_rc_b_name_match_raw:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and out: "ri_lts k (ri_chart_env G H c) T P (RIANOut a v) R"
  shows "\<exists>B C Y. ri_red_star k (ri_chart_env G H c) T Q B \<and>
    ri_lts k (ri_chart_env G H c) T B (RIANOut a v) C \<and>
    ri_red_star k (ri_chart_env G H c) T C Y \<and>
    ri_pack_candidate k G H T (ri_config_class G H T c R) (ri_config_class G H T c Y)"
proof -
  let ?E = "ri_chart_env G H c"
  from ri_pack_trigger_exists[OF cp, where Q=Q] obtain t where tok: "ri_pack_trigger_ok G H c P Q t" by (elim exE)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  from ri_pack_handle_enum[OF fh] obtain hs where dc: "distinct hs" and sets: "set hs = dom H" by (elim exE conjE)
  let ?J = "ri_pack_env G H t"
  let ?OldOpen = "ri_pack_open_env ?J H c hs"
  let ?Pack = "ri_pack_process H c t hs"
  note lay = ri_pack_open_layout[OF cp tok dc sets]
  have tc: "ri_chart_ok ?E H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  have ew: "ri_ewbc k ?J T (?Pack P) (?Pack Q)"
    by (rule ri_pack_candidate_at, fact rel, fact cp, fact cq, rule refl, rule refl, fact tok, fact dc, fact sets)
  from ri_subst_fresh_decl[OF lay(6)] obtain l where lf: "l \<notin> dom ?OldOpen" by (elim exE)
  from ri_subst_fresh_decl[OF fh] obtain h where hf0: "h \<notin> dom H" by (elim exE)
  have hf: "h \<notin> set hs" unfolding sets by (fact hf0)
  let ?c = "c(h := l)"
  let ?t = "t(h := l)"
  let ?PublicLock = "?J(l := Some RINameKind)"
  let ?L = "ri_pack_open_env ?PublicLock H ?c hs"
  let ?O = "RIPNOut l l :: 'd ri_proc"
  let ?F = "ri_pack_outputs ?c ?t hs :: 'd ri_proc"
  let ?PackAux = "ri_pack_process H ?c ?t hs"
  have oldc: "\<And>j. j \<in> set hs \<Longrightarrow> ?c j = c j" using hf by auto
  have oldt: "\<And>j. j \<in> set hs \<Longrightarrow> ?t j = t j" using hf by auto
  have ci: "?c ` set hs = c ` set hs" by (rule image_cong, rule refl, rule oldc, assumption)
  have ti: "?t ` set hs = t ` set hs" by (rule image_cong, rule refl, rule oldt, assumption)
  have clo: "l \<notin> c ` set hs" using lf lay(8) by (auto simp: dom_def)
  have tlo: "l \<notin> t ` set hs" using lf lay(8) by (auto simp: dom_def)
  have jext: "ri_ctx_extends ?J ?OldOpen"
    by (rule ri_rc_b_open_ext[where J="?J" and H=H and c=c and hs=hs], fact lay(4))
  have lj: "l \<notin> dom ?J" using jext lf unfolding ri_ctx_extends_def dom_def by blast
  have le: "l \<notin> dom ?E" using lay(7) lf unfolding ri_ctx_extends_def dom_def by blast
  have off_open: "?L = ri_pack_open_env ?PublicLock H c hs"
    by (rule ri_rc_b_off_index_open[where h=h and hs=hs and c=c and l=l and J="?PublicLock" and H=H], fact hf)
  have update_open: "ri_pack_open_env ?PublicLock H c hs = ?OldOpen(l := Some RINameKind)"
    by (rule ri_pack_open_update_outside[where n=l and c=c and hs=hs and J="?J" and H=H and K=RINameKind], fact clo)
  have lenv: "?L = ?OldOpen(l := Some RINameKind)" by (rule trans[OF off_open update_open])
  have pack_eq: "\<And>R. ?PackAux R = ?Pack R" by (rule ri_rc_b_off_index_process, fact hf)
  have fj: "finite (dom ?PublicLock)" by (rule ri_ctx_update_finite, fact lay(1))
  have fl: "finite (dom ?L)" unfolding lenv by (rule ri_ctx_update_finite, fact lay(6))
  have ft: "finite (dom T)" by (fact lay(2))
  have ic: "inj_on ?c (set hs)" using lay(3) oldc unfolding inj_on_def by metis
  have dis: "?c ` set hs \<inter> dom ?PublicLock = {}" unfolding ci ri_scope_dom_update using clo lay(4) by blast
  have pub: "?t h \<in> dom ?PublicLock" by simp
  have old_trigger_dom: "t ` set hs \<subseteq> dom ?J"
    unfolding ri_pack_env_dom sets by blast
  have public_lock_ext: "ri_ctx_extends ?J ?PublicLock"
    by (rule ri_ctx_fresh_extend, fact lj)
  have public_lock_dom: "dom ?J \<subseteq> dom ?PublicLock"
    by (rule ri_ctx_extension_domain, fact public_lock_ext)
  have old_trigger_big: "t ` set hs \<subseteq> dom ?PublicLock"
    by (rule subset_trans, fact old_trigger_dom, fact public_lock_dom)
  have tsub: "?t ` set hs \<subseteq> dom ?PublicLock"
    unfolding ti by (fact old_trigger_big)
  have rows0: "\<forall>j\<in>set hs. ?L (?t j) = Some RINameKind \<and> ?L (?c j) \<noteq> None"
  proof (rule ballI)
    fix j assume jm: "j \<in> set hs"
    have tj: "?t j = t j" by (rule oldt, fact jm)
    have cj: "?c j = c j" by (rule oldc, fact jm)
    have tl: "t j \<noteq> l" using jm tlo by blast
    have cl: "c j \<noteq> l" using jm clo by blast
    have row: "?OldOpen (t j) = Some RINameKind \<and> ?OldOpen (c j) \<noteq> None"
      by (rule bspec[OF lay(8) jm])
    show "?L (?t j) = Some RINameKind \<and> ?L (?c j) \<noteq> None"
      unfolding lenv tj cj using row tl cl by (simp add: fun_upd_apply)
  qed
  have gm: "?L (?c h) = Some RINameKind" unfolding lenv by simp
  have ch: "?L (?t h) = Some RINameKind" unfolding lenv by simp
  have rows: "\<forall>j\<in>set (h # hs). ?L (?t j) = Some RINameKind \<and> ?L (?c j) \<noteq> None"
    using rows0 gm ch by simp
  have it: "inj_on ?t (set (h # hs))"
    using tok hf tlo unfolding ri_pack_trigger_ok_def sets[symmetric] inj_on_def by auto
  have dt: "distinct (h # hs)" using dc hf by simp
  have ee: "ri_ctx_extends ?E ?L" using lay(7) lf unfolding lenv ri_ctx_extends_def dom_def by auto
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have pl: "ri_proc_wf ?L T P" by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cp, fact fl, fact ft, fact ee, fact tex)
  have ql: "ri_proc_wf ?L T Q" by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cq, fact fl, fact ft, fact ee, fact tex)
  have expose: "ri_sc ?E T P (RIPPar (RIPNOut a v) R)" by (rule ri_lts_nout_exposure, fact out)
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF expose]]
  have ow: "ri_proc_wf ?E T (RIPNOut a v)" by (fact parts[THEN conjunct1])
  have rw: "ri_proc_wf ?E T R" by (fact parts[THEN conjunct2])
  obtain K where decl: "?E a = Some RINameKind" and va: "?E v = Some K" using ow by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
  have decl_big: "?L a = Some RINameKind" by (rule ri_ctx_extends_at[OF ee decl])
  have va_big: "?L v = Some K" by (rule ri_ctx_extends_at[OF ee va])
  have expose_big: "ri_sc ?L T P (RIPPar (RIPNOut a v) R)" by (rule ri_sc_weaken[OF expose fl ft ee tex])
  have out_big: "ri_lts k ?L T P (RIANOut a v) R" by (rule ri_nout_exposure_lts, fact expose_big)
  from ri_subst_fresh_decl[OF fl] obtain x where xf: "x \<notin> dom ?L" by (elim exE)
  have fx: "finite (dom (?L(x := Some K)))" by (rule ri_ctx_update_finite, fact fl)
  from ri_subst_fresh_decl[OF fx] obtain b where bfx: "b \<notin> dom (?L(x := Some K))" by (elim exE)
  have bf: "b \<notin> dom ?L" and bx: "b \<noteq> x" using bfx by (auto simp: ri_scope_dom_update)
  have vx: "v \<noteq> x" using va_big xf by auto
  have guard: "ri_ncond_wf (?L(x := Some K)) (ri_name_eq_atom x v)" using va_big vx by auto
  have trigger: "\<forall>s. None = Some s \<longrightarrow> ?L s = Some RINameKind" by simp
  let ?Obs = "ri_rc_b_name_observer a x K (ri_name_eq_atom x v) (?t h) b None"
  have obs_w: "ri_proc_wf ?L T ?Obs" by (rule ri_rc_b_name_observer_wf[OF fl ft xf bf bx decl_big ch guard trigger])
  from ri_rc_b_public_plan_layout[where J="?PublicLock" and H=H and c="?c" and hs=hs and L="?L" and t="?t", OF refl obs_w rows0 dis tsub]
  obtain Z where plan: "ri_pack_acquire_plan ?L T ?c ?t hs Z ?Obs" and zj: "ri_proc_wf ?PublicLock T Z"
    and zl: "ri_proc_wf ?L T Z" by (elim exE conjE)
  have lw: "ri_proc_wf ?PublicLock T ?O" by (rule ri_proc_wf.WFNOut, fact fj, fact ft, rule fun_upd_same, rule fun_upd_same)
  have lw': "ri_proc_wf ?PublicLock T (RIPNOut (?t h) (?c h))" by (simp only: fun_upd_same lw)
  have fw: "ri_proc_wf ?L T ?F" by (rule ri_pack_outputs_wf, fact fl, fact ft, fact rows0)
  have ffull: "ri_proc_wf ?L T (ri_pack_outputs ?c ?t (h # hs))" by (rule ri_pack_outputs_wf, fact fl, fact ft, fact rows)
  have pre_p: "ri_sc ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P)))
    (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) P) Z))"
  proof -
    note s = ri_rc_b_outer_observer_sc[where L="?L", OF refl fj ft dc ic dis lay(5) zj lw' pl fw]
    show ?thesis using s by (simp only: fun_upd_same pack_eq)
  qed
  have pre_q: "ri_sc ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack Q)))
    (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) Q) Z))"
  proof -
    note s = ri_rc_b_outer_observer_sc[where L="?L", OF refl fj ft dc ic dis lay(5) zj lw' ql fw]
    show ?thesis using s by (simp only: fun_upd_same pack_eq)
  qed
  have ew1: "ri_ewbc k ?PublicLock T (?Pack P) (?Pack Q)"
    by (rule ri_ewbc_public_extension, fact ew, fact fj, rule ri_ctx_fresh_extend, fact lj)
  have start: "ri_ewbc k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) (RIPPar Z (RIPPar ?O (?Pack Q)))"
    by (rule ri_pack_ewbc_public_par, rule ri_pack_ewbc_public_par, fact ew1, fact lw, fact zj)
  have sub: "set hs \<subseteq> set (h # hs)"
  proof (rule subsetI)
    fix j assume mem: "j \<in> set hs"
    show "j \<in> set (h # hs)"
      by (simp only: list.set, rule insertI2, fact mem)
  qed
  have source_open: "ri_red_star k ?L T (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) P) Z) (RIPPar ?F R)"
    by (rule ri_rc_b_acquired_name_replay[OF plan out_big decl_big va_big xf bf bx rows gm sub])
  have source_closed: "ri_red_star k ?PublicLock T
      (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) P) Z)) (?PackAux R)"
    unfolding ri_pack_process_def by (rule ri_rc_b_restrict_star_forward[OF fj ft dc ic dis lay(5)], fact source_open)
  from ri_rc_b_star_from_sc[OF pre_p source_closed] obtain U where source: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) U"
    and usc: "ri_sc ?PublicLock T U (?PackAux R)" by (elim exE conjE)
  from ri_weak_equiv_star[OF start source] obtain V where defend: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack Q))) V"
    and end_ew: "ri_ewbc k ?PublicLock T U V" by (elim exE conjE)
  have end_source: "ri_ewbc k ?PublicLock T (?PackAux R) V"
    by (rule ri_weak_equiv_trans, rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact usc, fact end_ew)
  have cr: "ri_config_rep G H T c R" by (rule ri_causal_rep_from_wf[OF cp rw])
  have tok_r: "ri_pack_trigger_ok G H c R R t" by (rule ri_pack_trigger_chart[OF cr cr, THEN iffD2], fact tc)
  have rwpack: "ri_proc_wf ?J T (?Pack R)" by (rule ri_pack_process_wf[OF cr tok_r dc sets])
  have ufree: "?t h \<notin> ri_proc_names (?PackAux R)"
    using ri_proc_wf_names[OF rwpack] lj by (simp only: fun_upd_same pack_eq, blast)
  have tn: "t ` set hs \<inter> dom ?E = {}" using tc unfolding ri_chart_ok_def sets by blast
  have qnames: "ri_proc_names Q \<subseteq> dom ?E" by (rule ri_proc_wf_names, rule ri_config_rep_proc, fact cq)
  have full_triggers: "?t ` set (h # hs) = insert l (t ` set hs)" by (simp only: list.set image_insert fun_upd_same ti)
  have qfresh: "?t ` set (h # hs) \<inter> ri_proc_names Q = {}" unfolding full_triggers using tn le qnames by blast
  have af: "a \<notin> ?t ` set (h # hs)" unfolding full_triggers using tn le decl by auto
  have pre: "ri_sc ?PublicLock T (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) Q) Z))
      (RIPPar Z (RIPPar ?O (?Pack Q)))" by (rule ri_sc.SCSym, fact pre_q)
  from ri_rc_b_record_path_total[OF defend] obtain rs where outer_path: "ri_rc_b_record_path k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack Q))) rs V" by (elim exE)
  from ri_rc_b_outer_name_success[where J="?PublicLock" and H=H and c="?c" and t="?t" and hs=hs and h=h and readers=hs and L="?L" and P=Q and U="?PackAux R",
      OF refl fj ft dc ic dis lay(5) pub plan ql zl rows qfresh it dt sub af xf bf bx va_big gm pre outer_path end_source ufree]
  obtain B C Y where pre_big: "ri_red_star k ?L T Q B" and vis_big: "ri_lts k ?L T B (RIANOut a v) C"
    and post_big: "ri_red_star k ?L T C Y" and end_at: "ri_ewbc k ?PublicLock T (?PackAux R) (?PackAux Y)" by (elim exE conjE)
  have pre_small: "ri_red_star k ?E T Q B" by (rule ri_red_star_strengthen_names[OF pre_big ee qnames])
  have cb: "ri_config_rep G H T c B" by (rule ri_cpar_star_rep[OF cq pre_small])
  have bn: "ri_proc_names B \<subseteq> dom ?E" by (rule ri_proc_wf_names, rule ri_config_rep_proc, fact cb)
  have expose_c: "ri_sc ?E T B (RIPPar (RIPNOut a v) C)"
    by (rule ri_sc_strengthen_names, rule ri_lts_nout_exposure, fact vis_big, fact ee, fact bn)
  have vis_small: "ri_lts k ?E T B (RIANOut a v) C" by (rule ri_nout_exposure_lts, fact expose_c)
  have cw: "ri_proc_wf ?E T C" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, fact expose_c)
  have cn: "ri_proc_names C \<subseteq> dom ?E" by (rule ri_proc_wf_names, fact cw)
  have post_small: "ri_red_star k ?E T C Y" by (rule ri_red_star_strengthen_names[OF post_big ee cn])
  have cc: "ri_config_rep G H T c C" by (rule ri_causal_rep_from_wf[OF cb cw])
  have cy: "ri_config_rep G H T c Y" by (rule ri_cpar_star_rep[OF cc post_small])
  have tok_y: "ri_pack_trigger_ok G H c Y Y t" by (rule ri_pack_trigger_chart[OF cy cy, THEN iffD2], fact tc)
  have ywpack: "ri_proc_wf ?J T (?Pack Y)" by (rule ri_pack_process_wf[OF cy tok_y dc sets])
  have final_ew: "ri_ewbc k ?J T (?Pack R) (?Pack Y)"
    by (rule ri_rc_b_ewbc_drop_lock, fact end_at[unfolded pack_eq], fact rwpack, fact ywpack, fact lj)
  have tok_final: "ri_pack_trigger_ok G H c R Y t" by (rule ri_pack_trigger_chart[OF cr cy, THEN iffD2], fact tc)
  have candidate: "ri_pack_candidate k G H T (ri_config_class G H T c R) (ri_config_class G H T c Y)"
    unfolding ri_pack_candidate_def by (rule exI[where x=c], rule exI[where x=R], rule exI[where x=Y], rule exI[where x=t], rule exI[where x=hs],
      rule conjI, fact cr, rule conjI, fact cy, rule conjI, rule refl, rule conjI, rule refl, rule conjI, fact tok_final, rule conjI, fact dc, rule conjI, fact sets, fact final_ew)
  show ?thesis by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=Y], rule conjI, fact pre_small, rule conjI, fact vis_small, rule conjI, fact post_small, fact candidate)
qed

text \<open>The exact name-output part of the original Pack Out clause.
  No extra reflection hypothesis or NWSS output field is assumed.\<close>
theorem ri_pack_candidate_name_out:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
    and attack: "ri_nb_class_step k G H T X (RISNNOut u v) A"
  shows "\<exists>B. ri_sem_weak_out k G H T Y (RISNNOut u v) B \<and> ri_pack_candidate k G H T A B"
proof -
  from rel obtain c P Q t hs where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  have ok: "ri_nb_ok G H T (RISNNOut u v)" by (fact attack[unfolded ri_nb_class_step_def, THEN conjunct1])
  note raw = ri_nb_class_step_rep[OF cp ok, THEN iffD1, OF attack[unfolded xx], unfolded ri_nb_realize.simps ri_nb_target.simps]
  from raw obtain R where out: "ri_lts k (ri_chart_env G H c) T P (RIANOut (ri_realize_ref c u) (ri_realize_ref c v)) R"
    and aa: "A = ri_config_class G H T c R" by (elim exE conjE)
  from ri_rc_b_name_match_raw[OF rel[unfolded xx yy] cp cq out] obtain B C Z where
    pre: "ri_red_star k (ri_chart_env G H c) T Q B" and vis: "ri_lts k (ri_chart_env G H c) T B (RIANOut (ri_realize_ref c u) (ri_realize_ref c v)) C"
    and post: "ri_red_star k (ri_chart_env G H c) T C Z" and related: "ri_pack_candidate k G H T (ri_config_class G H T c R) (ri_config_class G H T c Z)" by (elim exE conjE)
  have label: "ri_sem_output_label (RISNNOut u v)" by simp
  have weak: "ri_sem_weak_out k G H T Y (RISNNOut u v) (ri_config_class G H T c Z)" unfolding yy
    by (rule ri_sem_weak_out_rep[OF cq label ok, THEN iffD2], rule exI[where x=B], rule exI[where x=C], rule exI[where x=Z],
      rule conjI, fact pre, simp only: ri_nb_realize.simps, rule conjI, fact vis, rule conjI, fact post, rule refl)
  show ?thesis by (rule exI[where x="ri_config_class G H T c Z"], rule conjI, fact weak, fact related[folded aa])
qed

theorem ri_pack_candidate_out:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_out_at k (ri_pack_candidate k) G H T X Y"
proof (unfold ri_nwss_out_at_def, intro allI impI)
  fix l A assume label: "ri_sem_output_label l" and edge: "ri_nb_class_step k G H T X l A"
  show "\<exists>B. ri_sem_weak_out k G H T Y l B \<and> ri_pack_candidate k G H T A B"
  proof (cases l)
    case RISNTau
    have impossible: False using label unfolding RISNTau by simp
    show ?thesis by (rule FalseE, fact impossible)
  next
    case (RISNVOut u v)
    show ?thesis unfolding RISNVOut by (rule ri_pack_candidate_value_out[OF rel], fact edge[unfolded RISNVOut])
  next
    case (RISNNOut u v)
    show ?thesis unfolding RISNNOut by (rule ri_pack_candidate_name_out[OF rel], fact edge[unfolded RISNNOut])
  next
    case (RISNDemand delta)
    have impossible: False using label unfolding RISNDemand by (simp only: ri_sem_output_label.simps)
    show ?thesis by (rule FalseE, fact impossible)
  qed
qed

end
