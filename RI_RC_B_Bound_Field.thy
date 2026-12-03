theory RI_RC_B_Bound_Field
  imports RI_RC_B_Bound_Terminal RI_RC_B_Bilateral_Terminal RI_RC_B_Name_Field
begin

text \<open>The actual source strong residual is fixed by the prescribed
  handle. Only its concrete coordinate is refreshed before replay. The
  common public environment includes the new trigger, not the new owner.
  The independent lock index never enters the semantic world.\<close>
theorem ri_rc_b_bound_match_raw:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and ref_at: "u \<in> ri_refs G H" and jf: "j \<notin> dom H"
    and attack: "ri_bout_class_step k G H T (ri_config_class G H T c P) u K j A"
  shows "\<exists>B. ri_weak_bout_at k G H T (ri_config_class G H T c Q) u K j B \<and>
    ri_pack_candidate k G (H(j := Some K)) T A B"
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
  from ri_subst_fresh_decl[OF lay(6)] obtain s where sf: "s \<notin> dom ?OldOpen" by (elim exE)
  have ftrig: "finite (dom (?OldOpen(s := Some RINameKind)))" by (rule ri_ctx_update_finite, fact lay(6))
  from ri_subst_fresh_decl[OF ftrig] obtain l where lf: "l \<notin> dom (?OldOpen(s := Some RINameKind))" by (elim exE)
  have lold: "l \<notin> dom ?OldOpen" and ls: "l \<noteq> s" using lf by (auto simp: ri_scope_dom_update)
  have fhj: "finite (dom (H(j := Some K)))" by (rule ri_ctx_update_finite, fact fh)
  from ri_subst_fresh_decl[OF fhj] obtain h where hfplus: "h \<notin> dom (H(j := Some K))" by (elim exE)
  have hf0: "h \<notin> dom H" and hj: "h \<noteq> j" using hfplus by (auto simp: ri_scope_dom_update)
  have jh: "j \<notin> set hs" unfolding sets by (fact jf)
  have hf: "h \<notin> set hs" unfolding sets by (fact hf0)
  let ?c = "c(h := l)"
  let ?t = "t(h := l)"
  let ?PublicTrigger = "?J(s := Some RINameKind)"
  let ?PublicLock = "?PublicTrigger(l := Some RINameKind)"
  let ?L = "ri_pack_open_env ?PublicLock H ?c hs"
  let ?O = "RIPNOut l l :: 'd ri_proc"
  let ?F = "ri_pack_outputs ?c ?t hs :: 'd ri_proc"
  let ?PackAux = "ri_pack_process H ?c ?t hs"
  have oldc: "\<And>j. j \<in> set hs \<Longrightarrow> ?c j = c j" using hf by auto
  have oldt: "\<And>j. j \<in> set hs \<Longrightarrow> ?t j = t j" using hf by auto
  have ci: "?c ` set hs = c ` set hs" by (rule image_cong, rule refl, rule oldc, assumption)
  have ti: "?t ` set hs = t ` set hs" by (rule image_cong, rule refl, rule oldt, assumption)
  have clo: "l \<notin> c ` set hs" using lold lay(8) by (auto simp: dom_def)
  have tlo: "l \<notin> t ` set hs" using lold lay(8) by (auto simp: dom_def)
  have jext: "ri_ctx_extends ?J ?OldOpen"
    by (rule ri_rc_b_open_ext[where J="?J" and H=H and c=c and hs=hs], fact lay(4))
  have lj0: "l \<notin> dom ?J" using jext lold unfolding ri_ctx_extends_def dom_def by blast
  have le: "l \<notin> dom ?E" using lay(7) lold unfolding ri_ctx_extends_def dom_def by blast
  have sj: "s \<notin> dom ?J" using jext sf unfolding ri_ctx_extends_def dom_def by blast
  have se: "s \<notin> dom ?E" using lay(7) sf unfolding ri_ctx_extends_def dom_def by blast
  have lj: "l \<notin> dom ?PublicTrigger" using lj0 ls by (auto simp: ri_scope_dom_update)
  have sco: "s \<notin> c ` set hs" using sf lay(8) by (auto simp: dom_def)
  have sto: "s \<notin> t ` set hs" using sf lay(8) by (auto simp: dom_def)
  have off_open: "?L = ri_pack_open_env ?PublicLock H c hs"
    by (rule ri_rc_b_off_index_open[where h=h and hs=hs and c=c and l=l and J="?PublicLock" and H=H], fact hf)
  have update_open: "ri_pack_open_env ?PublicLock H c hs = (ri_pack_open_env ?PublicTrigger H c hs)(l := Some RINameKind)"
    by (rule ri_pack_open_update_outside[where n=l and c=c and hs=hs and J="?PublicTrigger" and H=H and K=RINameKind], fact clo)
  have update_trig: "ri_pack_open_env ?PublicTrigger H c hs = ?OldOpen(s := Some RINameKind)"
    by (rule ri_pack_open_update_outside[where n=s and c=c and hs=hs and J="?J" and H=H and K=RINameKind], fact sco)
  have lenv: "?L = (?OldOpen(s := Some RINameKind))(l := Some RINameKind)"
    by (simp only: off_open update_open update_trig)
  have pack_eq: "\<And>R. ?PackAux R = ?Pack R" by (rule ri_rc_b_off_index_process, fact hf)
  have fj: "finite (dom ?PublicLock)" by (rule ri_ctx_update_finite, rule ri_ctx_update_finite, fact lay(1))
  have fl: "finite (dom ?L)" unfolding lenv by (rule ri_ctx_update_finite, rule ri_ctx_update_finite, fact lay(6))
  have ft: "finite (dom T)" by (fact lay(2))
  have ic: "inj_on ?c (set hs)" using lay(3) oldc unfolding inj_on_def by metis
  have dis: "?c ` set hs \<inter> dom ?PublicLock = {}" unfolding ci ri_scope_dom_update using clo sco lay(4) by blast
  have pub: "?t h \<in> dom ?PublicLock" by simp
  have old_trigger_dom: "t ` set hs \<subseteq> dom ?J"
    unfolding ri_pack_env_dom sets by blast
  have public_lock_ext: "ri_ctx_extends ?J ?PublicLock"
    using sj lj0 unfolding ri_ctx_extends_def dom_def by auto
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
    have ts: "t j \<noteq> s" using jm sto by blast
    have cs: "c j \<noteq> s" using jm sco by blast
    have row: "?OldOpen (t j) = Some RINameKind \<and> ?OldOpen (c j) \<noteq> None"
      by (rule bspec[OF lay(8) jm])
    show "?L (?t j) = Some RINameKind \<and> ?L (?c j) \<noteq> None"
      unfolding lenv tj cj using row tl cl ts cs by (simp add: fun_upd_apply)
  qed
  have gm: "?L (?c h) = Some RINameKind" unfolding lenv by simp
  have ch: "?L (?t h) = Some RINameKind" unfolding lenv by simp
  have rows: "\<forall>j\<in>set (h # hs). ?L (?t j) = Some RINameKind \<and> ?L (?c j) \<noteq> None"
    using rows0 gm ch by simp
  have it: "inj_on ?t (set (h # hs))"
    using tok hf tlo unfolding ri_pack_trigger_ok_def sets[symmetric] inj_on_def by auto
  have dt: "distinct (h # hs)" using dc hf by simp
  have ee: "ri_ctx_extends ?E ?L" using lay(7) lold sf unfolding lenv ri_ctx_extends_def dom_def by auto
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have pl: "ri_proc_wf ?L T P" by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cp, fact fl, fact ft, fact ee, fact tex)
  have ql: "ri_proc_wf ?L T Q" by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cq, fact fl, fact ft, fact ee, fact tex)
  let ?Subject = "ri_realize_ref c u"
  from ri_seal_bout_class_fresh_raw[OF cp ref_at jf fl attack] obtain m R where
    mf: "m \<notin> dom ?L" and out: "ri_lts k ?E T P (RIABOut ?Subject m K) R"
    and aa: "A = ri_config_class G (H(j := Some K)) T (c(j := m)) R" by (elim exE conjE)
  have decl: "?E ?Subject = Some RINameKind" by (fact ri_lts_label[OF out, unfolded ri_action_wf.simps, THEN conjunct1])
  have decl_big: "?L ?Subject = Some RINameKind" by (rule ri_ctx_extends_at[OF ee decl])
  have expose: "ri_sc ?E T P (RIPNew m K (RIPPar (RIPNOut ?Subject m) R))" by (rule ri_lts_bout_exposure, fact out)
  have expose_big: "ri_sc ?L T P (RIPNew m K (RIPPar (RIPNOut ?Subject m) R))" by (rule ri_sc_weaken[OF expose fl ft ee tex])
  have lab_big: "ri_action_wf ?L T (RIABOut ?Subject m K)" using decl_big mf by simp
  have out_big: "ri_lts k ?L T P (RIABOut ?Subject m K) R" by (rule ri_bout_exposure_lts[OF expose_big lab_big])
  have fm: "finite (dom (?L(m := Some K)))" by (rule ri_ctx_update_finite, fact fl)
  from ri_subst_fresh_decl[OF fm] obtain x where xfopen: "x \<notin> dom (?L(m := Some K))" by (elim exE)
  have fx: "finite (dom ((?L(m := Some K))(x := Some K)))" by (rule ri_ctx_update_finite, fact fm)
  from ri_subst_fresh_decl[OF fx] obtain b where bfx: "b \<notin> dom ((?L(m := Some K))(x := Some K))" by (elim exE)
  have bfopen: "b \<notin> dom (?L(m := Some K))" and bx: "b \<noteq> x" using bfx by (auto simp: ri_scope_dom_update)
  have xf: "x \<notin> dom ?L" using xfopen by (auto simp: ri_scope_dom_update)
  have bf: "b \<notin> dom ?L" using bfopen by (auto simp: ri_scope_dom_update)
  from ri_rc_b_typed_fresh_test_enum[OF fl, where K=K] obtain names where enum: "set names = {n. ?L n = Some K}" by (elim exE conjE)
  have name_rows: "\<forall>n\<in>set names. (?L(x := Some K)) n = Some K" using enum xf by auto
  have guard: "ri_ncond_wf (?L(x := Some K)) (ri_rc_b_fresh_test x names)" by (rule ri_rc_b_fresh_test_wf, rule fun_upd_same, fact name_rows)
  have sdecl: "?L s = Some RINameKind" unfolding lenv using ls by simp
  have trigger: "\<forall>s'. Some s = Some s' \<longrightarrow> ?L s' = Some RINameKind" using sdecl by simp
  let ?Obs = "ri_rc_b_name_observer ?Subject x K (ri_rc_b_fresh_test x names) (?t h) b (Some s)"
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
    by (rule ri_ewbc_public_extension, fact ew, fact fj, fact public_lock_ext)
  have start: "ri_ewbc k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) (RIPPar Z (RIPPar ?O (?Pack Q)))"
    by (rule ri_pack_ewbc_public_par, rule ri_pack_ewbc_public_par, fact ew1, fact lw, fact zj)
  have sub: "set hs \<subseteq> set (h # hs)"
  proof (rule subsetI)
    fix j assume mem: "j \<in> set hs"
    show "j \<in> set (h # hs)"
      by (simp only: list.set, rule insertI2, fact mem)
  qed
  have acq_path: "ri_red_star k ?L T (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) P) Z) (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) P) ?Obs)"
    by (rule ri_pack_acquire_plan_run[where G="?L" and T=T and c="?c" and t="?t" and rs=hs and hs="h # hs" and Z=Z and A="?Obs" and P=P and k=k, OF plan pl rows sub])
  let ?RawSrc = "RIPNew m K (RIPPar (ri_pack_outputs (?c(j := m)) (?t(j := s)) (j # hs)) R)"
  from ri_rc_b_bound_replay[where j=j, OF out_big decl_big sdecl xfopen bfopen bx enum rows gm jh]
  obtain Wsrc where replay: "ri_red_star k ?L T (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) P) ?Obs) Wsrc"
    and replay_sc: "ri_sc ?L T Wsrc ?RawSrc" by (elim exE conjE)
  have source_open: "ri_red_star k ?L T (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) P) Z) Wsrc" by (rule rtranclp_trans[OF acq_path replay])
  have source_closed: "ri_red_star k ?PublicLock T
      (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) P) Z)) (ri_pack_restrict H ?c hs Wsrc)"
    by (rule ri_rc_b_restrict_star_forward[OF fj ft dc ic dis lay(5)], fact source_open)
  from ri_rc_b_star_from_sc[OF pre_p source_closed] obtain U where source: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) U"
    and usc: "ri_sc ?PublicLock T U (ri_pack_restrict H ?c hs Wsrc)" by (elim exE conjE)
  have raw_source: "ri_sc ?PublicLock T (ri_pack_restrict H ?c hs ?RawSrc) U"
    by (rule ri_sc.SCTrans, rule ri_pack_restrict_sc[OF fj ft dc ic dis lay(5)], rule ri_sc.SCSym, fact replay_sc, rule ri_sc.SCSym, fact usc)
  from ri_weak_equiv_star[OF start source] obtain V where defend: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack Q))) V"
    and end_ew: "ri_ewbc k ?PublicLock T U V" by (elim exE conjE)
  let ?Hplus = "H(j := Some K)"
  let ?Tplus = "t(j := s)"
  let ?Csrc = "c(j := m)"
  let ?NewJ = "ri_pack_env G ?Hplus ?Tplus"
  let ?SourcePack = "ri_pack_process ?Hplus ?Csrc ?Tplus (j # hs) R"
  have env_eq: "?NewJ = ?PublicTrigger" by (rule ri_rc_b_pack_env_new_trigger[OF jf])
  have lfnew: "l \<notin> dom ?NewJ" unfolding env_eq by (fact lj)
  have dx: "distinct (j # hs)" using dc jh by simp
  have sx: "set (j # hs) = dom ?Hplus"
    by (simp only: list.set ri_scope_dom_update sets)
  have packet_off: "\<And>d. ri_pack_outputs (?c(j := d)) (?t(j := s)) (j # hs) = (ri_pack_outputs (c(j := d)) ?Tplus (j # hs) :: 'd ri_proc)"
  proof -
    fix d
    have old_left: "ri_pack_outputs (?c(j := d)) (?t(j := s)) hs = (ri_pack_outputs ?c ?t hs :: 'd ri_proc)" by (rule ri_rc_b_extend_packet_old[OF jh])
    have old_right: "ri_pack_outputs (c(j := d)) ?Tplus hs = (ri_pack_outputs c t hs :: 'd ri_proc)" by (rule ri_rc_b_extend_packet_old[OF jh])
    have off_old: "ri_pack_outputs ?c ?t hs = (ri_pack_outputs c t hs :: 'd ri_proc)" by (rule ri_rc_b_off_index_outputs, fact hf)
    show "ri_pack_outputs (?c(j := d)) (?t(j := s)) (j # hs) = (ri_pack_outputs (c(j := d)) ?Tplus (j # hs) :: 'd ri_proc)"
      by (simp only: ri_pack_outputs.simps fun_upd_same old_left old_right off_old)
  qed
  have restrict_off: "\<And>W. ri_pack_restrict H ?c hs W = ri_pack_restrict H c hs W" by (rule ri_rc_b_off_index_restrict, fact hf)
  have cr: "ri_config_rep G ?Hplus T ?Csrc R" by (rule ri_bout_endpoint[OF cp jf out])
  have mfE: "m \<notin> dom ?E" using mf ri_ctx_extension_domain[OF ee] by blast
  have old_trigger_open: "t ` dom H \<subseteq> dom ?L"
  proof (rule subsetI)
    fix v assume "v \<in> t ` dom H"
    then obtain i where im: "i \<in> set hs" and eq: "v = t i" unfolding sets by (elim imageE) auto
    have row: "?L (?t i) = Some RINameKind" by (fact bspec[OF rows0 im, THEN conjunct1])
    have decl_at: "?L v = Some RINameKind" by (fact row[unfolded oldt[OF im] eq[symmetric]])
    show "v \<in> dom ?L" by (rule domI, fact decl_at)
  qed
  have mt: "m \<notin> t ` dom H" using mf old_trigger_open by blast
  have sm: "s \<noteq> m" using sdecl mf by auto
  have st: "s \<notin> t ` dom H" using sto unfolding sets by assumption
  have tcsrc: "ri_chart_ok (ri_chart_env G ?Hplus ?Csrc) ?Hplus ?Tplus"
    by (rule ri_rc_b_new_trigger_chart[OF ri_config_rep_chart[OF cp] tc jf mfE mt se st sm])
  have tok_r: "ri_pack_trigger_ok G ?Hplus ?Csrc R R ?Tplus" by (rule ri_pack_trigger_chart[OF cr cr, THEN iffD2], fact tcsrc)
  have sl: "ri_sc ?PublicLock T ?SourcePack U"
    by (fact ri_rc_b_bound_terminal_pack[OF cr tok_r jf dc sets lfnew, unfolded env_eq, OF raw_source[unfolded packet_off restrict_off]])
  have end_source: "ri_ewbc k ?PublicLock T ?SourcePack V" by (rule ri_weak_equiv_trans, rule ri_sc_weak_equiv, fact sl, fact end_ew)
  have rwpack: "ri_proc_wf ?NewJ T ?SourcePack" by (rule ri_pack_process_wf[OF cr tok_r dx sx])
  have ufree: "?t h \<notin> ri_proc_names ?SourcePack" using ri_proc_wf_names[OF rwpack] lfnew by (simp only: fun_upd_same, blast)
  have tn: "t ` set hs \<inter> dom ?E = {}" using tc unfolding ri_chart_ok_def sets by blast
  have qnames: "ri_proc_names Q \<subseteq> dom ?E" by (rule ri_proc_wf_names, rule ri_config_rep_proc, fact cq)
  have full_triggers: "?t ` set (h # hs) = insert l (t ` set hs)" by (simp only: list.set image_insert fun_upd_same ti)
  have qfresh: "?t ` set (h # hs) \<inter> ri_proc_names Q = {}" unfolding full_triggers using tn le qnames by blast
  have af: "?Subject \<notin> ?t ` set (h # hs)" unfolding full_triggers using tn le decl by auto
  have sfree: "s \<notin> ri_proc_names Q" using se qnames by blast
  have pre: "ri_sc ?PublicLock T (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) Q) Z))
      (RIPPar Z (RIPPar ?O (?Pack Q)))" by (rule ri_sc.SCSym, fact pre_q)
  from ri_rc_b_record_path_total[OF defend] obtain rs where outer_path: "ri_rc_b_record_path k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack Q))) rs V" by (elim exE)
  from ri_rc_b_outer_bound_success[where J="?PublicLock" and H=H and c="?c" and t="?t" and hs=hs and h=h and readers=hs and L="?L" and P=Q and U="?SourcePack" and j=j,
      OF refl fj ft dc ic dis lay(5) pub plan ql zl rows qfresh it dt sub af xf bf bx enum sdecl sfree jh gm pre outer_path end_source ufree]
  obtain n B C Y where nf: "n \<notin> dom ?L" and pre_big: "ri_red_star k ?L T Q B" and vis_big: "ri_lts k ?L T B (RIABOut ?Subject n K) C"
    and post_big: "ri_red_star k (?L(n := Some K)) T C Y"
    and raw_right: "ri_sc ?PublicLock T (ri_pack_restrict H ?c hs (RIPNew n K (RIPPar (ri_pack_outputs (?c(j := n)) (?t(j := s)) (j # hs)) Y))) V" by (elim exE conjE)
  have pre_small: "ri_red_star k ?E T Q B" by (rule ri_red_star_strengthen_names[OF pre_big ee qnames])
  have cb: "ri_config_rep G H T c B" by (rule ri_cpar_star_rep[OF cq pre_small])
  have bn: "ri_proc_names B \<subseteq> dom ?E" by (rule ri_proc_wf_names, rule ri_config_rep_proc, fact cb)
  have expose_c: "ri_sc ?E T B (RIPNew n K (RIPPar (RIPNOut ?Subject n) C))"
    by (rule ri_sc_strengthen_names, rule ri_lts_bout_exposure, fact vis_big, fact ee, fact bn)
  have nfE: "n \<notin> dom ?E" using nf ri_ctx_extension_domain[OF ee] by blast
  have lab_small: "ri_action_wf ?E T (RIABOut ?Subject n K)" using decl nfE by simp
  have vis_small: "ri_lts k ?E T B (RIABOut ?Subject n K) C" by (rule ri_bout_exposure_lts[OF expose_c lab_small])
  let ?Cdef = "c(j := n)"
  have cc: "ri_config_rep G ?Hplus T ?Cdef C" by (rule ri_bout_endpoint[OF cb jf vis_small])
  have env_def: "ri_chart_env G ?Hplus ?Cdef = ?E(n := Some K)" by (rule ri_chart_handle_single_env[OF ri_config_rep_chart[OF cp] jf nfE])
  have extn: "ri_ctx_extends (?E(n := Some K)) (?L(n := Some K))" using ee unfolding ri_ctx_extends_def by auto
  have cn: "ri_proc_names C \<subseteq> dom (?E(n := Some K))" by (rule ri_proc_wf_names, fact ri_config_rep_proc[OF cc, unfolded env_def])
  have post_small: "ri_red_star k (ri_chart_env G ?Hplus ?Cdef) T C Y" unfolding env_def by (rule ri_red_star_strengthen_names[OF post_big extn cn])
  have cy: "ri_config_rep G ?Hplus T ?Cdef Y" by (rule ri_cpar_star_rep[OF cc post_small])
  have nt: "n \<notin> t ` dom H" using nf old_trigger_open by blast
  have sn: "s \<noteq> n" using sdecl nf by auto
  have tcdef: "ri_chart_ok (ri_chart_env G ?Hplus ?Cdef) ?Hplus ?Tplus"
    by (rule ri_rc_b_new_trigger_chart[OF ri_config_rep_chart[OF cp] tc jf nfE nt se st sn])
  have tok_y: "ri_pack_trigger_ok G ?Hplus ?Cdef Y Y ?Tplus" by (rule ri_pack_trigger_chart[OF cy cy, THEN iffD2], fact tcdef)
  have sr: "ri_sc ?PublicLock T (ri_pack_process ?Hplus ?Cdef ?Tplus (j # hs) Y) V"
    by (fact ri_rc_b_bound_terminal_pack[OF cy tok_y jf dc sets lfnew, unfolded env_eq, OF raw_right[unfolded packet_off restrict_off]])
  let ?Bclass = "ri_config_class G ?Hplus T ?Cdef Y"
  have related: "ri_pack_candidate k G ?Hplus T A ?Bclass" unfolding aa
    by (rule ri_rc_b_bilateral_terminal_repack[OF cr cy tok_r tok_y dx sx lfnew, unfolded env_eq, OF sl sr end_ew])
  have weak: "ri_weak_bout_at k G H T (ri_config_class G H T c Q) u K j ?Bclass"
    by (rule ri_weak_bout_at_rep[OF cq ref_at jf, THEN iffD2], rule exI[where x=B], rule exI[where x=n], rule exI[where x=C], rule exI[where x=Y], rule conjI, fact pre_small, rule conjI, fact vis_small, rule conjI, fact post_small, rule refl)
  show ?thesis by (rule exI[where x="?Bclass"], rule conjI, fact weak, fact related)
qed

text \<open>The source residual is opened at the universally prescribed
  fresh handle before invoking raw matching. Both residuals use that very
  handle; the source is not weakened to a different endpoint.\<close>
theorem ri_pack_candidate_bout:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_bout_at k (ri_pack_candidate k) G H T X Y"
proof (unfold ri_nwss_bout_at_def, intro allI impI)
  fix u K C j
  assume attack: "ri_bout_res_step k G H T X u K C" and jf: "j \<notin> dom H"
  from ri_handle_res_open_total_unique[OF ri_bout_res_step_target[OF attack] jf] obtain A where source_open: "ri_handle_res_open G H T K C j A" by (elim ex1E)
  have strong: "ri_bout_class_step k G H T X u K j A" by (rule ri_bout_res_step_open[OF attack source_open])
  have ref_at: "u \<in> ri_refs G H" by (fact strong[unfolded ri_bout_class_step_def, THEN conjunct1])
  from rel obtain c P Q t hs where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q" unfolding ri_pack_candidate_def by (elim exE conjE)
  from ri_rc_b_bound_match_raw[OF rel[unfolded xx yy] cp cq ref_at jf strong[unfolded xx]] obtain B where
    weak: "ri_weak_bout_at k G H T Y u K j B" and related: "ri_pack_candidate k G (H(j := Some K)) T A B" unfolding yy by (elim exE conjE)
  let ?D = "ri_handle_res_class G H T K j B"
  have weak_res: "ri_weak_bout_res k G H T Y u K ?D" unfolding ri_weak_bout_res_def
    by (rule exI[where x=j], rule exI[where x=B], rule conjI, fact weak, rule refl)
  have opened: "ri_handle_res_open G H T K ?D j B" by (rule ri_handle_res_open_self[OF jf ri_weak_bout_at_parts(2)[OF weak]])
  show "\<exists>D A B. ri_weak_bout_res k G H T Y u K D \<and> ri_handle_res_open G H T K C j A \<and> ri_handle_res_open G H T K D j B \<and> ri_pack_candidate k G (H(j := Some K)) T A B"
    by (rule exI[where x="?D"], rule exI[where x=A], rule exI[where x=B], rule conjI, fact weak_res, rule conjI, fact source_open, rule conjI, fact opened, fact related)
qed

end
