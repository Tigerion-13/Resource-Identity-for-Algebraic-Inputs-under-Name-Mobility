theory RI_RC_B_Supplied_Matching
  imports RI_RC_B_Lock_Replay
begin

lemma ri_rc_b_off_index_outputs:
  assumes fresh: "h \<notin> set hs"
  shows "ri_pack_outputs (c(h := l)) (t(h := l)) hs = (ri_pack_outputs c t hs :: 'd::fs ri_proc)"
  using fresh by (induction hs) auto

lemma ri_rc_b_off_index_restrict:
  assumes fresh: "h \<notin> set hs"
  shows "ri_pack_restrict H (c(h := l)) hs P = ri_pack_restrict H c hs P"
  using fresh by (induction hs) auto

lemma ri_rc_b_off_index_open:
  assumes fresh: "h \<notin> set hs"
  shows "ri_pack_open_env J H (c(h := l)) hs = ri_pack_open_env J H c hs"
  using fresh by (induction hs arbitrary: J) auto

lemma ri_rc_b_off_index_process:
  assumes fresh: "h \<notin> set hs"
  shows "ri_pack_process H (c(h := l)) (t(h := l)) hs P = ri_pack_process H c t hs P"
  unfolding ri_pack_process_def ri_rc_b_off_index_outputs[OF fresh] ri_rc_b_off_index_restrict[OF fresh] by (rule refl)

lemma ri_rc_b_open_ext:
  assumes dis: "c ` set hs \<inter> dom J = {}"
  shows "ri_ctx_extends J (ri_pack_open_env J H c hs)"
  unfolding ri_ctx_extends_def
proof (intro allI impI)
  fix a K assume row: "J a = Some K"
  have mem: "a \<in> dom J" by (rule domI, fact row)
  have outside: "a \<notin> c ` set hs" using mem dis by blast
  show "ri_pack_open_env J H c hs a = Some K" by (rule trans, rule ri_pack_open_outside, fact outside, fact row)
qed

lemma ri_rc_b_public_plan_layout:
  fixes J :: "'d::fs ri_nctx"
  assumes le: "L = ri_pack_open_env J H c hs"
    and aw: "ri_proc_wf L T A"
    and rows: "\<forall>j\<in>set hs. L (t j) = Some RINameKind \<and> L (c j) \<noteq> None"
    and dis: "c ` set hs \<inter> dom J = {}"
    and tr: "t ` set hs \<subseteq> dom J"
  shows "\<exists>Z. ri_pack_acquire_plan L T c t hs Z A \<and> ri_proc_wf J T Z \<and> ri_proc_wf L T Z"
proof -
  have sep: "c ` set hs \<inter> t ` set hs = {}" using dis tr by blast
  from ri_rc_b_acquisition_plan_total[OF aw rows sep] obtain Z where plan: "ri_pack_acquire_plan L T c t hs Z A"
    and zw: "ri_proc_wf L T Z" and bound: "ri_proc_names Z \<subseteq> (ri_proc_names A - c ` set hs) \<union> t ` set hs" by (elim exE conjE)
  have ext: "ri_ctx_extends J L" unfolding le by (rule ri_rc_b_open_ext, fact dis)
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have zn: "ri_proc_names Z \<inter> c ` set hs = {}" using bound sep by blast
  have sub: "ri_proc_names Z \<subseteq> dom J"
  proof (rule subsetI)
    fix a assume mem: "a \<in> ri_proc_names Z"
    have absent: "a \<notin> c ` set hs" using mem zn by blast
    have eq: "L a = J a" unfolding le by (rule ri_pack_open_outside, fact absent)
    have at: "a \<in> dom L" by (rule subsetD[OF ri_proc_wf_names[OF zw] mem])
    from at obtain K where lookup: "L a = Some K" unfolding dom_def by blast
    have lookup_public: "J a = Some K" by (fact lookup[unfolded eq])
    show "a \<in> dom J" by (rule domI, fact lookup_public)
  qed
  have pub: "ri_proc_wf J T Z" by (rule ri_proc_wf_strengthen, fact zw, fact ext, fact tex, fact sub, rule ri_proc_wf_vars, fact zw)
  show ?thesis by (rule exI[where x=Z], rule conjI, fact plan, rule conjI, fact pub, fact zw)
qed

lemma ri_rc_b_outer_observer_sc:
  fixes J :: "'d::fs ri_nctx"
  assumes le: "L = ri_pack_open_env J H c hs"
    and fj: "finite (dom J)" and ft: "finite (dom T)"
    and dc: "distinct hs" and ic: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>j\<in>set hs. H j \<noteq> None"
    and zw: "ri_proc_wf J T Z" and lw: "ri_proc_wf J T (RIPNOut (t h) (c h))"
    and pw: "ri_proc_wf L T P" and fw: "ri_proc_wf L T (ri_pack_outputs c t hs)"
  shows "ri_sc J T (RIPPar Z (RIPPar (RIPNOut (t h) (c h)) (ri_pack_process H c t hs P)))
     (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z))"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?O = "RIPNOut (t h) (c h) :: 'd ri_proc"
  let ?W = "RIPPar ?F P"
  let ?R = "ri_pack_restrict H c hs"
  have ext: "ri_ctx_extends J L" unfolding le by (rule ri_rc_b_open_ext, fact dis)
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have fl: "finite (dom L)" by (rule ri_proc_wf_finite[THEN conjunct1], fact pw)
  have zo: "ri_proc_wf L T Z" by (rule ri_proc_wf_weaken, fact zw, fact fl, fact ft, fact ext, fact tex)
  have lo: "ri_proc_wf L T ?O" by (rule ri_proc_wf_weaken, fact lw, fact fl, fact ft, fact ext, fact tex)
  have ww: "ri_proc_wf L T ?W" by (rule ri_colour_par_wf, fact fw, fact pw)
  have ow: "ri_proc_wf L T (RIPPar ?O ?W)" by (rule ri_colour_par_wf, fact lo, fact ww)
  have first: "ri_sc J T (RIPPar ?O (?R ?W)) (?R (RIPPar ?O ?W))"
    by (rule ri_pack_restrict_public_par, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact lw, fact ww[unfolded le])
  have second: "ri_sc J T (RIPPar Z (?R (RIPPar ?O ?W))) (?R (RIPPar Z (RIPPar ?O ?W)))"
    by (rule ri_pack_restrict_public_par, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact zw, fact ow[unfolded le])
  have shuffle: "ri_sc L T (RIPPar Z (RIPPar ?O ?W)) (RIPPar (RIPPar (RIPPar ?O ?F) P) Z)"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact zo, fact ow,
        rule ri_sc_par_left, rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact lo, fact fw, fact pw, fact zo)
  have third: "ri_sc J T (?R (RIPPar Z (RIPPar ?O ?W))) (?R (RIPPar (RIPPar (RIPPar ?O ?F) P) Z))"
    by (rule ri_pack_restrict_sc, fact fj, fact ft, fact dc, fact ic, fact dis, fact decl, fact shuffle[unfolded le])
  show ?thesis unfolding ri_pack_process_def ri_pack_outputs.simps
    by (rule ri_sc.SCTrans, rule ri_sc_par_right, fact zw, fact first, rule ri_sc.SCTrans, fact second, fact third)
qed

text \<open>General supplied challenge matching. The provider continuation may
  use arbitrary chart coordinates; it is not required to be public. The
  auxiliary packet index is outside the actual handle enumeration. The
  lock is introduced in a fresh public extension and removed only after
  the two terminal Packs have been recovered.\<close>
theorem ri_rc_b_supplied_match:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and aw: "ri_proc_wf (ri_chart_env G H c) T A"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar A P)) X"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar A Q)) Z \<and> ri_pack_candidate k G H T X Z"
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
  have al: "ri_proc_wf ?L T A" by (rule ri_proc_wf_weaken, fact aw, fact fl, fact ft, fact ee, fact tex)
  from ri_subst_fresh_decl[OF fl] obtain b where bf: "b \<notin> dom ?L" by (elim exE)
  from ri_rc_b_abstract_name[OF al gm bf] obtain Body where
    graph: "ri_proc_subst (?L(b := Some RINameKind)) T ?L T (id(b := ?c h)) RI_X Body A" .
  let ?Gate = "RIPNIn (?t h) b RINameKind Body"
  have gw: "ri_proc_wf ?L T ?Gate" by (rule ri_proc_wf.WFNIn, fact fl, fact ft, fact ch, fact bf, rule ri_proc_subst_source, fact graph)
  from ri_rc_b_public_plan_layout[where J="?PublicLock" and H=H and c="?c" and hs=hs and L="?L" and t="?t", OF refl gw rows0 dis tsub]
  obtain Z where plan: "ri_pack_acquire_plan ?L T ?c ?t hs Z ?Gate" and zj: "ri_proc_wf ?PublicLock T Z"
    and zl: "ri_proc_wf ?L T Z" by (elim exE conjE)
  have lw: "ri_proc_wf ?PublicLock T ?O" by (rule ri_proc_wf.WFNOut, fact fj, fact ft, rule fun_upd_same, rule fun_upd_same)
  have lw': "ri_proc_wf ?PublicLock T (RIPNOut (?t h) (?c h))" by (simp only: fun_upd_same lw)
  have fw: "ri_proc_wf ?L T ?F" by (rule ri_pack_outputs_wf, fact fl, fact ft, fact rows0)
  have ffull: "ri_proc_wf ?L T (ri_pack_outputs ?c ?t (h # hs))" by (rule ri_pack_outputs_wf, fact fl, fact ft, fact rows)
  have wq: "ri_proc_wf ?L T (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) Q) Z)"
    by (rule ri_colour_par_wf, rule ri_colour_par_wf, fact ffull, fact ql, fact zl)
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
  have replay: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) (?Pack (RIPPar A P))"
  proof -
    have r: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) (?PackAux (RIPPar A P))"
      by (rule ri_rc_b_locked_source_replay[where L="?L" and h=h and rs=hs and K=RINameKind],
          rule refl, fact fj, fact ft, fact dc, fact ic, fact dis, fact lay(5), fact plan, fact pl, fact rows,
          rule subset_refl, fact gm, fact bf, fact graph, fact pre_p)
    show ?thesis by (fact r[unfolded pack_eq])
  qed
  have ca: "ri_config_rep G H T c A" by (rule ri_causal_rep_from_wf, fact cp, fact aw)
  have cap: "ri_config_rep G H T c (RIPPar A P)" by (rule ri_cpar_rep, fact ca, fact cp)
  have caq: "ri_config_rep G H T c (RIPPar A Q)" by (rule ri_cpar_rep, fact ca, fact cq)
  from ri_sem_tau_rep[OF cap, THEN iffD1, OF attack] obtain P1 where body_attack: "ri_red k ?E T (RIPPar A P) P1"
    and xx: "X = ri_config_class G H T c P1" by (elim exE conjE)
  have cp1: "ri_config_rep G H T c P1" by (rule ri_cpar_red_rep, fact cap, fact body_attack)
  have tok_a: "ri_pack_trigger_ok G H c (RIPPar A P) (RIPPar A Q) t" by (rule ri_pack_trigger_chart[OF cap caq, THEN iffD2], fact tc)
  have body_packed: "ri_red k ?J T (?Pack (RIPPar A P)) (?Pack P1)"
    by (rule ri_pack_tau_forward, fact cap, fact tok_a, fact dc, fact sets, fact body_attack)
  have edge: "ri_red k ?PublicLock T (?Pack (RIPPar A P)) (?Pack P1)"
    by (rule ri_red_weaken, fact body_packed, fact fj, fact ft, rule ri_ctx_fresh_extend, fact lj, fact tex)
  have source: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) (?Pack P1)"
    by (rule rtranclp.rtrancl_into_rtrancl, fact replay, fact edge)
  from ri_weak_equiv_star[OF start source] obtain V where defend: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack Q))) V"
    and end_ew: "ri_ewbc k ?PublicLock T (?Pack P1) V" by (elim exE conjE)
  have tok_p1: "ri_pack_trigger_ok G H c P1 P1 t" by (rule ri_pack_trigger_chart[OF cp1 cp1, THEN iffD2], fact tc)
  have p1w: "ri_proc_wf ?J T (?Pack P1)" by (rule ri_pack_process_wf, fact cp1, fact tok_p1, fact dc, fact sets)
  have uf0: "l \<notin> ri_proc_names (?Pack P1)" using ri_proc_wf_names[OF p1w] lj by blast
  have uf: "?t h \<notin> ri_proc_names (?Pack P1)" unfolding fun_upd_same by (fact uf0)
  have tn: "t ` set hs \<inter> dom ?E = {}" using tc unfolding ri_chart_ok_def sets by blast
  have qnames: "ri_proc_names Q \<subseteq> dom ?E" by (rule ri_proc_wf_names, rule ri_config_rep_proc, fact cq)
  have anames: "ri_proc_names A \<subseteq> dom ?E" by (rule ri_proc_wf_names, fact aw)
  have full_triggers: "?t ` set (h # hs) = insert l (t ` set hs)"
    by (simp only: list.set image_insert fun_upd_same ti)
  have qfresh: "?t ` set (h # hs) \<inter> ri_proc_names Q = {}"
    unfolding full_triggers using tn le qnames by blast
  have af: "?t ` set hs \<inter> ri_proc_names A = {}" unfolding ti using tn anames by blast
  have pre: "ri_sc ?PublicLock T (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) Q) Z))
    (RIPPar Z (RIPPar ?O (?Pack Q)))" by (rule ri_sc.SCSym, fact pre_q)
  have reflected: "\<exists>Q1. ri_red_star k ?L T (RIPPar A Q) Q1 \<and>
    ri_sc ?PublicLock T (?PackAux Q1) V \<and> ri_ewbc k ?PublicLock T (?Pack P1) (?PackAux Q1)"
    by (rule ri_rc_b_locked_outer_repack[where L="?L" and h=h and rs=hs and K=RINameKind],
        rule refl, fact fj, fact ft, fact dc, fact ic, fact dis, fact lay(5), fact pub,
        fact plan, fact ql, fact wq, fact rows, fact qfresh, fact it, fact dt, rule subset_refl,
        fact gm, fact bf, fact graph, fact pre, fact defend, fact end_ew, fact uf, fact af)
  from reflected obtain Q1 where run: "ri_red_star k ?L T (RIPPar A Q) Q1"
    and end1: "ri_ewbc k ?PublicLock T (?Pack P1) (?Pack Q1)" unfolding pack_eq by (elim exE conjE)
  have ns: "ri_proc_names (RIPPar A Q) \<subseteq> dom ?E" unfolding ri_names_par using anames qnames by blast
  have raw: "ri_red_star k ?E T (RIPPar A Q) Q1" by (rule ri_red_star_strengthen_names, fact run, fact ee, fact ns)
  have cq1: "ri_config_rep G H T c Q1" by (rule ri_cpar_star_rep, fact caq, fact raw)
  have tok1: "ri_pack_trigger_ok G H c P1 Q1 t" by (rule ri_pack_trigger_chart[OF cp1 cq1, THEN iffD2], fact tc)
  have tok_q1: "ri_pack_trigger_ok G H c Q1 Q1 t" by (rule ri_pack_trigger_chart[OF cq1 cq1, THEN iffD2], fact tc)
  have q1w: "ri_proc_wf ?J T (?Pack Q1)" by (rule ri_pack_process_wf, fact cq1, fact tok_q1, fact dc, fact sets)
  have final: "ri_ewbc k ?J T (?Pack P1) (?Pack Q1)" by (rule ri_rc_b_ewbc_drop_lock, fact end1, fact p1w, fact q1w, fact lj)
  let ?Z = "ri_config_class G H T c Q1"
  have sem: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar A Q)) ?Z"
    by (rule ri_sem_tau_star_rep[OF caq, THEN iffD2], rule exI[where x=Q1], rule conjI, fact raw, rule refl)
  have pack: "ri_pack_candidate k G H T X ?Z" unfolding ri_pack_candidate_def
    by (rule exI[where x=c], rule exI[where x=P1], rule exI[where x=Q1], rule exI[where x=t], rule exI[where x=hs],
        rule conjI, fact cp1, rule conjI, fact cq1, rule conjI, fact xx, rule conjI, rule refl,
        rule conjI, fact tok1, rule conjI, fact dc, rule conjI, fact sets, fact final)
  show ?thesis by (rule exI[where x="?Z"], rule conjI, fact sem, fact pack)
qed

end
