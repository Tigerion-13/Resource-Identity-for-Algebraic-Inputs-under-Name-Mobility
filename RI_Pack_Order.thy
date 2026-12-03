theory RI_Pack_Order
  imports RI_Pack_World_Action
begin

text \<open>Enumeration independence is a typed structural equivalence,
  not an appeal to commutativity of an untyped multiset of outputs.
  Opening all declarations is order independent; restriction commutation
  uses distinct concrete names and the original SCNewComm generator.\<close>
lemma ri_pack_open_order:
  assumes dx: "distinct xs" and dy: "distinct ys"
    and sets: "set xs = set ys" and inj: "inj_on c (set xs)"
  shows "ri_pack_open_env J H c xs = ri_pack_open_env J H c ys"
proof (rule ext)
  fix a
  have iy: "inj_on c (set ys)" by (fact inj[unfolded sets])
  show "ri_pack_open_env J H c xs a = ri_pack_open_env J H c ys a"
  proof (cases "a \<in> c ` set xs")
    case True
    from True obtain h where hm: "h \<in> set xs" and ae: "a = c h" by (elim imageE)
    have hy: "h \<in> set ys" by (fact hm[unfolded sets])
    have l: "ri_pack_open_env J H c xs (c h) = H h" by (rule ri_pack_open_at, fact dx, fact inj, fact hm)
    have r: "ri_pack_open_env J H c ys (c h) = H h" by (rule ri_pack_open_at, fact dy, fact iy, fact hy)
    show ?thesis unfolding ae l r by (rule refl)
  next
    case False
    have fy: "a \<notin> c ` set ys" by (fact False[unfolded sets])
    have l: "ri_pack_open_env J H c xs a = J a" by (rule ri_pack_open_outside, fact False)
    have r: "ri_pack_open_env J H c ys a = J a" by (rule ri_pack_open_outside, fact fy)
    show ?thesis unfolding l r by (rule refl)
  qed
qed

lemma ri_pack_outputs_head_wf:
  fixes J :: "'d::fs ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and chan: "J (t h) = Some RINameKind" and pay: "J (c h) \<noteq> None"
  shows "ri_proc_wf J T (RIPNOut (t h) (c h))"
proof -
  obtain K where hk: "J (c h) = Some K" using pay by (cases "J (c h)") auto
  show ?thesis by (rule ri_proc_wf.WFNOut, fact fj, fact ft, fact chan, fact hk)
qed

lemma ri_pack_outputs_pull:
  fixes J :: "'d::fs ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and rows: "\<forall>h\<in>set (xs @ r # ys). J (t h) = Some RINameKind \<and> J (c h) \<noteq> None"
  shows "ri_sc J T (ri_pack_outputs c t (xs @ r # ys))
    (RIPPar (RIPNOut (t r) (c r)) (ri_pack_outputs c t (xs @ ys)))"
  using rows
proof (induction xs)
  case Nil
  have rows0: "\<forall>h\<in>set (r # ys). J (t h) = Some RINameKind \<and> J (c h) \<noteq> None"
    using Nil.prems by simp
  have w: "ri_proc_wf J T (ri_pack_outputs c t (r # ys))" by (rule ri_pack_outputs_wf, fact fj, fact ft, fact rows0)
  have sc: "ri_sc J T (ri_pack_outputs c t (r # ys)) (ri_pack_outputs c t (r # ys))" by (rule ri_sc.SCRef, fact w)
  show ?case using sc by (simp only: append_Nil ri_pack_outputs.simps)
next
  case (Cons h xs)
  let ?A = "RIPNOut (t h) (c h) :: 'd ri_proc"
  let ?B = "RIPNOut (t r) (c r) :: 'd ri_proc"
  let ?S = "ri_pack_outputs c t (xs @ ys) :: 'd ri_proc"
  have h1: "J (t h) = Some RINameKind" and h2: "J (c h) \<noteq> None" using Cons.prems by simp_all
  have r1: "J (t r) = Some RINameKind" and r2: "J (c r) \<noteq> None" using Cons.prems by simp_all
  have a: "ri_proc_wf J T ?A" by (rule ri_pack_outputs_head_wf, fact fj, fact ft, fact h1, fact h2)
  have b: "ri_proc_wf J T ?B" by (rule ri_pack_outputs_head_wf, fact fj, fact ft, fact r1, fact r2)
  have rt: "\<forall>j\<in>set (xs @ r # ys). J (t j) = Some RINameKind \<and> J (c j) \<noteq> None" using Cons.prems by simp
  have rs: "\<forall>j\<in>set (xs @ ys). J (t j) = Some RINameKind \<and> J (c j) \<noteq> None" using Cons.prems by auto
  have w: "ri_proc_wf J T ?S" by (rule ri_pack_outputs_wf, fact fj, fact ft, fact rs)
  have inner: "ri_sc J T (ri_pack_outputs c t (xs @ r # ys)) (RIPPar ?B ?S)" by (rule Cons.IH, fact rt)
  have l: "ri_sc J T (RIPPar ?A (ri_pack_outputs c t (xs @ r # ys))) (RIPPar ?A (RIPPar ?B ?S))"
    by (rule ri_sc_par_right, fact a, fact inner)
  have m: "ri_sc J T (RIPPar ?A (RIPPar ?B ?S)) (RIPPar ?B (RIPPar ?A ?S))" by (rule ri_sc_par_swap_heads, fact a, fact b, fact w)
  have sc: "ri_sc J T (RIPPar ?A (ri_pack_outputs c t (xs @ r # ys))) (RIPPar ?B (RIPPar ?A ?S))"
    by (rule ri_sc.SCTrans, fact l, fact m)
  show ?case using sc by (simp only: append_Cons ri_pack_outputs.simps)
qed

lemma ri_pack_outputs_order:
  fixes J :: "'d::fs ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dx: "distinct xs" and dy: "distinct ys" and sets: "set xs = set ys"
    and rows: "\<forall>h\<in>set xs. J (t h) = Some RINameKind \<and> J (c h) \<noteq> None"
  shows "ri_sc J T (ri_pack_outputs c t xs) (ri_pack_outputs c t ys)"
  using dx dy sets rows
proof (induction xs arbitrary: ys)
  case Nil
  have ey: "ys = []" using Nil.prems(3) by simp
  have w: "ri_proc_wf J T RIPZero" by (rule ri_proc_wf.WFZero, fact fj, fact ft)
  show ?case unfolding ey ri_pack_outputs.simps by (rule ri_sc.SCRef, fact w)
next
  case (Cons h xs)
  have head_mem: "h \<in> set (h # xs)" by simp
  have mem: "h \<in> set ys" by (fact head_mem[unfolded Cons.prems(3)])
  obtain ls rs where shape: "ys = ls @ h # rs" using split_list[OF mem] by (elim exE)
  have hx: "h \<notin> set xs" and dx: "distinct xs" using Cons.prems(1) by simp_all
  have dy: "distinct (ls @ rs)" and hy: "h \<notin> set (ls @ rs)" using Cons.prems(2) unfolding shape by (auto simp: distinct_append)
  have sets: "set xs = set (ls @ rs)" using Cons.prems(3) hx hy unfolding shape by auto
  have rows: "\<forall>j\<in>set xs. J (t j) = Some RINameKind \<and> J (c j) \<noteq> None" using Cons.prems(4) by simp
  have rys: "\<forall>j\<in>set (ls @ h # rs). J (t j) = Some RINameKind \<and> J (c j) \<noteq> None"
    using Cons.prems(4) unfolding Cons.prems(3) shape by assumption
  have h1: "J (t h) = Some RINameKind" and h2: "J (c h) \<noteq> None" using Cons.prems(4) by simp_all
  have w: "ri_proc_wf J T (RIPNOut (t h) (c h))" by (rule ri_pack_outputs_head_wf, fact fj, fact ft, fact h1, fact h2)
  have rec: "ri_sc J T (ri_pack_outputs c t xs) (ri_pack_outputs c t (ls @ rs))" by (rule Cons.IH, fact dx, fact dy, fact sets, fact rows)
  have l: "ri_sc J T (ri_pack_outputs c t (h # xs)) (RIPPar (RIPNOut (t h) (c h)) (ri_pack_outputs c t (ls @ rs)))"
    unfolding ri_pack_outputs.simps by (rule ri_sc_par_right, fact w, fact rec)
  have r: "ri_sc J T (ri_pack_outputs c t (ls @ h # rs)) (RIPPar (RIPNOut (t h) (c h)) (ri_pack_outputs c t (ls @ rs)))"
    by (rule ri_pack_outputs_pull, fact fj, fact ft, fact rys)
  show ?case unfolding shape by (rule ri_sc.SCTrans, fact l, rule ri_sc.SCSym, fact r)
qed

text \<open>Adjacent restriction exchange needs a typed body at the
  common double-update environment. This is a direct SC generator.\<close>
lemma ri_pack_new_exchange:
  fixes J :: "'d::fs ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and af: "a \<notin> dom J" and bf: "b \<notin> dom J" and neq: "a \<noteq> b"
    and w: "ri_proc_wf ((J(a := Some K))(b := Some L)) T P"
  shows "ri_sc J T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))"
  by (rule ri_owner_new_comm_wf, fact af, fact bf, fact neq, fact fj, fact ft, fact w)

lemma ri_pack_restrict_pull:
  fixes J :: "'d::fs ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct (xs @ r # ys)" and inj: "inj_on c (set (xs @ r # ys))"
    and dis: "c ` set (xs @ r # ys) \<inter> dom J = {}"
    and decl: "\<forall>h\<in>set (xs @ r # ys). H h \<noteq> None"
    and w: "ri_proc_wf (ri_pack_open_env J H c (xs @ r # ys)) T P"
  shows "ri_sc J T (ri_pack_restrict H c (xs @ r # ys) P)
    (ri_pack_restrict H c (r # xs @ ys) P)"
  using fj dist inj dis decl w
proof (induction xs arbitrary: J)
  case Nil
  have d: "distinct (r # ys)" and i: "inj_on c (set (r # ys))" and dj: "c ` set (r # ys) \<inter> dom J = {}"
    and de: "\<forall>h\<in>set (r # ys). H h \<noteq> None" using Nil.prems(2,3,4,5) by simp_all
  have wb: "ri_proc_wf (ri_pack_open_env J H c (r # ys)) T P" using Nil.prems(6) by simp
  have wf: "ri_proc_wf J T (ri_pack_restrict H c (r # ys) P)" by (rule ri_pack_restrict_wf, fact Nil.prems(1), fact ft, fact d, fact i, fact dj, fact de, fact wb)
  have sc: "ri_sc J T (ri_pack_restrict H c (r # ys) P) (ri_pack_restrict H c (r # ys) P)" by (rule ri_sc.SCRef, fact wf)
  show ?case using sc by simp
next
  case (Cons h xs)
  let ?ss = "xs @ r # ys"
  let ?tt = "r # xs @ ys"
  let ?tail = "xs @ ys"
  obtain K L where hk: "H h = Some K" and rk: "H r = Some L" using Cons.prems(5) by (cases "H h"; cases "H r") auto
  have neq_hr: "h \<noteq> r" using Cons.prems(2) by simp
  have neq: "c h \<noteq> c r" using Cons.prems(3) neq_hr unfolding inj_on_def by auto
  have hf: "c h \<notin> dom J" and rf: "c r \<notin> dom J" using Cons.prems(4) by auto+
  have ht: "h \<notin> set ?ss" and dt: "distinct ?ss" using Cons.prems(2) by simp_all
  have it: "inj_on c (set ?ss)" using Cons.prems(3) unfolding inj_on_def by auto
  have nh: "c h \<notin> c ` set ?ss" using Cons.prems(3) ht unfolding inj_on_def by auto
  let ?Jh = "J(c h := Some K)"
  have fjh: "finite (dom ?Jh)" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have dis: "c ` set ?ss \<inter> dom ?Jh = {}" using Cons.prems(4) nh by auto
  have decl: "\<forall>j\<in>set ?ss. H j \<noteq> None" using Cons.prems(5) by simp
  have body: "ri_proc_wf (ri_pack_open_env ?Jh H c ?ss) T P" by (fact Cons.prems(6)[unfolded append_Cons ri_pack_open_env.simps hk])
  have inner: "ri_sc ?Jh T (ri_pack_restrict H c ?ss P) (ri_pack_restrict H c ?tt P)"
    by (rule Cons.IH, fact fjh, fact dt, fact it, fact dis, fact decl, fact body)
  have l0: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c ?ss P)) (RIPNew (c h) K (ri_pack_restrict H c ?tt P))"
    by (rule ri_sc.SCNew, fact Cons.prems(1), fact ft, fact hf, fact inner)
  have l: "ri_sc J T (ri_pack_restrict H c (h # ?ss) P) (RIPNew (c h) K (ri_pack_restrict H c ?tt P))"
    using l0 by (simp only: ri_pack_restrict.simps hk option.sel)
  have se: "set ?ss = set ?tt" by auto
  have it': "inj_on c (set ?tt)" by (fact it[unfolded se])
  have dt': "distinct ?tt" using dt by (auto simp: distinct_append)
  have eq: "ri_pack_open_env ?Jh H c ?ss = ri_pack_open_env ?Jh H c ?tt" by (rule ri_pack_open_order, fact dt, fact dt', fact se, fact it)
  let ?Jhr = "?Jh(c r := Some L)"
  have w_open: "ri_proc_wf (ri_pack_open_env ?Jhr H c ?tail) T P" by (fact body[unfolded eq ri_pack_open_env.simps rk])
  have fjhr: "finite (dom ?Jhr)" by (rule ri_ctx_update_finite, fact fjh)
  have drest: "distinct ?tail" using dt' by simp
  have irest: "inj_on c (set ?tail)" using it' unfolding inj_on_def by auto
  have rnot: "r \<notin> set ?tail" using dt' by simp
  have nr: "c r \<notin> c ` set ?tail" using it' rnot unfolding inj_on_def by auto
  have drest_j: "c ` set ?tail \<inter> dom ?Jhr = {}" using dis se nr by auto
  have derest: "\<forall>j\<in>set ?tail. H j \<noteq> None" using decl by auto
  have w_tail: "ri_proc_wf ?Jhr T (ri_pack_restrict H c ?tail P)"
    by (rule ri_pack_restrict_wf, fact fjhr, fact ft, fact drest, fact irest, fact drest_j, fact derest, fact w_open)
  have swap: "ri_sc J T (RIPNew (c h) K (RIPNew (c r) L (ri_pack_restrict H c ?tail P)))
      (RIPNew (c r) L (RIPNew (c h) K (ri_pack_restrict H c ?tail P)))"
    by (rule ri_pack_new_exchange, fact Cons.prems(1), fact ft, fact hf, fact rf, fact neq, fact w_tail)
  have m: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c ?tt P))
      (ri_pack_restrict H c (r # h # ?tail) P)"
    using swap by (simp only: ri_pack_restrict.simps hk rk option.sel)
  have out: "ri_sc J T (ri_pack_restrict H c (h # ?ss) P) (ri_pack_restrict H c (r # h # ?tail) P)"
    by (rule ri_sc.SCTrans, fact l, fact m)
  show ?case using out by (simp only: append_Cons)
qed

lemma ri_pack_restrict_order:
  fixes J :: "'d::fs ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dx: "distinct xs" and dy: "distinct ys" and sets: "set xs = set ys"
    and inj: "inj_on c (set xs)" and dis: "c ` set xs \<inter> dom J = {}"
    and decl: "\<forall>h\<in>set xs. H h \<noteq> None"
    and w: "ri_proc_wf (ri_pack_open_env J H c xs) T P"
  shows "ri_sc J T (ri_pack_restrict H c xs P) (ri_pack_restrict H c ys P)"
  using fj dx dy sets inj dis decl w
proof (induction xs arbitrary: J ys)
  case Nil
  have ey: "ys = []" using Nil.prems(4) by simp
  have w: "ri_proc_wf J T P" by (fact Nil.prems(8)[unfolded ri_pack_open_env.simps])
  show ?case unfolding ey ri_pack_restrict.simps by (rule ri_sc.SCRef, fact w)
next
  case (Cons h xs)
  have head_mem: "h \<in> set (h # xs)" by simp
  have mem: "h \<in> set ys" by (fact head_mem[unfolded Cons.prems(4)])
  obtain ls rs where shape: "ys = ls @ h # rs" using split_list[OF mem] by (elim exE)
  have hx: "h \<notin> set xs" and dx: "distinct xs" using Cons.prems(2) by simp_all
  have dy: "distinct (ls @ rs)" and hy: "h \<notin> set (ls @ rs)" using Cons.prems(3) unfolding shape by (auto simp: distinct_append)
  have sets: "set xs = set (ls @ rs)" using Cons.prems(4) hx hy unfolding shape by auto
  obtain K where hk: "H h = Some K" using Cons.prems(7) by (cases "H h") auto
  let ?J = "J(c h := Some K)"
  have nf: "c h \<notin> dom J" using Cons.prems(6) by auto
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have inj: "inj_on c (set xs)" using Cons.prems(5) unfolding inj_on_def by auto
  have abs: "c h \<notin> c ` set xs" using Cons.prems(5) hx unfolding inj_on_def by auto
  have dis: "c ` set xs \<inter> dom ?J = {}" using Cons.prems(6) abs by auto
  have decl: "\<forall>j\<in>set xs. H j \<noteq> None" using Cons.prems(7) by simp
  have wb: "ri_proc_wf (ri_pack_open_env ?J H c xs) T P" by (fact Cons.prems(8)[unfolded ri_pack_open_env.simps hk])
  have inner: "ri_sc ?J T (ri_pack_restrict H c xs P) (ri_pack_restrict H c (ls @ rs) P)"
    by (rule Cons.IH, fact fj, fact dx, fact dy, fact sets, fact inj, fact dis, fact decl, fact wb)
  have l0: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c xs P)) (RIPNew (c h) K (ri_pack_restrict H c (ls @ rs) P))"
    by (rule ri_sc.SCNew, fact Cons.prems(1), fact ft, fact nf, fact inner)
  have l: "ri_sc J T (ri_pack_restrict H c (h # xs) P) (ri_pack_restrict H c (h # ls @ rs) P)"
    using l0 by (simp only: ri_pack_restrict.simps hk option.sel)
  have dy': "distinct (ls @ h # rs)" by (fact Cons.prems(3)[unfolded shape])
  have sy: "set (h # xs) = set (ls @ h # rs)" by (fact Cons.prems(4)[unfolded shape])
  have iy: "inj_on c (set (ls @ h # rs))" by (fact Cons.prems(5)[unfolded sy])
  have dj: "c ` set (ls @ h # rs) \<inter> dom J = {}" by (fact Cons.prems(6)[unfolded sy])
  have de: "\<forall>j\<in>set (ls @ h # rs). H j \<noteq> None" by (fact Cons.prems(7)[unfolded sy])
  have env: "ri_pack_open_env J H c (h # xs) = ri_pack_open_env J H c (ls @ h # rs)"
    by (rule ri_pack_open_order, fact Cons.prems(2), fact dy', fact sy, fact Cons.prems(5))
  have wy: "ri_proc_wf (ri_pack_open_env J H c (ls @ h # rs)) T P" by (fact Cons.prems(8)[unfolded env])
  have r: "ri_sc J T (ri_pack_restrict H c (ls @ h # rs) P) (ri_pack_restrict H c (h # ls @ rs) P)"
    by (rule ri_pack_restrict_pull, fact Cons.prems(1), fact ft, fact dy', fact iy, fact dj, fact de, fact wy)
  show ?case unfolding shape by (rule ri_sc.SCTrans, fact l, rule ri_sc.SCSym, fact r)
qed

text \<open>Common open layout used by both order independence and the
  operational Pack lemmas. The trigger packet is typed in precisely the
  same environment as the weakened original body.\<close>
lemma ri_pack_open_layout:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
  shows "finite (dom (ri_pack_env G H t))"
    and "finite (dom T)"
    and "inj_on c (set hs)"
    and "c ` set hs \<inter> dom (ri_pack_env G H t) = {}"
    and "\<forall>h\<in>set hs. H h \<noteq> None"
    and "finite (dom (ri_pack_open_env (ri_pack_env G H t) H c hs))"
    and "ri_ctx_extends (ri_chart_env G H c) (ri_pack_open_env (ri_pack_env G H t) H c hs)"
    and "\<forall>h\<in>set hs. ri_pack_open_env (ri_pack_env G H t) H c hs (t h) = Some RINameKind \<and>
      ri_pack_open_env (ri_pack_env G H t) H c hs (c h) \<noteq> None"
    and "ri_proc_wf (ri_pack_open_env (ri_pack_env G H t) H c hs) T P"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have tc: "ri_chart_ok (ri_chart_env G H c) H t"
  proof -
    have cq_names: "ri_proc_names P \<subseteq> dom (ri_chart_env G H c)" by (rule ri_proc_wf_names, rule ri_config_rep_proc, fact cp)
    show ?thesis using tok cq_names unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def ri_chart_ok_def ri_chart_env_dom by blast
  qed
  note fin = ri_world_finite_parts[OF ri_config_rep_world[OF cp]]
  show fj: "finite (dom ?J)" by (rule ri_pack_env_finite, fact fin(1), fact fin(2))
  show ft: "finite (dom T)" by (fact fin(3))
  show decl: "\<forall>h\<in>set hs. H h \<noteq> None" unfolding sets dom_def by simp
  show fl: "finite (dom ?L)" by (rule ri_pack_open_finite, fact fj, fact decl)
  show inj: "inj_on c (set hs)" using chart_at unfolding sets ri_chart_ok_def by blast
  have cdis: "c ` dom H \<inter> dom G = {}" using chart_at unfolding ri_chart_ok_def by blast
  have tdis: "t ` dom H \<inter> (dom G \<union> c ` dom H) = {}" using tc unfolding ri_chart_ok_def ri_chart_env_dom by blast
  show "c ` set hs \<inter> dom ?J = {}" unfolding sets ri_pack_env_dom using cdis tdis by blast
  show ext: "ri_ctx_extends (ri_chart_env G H c) ?L" by (rule ri_pack_open_extends_chart, fact chart_at, fact tc, fact dist, fact sets)
  show "\<forall>h\<in>set hs. ?L (t h) = Some RINameKind \<and> ?L (c h) \<noteq> None"
  proof (rule ballI)
    fix h assume hm: "h \<in> set hs"
    have ht: "h \<in> dom H" by (fact hm[unfolded sets])
    have im: "t h \<in> t ` dom H" by (rule imageI, fact ht)
    have out: "t h \<notin> c ` set hs" using im tdis unfolding sets by blast
    have te: "?L (t h) = ?J (t h)" by (rule ri_pack_open_outside, fact out)
    have chan: "?L (t h) = Some RINameKind" unfolding te ri_pack_env_def using im by simp
    have he: "?L (c h) = H h" by (rule ri_pack_open_at, fact dist, fact inj, fact hm)
    have non: "?L (c h) \<noteq> None" unfolding he using ht unfolding dom_def by simp
    show "?L (t h) = Some RINameKind \<and> ?L (c h) \<noteq> None" by (rule conjI, fact chan, fact non)
  qed
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show "ri_proc_wf ?L T P" by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cp, fact fl, fact ft, fact ext, fact tex)
qed

theorem ri_pack_process_order:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dx: "distinct xs" and sx: "set xs = dom H" and dy: "distinct ys" and sy: "set ys = dom H"
  shows "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t xs P) (ri_pack_process H c t ys P)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c xs"
  note lay = ri_pack_open_layout[OF cp tok dx sx]
  have sets: "set xs = set ys" by (rule trans, fact sx, fact sy[symmetric])
  have env: "?L = ri_pack_open_env ?J H c ys" by (rule ri_pack_open_order, fact dx, fact dy, fact sets, fact lay(3))
  have out: "ri_sc ?L T (ri_pack_outputs c t xs) (ri_pack_outputs c t ys)"
    by (rule ri_pack_outputs_order, fact lay(6), fact lay(2), fact dx, fact dy, fact sets, fact lay(8))
  let ?A = "RIPPar (ri_pack_outputs c t xs) P"
  let ?B = "RIPPar (ri_pack_outputs c t ys) P"
  have body: "ri_sc ?L T ?A ?B" by (rule ri_sc_par_left, fact out, fact lay(9))
  have sc1: "ri_sc ?J T (ri_pack_restrict H c xs ?A) (ri_pack_restrict H c xs ?B)"
    by (rule ri_pack_restrict_sc, fact lay(1), fact lay(2), fact dx, fact lay(3), fact lay(4), fact lay(5), fact body)
  have w: "ri_proc_wf ?L T ?B" by (rule ri_sc_target, fact body)
  have sc2: "ri_sc ?J T (ri_pack_restrict H c xs ?B) (ri_pack_restrict H c ys ?B)"
    by (rule ri_pack_restrict_order, fact lay(1), fact lay(2), fact dx, fact dy, fact sets, fact lay(3), fact lay(4), fact lay(5), fact w)
  show ?thesis unfolding ri_pack_process_def by (rule ri_sc.SCTrans, fact sc1, fact sc2)
qed

lemma ri_pack_ewbc_order:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and tok: "ri_pack_trigger_ok G H c P Q t"
    and dx: "distinct xs" and sx: "set xs = dom H" and dy: "distinct ys" and sy: "set ys = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t xs P) (ri_pack_process H c t xs Q)"
  shows "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t ys P) (ri_pack_process H c t ys Q)"
proof -
  have tok': "ri_pack_trigger_ok G H c Q P t" using tok unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def by (simp add: Un_commute Un_left_commute Un_assoc)
  have sp: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t xs P) (ri_pack_process H c t ys P)"
    by (rule ri_pack_process_order, fact cp, fact tok, fact dx, fact sx, fact dy, fact sy)
  have sq: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t xs Q) (ri_pack_process H c t ys Q)"
    by (rule ri_pack_process_order, fact cq, fact tok', fact dx, fact sx, fact dy, fact sy)
  have mid: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t ys P) (ri_pack_process H c t xs Q)"
    by (rule ri_weak_equiv_trans, rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact sp, fact ew)
  show ?thesis by (rule ri_weak_equiv_trans, fact mid, rule ri_sc_weak_equiv, fact sq)
qed

text \<open>Universal representative form of the original existential
  candidate: any prescribed common chart, representatives, triggers and
  complete enumeration are admissible witnesses.\<close>
theorem ri_pack_candidate_at:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
    and ca: "ri_config_rep G H T d A" and cb: "ri_config_rep G H T d B"
    and xa: "X = ri_config_class G H T d A" and yb: "Y = ri_config_class G H T d B"
    and vok: "ri_pack_trigger_ok G H d A B v" and dy: "distinct ys" and sy: "set ys = dom H"
  shows "ri_ewbc k (ri_pack_env G H v) T (ri_pack_process H d v ys A) (ri_pack_process H d v ys B)"
proof -
  from rel obtain c P Q t hs where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    and tok: "ri_pack_trigger_ok G H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  have pe: "ri_config_class G H T c P = ri_config_class G H T d A" by (rule trans, fact xx[symmetric], fact xa)
  have qe: "ri_config_class G H T c Q = ri_config_class G H T d B" by (rule trans, fact yy[symmetric], fact yb)
  have moved: "ri_ewbc k (ri_pack_env G H v) T (ri_pack_process H d v hs A) (ri_pack_process H d v hs B)"
    by (rule ri_pack_change_representation[where c=c and P=P and Q=Q and t=t], fact cp, fact cq, fact ca, fact cb, fact pe, fact qe, fact tok, fact vok, fact dist, fact sets, fact ew)
  show ?thesis by (rule ri_pack_ewbc_order, fact ca, fact cb, fact vok, fact dist, fact sets, fact dy, fact sy, fact moved)
qed

end
