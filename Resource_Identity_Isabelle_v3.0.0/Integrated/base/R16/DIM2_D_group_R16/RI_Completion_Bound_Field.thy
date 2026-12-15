theory RI_Completion_Bound_Field
  imports RI_Completion_Name_Field
    RI_Completion_Output_Terminal_Assembly
    RI_NWSS_Seal_BOut_Field
begin

section \<open>Bound Name\<close>

(* Source theory: RI_RC_B_Bound_Name (v1.1.0). Original body follows. *)

lemma ri_rc_b_bound_name_success:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes initial: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s))) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and rows: "\<forall>i\<in>set (h # hs). G (t i) = Some RINameKind \<and> G (c i) \<noteq> None"
    and af: "a \<notin> t ` set (h # hs)" and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and enum: "set names = {m. G m = Some K}"
    and trig: "G s = Some RINameKind" and sf: "s \<notin> ri_proc_names P" and jf: "j \<notin> set hs" and gm: "G (c h) = Some RINameKind"
    and run: "ri_rc_b_record_path k G T Start rs V" and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>Q R m Y. m \<notin> dom G \<and> ri_red_star k G T P Q \<and> ri_lts k G T Q (RIABOut a m K) R \<and>
    ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y)) V"
proof -
  have xnot: "x \<notin> set names" using xf enum by auto
  have rows_guard: "\<forall>m\<in>set names. (G(x := Some K)) m = Some K" using enum xnot by auto
  have guard: "ri_ncond_wf (G(x := Some K)) (ri_rc_b_fresh_test x names)" by (rule ri_rc_b_fresh_test_wf, rule fun_upd_same, fact rows_guard)
  have lock: "G (t h) = Some RINameKind" using rows by simp
  have trigger: "\<forall>n. Some s = Some n \<longrightarrow> G n = Some RINameKind \<and> n \<notin> ri_proc_names P" using trig sf by simp
  from ri_rc_b_name_reflect[where j=j, OF initial fresh rows af inj dist xf bf bx lock gm guard trigger jf run absent]
  have raw: "\<exists>Q R m Y. ri_red_star k G T P Q \<and>
    ((G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_rc_b_fresh_test m names) = RITrue \<and>
      ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V) \<or>
     (m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and>
      ri_nverdict (G(m := Some K)) (ri_rc_b_fresh_test m names) = RITrue \<and>
      ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y)) V))"
    unfolding option.case ri_rc_b_fresh_test_receive[OF xnot] by blast
  from raw obtain Q R m Y where pre: "ri_red_star k G T P Q" and cases_at: "(G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_rc_b_fresh_test m names) = RITrue \<and>
      ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V) \<or>
     (m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and>
      ri_nverdict (G(m := Some K)) (ri_rc_b_fresh_test m names) = RITrue \<and>
      ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y)) V)" by (elim exE conjE)
  from cases_at show ?thesis
  proof (elim disjE)
    assume public_branch: "G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_rc_b_fresh_test m names) = RITrue \<and>
      ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V"
    from public_branch have dm: "G m = Some K" and truth: "ri_nverdict G (ri_rc_b_fresh_test m names) = RITrue" by blast+
    have mem: "m \<in> set names" using enum dm by simp
    have nm: "m \<notin> set names" by (rule ri_rc_b_fresh_test_verdict[THEN iffD1], fact truth)
    show ?thesis by (rule FalseE, rule notE[OF nm mem])
  next
    assume private_branch: "m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and>
      ri_nverdict (G(m := Some K)) (ri_rc_b_fresh_test m names) = RITrue \<and>
      ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y)) V"
    show ?thesis using private_branch pre by blast
  qed
qed


section \<open>Bound Replay\<close>

(* Source theory: RI_RC_B_Bound_Replay (v1.1.0). Original body follows. *)

lemma ri_rc_b_name_trigger_replay:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes out: "ri_lts k G T P (RIANOut a v) R"
    and decl: "G a = Some RINameKind" and adm: "G v = Some K"
    and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and rows: "\<forall>j\<in>set (h # hs). G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and gm: "G (c h) = Some RINameKind"
    and guard: "ri_ncond_wf (G(x := Some K)) g" and trig: "G s = Some RINameKind"
    and truth: "ri_nverdict G (ri_ncond_rename (id(x := v)) g) = RITrue" and jf: "j \<notin> set hs"
  shows "ri_red_star k G T
    (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_rc_b_name_observer a x K g (t h) b (Some s)))
    (RIPPar (ri_pack_outputs (c(j := v)) (t(j := s)) (j # hs)) R)"
proof -
  let ?Packet = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?OldPacket = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b RINameKind (RIPNOut s v :: 'd ri_proc)"
  let ?Body = "RIPNGuard g (RIPNIn (t h) b RINameKind (RIPNOut s x))"
  let ?Received = "RIPNGuard (ri_ncond_rename (id(x := v)) g) ?Gate"
  let ?Input = "RIPNIn a x K ?Body"
  let ?Provider = "RIPNOut a v :: 'd ri_proc"
  have expose: "ri_sc G T P (RIPPar ?Provider R)" by (rule ri_lts_nout_exposure, fact out)
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF expose]]
  have ow: "ri_proc_wf G T ?Provider" by (fact parts[THEN conjunct1])
  have rw: "ri_proc_wf G T R" by (fact parts[THEN conjunct2])
  note fin = ri_proc_wf_finite[OF rw]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have lock: "G (t h) = Some RINameKind" using rows by simp
  have fw: "ri_proc_wf G T ?Packet" by (rule ri_pack_outputs_wf[OF fg ft rows])
  have ext: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have trigger: "\<forall>n. Some s = Some n \<longrightarrow> G n = Some RINameKind" using trig by simp
  note graph0 = ri_rc_b_name_guard_graph[OF fg fg ft ext xf bf bx adm lock bf guard trigger]
  have graph: "ri_proc_subst (G(x := Some K)) T G T (id(x := v)) RI_X ?Body ?Received"
    by (fact graph0[unfolded ri_rc_b_name_tail.simps])
  have recv: "ri_red k G T (RIPPar ?Provider ?Input) ?Received"
    by (rule ri_red.Prim, rule ri_prim.NCom[OF decl adm xf graph])
  have iw: "ri_proc_wf G T ?Input" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_red_source, fact recv)
  have pw: "ri_proc_wf G T P" by (rule ri_sc_source, fact expose)
  have fpw: "ri_proc_wf G T (RIPPar ?Packet P)" by (rule ri_colour_par_wf[OF fw pw])
  have frw: "ri_proc_wf G T (RIPPar ?Packet R)" by (rule ri_colour_par_wf[OF fw rw])
  have pre0: "ri_sc G T (RIPPar (RIPPar ?Packet P) ?Input) (RIPPar (RIPPar ?Packet (RIPPar ?Provider R)) ?Input)"
    by (rule ri_sc_par_left, rule ri_sc_par_right, fact fw, fact expose, fact iw)
  have pre1: "ri_sc G T (RIPPar (RIPPar ?Packet (RIPPar ?Provider R)) ?Input) (RIPPar (RIPPar (RIPPar ?Provider ?Packet) R) ?Input)"
    by (rule ri_sc_par_left, rule ri_sc.SCTrans, rule ri_sc.SCSym, rule ri_sc_par_assoc_wf[OF fw ow rw],
        rule ri_sc_par_left, rule ri_sc_par_comm_wf[OF fw ow], fact rw, fact iw)
  have pre2: "ri_sc G T (RIPPar (RIPPar (RIPPar ?Provider ?Packet) R) ?Input) (RIPPar (RIPPar ?Provider ?Input) (RIPPar ?Packet R))"
    by (rule ri_pack_acquire_shuffle[OF ow fw rw iw])
  have mix: "ri_red k G T (RIPPar (RIPPar ?Provider ?Input) (RIPPar ?Packet R)) (RIPPar ?Received (RIPPar ?Packet R))"
    by (rule ri_red.ActLeft[OF recv frw])
  have rev: "ri_sc G T (RIPPar ?Received (RIPPar ?Packet R)) (RIPPar (RIPPar ?Packet R) ?Received)"
    by (rule ri_sc_par_comm_wf, rule ri_red_subject, fact recv, fact frw)
  have first_step: "ri_red k G T (RIPPar (RIPPar ?Packet P) (ri_rc_b_name_observer a x K g (t h) b (Some s))) (RIPPar (RIPPar ?Packet R) ?Received)"
    unfolding ri_rc_b_name_observer_def ri_rc_b_name_tail.simps by (rule ri_red.RedCong, rule ri_sc.SCTrans, fact pre0, rule ri_sc.SCTrans, fact pre1, fact pre2, fact mix, fact rev)
  have cond: "ri_ncond_wf G (ri_ncond_rename (id(x := v)) g)"
  proof -
    note pair = ri_rc_b_name_receive_pair[OF fg fg ft ext xf adm]
    have typed: "ri_typed_map (G(x := Some K)) G (id(x := v))" by (fact pair[unfolded ri_subst_pair_def, THEN conjunct1])
    show ?thesis by (rule ri_ncond_wf_rename[OF guard typed])
  qed
  have gate_wf: "ri_proc_wf G T ?Gate"
  proof -
    have sd: "s \<noteq> b" and vd: "v \<noteq> b" using trig adm bf by auto+
    have tw: "ri_proc_wf (G(b := Some RINameKind)) T (RIPNOut s v)" by (rule ri_proc_wf.WFNOut, rule ri_ctx_update_finite, fact fg, fact ft, use sd trig in simp, use vd adm in simp)
    show ?thesis by (rule ri_proc_wf.WFNIn[OF fg ft lock bf tw])
  qed
  have second_step: "ri_red k G T (RIPPar (RIPPar ?Packet R) ?Received) (RIPPar (RIPPar ?Packet R) ?Gate)"
    by (rule ri_red.ActRight, fact frw, rule ri_red.Prim, rule ri_prim.NGTrue[OF cond gate_wf truth])
  have tail_wf: "ri_proc_wf G T (ri_rc_b_name_tail (Some s) v)" by (rule ri_rc_b_name_tail_wf[OF fg ft adm trigger])
  note zg = ri_rc_b_name_tail_gate_graph[OF tail_wf bf gm, unfolded ri_rc_b_name_tail.simps]
  have consume: "ri_red k G T (RIPPar (RIPPar ?Packet R) ?Gate) (RIPPar ?OldPacket (RIPPar (RIPNOut s v) R))"
    by (rule ri_rc_b_gate_forward[where P=R and h=h and hs=hs and c=c and t=t, OF rw rows gm bf zg])
  have old_rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None" using rows by simp
  have old_wf: "ri_proc_wf G T ?OldPacket" by (rule ri_pack_outputs_wf[OF fg ft old_rows])
  have old: "ri_pack_outputs (c(j := v)) (t(j := s)) hs = ?OldPacket" using jf by (induction hs) auto
  have packet: "ri_pack_outputs (c(j := v)) (t(j := s)) (j # hs) = RIPPar (RIPNOut s v) ?OldPacket" by (simp only: ri_pack_outputs.simps fun_upd_same old)
  have tw: "ri_proc_wf G T (RIPNOut s v)" by (fact tail_wf[unfolded ri_rc_b_name_tail.simps])
  have clean: "ri_sc G T (RIPPar ?OldPacket (RIPPar (RIPNOut s v) R)) (RIPPar (ri_pack_outputs (c(j := v)) (t(j := s)) (j # hs)) R)"
    unfolding packet by (rule ri_sc.SCTrans, rule ri_sc_par_swap_heads[OF old_wf tw rw], rule ri_sc.SCSym, rule ri_sc_par_assoc_wf[OF tw old_wf rw])
  have third_step: "ri_red k G T (RIPPar (RIPPar ?Packet R) ?Gate) (RIPPar (ri_pack_outputs (c(j := v)) (t(j := s)) (j # hs)) R)"
    by (rule ri_red.RedCong, rule ri_sc.SCRef, rule ri_red_source, fact consume, fact consume, fact clean)
  show ?thesis by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_into_rtrancl,
      rule r_into_rtranclp, fact first_step, fact second_step, fact third_step)
qed


text \<open>Source-only replay at a refreshed bound payload. First acquire
and restore the old packet in the old environment. Open the restriction
only in the construction of the mixed step, and close the whole success
path again. The source Body residual is exactly the given LTS residual.\<close>
lemma ri_rc_b_bound_replay:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes out: "ri_lts k G T P (RIABOut a m K) R"
    and decl: "G a = Some RINameKind" and trig: "G s = Some RINameKind"
    and xf: "x \<notin> dom (G(m := Some K))" and bf: "b \<notin> dom (G(m := Some K))" and bx: "b \<noteq> x"
    and enum: "set names = {n. G n = Some K}"
    and rows: "\<forall>i\<in>set (h # hs). G (t i) = Some RINameKind \<and> G (c i) \<noteq> None"
    and gm: "G (c h) = Some RINameKind" and jf: "j \<notin> set hs"
  shows "\<exists>W. ri_red_star k G T
    (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s)))
    W \<and> ri_sc G T W (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) R))"
proof -
  let ?Opened = "G(m := Some K)"
  let ?F = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?Obs = "ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s)"
  let ?Prov = "RIPNOut a m :: 'd ri_proc"
  let ?End = "RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) R"
  have mf: "m \<notin> dom G" by (fact ri_lts_label[OF out, unfolded ri_action_wf.simps, THEN conjunct2])
  have expose: "ri_sc G T P (RIPNew m K (RIPPar ?Prov R))" by (rule ri_lts_bout_exposure, fact out)
  have pw: "ri_proc_wf G T P" by (rule ri_lts_source, fact out)
  note fin = ri_proc_wf_finite[OF pw]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have fo: "finite (dom ?Opened)" by (rule ri_ctx_update_finite, fact fg)
  have ext: "ri_ctx_extends G ?Opened" by (rule ri_ctx_fresh_extend, fact mf)
  have lock: "G (t h) = Some RINameKind" using rows by simp
  have xold: "x \<notin> dom G" and bold: "b \<notin> dom G" using xf bf by (auto simp: ri_scope_dom_update)+
  have xnot: "x \<notin> set names" using xold enum by auto
  have guard: "ri_ncond_wf (G(x := Some K)) (ri_rc_b_fresh_test x names)"
    by (rule ri_rc_b_fresh_test_wf, simp, use enum xnot in auto)
  have trig_at: "\<forall>n. Some s = Some n \<longrightarrow> G n = Some RINameKind" using trig by simp
  have obs_w: "ri_proc_wf G T ?Obs" by (rule ri_rc_b_name_observer_wf[OF fg ft xold bold bx decl lock guard trig_at])
  have fw: "ri_proc_wf G T ?F" by (rule ri_pack_outputs_wf[OF fg ft rows])
  have obs_open: "ri_proc_wf ?Opened T ?Obs" by (rule ri_owner_weaken_one[OF obs_w mf])
  have fw_open: "ri_proc_wf ?Opened T ?F" by (rule ri_owner_weaken_one[OF fw mf])
  have whole: "ri_proc_wf ?Opened T (RIPPar ?Prov R)" by (rule ri_bout_exposure_body_wf, fact out)
  have ow: "ri_proc_wf ?Opened T ?Prov" and rw: "ri_proc_wf ?Opened T R" using ri_completion_wf_par_components[OF whole] by blast+
  have qo: "ri_proc_wf G T (RIPPar ?F ?Obs)" by (rule ri_colour_par_wf[OF fw obs_w])
  have pre0: "ri_sc G T (RIPPar (RIPPar ?F P) ?Obs) (RIPPar P (RIPPar ?F ?Obs))"
    by (rule ri_sc.SCTrans, rule ri_sc_par_assoc_wf[OF fw pw obs_w], rule ri_sc_par_swap_heads[OF fw pw obs_w])
  have pre1: "ri_sc G T (RIPPar P (RIPPar ?F ?Obs)) (RIPPar (RIPNew m K (RIPPar ?Prov R)) (RIPPar ?F ?Obs))"
    by (rule ri_sc_par_left, fact expose, fact qo)
  have pre2: "ri_sc G T (RIPPar (RIPNew m K (RIPPar ?Prov R)) (RIPPar ?F ?Obs)) (RIPNew m K (RIPPar (RIPPar ?Prov R) (RIPPar ?F ?Obs)))"
    by (rule ri_owner_hoist_left[OF mf whole qo])
  have arrange: "ri_sc ?Opened T (RIPPar (RIPPar ?Prov R) (RIPPar ?F ?Obs)) (RIPPar (RIPPar ?F (RIPPar ?Prov R)) ?Obs)"
    by (rule ri_sc.SCTrans, rule ri_sc_par_swap_heads, fact whole, fact fw_open, fact obs_open,
        rule ri_sc.SCSym, rule ri_sc_par_assoc_wf[OF fw_open whole obs_open])
  have pre: "ri_sc G T (RIPPar (RIPPar ?F P) ?Obs) (RIPNew m K (RIPPar (RIPPar ?F (RIPPar ?Prov R)) ?Obs))"
    by (rule ri_sc.SCTrans, fact pre0, rule ri_sc.SCTrans, fact pre1, rule ri_sc.SCTrans, fact pre2,
        rule ri_sc.SCNew[OF fg ft mf arrange])
  have aopen: "?Opened a = Some RINameKind" by (rule ri_ctx_extends_at[OF ext decl])
  have sopen: "?Opened s = Some RINameKind" by (rule ri_ctx_extends_at[OF ext trig])
  have gm_open: "?Opened (c h) = Some RINameKind" by (rule ri_ctx_extends_at[OF ext gm])
  have rows_open: "\<forall>i\<in>set (h # hs). ?Opened (t i) = Some RINameKind \<and> ?Opened (c i) \<noteq> None" using rows ri_ctx_extends_at[OF ext] by (auto simp: dom_def)
  have guard_open: "ri_ncond_wf (?Opened(x := Some K)) (ri_rc_b_fresh_test x names)"
    by (rule ri_rc_b_fresh_test_wf, simp, use enum xnot mf in auto)
  have mdecl: "?Opened m = Some K" by simp
  have truth: "ri_nverdict ?Opened (ri_ncond_rename (id(x := m)) (ri_rc_b_fresh_test x names)) = RITrue"
    unfolding ri_rc_b_fresh_test_receive[OF xnot] by (rule ri_rc_b_typed_fresh_test[OF ext mdecl enum, THEN iffD2], fact mf)
  have edge_at: "ri_lts k ?Opened T (RIPPar ?Prov R) (RIANOut a m) R" by (rule ri_nout_exposure_lts, rule ri_sc.SCRef, fact whole)
  have inside: "ri_red_star k ?Opened T (RIPPar (RIPPar ?F (RIPPar ?Prov R)) ?Obs) ?End"
    by (rule ri_rc_b_name_trigger_replay[OF edge_at aopen mdecl xf bf bx rows_open gm_open guard_open sopen truth jf])
  have close_path: "ri_red_star k G T (RIPNew m K (RIPPar (RIPPar ?F (RIPPar ?Prov R)) ?Obs)) (RIPNew m K ?End)"
    by (rule ri_seal_red_star_new[OF fg ft mf inside])
  show ?thesis by (rule ri_rc_b_star_from_sc[OF pre close_path])
qed


section \<open>Outer Bound\<close>

(* Source theory: RI_RC_B_Outer_Bound (v1.1.0). Original body follows. *)

text \<open>One chosen sealed defender path, with the same terminal, is
  transported into the acquired bound-name reflection theorem. The projected
  event sequence is related pointwise by the protected primitive core
  relation. The final comparison uses SC at that very outer terminal.\<close>
theorem ri_rc_b_outer_bound_success:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes le: "L = ri_pack_open_env J H c hs"
    and fj: "finite (dom J)" and ft: "finite (dom T)"
    and dc: "distinct hs" and ic: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>j\<in>set hs. H j \<noteq> None"
    and pub: "t h \<in> dom J"
    and plan: "ri_pack_acquire_plan L T c t readers Z (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s))"
    and pw: "ri_proc_wf L T P" and zw: "ri_proc_wf L T Z"
    and rows: "\<forall>j\<in>set (h # hs). L (t j) = Some RINameKind \<and> L (c j) \<noteq> None"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and sub: "set readers \<subseteq> set (h # hs)"
    and af: "a \<notin> t ` set (h # hs)" and xf: "x \<notin> dom L" and bf: "b \<notin> dom L" and bx: "b \<noteq> x"
    and enum: "set names = {m. L m = Some K}"
    and trig: "L s = Some RINameKind" and sf: "s \<notin> ri_proc_names P" and jf: "j \<notin> set hs" and gm: "L (c h) = Some RINameKind"
    and pre: "ri_sc J T (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)) S"
    and path: "ri_rc_b_record_path k J T S rs V"
    and ew: "ri_ewbc k J T U V" and uf: "t h \<notin> ri_proc_names U"
  shows "\<exists>m Q R Y. m \<notin> dom L \<and> ri_red_star k L T P Q \<and> ri_lts k L T Q (RIABOut a m K) R \<and>
    ri_red_star k (L(m := Some K)) T R Y \<and>
    ri_sc J T (ri_pack_restrict H c hs (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y))) V"
proof -
  let ?Start = "RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z"
  from ri_rc_b_restrict_record_path[OF fj ft dc ic dis decl pre path subset_refl] obtain W ss where
    run0: "ri_rc_b_record_path k (ri_pack_open_env J H c hs) T ?Start ss W"
    and cores: "list_all2 (ri_rc_b_leaf_core (dom J)) (map ri_red_leaf rs) (map ri_red_leaf ss)"
    and post: "ri_sc J T (ri_pack_restrict H c hs W) V" by (elim exE conjE)
  have run: "ri_rc_b_record_path k L T ?Start ss W" unfolding le by (fact run0)
  have absent: "\<not> ri_barb J T V (t h)" by (rule ri_rc_b_ewbc_no_barb[OF ew uf])
  have noW: "\<not> ri_barb L T W (t h)"
  proof
    assume hit: "ri_barb L T W (t h)"
    have closed: "ri_barb J T (ri_pack_restrict H c hs W) (t h)"
      by (rule ri_rc_b_restrict_barb[OF fj ft dc ic dis decl pub], fact hit[unfolded le])
    have bad: "ri_barb J T V (t h)" by (rule ri_barb_sc[OF post closed])
    show False by (rule notE[OF absent bad])
  qed
  have ref: "ri_sc L T ?Start ?Start"
  proof -
    note fin = ri_proc_wf_finite[OF pw]
    have fw: "ri_proc_wf L T (ri_pack_outputs c t (h # hs))" by (rule ri_pack_outputs_wf[OF fin[THEN conjunct1] ft rows])
    show ?thesis by (rule ri_sc.SCRef, rule ri_colour_par_wf, rule ri_colour_par_wf, fact fw, fact pw, fact zw)
  qed
  from ri_rc_b_acquisition_record_release[OF plan pw rows fresh inj dist sub ref run] have released:
    "\<exists>P0 Released rest. ri_red_star k L T P P0 \<and> ri_rc_b_record_path k L T Released rest W \<and>
      ri_sc L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P0) (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s))) Released"
  proof (elim disjE)
    assume pend: "\<exists>Q rem Z'. rem \<noteq> [] \<and> set rem \<subseteq> set (h # hs) \<and> ri_red_star k L T P Q \<and>
      rtranclp (ri_pack_acquire_next L T c t) (readers,Z) (rem,Z') \<and>
      ri_pack_acquire_plan L T c t rem Z' (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s)) \<and>
      ri_sc L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) Z') W"
    from pend obtain Q rem Z' where sc: "ri_sc L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) Z') W" by (elim exE conjE)
    have hit: "ri_barb L T W (t h)" by (rule ri_rc_b_pending_lock_barb[OF sc])
    show ?thesis by (rule FalseE, rule notE[OF noW hit])
  next
    assume finished: "\<exists>Q W0 pre_records post_records. ss = pre_records @ post_records \<and>
      ri_rc_b_record_path k L T ?Start pre_records W0 \<and> ri_rc_b_record_path k L T W0 post_records W \<and>
      ri_red_star k L T P Q \<and> rtranclp (ri_pack_acquire_next L T c t) (readers,Z) ([],ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s)) \<and>
      ri_sc L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s))) W0"
    show ?thesis using finished by blast
  qed
  from released obtain P0 Released rest where body_acq: "ri_red_star k L T P P0" and remaining: "ri_rc_b_record_path k L T Released rest W"
    and sc: "ri_sc L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P0) (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s))) Released" by (elim exE conjE)
  have pf: "t ` set (h # hs) \<inter> ri_proc_names P0 = {}" using fresh ri_red_star_names_subset[OF body_acq] by blast
  have sf0: "s \<notin> ri_proc_names P0" using sf ri_red_star_names_subset[OF body_acq] by blast
  from ri_rc_b_bound_name_success[OF sc pf rows af inj dist xf bf bx enum trig sf0 jf gm remaining noW] obtain Q R m Y where
    mf: "m \<notin> dom L" and body_pre: "ri_red_star k L T P0 Q" and visible: "ri_lts k L T Q (RIABOut a m K) R"
    and body_post: "ri_red_star k (L(m := Some K)) T R Y"
    and terminal: "ri_sc L T (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y)) W" by (elim exE conjE)
  have lift: "ri_sc J T (ri_pack_restrict H c hs (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y))) (ri_pack_restrict H c hs W)"
    by (rule ri_pack_restrict_sc[OF fj ft dc ic dis decl], fact terminal[unfolded le])
  have end_at: "ri_sc J T (ri_pack_restrict H c hs (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y))) V" by (rule ri_sc.SCTrans[OF lift post])
  show ?thesis by (rule exI[where x=m], rule exI[where x=Q], rule exI[where x=R], rule exI[where x=Y], rule conjI, fact mf, rule conjI, rule rtranclp_trans[OF body_acq body_pre], rule conjI, fact visible, rule conjI, fact body_post, fact end_at)
qed


section \<open>Bound Terminal\<close>

(* Source theory: RI_RC_B_Bound_Terminal (v1.1.0). Original body follows. *)

text \<open>The proof-level lock index is never a semantic handle. The
following algebra transports only a genuinely fresh handle j. The old
restriction stack is unchanged; the new restriction can be moved to its
head by the existing typed restriction-order theorem.\<close>
lemma ri_rc_b_extend_packet_old:
  assumes "j \<notin> set hs"
  shows "ri_pack_outputs (c(j := m)) (t(j := s)) hs = (ri_pack_outputs c t hs :: 'd::fs ri_proc)"
  using assms by (induction hs) auto

lemma ri_rc_b_extend_restrict_old:
  assumes "j \<notin> set hs"
  shows "ri_pack_restrict (H(j := Some K)) (c(j := m)) hs P = ri_pack_restrict H c hs P"
  using assms by (induction hs) auto

lemma ri_rc_b_extend_open_old:
  assumes "j \<notin> set hs"
  shows "ri_pack_open_env J (H(j := Some K)) (c(j := m)) hs = ri_pack_open_env J H c hs"
  using assms by (induction hs arbitrary: J) auto

lemma ri_rc_b_restrict_append:
  "ri_pack_restrict H c (xs @ ys) P = ri_pack_restrict H c xs (ri_pack_restrict H c ys P)"
  by (induction xs) simp_all

lemma ri_rc_b_pack_env_new_trigger:
  assumes jf: "j \<notin> dom H"
  shows "ri_pack_env G (H(j := Some K)) (t(j := s)) = (ri_pack_env G H t)(s := Some RINameKind)"
proof -
  have old: "(t(j := s)) ` dom H = t ` dom H"
    by (rule image_cong, rule refl, use jf in auto)
  have all_at: "(t(j := s)) ` dom (H(j := Some K)) = insert s (t ` dom H)"
    by (simp only: ri_scope_dom_update image_insert fun_upd_same old)
  show ?thesis unfolding ri_pack_env_def all_at by (rule ext, simp add: fun_upd_apply)
qed

lemma ri_rc_b_new_trigger_chart:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes old: "ri_chart_ok G H c" and trig: "ri_chart_ok (ri_chart_env G H c) H t"
    and jf: "j \<notin> dom H" and mf: "m \<notin> dom (ri_chart_env G H c)"
    and mt: "m \<notin> t ` dom H" and sf: "s \<notin> dom (ri_chart_env G H c)" and st: "s \<notin> t ` dom H" and sm: "s \<noteq> m"
  shows "ri_chart_ok (ri_chart_env G (H(j := Some K)) (c(j := m))) (H(j := Some K)) (t(j := s))"
proof -
  let ?E = "ri_chart_env G H c"
  have env: "ri_chart_env G (H(j := Some K)) (c(j := m)) = ?E(m := Some K)" by (rule ri_chart_handle_single_env[OF old jf mf])
  have tj: "\<And>i. i \<in> dom H \<Longrightarrow> (t(j := s)) i = t i" using jf by auto
  have ti: "(t(j := s)) ` dom H = t ` dom H" by (rule image_cong, rule refl, rule tj, assumption)
  have inject: "inj_on (t(j := s)) (insert j (dom H))" using trig jf st unfolding ri_chart_ok_def inj_on_def by auto
  have dis: "insert s (t ` dom H) \<inter> insert m (dom ?E) = {}" using trig mt sf sm unfolding ri_chart_ok_def by blast
  show ?thesis unfolding ri_chart_ok_def env ri_scope_dom_update image_insert fun_upd_same ti
    by (rule conjI, fact inject, fact dis)
qed

text \<open>Raw actual terminal after X/G/L is converted to the existing
Pack with the prescribed fresh handle; no new packing definition.\<close>
lemma ri_rc_b_bound_terminal_pack:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep: "ri_config_rep G (H(j := Some K)) T (c(j := m)) R"
    and tok: "ri_pack_trigger_ok G (H(j := Some K)) (c(j := m)) R R (t(j := s))"
    and jf: "j \<notin> dom H" and dist: "distinct hs" and sets: "set hs = dom H"
    and lf: "l \<notin> dom (ri_pack_env G (H(j := Some K)) (t(j := s)))"
    and raw: "ri_sc ((ri_pack_env G (H(j := Some K)) (t(j := s)))(l := Some RINameKind)) T
       (ri_pack_restrict H c hs (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) R))) V"
  shows "ri_sc ((ri_pack_env G (H(j := Some K)) (t(j := s)))(l := Some RINameKind)) T
    (ri_pack_process (H(j := Some K)) (c(j := m)) (t(j := s)) (j # hs) R) V"
proof -
  let ?H = "H(j := Some K)"
  let ?c = "c(j := m)"
  let ?t = "t(j := s)"
  let ?J = "ri_pack_env G ?H ?t"
  let ?Body = "RIPPar (ri_pack_outputs ?c ?t (j # hs)) R"
  have jh: "j \<notin> set hs" unfolding sets by (fact jf)
  have dx: "distinct (j # hs)" using dist jh by simp
  have dy: "distinct (hs @ [j])" using dist jh by simp
  have sx: "set (j # hs) = dom ?H"
    by (simp only: list.set ri_scope_dom_update sets)
  have sy: "set (j # hs) = set (hs @ [j])" by auto
  note lay = ri_pack_open_layout[OF rep tok dx sx]
  have bw: "ri_proc_wf (ri_pack_open_env ?J ?H ?c (j # hs)) T ?Body"
    by (rule ri_colour_par_wf, rule ri_pack_outputs_wf, fact lay(6), fact lay(2), fact lay(8), fact lay(9))
  have order_at: "ri_sc ?J T (ri_pack_restrict ?H ?c (j # hs) ?Body) (ri_pack_restrict ?H ?c (hs @ [j]) ?Body)"
    by (rule ri_pack_restrict_order[OF lay(1) lay(2) dx dy sy lay(3) lay(4) lay(5) bw])
  have right_eq: "ri_pack_restrict ?H ?c (hs @ [j]) ?Body = ri_pack_restrict H c hs (RIPNew m K ?Body)"
    by (simp only: ri_rc_b_restrict_append ri_pack_restrict.simps fun_upd_same option.sel ri_rc_b_extend_restrict_old[OF jh])
  have lifted: "ri_sc (?J(l := Some RINameKind)) T (ri_pack_process ?H ?c ?t (j # hs) R) (ri_pack_restrict H c hs (RIPNew m K ?Body))"
    unfolding ri_pack_process_def right_eq[symmetric]
    by (rule ri_sc_weaken, fact order_at, rule ri_ctx_update_finite, fact lay(1), fact lay(2), rule ri_ctx_fresh_extend, fact lf, simp add: ri_ctx_extends_def)
  show ?thesis by (rule ri_sc.SCTrans[OF lifted raw])
qed


section \<open>Bound Field\<close>

(* Source theory: RI_RC_B_Bound_Field (v1.1.0). Original body follows. *)

text \<open>The actual source strong residual is fixed by the prescribed
  handle. Only its concrete coordinate is refreshed before replay. The
  common public environment includes the new trigger, not the new owner.
  The independent lock index never enters the semantic world.\<close>
theorem ri_rc_b_bound_match_raw:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
