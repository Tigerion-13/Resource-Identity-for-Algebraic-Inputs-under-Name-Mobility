theory RI_Name_Prefix_Compatibility
  imports RI_Root_Finite_Promotion
begin

section \<open>Name Prefix Challenge\<close>

(* Source theory: RI_Name_Prefix_Challenge (v1.1.0). Original body follows. *)

lemma ri_nin_prefix_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes world: "ri_world_wf G H T" and chart: "ri_chart_ok G H c"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and wf: "ri_proc_wf ((ri_chart_env G H c)(b := Some K)) T P"
  shows "ri_config_rep G H T c (RIPNIn a b K P)"
  unfolding ri_config_rep_def
  by (rule conjI, fact world, rule conjI, fact chart, rule ri_proc_wf.WFNIn,
      rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world, rule ri_world_finite_parts(2), fact world,
      rule ri_world_finite_parts(3), fact world, fact ch, fact bf, fact wf)

lemma ri_nin_prefix_direct:
  assumes pw: "ri_proc_wf (G(b := Some K)) T P" and ch: "G a = Some RINameKind"
    and bf: "b \<notin> dom G"
  shows "ri_lts k G T (RIPNIn a b K P) (RIANIn a b K) P"
proof -
  note fin = ri_proc_wf_finite[OF pw]
  have fg: "finite (dom G)" using fin[THEN conjunct1] unfolding ri_scope_dom_update by simp
  have wf: "ri_proc_wf G T (RIPNIn a b K P)"
    by (rule ri_proc_wf.WFNIn, fact fg, fact fin[THEN conjunct2], fact ch, fact bf, fact pw)
  have ok: "ri_lts_ok G T (RIPNIn a b K P) (RIANIn a b K) P"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact wf, rule conjI, rule conjI, fact ch, fact bf, fact pw)
  show ?thesis by (rule ri_lts.LNIn, fact ch, fact bf, fact ok)
qed

text \<open>At an actual attacking residual, the original continuation is
compared by a noninjective graph, not by an assumed cancellation law.
The defender consumes precisely the supplied known reference (public or
handle) in one step.\<close>
theorem ri_nin_prefix_known_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
    and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L C"
    and decl: "ri_ref_kind G H w = Some L"
  shows "\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
    ri_known_challenge G H T u w L (ri_config_class G H T c (RIPNIn a b K Q)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_nwss_equiv k G H T A Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?m = "ri_realize_ref c w"
  have um: "u \<in> ri_refs G H" by (fact st[unfolded ri_nin_res_step_def, THEN conjunct1])
  from ri_nin_res_step_rep[OF cp um, THEN iffD1, OF st] obtain n X where
    edge: "ri_lts k ?E T (RIPNIn a b K P) (RIANIn (ri_realize_ref c u) n L) X"
    and ce: "C = ri_name_res_class G H T L n (ri_config_class (G(n := Some L)) H T c X)" by (elim exE conjE)
  have lab: "ri_realize_ref c u = a \<and> L = K" by (rule ri_isolated_nin_label_exact, fact edge)
  note ae = lab[THEN conjunct1]
  note ke = lab[THEN conjunct2]
  note raw = edge[unfolded ae ke]
  have nf: "n \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact cp, fact raw)
  have nc: "ri_config_rep (G(n := Some K)) H T c X" by (rule ri_nin_raw_open_at(1), fact cp, fact raw)
  have ox: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c X)"
    unfolding ce ke by (rule ri_nin_raw_open_at(3), fact cp, fact raw)
  have wm: "w \<in> ri_refs G H" using decl unfolding ri_refs_declared by simp
  have md: "?E ?m = Some K" by (rule trans, rule ri_chart_ref_at, rule ri_config_rep_chart, fact cp, fact wm, fact decl[unfolded ke])
  note wf = ri_root_nwss_typed[OF rel]
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cp]]
  have ch: "?E a = Some RINameKind" by (fact ri_lts_label[OF raw, unfolded ri_action_wf.simps, THEN conjunct1])
  from ri_proc_name_receive[OF wf(1) fin[THEN conjunct1] bf md] obtain A where
    ga: "ri_proc_subst (?E(b := Some K)) T ?E T (id(b := ?m)) RI_X P A" and aw: "ri_proc_wf ?E T A" by (elim exE conjE)
  from ri_root_nwss_ncom_continuation[where G="?E" and n=b and a=a and b="?m", OF rel ch bf md ga] obtain B where
    gb: "ri_proc_subst (?E(b := Some K)) T ?E T (id(b := ?m)) RI_X Q B"
    and run: "ri_red k ?E T (RIPPar (RIPNOut a ?m) (RIPNIn a b K Q)) B"
    and rr: "ri_root_nwss k ?E T A B" by (elim exE conjE)
  from ri_known_receive_raw_total[OF nf decl[unfolded ke] nc] obtain Y where
    gy: "ri_known_receive_raw G H T n K w c X Y" and cy: "ri_config_rep G H T c Y" by (elim exE conjE)
  have sc: "ri_sc ?E T Y A"
    by (rule ri_isolated_nin_receive_exact, fact raw, fact bf, fact md, fact ga, fact gy[unfolded ri_known_receive_raw_def])
  have ca: "ri_config_rep G H T c A" by (rule ri_causal_rep_from_wf, fact cp, fact aw)
  have cb: "ri_config_rep G H T c B" by (rule ri_causal_rep_from_wf, fact cq, rule ri_root_nwss_typed(2), fact rr)
  have eq: "ri_config_class G H T c Y = ri_config_class G H T c A" by (rule ri_cpar_sc_class, fact cy, fact sc)
  have kc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact st[unfolded ke])
  have recv: "ri_known_receive_res G H T K w C (ri_config_class G H T c Y)"
    unfolding ri_known_receive_res_def
    by (rule conjI, fact kc, rule exI[where x=n], rule exI[where x="ri_config_class (G(n := Some K)) H T c X"],
        rule conjI, fact ox, rule ri_known_receiveI, fact nf, fact decl[unfolded ke], fact nc, fact gy)
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact st)
  let ?S = "RIPPar (RIPNOut a ?m) (RIPNIn a b K Q)"
  have chq: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPNIn a b K Q)) (ri_config_class G H T c ?S)"
  proof -
    have orig: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPNIn a b K Q))
      (ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c u) ?m) (RIPNIn a b K Q)))"
      by (rule ri_known_challengeI, fact cq, fact chan, fact decl[unfolded ke])
    show ?thesis by (fact orig[unfolded ae])
  qed
  have cs: "ri_config_rep G H T c ?S" by (rule ri_causal_rep_from_wf, fact cq, rule ri_red_source, fact run)
  have sem: "ri_sem_tau k G H T (ri_config_class G H T c ?S) (ri_config_class G H T c B)"
    by (rule ri_sem_tau_rep[THEN iffD2], fact cs, rule exI[where x=B], rule conjI, fact run, rule refl)
  have end_rel: "ri_nwss_equiv k G H T (ri_config_class G H T c Y) (ri_config_class G H T c B)"
    unfolding eq by (rule ri_root_nwss_promote_chart, fact ca, fact cb, fact rr)
  show ?thesis unfolding ke
    by (rule exI[where x="ri_config_class G H T c Y"], rule exI[where x="ri_config_class G H T c ?S"],
        rule exI[where x="ri_config_class G H T c B"], rule conjI, fact recv, rule conjI, fact chq,
        rule conjI, rule ri_sem_tau_star_one, fact sem, fact end_rel)
qed


section \<open>Name Prefix Fresh\<close>

(* Source theory: RI_Name_Prefix_Fresh (v1.1.0). Original body follows. *)

text \<open>The fresh challenge index is arbitrary and need not be the actual
binder of either prefix. Completion uses the already verified finite
avoidance theorem; the two closed continuations are compared before any
weak suffix is chosen.\<close>
theorem ri_nin_prefix_fresh_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
    and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L C"
    and df: "d \<notin> dom G"
  shows "\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
    ri_fresh_challenge G H T u d L (ri_config_class G H T c (RIPNIn a b K Q)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_nwss_equiv k G H T A Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?D = "ri_name_res_class G H T K b (ri_config_class (G(b := Some K)) H T c Q)"
  have um: "u \<in> ri_refs G H" by (fact st[unfolded ri_nin_res_step_def, THEN conjunct1])
  from ri_nin_res_step_rep[OF cp um, THEN iffD1, OF st] obtain n X where
    edge: "ri_lts k ?E T (RIPNIn a b K P) (RIANIn (ri_realize_ref c u) n L) X"
    and ce: "C = ri_name_res_class G H T L n (ri_config_class (G(n := Some L)) H T c X)" by (elim exE conjE)
  have lab: "ri_realize_ref c u = a \<and> L = K" by (rule ri_isolated_nin_label_exact, fact edge)
  note ae = lab[THEN conjunct1]
  note ke = lab[THEN conjunct2]
  note raw = edge[unfolded ae ke]
  have nf: "n \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact cp, fact raw)
  have ne: "n \<notin> dom ?E" by (fact ri_lts_label[OF raw, unfolded ri_action_wf.simps, THEN conjunct2])
  have nc: "ri_config_rep (G(n := Some K)) H T c X" by (rule ri_nin_raw_open_at(1), fact cp, fact raw)
  have ox: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c X)"
    unfolding ce ke by (rule ri_nin_raw_open_at(3), fact cp, fact raw)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact st[unfolded ke])
  let ?A = "ri_config_class G H T c (RIPNew n K X)"
  have recv: "ri_fresh_receive G H T K C ?A" unfolding ri_fresh_receive_def
    by (rule conjI, fact cc, rule exI[where x=n], rule exI[where x="ri_config_class (G(n := Some K)) H T c X"],
        rule conjI, fact ox, rule ri_name_close_atI, fact nf, fact nc)
  note wf = ri_root_nwss_typed[OF rel]
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cp]]
  have ch: "?E a = Some RINameKind" by (fact ri_lts_label[OF raw, unfolded ri_action_wf.simps, THEN conjunct1])
  have def_edge: "ri_lts k ?E T (RIPNIn a b K Q) (RIANIn a b K) Q"
    by (rule ri_nin_prefix_direct, fact wf(2), fact ch, fact bf)
  have def_label: "ri_lts k ?E T (RIPNIn a b K Q) (RIANIn (ri_realize_ref c u) b K) Q"
    unfolding ae by (fact def_edge)
  have step_q: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPNIn a b K Q)) u K ?D"
    by (rule ri_nin_res_step_rep[THEN iffD2], fact cq, fact um, rule exI[where x=b], rule exI[where x=Q], rule conjI, fact def_label, rule refl)
  have bc: "ri_config_rep (G(b := Some K)) H T c Q" by (rule ri_nin_raw_open_at(1), fact cq, fact def_edge)
  have bg: "b \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact cq, fact def_edge)
  have ob: "ri_name_res_open G H T K ?D b (ri_config_class (G(b := Some K)) H T c Q)"
    by (rule ri_nin_raw_open_at(3), fact cq, fact def_edge)
  have dc: "?D \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_q)
  let ?Z = "ri_config_class G H T c (RIPNew b K Q)"
  have recv_q: "ri_fresh_receive G H T K ?D ?Z" unfolding ri_fresh_receive_def
    by (rule conjI, fact dc, rule exI[where x=b], rule exI[where x="ri_config_class (G(b := Some K)) H T c Q"],
        rule conjI, fact ob, rule ri_name_close_atI, fact bg, fact bc)
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact st)
  from ri_fresh_challenge_exists_unique[where K=K, OF ri_config_class_member[OF cq] chan df] obtain B where
    chy: "ri_fresh_challenge G H T u d K (ri_config_class G H T c (RIPNIn a b K Q)) B" by (elim ex1E)
  have run: "ri_sem_tau k G H T B ?Z" by (rule ri_fresh_challenge_completion, fact step_q, fact recv_q, fact chy)
  have sc: "ri_sc (?E(n := Some K)) T X ((atom b \<rightleftharpoons> atom n) \<bullet> P)"
    by (rule ri_isolated_nin_residual, fact raw, fact bf, fact wf(1))
  have alpha: "RIPNew b K P = RIPNew n K ((atom b \<rightleftharpoons> atom n) \<bullet> P)"
    by (rule ri_new_typed_alpha, fact wf(1), fact ne)
  have closed: "ri_sc ?E T (RIPNew n K X) (RIPNew b K P)"
    unfolding alpha by (rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact ne, fact sc)
  have ca: "ri_config_rep G H T c (RIPNew n K X)" by (rule ri_name_close_rep_wf, fact nf, fact nc)
  have cz: "ri_config_rep G H T c (RIPNew b K Q)" by (rule ri_name_close_rep_wf, fact bg, fact bc)
  have ca_intended: "ri_config_rep G H T c (RIPNew b K P)" by (rule ri_causal_rep_from_wf, fact cp, rule ri_sc_target, fact closed)
  have eq: "?A = ri_config_class G H T c (RIPNew b K P)" by (rule ri_cpar_sc_class, fact ca, fact closed)
  have closed_rel: "ri_root_nwss k ?E T (RIPNew b K P) (RIPNew b K Q)" by (rule ri_root_nwss_new, fact bf, fact rel)
  have rr: "ri_nwss_equiv k G H T ?A ?Z"
    unfolding eq by (rule ri_root_nwss_promote_chart, fact ca_intended, fact cz, fact closed_rel)
  show ?thesis unfolding ke
    by (rule exI[where x="?A"], rule exI[where x=B], rule exI[where x="?Z"], rule conjI, fact recv,
        rule conjI, fact chy, rule conjI, rule ri_sem_tau_star_one, fact run, fact rr)
qed


section \<open>Name Prefix Image\<close>

(* Source theory: RI_Name_Prefix_Image (v1.1.0). Original body follows. *)

text \<open>A one-prefix image of the greatest root relation, interpreted on
an arbitrary finite chart. No closure is asserted by its definition.\<close>
definition ri_nin_image :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family" where
  "ri_nin_image k G H T X Y \<longleftrightarrow>
    (\<exists>c a b K P Q. ri_config_rep G H T c (RIPNIn a b K P) \<and>
      ri_config_rep G H T c (RIPNIn a b K Q) \<and>
      ri_chart_env G H c a = Some RINameKind \<and>
      b \<notin> dom (ri_chart_env G H c) \<and>
      ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q \<and>
      X = ri_config_class G H T c (RIPNIn a b K P) \<and>
      Y = ri_config_class G H T c (RIPNIn a b K Q))"

lemma ri_nin_imageI:
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
    and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
  shows "ri_nin_image k G H T (ri_config_class G H T c (RIPNIn a b K P)) (ri_config_class G H T c (RIPNIn a b K Q))"
  unfolding ri_nin_image_def
  by (rule exI[where x=c], rule exI[where x=a], rule exI[where x=b], rule exI[where x=K], rule exI[where x=P], rule exI[where x=Q],
      rule conjI, fact cp, rule conjI, fact cq, rule conjI, fact ch, rule conjI, fact bf, rule conjI, fact rel, rule conjI, rule refl, rule refl)

lemma ri_nin_image_carriers:
  assumes r: "ri_nin_image k G H T X Y"
  shows "X \<in> ri_config_carrier G H T" "Y \<in> ri_config_carrier G H T"
  using r unfolding ri_nin_image_def by (blast intro: ri_config_class_member)+

lemma ri_nin_image_sym:
  assumes r: "ri_nin_image k G H T X Y"
  shows "ri_nin_image k G H T Y X"
proof -
  from r obtain c a b K P Q where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and xx: "X = ri_config_class G H T c (RIPNIn a b K P)" and yy: "Y = ri_config_class G H T c (RIPNIn a b K Q)"
    unfolding ri_nin_image_def by (elim exE conjE)
  show ?thesis unfolding xx yy by (rule ri_nin_imageI, fact cq, fact cp, fact ch, fact bf, rule ri_root_nwss_sym, fact rel)
qed

lemma ri_nin_image_nin:
  assumes r: "ri_nin_image k G H T X Y"
  shows "ri_nwss_nin_at k (ri_nwss_equiv k) G H T X Y"
proof -
  from r obtain c a b K P Q where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and bf: "b \<notin> dom (ri_chart_env G H c)" and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and xx: "X = ri_config_class G H T c (RIPNIn a b K P)" and yy: "Y = ri_config_class G H T c (RIPNIn a b K Q)"
    unfolding ri_nin_image_def by (elim exE conjE)
  show ?thesis unfolding ri_nwss_nin_at_def xx yy
  proof (intro allI impI conjI)
    fix u L C w
    assume st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L C" and decl: "ri_ref_kind G H w = Some L"
    show "\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
      ri_known_challenge G H T u w L (ri_config_class G H T c (RIPNIn a b K Q)) B \<and>
      ri_sem_tau_star k G H T B Z \<and> ri_nwss_equiv k G H T A Z"
      by (rule ri_nin_prefix_known_field, fact cp, fact cq, fact bf, fact rel, fact st, fact decl)
  next
    fix u L C d
    assume st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L C" and df: "d \<notin> dom G"
    show "\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
      ri_fresh_challenge G H T u d L (ri_config_class G H T c (RIPNIn a b K Q)) B \<and>
      ri_sem_tau_star k G H T B Z \<and> ri_nwss_equiv k G H T A Z"
      by (rule ri_nin_prefix_fresh_field, fact cp, fact cq, fact bf, fact rel, fact st, fact df)
  qed
qed

lemma ri_nin_prefix_no_nb:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
  shows "\<not> ri_nb_class_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) l A"
proof
  assume st: "ri_nb_class_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) l A"
  have ok: "ri_nb_ok G H T l" by (fact st[unfolded ri_nb_class_step_def, THEN conjunct1])
  from ri_nb_class_step_rep[OF cp ok, THEN iffD1, OF st] obtain Q where edge: "ri_lts k (ri_chart_env G H c) T (RIPNIn a b K P) (ri_nb_realize c l) Q" by (elim exE conjE)
  have only_nin: "\<exists>v m L. (ri_nb_realize c l :: 'd ri_action) = RIANIn v m L"
    by (fact ri_isolated_nin_action[OF edge])
  have impossible: "\<not> (\<exists>v m L. (ri_nb_realize c l :: 'd ri_action) = RIANIn v m L)"
    by (cases l) (simp_all add: ri_nb_realize.simps)
  show False by (rule notE, fact impossible, fact only_nin)
qed

lemma ri_nin_prefix_no_demand:
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
  shows "\<not> ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) d A"
proof
  assume st: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) d A"
  have ok: "ri_sem_demand_ok G H T d" by (fact st[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  from ri_sem_demand_class_step_rep[OF cp ok, THEN iffD1, OF st] obtain Q where edge: "ri_lts k (ri_chart_env G H c) T (RIPNIn a b K P) (RIADemand (ri_realize_demand c d)) Q" by (elim exE conjE)
  from ri_isolated_nin_action[OF edge] show False by simp
qed

lemma ri_nin_prefix_no_bout:
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
  shows "\<not> ri_bout_res_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L C"
proof
  assume st: "ri_bout_res_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L C"
  from st obtain h A where edge: "ri_bout_class_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L h A"
    unfolding ri_bout_res_step_def by (elim exE conjE)
  have um: "u \<in> ri_refs G H" by (fact edge[unfolded ri_bout_class_step_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (fact edge[unfolded ri_bout_class_step_def, THEN conjunct2, THEN conjunct1])
  from ri_bout_res_step_rep[OF cp um hf, THEN iffD1, OF st] obtain m Q where raw: "ri_lts k (ri_chart_env G H c) T (RIPNIn a b K P) (RIABOut (ri_realize_ref c u) m L) Q" by (elim exE conjE)
  from ri_isolated_nin_action[OF raw] show False by simp
qed

lemma ri_nin_image_other_actions:
  assumes r: "ri_nin_image k G H T X Y"
  shows "ri_nwss_tau_at k R G H T X Y" "ri_nwss_vin_at k R G H T X Y"
    "ri_nwss_out_at k R G H T X Y" "ri_nwss_bout_at k R G H T X Y"
proof -
  from r obtain c a b K P where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and xx: "X = ri_config_class G H T c (RIPNIn a b K P)"
    unfolding ri_nin_image_def by blast
  show "ri_nwss_tau_at k R G H T X Y" unfolding ri_nwss_tau_at_def xx using ri_nin_prefix_no_nb[OF cp] by blast
  show "ri_nwss_vin_at k R G H T X Y" unfolding ri_nwss_vin_at_def xx using ri_nin_prefix_no_demand[OF cp] by blast
  show "ri_nwss_out_at k R G H T X Y" unfolding ri_nwss_out_at_def xx using ri_nin_prefix_no_nb[OF cp] by blast
  show "ri_nwss_bout_at k R G H T X Y" unfolding ri_nwss_bout_at_def xx using ri_nin_prefix_no_bout[OF cp] by blast
qed


section \<open>Name Prefix Discharge\<close>

(* Source theory: RI_Name_Prefix_Discharge (v1.1.0). Original body follows. *)

text \<open>Discharge of a prefix is not inferred from weak reachability.
The typed graph is built with the same binder on both sides; functionality
of the original substitution and semantic graph fixes the exact target.\<close>
lemma ri_nin_image_pdis:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_nin_image k G H T X Y" and ge: "G = J(n := Some D)"
    and dx: "ri_public_discharge J H T n D m X U" and dy: "ri_public_discharge J H T n D m Y V"
  shows "ri_nin_image k J H T U V"
proof -
  from r obtain c a b K P Q where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and xx: "X = ri_config_class G H T c (RIPNIn a b K P)" and yy: "Y = ri_config_class G H T c (RIPNIn a b K Q)"
    unfolding ri_nin_image_def by (elim exE conjE)
  let ?E = "ri_chart_env J H c"
  let ?F = "ri_chart_env G H c"
  let ?g = "id(n := m)"
  have nf: "n \<notin> dom J" and md: "J m = Some D" using dx unfolding ri_public_discharge_def by blast+
  have ok: "ri_chart_ok (J(n := Some D)) H c" by (fact ri_config_rep_chart[OF cp, unfolded ge])
  have small: "ri_chart_ok J H c" by (rule ri_public_discharge_chart(1), fact nf, fact ok)
  have ne: "n \<notin> dom ?E" by (rule ri_public_discharge_chart(2)[where K=D], fact nf, fact ok)
  have env: "?F = ?E(n := Some D)" unfolding ge by (rule ri_public_discharge_chart(3), fact nf, fact ok)
  have bsmall: "b \<notin> dom ?E" using bf unfolding env ri_scope_dom_update by simp
  have bn: "b \<noteq> n" using bf unfolding env ri_scope_dom_update by auto
  have world: "ri_world_wf J H T" by (rule ri_public_discharge_world[where n=n and K=D], fact nf, fact ri_config_rep_world[OF cp, unfolded ge])
  note fin = ri_world_finite_parts[OF world]
  have fe: "finite (dom ?E)" by (rule ri_chart_env_finite, fact fin(1), fact fin(2))
  have mm: "m \<in> dom J" by (rule domI, fact md)
  have mdecl: "?E m = Some D" by (rule trans, rule ri_chart_public_at, fact mm, fact md)
  have mb: "m \<noteq> b" using bsmall mdecl unfolding dom_def by auto
  have comm: "(?F(b := Some K)) = (?E(b := Some K))(n := Some D)"
    unfolding env by (rule ri_sc_update_comm, fact bn[symmetric])
  have ne_big: "n \<notin> dom (?E(b := Some K))" using ne bn unfolding ri_scope_dom_update by auto
  have m_big: "(?E(b := Some K)) m = Some D" using mb mdecl by simp
  have rbody: "ri_root_nwss k ((?E(b := Some K))(n := Some D)) T P Q" by (fact rel[unfolded comm])
  have fe_big: "finite (dom (?E(b := Some K)))" by (rule ri_ctx_update_finite, fact fe)
  from ri_proc_name_receive[OF ri_root_nwss_typed(1)[OF rbody] fe_big ne_big m_big] obtain A where ga:
    "ri_proc_subst ((?E(b := Some K))(n := Some D)) T (?E(b := Some K)) T ?g RI_X P A" by (elim exE conjE)
  from ri_root_nwss_name_receive[where G="?E(b := Some K)" and n=n and K=D and b=m, OF rbody ne_big m_big ga] obtain B where
    gb: "ri_proc_subst ((?E(b := Some K))(n := Some D)) T (?E(b := Some K)) T ?g RI_X Q B"
    and rr: "ri_root_nwss k (?E(b := Some K)) T A B" by (elim exE conjE)
  have tm: "ri_typed_map ?F ?E ?g" unfolding env by (rule ri_name_receive_map, fact fe, fact ne, fact mdecl)
  have pair: "ri_subst_pair ?F T ?E T ?g RI_X" unfolding ri_subst_pair_def
    by (rule conjI, fact tm, rule ri_typed_vsubst_id, fact fin(3))
  have fixb: "?g b = b" using bn by simp
  have lifted: "?g(b := b) = ?g"
  proof (rule ext)
    fix z :: ri_name
    show "(?g(b := b)) z = ?g z" using fixb by (cases "z = b") simp_all
  qed
  have pa: "ri_public_discharge_raw J H T n D m c (RIPNIn a b K P) (RIPNIn (?g a) b K A)"
    unfolding ri_public_discharge_raw_def env[symmetric]
    by (rule ri_proc_subst.PSNIn, fact pair, fact ch, fact bf, fact bsmall, unfold comm lifted, fact ga)
  have pb: "ri_public_discharge_raw J H T n D m c (RIPNIn a b K Q) (RIPNIn (?g a) b K B)"
    unfolding ri_public_discharge_raw_def env[symmetric]
    by (rule ri_proc_subst.PSNIn, fact pair, fact ch, fact bf, fact bsmall, unfold comm lifted, fact gb)
  have sa: "ri_public_discharge J H T n D m X (ri_config_class J H T c (RIPNIn (?g a) b K A))"
    unfolding xx ge by (rule ri_public_dischargeI, fact nf, fact md, fact cp[unfolded ge], fact pa)
  have sb: "ri_public_discharge J H T n D m Y (ri_config_class J H T c (RIPNIn (?g a) b K B))"
    unfolding yy ge by (rule ri_public_dischargeI, fact nf, fact md, fact cq[unfolded ge], fact pb)
  have ue: "U = ri_config_class J H T c (RIPNIn (?g a) b K A)" by (rule ri_public_discharge_unique, fact dx, fact sa)
  have ve: "V = ri_config_class J H T c (RIPNIn (?g a) b K B)" by (rule ri_public_discharge_unique, fact dy, fact sb)
  have cha: "?E (?g a) = Some RINameKind" by (rule ri_typed_map_kind, fact tm, fact ch)
  have ca: "ri_config_rep J H T c (RIPNIn (?g a) b K A)" by (rule ri_nin_prefix_rep, fact world, fact small, fact cha, fact bsmall, rule ri_root_nwss_typed(1), fact rr)
  have cb: "ri_config_rep J H T c (RIPNIn (?g a) b K B)" by (rule ri_nin_prefix_rep, fact world, fact small, fact cha, fact bsmall, rule ri_root_nwss_typed(2), fact rr)
  show ?thesis unfolding ue ve by (rule ri_nin_imageI, fact ca, fact cb, fact cha, fact bsmall, fact rr)
qed

lemma ri_nin_image_vdis:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_nin_image k G H T X Y" and te: "T = W(x := Some D)"
    and dx: "ri_value_discharge G H W x D v X U" and dy: "ri_value_discharge G H W x D v Y V"
  shows "ri_nin_image k G H W U V"
proof -
  from r obtain c a b K P Q where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and xx: "X = ri_config_class G H T c (RIPNIn a b K P)" and yy: "Y = ri_config_class G H T c (RIPNIn a b K Q)"
    unfolding ri_nin_image_def by (elim exE conjE)
  let ?E = "ri_chart_env G H c"
  let ?s = "RI_X(x := v)"
  have xf: "x \<notin> dom W" and adm: "ri_value_adm W v D" using dx unfolding ri_value_discharge_def by blast+
  have world: "ri_world_wf G H W" by (rule ri_value_discharge_world[where x=x and D=D], fact xf, fact ri_config_rep_world[OF cp, unfolded te])
  note fin = ri_world_finite_parts[OF world]
  have fe: "finite (dom ?E)" by (rule ri_chart_env_finite, fact fin(1), fact fin(2))
  have rbody: "ri_root_nwss k (?E(b := Some K)) (W(x := Some D)) P Q" by (fact rel[unfolded te])
  from ri_proc_value_receive[OF ri_root_nwss_typed(1)[OF rbody] fin(3) xf adm] obtain A where
    ga: "ri_proc_subst (?E(b := Some K)) (W(x := Some D)) (?E(b := Some K)) W id ?s P A" by (elim exE conjE)
  from ri_root_nwss_value_receive[where G="?E(b := Some K)" and x=x and D=D and v=v, OF rbody xf adm ga] obtain B where
    gb: "ri_proc_subst (?E(b := Some K)) (W(x := Some D)) (?E(b := Some K)) W id ?s Q B"
    and rr: "ri_root_nwss k (?E(b := Some K)) W A B" by (elim exE conjE)
  have pair: "ri_subst_pair ?E (W(x := Some D)) ?E W id ?s" unfolding ri_subst_pair_def
    by (rule conjI, rule ri_typed_map_id, fact fe, rule ri_value_receive_map, fact fin(3), fact xf, fact adm)
  have lift: "(id(b := b) :: ri_name \<Rightarrow> ri_name) = id" by (rule ext) simp
  have pa: "ri_value_discharge_raw G H W x D v c (RIPNIn a b K P) (RIPNIn a b K A)"
    unfolding ri_value_discharge_raw_def
  proof -
    have graph: "ri_proc_subst ?E (W(x := Some D)) ?E W id ?s (RIPNIn a b K P) (RIPNIn (id a) b K A)"
      by (rule ri_proc_subst.PSNIn, fact pair, fact ch, fact bf, fact bf, unfold lift, fact ga)
    show "ri_proc_subst ?E (W(x := Some D)) ?E W id ?s (RIPNIn a b K P) (RIPNIn a b K A)" using graph by (simp only: id_apply)
  qed
  have pb: "ri_value_discharge_raw G H W x D v c (RIPNIn a b K Q) (RIPNIn a b K B)"
    unfolding ri_value_discharge_raw_def
  proof -
    have graph: "ri_proc_subst ?E (W(x := Some D)) ?E W id ?s (RIPNIn a b K Q) (RIPNIn (id a) b K B)"
      by (rule ri_proc_subst.PSNIn, fact pair, fact ch, fact bf, fact bf, unfold lift, fact gb)
    show "ri_proc_subst ?E (W(x := Some D)) ?E W id ?s (RIPNIn a b K Q) (RIPNIn a b K B)" using graph by (simp only: id_apply)
  qed
  have sa: "ri_value_discharge G H W x D v X (ri_config_class G H W c (RIPNIn a b K A))"
    unfolding xx te by (rule ri_value_dischargeI, fact xf, fact adm, fact cp[unfolded te], fact pa)
  have sb: "ri_value_discharge G H W x D v Y (ri_config_class G H W c (RIPNIn a b K B))"
    unfolding yy te by (rule ri_value_dischargeI, fact xf, fact adm, fact cq[unfolded te], fact pb)
  have ue: "U = ri_config_class G H W c (RIPNIn a b K A)" by (rule ri_value_discharge_unique, fact dx, fact sa)
  have ve: "V = ri_config_class G H W c (RIPNIn a b K B)" by (rule ri_value_discharge_unique, fact dy, fact sb)
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have ca: "ri_config_rep G H W c (RIPNIn a b K A)" by (rule ri_nin_prefix_rep, fact world, fact chart, fact ch, fact bf, rule ri_root_nwss_typed(1), fact rr)
  have cb: "ri_config_rep G H W c (RIPNIn a b K B)" by (rule ri_nin_prefix_rep, fact world, fact chart, fact ch, fact bf, rule ri_root_nwss_typed(2), fact rr)
  show ?thesis unfolding ue ve by (rule ri_nin_imageI, fact ca, fact cb, fact ch, fact bf, fact rr)
qed


section \<open>Name Prefix World\<close>

(* Source theory: RI_Name_Prefix_World (v1.1.0). Original body follows. *)

lemma ri_nin_prefix_transport_body:
  fixes E F :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ch: "E a = Some RINameKind" and bf: "b \<notin> dom E"
    and rel: "ri_root_nwss k (E(b := Some K)) T P Q"
    and names: "ri_name_only_perm p" and env: "p \<bullet> E = F"
  shows "F (p \<bullet> a) = Some RINameKind"
    and "p \<bullet> b \<notin> dom F"
    and "ri_root_nwss k (F(p \<bullet> b := Some K)) T (p \<bullet> P) (p \<bullet> Q)"
proof -
  have ch_raw: "(p \<bullet> E) (p \<bullet> a) = E a" by (rule ri_ctx_perm_at)
  show "F (p \<bullet> a) = Some RINameKind" by (rule trans, fact ch_raw[unfolded env], fact ch)
  have bf_raw: "p \<bullet> b \<notin> dom (p \<bullet> E)" unfolding ri_ctx_perm_dom ri_boundary_perm_mem by (fact bf)
  show "p \<bullet> b \<notin> dom F" by (fact bf_raw[unfolded env])
  have rr: "ri_root_nwss k (p \<bullet> (E(b := Some K))) T (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_root_nwss_name_perm, fact rel, fact names)
  show "ri_root_nwss k (F(p \<bullet> b := Some K)) T (p \<bullet> P) (p \<bullet> Q)"
    by (fact rr[unfolded ri_ctx_update_perm env])
qed

lemma ri_nin_image_world:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_nin_image k G H T X Y"
    and dx: "ri_world_action G H T J L f g X U" and dy: "ri_world_action G H T J L f g Y V"
  shows "ri_nin_image k J L T U V"
proof -
  from r obtain c a b K P Q where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and xx: "X = ri_config_class G H T c (RIPNIn a b K P)" and yy: "Y = ri_config_class G H T c (RIPNIn a b K Q)"
    unfolding ri_nin_image_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" by (fact dx[unfolded ri_world_action_def, THEN conjunct1])
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have target: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact world)
  obtain d where dc: "ri_chart_ok J L d" using ri_chart_exists[OF ri_world_finite_parts(1)[OF target] ri_world_finite_parts(2)[OF target]] by (elim exE)
  obtain p where real: "ri_iso_realizes G H f g c d p" using ri_iso_realizes_exists[OF iso world ri_config_rep_chart[OF cp] dc] by (elim exE)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d" by (rule ri_iso_realizes_env, fact iso, fact real, rule ri_config_rep_chart, fact cp, fact dc)
  have names: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact real)
  note moved = ri_nin_prefix_transport_body[OF ch bf rel names env]
  let ?A = "RIPNIn (p \<bullet> a) (p \<bullet> b) K (p \<bullet> P)"
  let ?B = "RIPNIn (p \<bullet> a) (p \<bullet> b) K (p \<bullet> Q)"
  have pa: "p \<bullet> RIPNIn a b K P = ?A" by (simp only: ri_proc.perm_simps permute_pure)
  have pb: "p \<bullet> RIPNIn a b K Q = ?B" by (simp only: ri_proc.perm_simps permute_pure)
  have ca: "ri_config_rep J L T d ?A" by (rule ri_nin_prefix_rep, fact target, fact dc, fact moved(1), fact moved(2), rule ri_root_nwss_typed(1), fact moved(3))
  have cb: "ri_config_rep J L T d ?B" by (rule ri_nin_prefix_rep, fact target, fact dc, fact moved(1), fact moved(2), rule ri_root_nwss_typed(2), fact moved(3))
  have ax: "ri_world_action G H T J L f g X (ri_config_class J L T d (p \<bullet> RIPNIn a b K P))"
    unfolding xx by (rule ri_world_action_intro, fact iso, fact cp, fact dc, fact real)
  have ay: "ri_world_action G H T J L f g Y (ri_config_class J L T d (p \<bullet> RIPNIn a b K Q))"
    unfolding yy by (rule ri_world_action_intro, fact iso, fact cq, fact dc, fact real)
  have ue: "U = ri_config_class J L T d ?A" by (rule ri_world_action_unique, fact dx, fact ax[unfolded pa])
  have ve: "V = ri_config_class J L T d ?B" by (rule ri_world_action_unique, fact dy, fact ay[unfolded pb])
  show ?thesis unfolding ue ve by (rule ri_nin_imageI, fact ca, fact cb, fact moved(1), fact moved(2), fact moved(3))
qed


section \<open>Name Prefix Mon\<close>

(* Source theory: RI_Name_Prefix_Mon (v1.1.0). Original body follows. *)

text \<open>Refresh the binder before weakening: a public extension can
contain both an old chart name and the old input binder. Neither collision
is forbidden by the original Mon clause.\<close>
lemma ri_nin_prefix_weaken:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and ext: "ri_ctx_extends G J" and fj: "finite (dom J)" and chart: "ri_chart_ok J H c"
  shows "ri_nin_image k J H T (ri_config_class J H T c (RIPNIn a b K P)) (ri_config_class J H T c (RIPNIn a b K Q))"
proof -
  let ?E = "ri_chart_env G H c"
  let ?F = "ri_chart_env J H c"
  have w: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  note fin = ri_world_finite_parts[OF w]
  have fe: "finite (dom ?E)" by (rule ri_chart_env_finite, fact fin(1), fact fin(2))
  have ff: "finite (dom ?F)" by (rule ri_chart_env_finite, fact fj, fact fin(2))
  have ee: "ri_ctx_extends ?E ?F" by (rule ri_chart_public_env_extends, fact ext, fact chart)
  obtain z where zf: "z \<notin> dom ?F" using ri_subst_fresh_decl[OF ff] by (elim exE)
  have ze: "z \<notin> dom ?E" by (rule ri_ctx_extends_absent_small, fact ee, fact zf)
  let ?p = "(atom b \<rightleftharpoons> atom z)"
  have fixenv: "?p \<bullet> ?E = ?E" by (rule ri_name_swap_outer(1), fact fe, fact fin(3), fact bf, fact ze)
  have pz: "?p \<bullet> b = z" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have rr: "ri_root_nwss k (?p \<bullet> (?E(b := Some K))) T (?p \<bullet> P) (?p \<bullet> Q)"
    by (rule ri_root_nwss_name_perm, fact rel, rule ri_name_only_swap)
  have rb: "ri_root_nwss k (?E(z := Some K)) T (?p \<bullet> P) (?p \<bullet> Q)" by (fact rr[unfolded ri_ctx_update_perm fixenv pz])
  have re: "ri_root_nwss k (?F(z := Some K)) T (?p \<bullet> P) (?p \<bullet> Q)"
    by (rule ri_root_nwss_ext, fact rb, rule ri_ctx_update_finite, fact ff, rule ri_ctx_extends_update_same, fact ee)
  have cha: "?F a = Some RINameKind" by (rule ri_ctx_extends_at, fact ee, fact ch)
  have world: "ri_world_wf J H T" by (rule ri_world_ext_public, fact w, fact fj)
  have alpha_p: "RIPNIn a b K P = RIPNIn a z K (?p \<bullet> P)" by (rule ri_nin_typed_alpha, rule ri_root_nwss_typed(1), fact rel, fact ze)
  have alpha_q: "RIPNIn a b K Q = RIPNIn a z K (?p \<bullet> Q)" by (rule ri_nin_typed_alpha, rule ri_root_nwss_typed(2), fact rel, fact ze)
  have ca: "ri_config_rep J H T c (RIPNIn a z K (?p \<bullet> P))" by (rule ri_nin_prefix_rep, fact world, fact chart, fact cha, fact zf, rule ri_root_nwss_typed(1), fact re)
  have cb: "ri_config_rep J H T c (RIPNIn a z K (?p \<bullet> Q))" by (rule ri_nin_prefix_rep, fact world, fact chart, fact cha, fact zf, rule ri_root_nwss_typed(2), fact re)
  show ?thesis unfolding alpha_p alpha_q by (rule ri_nin_imageI, fact ca, fact cb, fact cha, fact zf, fact re)
qed

lemma ri_nin_image_mon:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_nin_image k G H T X Y"
    and dx: "ri_public_extension G H T J X U" and dy: "ri_public_extension G H T J Y V"
  shows "ri_nin_image k J H T U V"
proof -
  from r obtain c a b K P Q where cp: "ri_config_rep G H T c (RIPNIn a b K P)" and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and xx: "X = ri_config_class G H T c (RIPNIn a b K P)" and yy: "Y = ri_config_class G H T c (RIPNIn a b K Q)"
    unfolding ri_nin_image_def by (elim exE conjE)
  have ext: "ri_ctx_extends G J" and fj: "finite (dom J)" using dx unfolding ri_public_extension_def by blast+
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  obtain d where dc: "ri_chart_ok J H d" using ri_chart_exists[OF fj fh] by (elim exE)
  have old: "ri_chart_ok G H d" by (rule ri_chart_public_shrink, fact ext, fact dc)
  have refresh_exists: "\<exists>p. ri_chart_refresh G H T c d p"
    by (rule ri_chart_refresh_exists, fact fh, rule ri_config_rep_chart, fact cp, fact old)
  from refresh_exists obtain p where refresh: "ri_chart_refresh G H T c d p"
    by (elim exE)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d" by (rule ri_chart_refresh_env, fact refresh, rule ri_config_rep_chart, fact cp, fact old)
  have names: "ri_name_only_perm p" by (fact refresh[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  note moved = ri_nin_prefix_transport_body[OF ch bf rel names env]
  let ?A = "RIPNIn (p \<bullet> a) (p \<bullet> b) K (p \<bullet> P)"
  let ?B = "RIPNIn (p \<bullet> a) (p \<bullet> b) K (p \<bullet> Q)"
  have pa: "p \<bullet> RIPNIn a b K P = ?A" by (simp only: ri_proc.perm_simps permute_pure)
  have pb: "p \<bullet> RIPNIn a b K Q = ?B" by (simp only: ri_proc.perm_simps permute_pure)
  have op: "ri_config_orbit G H T c (RIPNIn a b K P) d ?A" unfolding pa[symmetric] by (rule ri_config_refresh_rep, fact cp, fact old, fact refresh)
  have oq: "ri_config_orbit G H T c (RIPNIn a b K Q) d ?B" unfolding pb[symmetric] by (rule ri_config_refresh_rep, fact cq, fact old, fact refresh)
  have ca: "ri_config_rep G H T d ?A" by (rule ri_config_orbit_rep(2), fact op)
  have cb: "ri_config_rep G H T d ?B" by (rule ri_config_orbit_rep(2), fact oq)
  have xa: "X = ri_config_class G H T d ?A" unfolding xx by (rule ri_config_class_eq[THEN iffD2], fact cp, fact ca, fact op)
  have yb: "Y = ri_config_class G H T d ?B" unfolding yy by (rule ri_config_class_eq[THEN iffD2], fact cq, fact cb, fact oq)
  have ax: "ri_public_extension G H T J X (ri_config_class J H T d ?A)" unfolding xa by (rule ri_pack_extension_rep, fact ca, fact ext, fact fj, fact dc)
  have ay: "ri_public_extension G H T J Y (ri_config_class J H T d ?B)" unfolding yb by (rule ri_pack_extension_rep, fact cb, fact ext, fact fj, fact dc)
  have ue: "U = ri_config_class J H T d ?A" by (rule ri_public_extension_unique, fact dx, fact ax)
  have ve: "V = ri_config_class J H T d ?B" by (rule ri_public_extension_unique, fact dy, fact ay)
  show ?thesis unfolding ue ve by (rule ri_nin_prefix_weaken, fact ca, fact moved(1), fact moved(2), fact moved(3), fact ext, fact fj, fact dc)
qed


section \<open>Name Prefix Compatibility\<close>

(* Source theory: RI_Name_Prefix_Compatibility (v1.1.0). Original body follows. *)

text \<open>The candidate includes the greatest NWSS and exactly one
name-input layer. Actual input completions return to the greatest NWSS;
administrative steps preserve the layer. This is not an appeal to the
unproved root soundness or to prefix compatibility itself.\<close>
definition ri_nin_candidate :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family" where
  "ri_nin_candidate k G H T X Y \<longleftrightarrow> ri_nwss_equiv k G H T X Y \<or> ri_nin_image k G H T X Y"

lemma ri_nin_candidate_base:
  "ri_nwss_equiv k G H T X Y \<Longrightarrow> ri_nin_candidate k G H T X Y"
  unfolding ri_nin_candidate_def by (rule disjI1)

lemma ri_nin_candidate_image:
  "ri_nin_image k G H T X Y \<Longrightarrow> ri_nin_candidate k G H T X Y"
  unfolding ri_nin_candidate_def by (rule disjI2)

lemma ri_nin_candidate_image_obligations:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_nin_image k G H T X Y"
  shows "ri_nwss_obligations k (ri_nin_candidate k) G H T X Y"
proof (rule ri_nwss_obligationsI)
  show "ri_nwss_tau_at k (ri_nin_candidate k) G H T X Y" by (rule ri_nin_image_other_actions(1), fact r)
next
  show "ri_nwss_nin_at k (ri_nin_candidate k) G H T X Y"
    by (rule ri_nwss_nin_mono[where R="ri_nwss_equiv k"], erule ri_nin_candidate_base, rule ri_nin_image_nin, fact r)
next
  show "ri_nwss_vin_at k (ri_nin_candidate k) G H T X Y" by (rule ri_nin_image_other_actions(2), fact r)
next
  show "ri_nwss_out_at k (ri_nin_candidate k) G H T X Y" by (rule ri_nin_image_other_actions(3), fact r)
next
  show "ri_nwss_bout_at k (ri_nin_candidate k) G H T X Y" by (rule ri_nin_image_other_actions(4), fact r)
next
  show "ri_nwss_pdis_at (ri_nin_candidate k) G H T X Y"
    unfolding ri_nwss_pdis_at_def
  proof (intro allI impI)
    fix J n K b A B
    assume ge: "G = J(n := Some K)" and dx: "ri_public_discharge J H T n K b X A" and dy: "ri_public_discharge J H T n K b Y B"
    show "ri_nin_candidate k J H T A B" by (rule ri_nin_candidate_image, rule ri_nin_image_pdis, fact r, fact ge, fact dx, fact dy)
  qed
next
  show "ri_nwss_vdis_at (ri_nin_candidate k) G H T X Y"
    unfolding ri_nwss_vdis_at_def
  proof (intro allI impI)
    fix U x D v A B
    assume te: "T = U(x := Some D)" and dx: "ri_value_discharge G H U x D v X A" and dy: "ri_value_discharge G H U x D v Y B"
    show "ri_nin_candidate k G H U A B" by (rule ri_nin_candidate_image, rule ri_nin_image_vdis, fact r, fact te, fact dx, fact dy)
  qed
next
  show "ri_nwss_mon_at (ri_nin_candidate k) G H T X Y"
    unfolding ri_nwss_mon_at_def
  proof (intro allI impI)
    fix J A B
    assume dx: "ri_public_extension G H T J X A" and dy: "ri_public_extension G H T J Y B"
    show "ri_nin_candidate k J H T A B" by (rule ri_nin_candidate_image, rule ri_nin_image_mon, fact r, fact dx, fact dy)
  qed
next
  show "ri_nwss_world_at (ri_nin_candidate k) G H T X Y"
    unfolding ri_nwss_world_at_def
  proof (intro allI impI)
    fix J L f g A B
    assume dx: "ri_world_action G H T J L f g X A" and dy: "ri_world_action G H T J L f g Y B"
    show "ri_nin_candidate k J L T A B" by (rule ri_nin_candidate_image, rule ri_nin_image_world, fact r, fact dx, fact dy)
  qed
qed

theorem ri_nin_candidate_nwss:
  "ri_nwss k (ri_nin_candidate k :: 'd::{fs,ab_group_add} ri_nwss_family)"
proof (rule ri_nwssI[where R="ri_nin_candidate k :: 'd ri_nwss_family" and k=k])
  fix G H T X Y assume r: "ri_nin_candidate k G H T X Y"
  from r show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    unfolding ri_nin_candidate_def by (elim disjE) (blast intro: ri_nwss_equiv_parts(1) ri_nwss_equiv_parts(2) ri_nin_image_carriers)+
next
  fix G H T X Y assume r: "ri_nin_candidate k G H T X Y"
  from r show "ri_nin_candidate k G H T Y X"
    unfolding ri_nin_candidate_def by (elim disjE) (blast intro: ri_nwss_equiv_parts(3) ri_nin_image_sym)+
next
  fix G H T X Y assume r: "ri_nin_candidate k G H T X Y"
  have cases_at: "ri_nwss_equiv k G H T X Y \<or> ri_nin_image k G H T X Y" by (fact r[unfolded ri_nin_candidate_def])
  from cases_at show "ri_nwss_obligations k (ri_nin_candidate k) G H T X Y"
  proof (elim disjE)
    assume b: "ri_nwss_equiv k G H T X Y"
    show ?thesis by (rule ri_nwss_obligations_mono[where R="ri_nwss_equiv k"], erule ri_nin_candidate_base, rule ri_nwss_equiv_parts(4), fact b)
  next
    assume im: "ri_nin_image k G H T X Y"
    show ?thesis by (rule ri_nin_candidate_image_obligations, fact im)
  qed
qed

theorem ri_root_nwss_nin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ch: "G a = Some RINameKind" and nf: "n \<notin> dom G"
    and rel: "ri_root_nwss k (G(n := Some K)) T P Q"
  shows "ri_root_nwss k G T (RIPNIn a n K P) (RIPNIn a n K Q)"
proof -
  let ?c = ri_root_chart
  note wf = ri_root_nwss_typed[OF rel]
  note fin = ri_proc_wf_finite[OF wf(1)]
  have fg: "finite (dom G)" using fin[THEN conjunct1] unfolding ri_scope_dom_update by simp
  have world: "ri_world_wf G Map.empty T" unfolding ri_world_wf_def by (rule conjI, fact fg, rule conjI, simp, fact fin[THEN conjunct2])
  have cha: "ri_chart_env G Map.empty ?c a = Some RINameKind" unfolding ri_root_env by (fact ch)
  have fresh: "n \<notin> dom (ri_chart_env G Map.empty ?c)" unfolding ri_root_env by (fact nf)
  have rb: "ri_root_nwss k ((ri_chart_env G Map.empty ?c)(n := Some K)) T P Q" unfolding ri_root_env by (fact rel)
  have cp: "ri_config_rep G Map.empty T ?c (RIPNIn a n K P)" by (rule ri_nin_prefix_rep, fact world, rule ri_root_chart_ok, fact cha, fact fresh, rule ri_root_nwss_typed(1), fact rb)
  have cq: "ri_config_rep G Map.empty T ?c (RIPNIn a n K Q)" by (rule ri_nin_prefix_rep, fact world, rule ri_root_chart_ok, fact cha, fact fresh, rule ri_root_nwss_typed(2), fact rb)
  have im: "ri_nin_image k G Map.empty T (ri_config_class G Map.empty T ?c (RIPNIn a n K P)) (ri_config_class G Map.empty T ?c (RIPNIn a n K Q))"
    by (rule ri_nin_imageI, fact cp, fact cq, fact cha, fact fresh, fact rb)
  show ?thesis unfolding ri_root_nwss_def ri_root_class_def
    by (rule ri_nwss_equiv_greatest[where R="ri_nin_candidate k"], rule ri_nin_candidate_nwss, rule ri_nin_candidate_image, fact im)
qed

theorem ri_root_soundness_if_four_constructors:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "\<And>J V A B. ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow> ri_root_nwss k J V (RIPRep A) (RIPRep B)"
    and vin_at: "\<And>J V e x D A B. ri_input_dim (J :: 'd ri_nctx) e D \<Longrightarrow> x \<notin> dom V \<Longrightarrow>
      ri_root_nwss k J (V(x := Some D)) A B \<Longrightarrow> ri_root_nwss k J V (RIPVIn e x A) (RIPVIn e x B)"
    and ng_at: "\<And>J V c A B. ri_ncond_wf (J :: 'd ri_nctx) c \<Longrightarrow> ri_root_nwss k J V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPNGuard c A) (RIPNGuard c B)"
    and vg_at: "\<And>J V c A B. ri_vcond_wf V c \<Longrightarrow> ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPVGuard c A) (RIPVGuard c B)"
    and rel: "ri_root_nwss k G T P Q"
  shows "ri_ewbc k G T P Q"
  by (rule ri_root_soundness_if_constructors[where G=G and T=T and P=P and Q=Q and k=k],
      fact rep_at, rule ri_root_nwss_nin, assumption, assumption, assumption,
      fact vin_at, fact ng_at, fact vg_at, fact rel)


theorem ri_root_fa_if_four_constructors_and_pack:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rep_at: "\<And>J V A B. ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow> ri_root_nwss k J V (RIPRep A) (RIPRep B)"
    and vin_at: "\<And>J V e x D A B. ri_input_dim (J :: 'd ri_nctx) e D \<Longrightarrow> x \<notin> dom V \<Longrightarrow>
      ri_root_nwss k J (V(x := Some D)) A B \<Longrightarrow> ri_root_nwss k J V (RIPVIn e x A) (RIPVIn e x B)"
    and ng_at: "\<And>J V c A B. ri_ncond_wf (J :: 'd ri_nctx) c \<Longrightarrow> ri_root_nwss k J V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPNGuard c A) (RIPNGuard c B)"
    and vg_at: "\<And>J V c A B. ri_vcond_wf V c \<Longrightarrow> ri_root_nwss k (J :: 'd ri_nctx) V A B \<Longrightarrow>
      ri_root_nwss k J V (RIPVGuard c A) (RIPVGuard c B)"
    and pack9: "ri_nwss k (ri_pack_candidate k :: 'd ri_nwss_family)"
  shows "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
proof (rule iffI)
  assume ew: "ri_ewbc k G T P Q"
  show "ri_root_nwss k G T P Q" by (rule ri_root_completeness_if_pack, fact pack9, fact ew)
next
  assume r: "ri_root_nwss k G T P Q"
  show "ri_ewbc k G T P Q"
    by (rule ri_root_soundness_if_four_constructors[where G=G and T=T and P=P and Q=Q and k=k],
        fact rep_at, fact vin_at, fact ng_at, fact vg_at, fact r)
qed

end
