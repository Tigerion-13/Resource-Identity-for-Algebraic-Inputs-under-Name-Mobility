theory RI_RC_B_Owner_Trace
  imports RI_RC_B_Normal_Owner
begin

text \<open>Reflect the given record, rather than forgetting it and
  invoking existence of an unrelated reduction. The reclosure is at
  the original target. Live extraction uses the verified owner SC
  transport; the vacuous case keeps the actual primitive and weakens.
  The core relation retains the entire local primitive package up to
  explicit coordinate moves and local name-interface extension.\<close>
lemma ri_rc_b_owner_record_fresh:
  fixes G :: "'d::fs ri_nctx"
  assumes edge: "ri_red_cert k G T P Q r" and leaf_at: "ri_red_leaf r = (H,U,L,R,p)"
    and own: "ri_owner_extract G T a K P A"
    and fresh: "a \<notin> dom H" and avoid: "a \<notin> ri_rc_b_name_avoid p"
    and protect: "F \<subseteq> dom G"
  shows "\<exists>B s. ri_red_cert k (G(a := Some K)) T A B s \<and>
    ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf s) \<and> ri_sc G T (RIPNew a K B) Q"
proof (cases "a \<in> ri_proc_names A")
  case True
  from ri_red_cert_joint_normalize_fixed_leaf[OF edge leaf_at] obtain c d where
    ctx: "ri_act_wf G T (ri_red_path r) H U" and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)" by (elim exE conjE)
  from ri_owner_extract_sc_transport[OF ri_sc_route_forget[OF pre] own True] obtain D where
    ext_at: "ri_owner_extract G T a K (ri_act_plug (ri_red_path r) L) D" and ad: "ri_sc (G(a := Some K)) T A D" by (elim exE conjE)
  from ri_rc_b_normal_owner[OF ctx prim ext_at fresh avoid protect] obtain B s where
    db: "ri_red_cert k (G(a := Some K)) T D B s" and core: "ri_rc_b_leaf_core F (H,U,L,R,p) (ri_red_leaf s)"
    and reclose: "ri_sc G T (RIPNew a K B) (ri_act_plug (ri_red_path r) R)" by (elim exE conjE)
  from ri_rc_b_record_pre[OF ad db] obtain t where child: "ri_red_cert k (G(a := Some K)) T A B t" and same: "ri_red_leaf t = ri_red_leaf s" by (elim exE conjE)
  have core_at: "ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf t)" unfolding leaf_at same by (fact core)
  have end_at: "ri_sc G T (RIPNew a K B) Q" by (rule ri_sc.SCTrans, fact reclose, rule ri_sc_route_forget, fact post)
  show ?thesis by (rule exI[where x=B], rule exI[where x=t], rule conjI, fact child, rule conjI, fact core_at, fact end_at)
next
  case False
  have nf: "a \<notin> dom G" by (rule ri_owner_extract_fresh, fact own)
  have pw: "ri_proc_wf G T P" by (rule ri_owner_extract_source, fact own)
  note fin = ri_proc_wf_finite[OF pw]
  have ext: "ri_ctx_extends G (G(a := Some K))" by (rule ri_ctx_fresh_extend, fact nf)
  have small: "ri_sc G T A P" by (rule ri_sc.SCSym, rule ri_owner_extract_vacuous(2), fact own, fact False)
  have pre: "ri_sc (G(a := Some K)) T A P" by (rule ri_sc_weaken, fact small, rule ri_ctx_update_finite, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact ext, simp add: ri_ctx_extends_def)
  from ri_rc_b_record_weaken[OF edge leaf_at fresh avoid, where K=K] obtain s where
    step_at: "ri_red_cert k (G(a := Some K)) T P Q s" and data_at: "ri_red_leaf s = (H(a := Some K),U,L,R,p)" by (elim exE conjE)
  from ri_rc_b_record_pre[OF pre step_at] obtain t where child: "ri_red_cert k (G(a := Some K)) T A Q t" and same: "ri_red_leaf t = ri_red_leaf s" by (elim exE conjE)
  have core: "ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf t)" unfolding leaf_at same data_at
    by (rule ri_rc_b_leaf_core.CoreWeak, rule ri_ctx_fresh_extend, fact fresh)
  have end_at: "ri_sc G T (RIPNew a K Q) Q" by (rule ri_sc_vacuous_new, rule ri_red_subject, rule ri_red_cert_forget, fact edge, fact nf)
  show ?thesis by (rule exI[where x=Q], rule exI[where x=t], rule conjI, fact child, rule conjI, fact core, fact end_at)
qed

theorem ri_rc_b_owner_record:
  fixes G :: "'d::fs ri_nctx"
  assumes edge: "ri_red_cert k G T P Q r" and own: "ri_owner_extract G T a K P A"
    and protect: "F \<subseteq> dom G"
  shows "\<exists>B s. ri_red_cert k (G(a := Some K)) T A B s \<and>
    ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf s) \<and> ri_sc G T (RIPNew a K B) Q"
proof -
  obtain H U L R p where leaf_at: "ri_red_leaf r = (H,U,L,R,p)" by (metis prod.exhaust)
  have ctx: "ri_act_wf G T (ri_red_path r) H U"
    using ri_red_cert_joint_normalize_fixed_leaf[OF edge leaf_at] by blast
  note fin = ri_act_outer_finite[OF ctx]
  have fh: "finite (dom H)" by (rule ri_act_hole_finite[THEN conjunct1], fact ctx)
  have finite_big: "finite (atom ` (dom H \<union> ri_rc_b_name_avoid p))"
    using fh ri_rc_b_name_avoid_finite[where p=p] by simp
  obtain b :: ri_name where outside_at: "atom b \<notin> atom ` (dom H \<union> ri_rc_b_name_avoid p)" by (rule obtain_at_base[OF finite_big])
  have bh: "b \<notin> dom H" and ba: "b \<notin> ri_rc_b_name_avoid p" using outside_at by auto+
  have bg: "b \<notin> dom G" using bh ri_ctx_extension_domain[OF ri_act_name_extension[OF ctx]] by blast
  have nf: "a \<notin> dom G" by (rule ri_owner_extract_fresh, fact own)
  let ?q = "(atom a \<rightleftharpoons> atom b)"
  note fixed = ri_name_swap_outer[OF fin[THEN conjunct1] fin[THEN conjunct2] nf bg]
  have pb: "?q \<bullet> a = b" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have ib_mid: "(- ?q) \<bullet> (?q \<bullet> a) = a" by (rule permute_minus_cancel)
  have ib: "(- ?q) \<bullet> b = a" by (fact ib_mid[unfolded pb])
  have ig_mid: "(- ?q) \<bullet> (?q \<bullet> G) = G" by (rule permute_minus_cancel)
  have ig: "(- ?q) \<bullet> G = G" by (fact ig_mid[unfolded fixed(1)])
  have it_mid: "(- ?q) \<bullet> (?q \<bullet> T) = T" by (rule permute_minus_cancel)
  have it: "(- ?q) \<bullet> T = T" by (fact it_mid[unfolded fixed(2)])
  have own_b: "ri_owner_extract G T b K P (?q \<bullet> A)" by (rule ri_owner_extract_refresh[OF own bg])
  from ri_rc_b_owner_record_fresh[OF edge leaf_at own_b bh ba protect] obtain B s where
    step_at: "ri_red_cert k (G(b := Some K)) T (?q \<bullet> A) B s"
    and core: "ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf s)" and end_at: "ri_sc G T (RIPNew b K B) Q" by (elim exE conjE)
  from ri_rc_b_record_perm[OF step_at, where q="- ?q"] obtain t where
    moved: "ri_red_cert k ((- ?q) \<bullet> (G(b := Some K))) ((- ?q) \<bullet> T) ((- ?q) \<bullet> (?q \<bullet> A)) ((- ?q) \<bullet> B) t"
    and data_at: "ri_red_leaf t = ri_rc_b_move_leaf (- ?q) (ri_red_leaf s)" by (elim exE conjE)
  have env_at: "(- ?q) \<bullet> (G(b := Some K)) = G(a := Some K)" by (simp only: ri_ctx_update_perm ig ib)
  have child: "ri_red_cert k (G(a := Some K)) T A ((- ?q) \<bullet> B) t" by (fact moved[unfolded env_at it permute_minus_cancel])
  have protects: "\<forall>x\<in>F. (- ?q) \<bullet> x = x"
  proof (rule ballI)
    fix x assume mem: "x \<in> F"
    have xg: "x \<in> dom G" using mem protect by blast
    have ax: "atom a \<noteq> atom x" and bx: "atom b \<noteq> atom x" using xg nf bg by auto+
    have fix_x: "?q \<bullet> x = x" by (rule ri_swap_fix_atom, fact ax, fact bx)
    have undo: "(- ?q) \<bullet> (?q \<bullet> x) = x" by (rule permute_minus_cancel)
    show "(- ?q) \<bullet> x = x" by (fact undo[unfolded fix_x])
  qed
  have core_step: "ri_rc_b_leaf_core F (ri_red_leaf s) (ri_red_leaf t)" unfolding data_at
    by (rule ri_rc_b_leaf_core.CorePerm, rule ri_name_only_inverse, rule ri_name_only_swap, fact protects)
  have core_at: "ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf t)" by (rule ri_rc_b_leaf_core.CoreTrans[OF core core_step])
  have qw: "ri_proc_wf G T Q" by (rule ri_red_subject, rule ri_red_cert_forget, fact edge)
  have fq: "?q \<bullet> Q = Q" by (rule ri_name_swap_proc_fixed[OF qw nf bg])
  have iq_mid: "(- ?q) \<bullet> (?q \<bullet> Q) = Q" by (rule permute_minus_cancel)
  have iq: "(- ?q) \<bullet> Q = Q" by (fact iq_mid[unfolded fq])
  have new_eq: "(- ?q) \<bullet> RIPNew b K B = RIPNew a K ((- ?q) \<bullet> B)" by (simp only: ri_proc.perm_simps permute_pure ib)
  have end_moved: "ri_sc ((- ?q) \<bullet> G) ((- ?q) \<bullet> T) ((- ?q) \<bullet> RIPNew b K B) ((- ?q) \<bullet> Q)"
    by (rule ri_sc_perm_forward, fact end_at)
  have end_final: "ri_sc G T (RIPNew a K ((- ?q) \<bullet> B)) Q" by (fact end_moved[unfolded ig it new_eq iq])
  show ?thesis by (rule exI[where x="(- ?q) \<bullet> B"], rule exI[where x=t], rule conjI, fact child, rule conjI, fact core_at, fact end_final)
qed

lemma ri_rc_b_open_record_step:
  assumes nf: "a \<notin> dom G" and pre: "ri_sc G T (RIPNew a K A) P" and edge: "ri_red_cert k G T P Q r"
    and protect: "F \<subseteq> dom G"
  shows "\<exists>B s. ri_red_cert k (G(a := Some K)) T A B s \<and>
    ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf s) \<and> ri_sc G T (RIPNew a K B) Q"
proof -
  from ri_rc_b_record_pre[OF pre edge] obtain t where e: "ri_red_cert k G T (RIPNew a K A) Q t" and same: "ri_red_leaf t = ri_red_leaf r" by (elim exE conjE)
  have aw: "ri_proc_wf (G(a := Some K)) T A" by (rule ri_boundary_wf_new_body, rule ri_sc_source, fact pre, fact nf)
  have own: "ri_owner_extract G T a K (RIPNew a K A) A" by (rule ri_owner_extract.OEHere, fact nf, fact aw)
  show ?thesis by (fact ri_rc_b_owner_record[OF e own protect, unfolded same])
qed

text \<open>Every edge of the supplied outer record list has a corresponding
  opened edge. The actual outer endpoint is retained even when the
  opening coordinate becomes vacuous. No red-star-to-record conversion
  is used inside the induction.\<close>
theorem ri_rc_b_open_record_path:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "a \<notin> dom G" and pre: "ri_sc G T (RIPNew a K A) Start"
    and run: "ri_rc_b_record_path k G T Start rs V"
    and protect: "F \<subseteq> dom G"
  shows "\<exists>B ss. ri_rc_b_record_path k (G(a := Some K)) T A ss B \<and>
    list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf rs) (map ri_red_leaf ss) \<and>
    ri_sc G T (RIPNew a K B) V"
  using run
proof (induction rule: ri_rc_b_record_path.induct)
  case PathNil
  show ?case by (rule exI[where x=A], rule exI[where x="[]"], rule conjI, rule ri_rc_b_record_path.PathNil, rule conjI, simp, fact pre)
next
  case (PathSnoc rs Q V r)
  from PathSnoc.IH obtain B ss where path_at: "ri_rc_b_record_path k (G(a := Some K)) T A ss B"
    and cores: "list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf rs) (map ri_red_leaf ss)"
    and sc_at: "ri_sc G T (RIPNew a K B) Q" by (elim exE conjE)
  from ri_rc_b_open_record_step[OF nf sc_at PathSnoc.hyps(2) protect] obtain C s where
    step_at: "ri_red_cert k (G(a := Some K)) T B C s"
    and core_at: "ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf s)" and end_at: "ri_sc G T (RIPNew a K C) V" by (elim exE conjE)
  have path_full: "ri_rc_b_record_path k (G(a := Some K)) T A (ss @ [s]) C" by (rule ri_rc_b_record_path.PathSnoc[OF path_at step_at])
  have cores_full: "list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf (rs @ [r])) (map ri_red_leaf (ss @ [s]))"
    using cores core_at by (simp add: list_all2_appendI)
  show ?case by (rule exI[where x=C], rule exI[where x="ss @ [s]"], rule conjI, fact path_full, rule conjI, fact cores_full, fact end_at)
qed

end
