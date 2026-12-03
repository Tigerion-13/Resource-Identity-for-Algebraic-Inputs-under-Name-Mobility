theory RI_NIn_Name_Weakening
  imports RI_NWSS_Seal_VIn_Field
begin

text \<open>Keep the actual input binder fixed. Unlike demand weakening,
name input changes the name context, so the two added coordinates must
be distinct. A finite avoidance set is used only internally.\<close>
lemma ri_nin_label_swap_fixed:
  fixes G :: "'d::fs ri_nctx"
  assumes lab: "ri_action_wf G T (RIANIn a b L)"
    and ef: "e \<notin> dom (G(b := Some L))"
    and nf: "n \<notin> dom (G(b := Some L))"
  shows "ri_action_move (atom e \<rightleftharpoons> atom n) (RIANIn a b L) = RIANIn a b L"
proof -
  have decl: "G a = Some RINameKind" by (fact lab[unfolded ri_action_wf.simps, THEN conjunct1])
  have ad: "a \<in> dom G" by (rule domI, fact decl)
  have ae: "a \<noteq> e" and an: "a \<noteq> n" using ad ef nf unfolding ri_scope_dom_update by auto+
  have be: "b \<noteq> e" and bn: "b \<noteq> n" using ef nf unfolding ri_scope_dom_update by auto+
  note pa = ri_public_name_swap_fixed[OF ae an]
  note pb = ri_public_name_swap_fixed[OF be bn]
  show ?thesis by (simp only: ri_action_move.simps pa pb)
qed

lemma ri_lts_nin_weaken_one:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_lts k G T P (RIANIn a b L) Q" and nf: "n \<notin> dom G" and nb: "n \<noteq> b"
  shows "ri_lts k (G(n := Some K)) T P (RIANIn a b L) Q"
proof -
  have ext_at: "ri_nin_finite_extension k G T P a b L Q" by (rule ri_lts_nin_finite_extension_aux, fact st, rule refl)
  from ext_at obtain F where fin: "finite F" and sub: "insert b (dom G) \<subseteq> F"
    and all_at: "\<forall>e M. e \<notin> F \<longrightarrow> ri_lts k (G(e := Some M)) T P (RIANIn a b L) Q"
    unfolding ri_nin_finite_extension_def by (elim exE conjE)
  have fin_atoms: "finite (atom ` (insert n F))" using fin by simp
  obtain e :: ri_name where outside_at: "atom e \<notin> atom ` (insert n F)" by (rule obtain_at_base[OF fin_atoms])
  have eF: "e \<notin> F" using outside_at by auto
  have ef: "e \<notin> dom G" and eb: "e \<noteq> b" using sub eF by auto+
  have child: "ri_lts k (G(e := Some K)) T P (RIANIn a b L) Q" using all_at eF by blast
  let ?p = "(atom e \<rightleftharpoons> atom n)"
  let ?J = "G(b := Some L)"
  note pw = ri_lts_source[OF st]
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps]
  note fin_at = ri_proc_wf_finite[OF pw]
  note fixed_at = ri_name_swap_outer[OF fin_at[THEN conjunct1] fin_at[THEN conjunct2] ef nf]
  have pe: "?p \<bullet> e = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env_eq: "?p \<bullet> (G(e := Some K)) = G(n := Some K)" by (simp only: ri_ctx_update_perm fixed_at(1) pe)
  have ef_big: "e \<notin> dom ?J" using ef eb unfolding ri_scope_dom_update by auto
  have nf_big: "n \<notin> dom ?J" using nf nb unfolding ri_scope_dom_update by auto
  have pfix: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, fact pw, fact ef, fact nf)
  have qfix: "?p \<bullet> Q = Q" by (rule ri_name_swap_proc_fixed, fact qw, fact ef_big, fact nf_big)
  have lfix: "ri_action_move ?p (RIANIn a b L) = RIANIn a b L"
    by (fact ri_nin_label_swap_fixed[OF ri_lts_label[OF st] ef_big nf_big])
  have moved: "ri_lts k (?p \<bullet> (G(e := Some K))) (?p \<bullet> T) (?p \<bullet> P)
      (ri_action_move ?p (RIANIn a b L)) (?p \<bullet> Q)" by (rule ri_lts_move_forward, fact child)
  show ?thesis by (fact moved[unfolded env_eq fixed_at(2) pfix qfix lfix])
qed

lemma ri_nin_rebuild_par:
  fixes G :: "'d::fs ri_nctx"
  assumes st: "ri_lts k G T P (RIANIn a b L) Q" and rw: "ri_proc_wf G T R"
  shows "ri_lts k G T (RIPPar P R) (RIANIn a b L) (RIPPar Q R)"
proof -
  note lab = ri_lts_label[OF st]
  note fr = ri_action_par_fresh[OF lab rw]
  have bf: "b \<notin> dom G" by (fact lab[unfolded ri_action_wf.simps, THEN conjunct2])
  have src: "ri_proc_wf G T (RIPPar P R)" by (rule ri_demand_par_wf, rule ri_lts_source, fact st, fact rw)
  have tgt: "ri_proc_wf (G(b := Some L)) T (RIPPar Q R)"
    by (rule ri_demand_par_wf, fact ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps],
        rule ri_owner_weaken_one, fact rw, fact bf)
  have form: "ri_lts_ok G T (RIPPar P R) (RIANIn a b L) (RIPPar Q R)"
    unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps by (rule conjI, fact src, rule conjI, fact lab, fact tgt)
  show ?thesis by (rule ri_lts.LPar, fact st, fact rw, fact fr[THEN conjunct1], fact fr[THEN conjunct2], fact form)
qed

lemma ri_nin_rebuild_cong:
  assumes pre_at: "ri_sc G T P P'" and st: "ri_lts k G T P' (RIANIn a b L) Q'"
    and post_at: "ri_sc (G(b := Some L)) T Q' Q"
  shows "ri_lts k G T P (RIANIn a b L) Q"
proof -
  have form: "ri_lts_ok G T P (RIANIn a b L) Q"
    unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, rule ri_sc_source, fact pre_at, rule conjI, rule ri_lts_label, fact st, rule ri_sc_target, fact post_at)
  show ?thesis by (rule ri_lts.LCong, fact pre_at, fact st,
      unfold ri_action_nctx.simps ri_action_vctx.simps, fact post_at, fact form)
qed

lemma ri_nin_rebuild_res:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G" and lab: "ri_action_wf G T (RIANIn a b L)"
    and nb: "n \<noteq> b" and st: "ri_lts k (G(n := Some K)) T P (RIANIn a b L) Q"
  shows "ri_lts k G T (RIPNew n K P) (RIANIn a b L) (RIPNew n K Q)"
proof -
  have src: "ri_proc_wf G T (RIPNew n K P)" by (rule ri_owner_close_wf, fact nf, rule ri_lts_source, fact st)
  note fin_at = ri_proc_wf_finite[OF src]
  have decl: "G a = Some RINameKind" by (fact lab[unfolded ri_action_wf.simps, THEN conjunct1])
  have ad: "a \<in> dom G" by (rule domI, fact decl)
  have na: "n \<noteq> a" using nf ad by auto
  have avoid: "n \<notin> ri_action_names (RIANIn a b L)" using na nb by simp
  have nf_big: "n \<notin> dom (G(b := Some L))" using nf nb unfolding ri_scope_dom_update by auto
  have env_eq: "(G(n := Some K))(b := Some L) = (G(b := Some L))(n := Some K)" by (rule ri_sc_update_comm, fact nb)
  note qw = ri_lts_subject[OF st, unfolded ri_action_nctx.simps ri_action_vctx.simps env_eq]
  have tgt: "ri_proc_wf (G(b := Some L)) T (RIPNew n K Q)" by (rule ri_owner_close_wf, fact nf_big, fact qw)
  have form: "ri_lts_ok G T (RIPNew n K P) (RIANIn a b L) (RIPNew n K Q)"
    unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps by (rule conjI, fact src, rule conjI, fact lab, fact tgt)
  show ?thesis by (rule ri_lts.LRes, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact nf, fact st, fact avoid, fact form)
qed

end
