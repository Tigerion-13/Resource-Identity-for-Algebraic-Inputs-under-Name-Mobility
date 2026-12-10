theory RI_Discharge_Beta_Value_Residual
  imports RI_Discharge_Beta_Candidate
    RI_Causal_Actual_VSync
    RI_Value_Prefix_Mon
begin

text \<open>Full discharge of an isolated leaf demand with the original payload.
The canonical demand is taken from the actual residual, not from an
assumed presentation of the original primitive.\<close>
lemma ri_rc_a_leaf_receive_exact:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dim: "ri_input_dim G (RILeaf a) D" and xf: "x \<notin> dom T"
    and adm: "ri_value_adm T v D"
    and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
    and edge: "ri_lts k G T (RIPVIn (RILeaf a) x P) (RIADemand delta) X"
    and pay: "ri_demand_assignment G T delta u"
    and vals: "\<forall>i\<in>dom delta. u i = v"
    and actual: "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) u) X Y"
  shows "ri_sc G T Y A"
proof -
  have pw: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_proc_subst_source, fact graph)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], rule ri_proc_subst_target, fact graph)
  from ri_isolated_vin_residual[OF edge dim xf pw] obtain B where w: "ri_vin_residual_at k G T (RIPVIn (RILeaf a) x P) delta B"
    and sc: "ri_sc G (ri_demand_target G T delta) X B" by (elim exE conjE)
  from w obtain f y F C z where eq: "RIPVIn (RILeaf a) x P = RIPVIn f y C"
    and df: "ri_input_dim G f F" and yf: "y \<notin> dom T"
    and inj: "inj_on z (ri_resources k f)" and fresh: "z ` ri_resources k f \<inter> insert y (dom T) = {}"
    and de: "delta = ri_canonical_demand k f z"
    and first: "ri_proc_subst G (T(y := Some F)) G (ri_demand_target G T delta) id
      (RI_X(y := ri_aggregate k f (RI_X \<circ> z))) C B"
    unfolding ri_vin_residual_at_def by (elim exE conjE)
  have fe: "f = RILeaf a" using eq by (simp add: ri_proc.eq_iff)
  have fd: "F = D" by (rule ri_input_dim_unique, fact df[unfolded fe], fact dim)
  have ok: "ri_demand_ok G T delta" by (rule ri_lts_demand_ok, fact edge)
  from ri_demand_full_total[OF ok pay ri_sc_target[OF sc] ft] obtain U where full:
    "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) u) B U" by (elim exE)
  have ysc: "ri_sc G T Y U" by (rule ri_sc_subst, fact sc, fact actual, fact full)
  have receive: "ri_proc_subst G (T(y := Some D)) G T id (RI_X(y := ri_aggregate k (RILeaf a) (u \<circ> z))) C U"
    by (rule ri_canonical_full_receive, fact ok[unfolded de fe], fact first[unfolded de fe fd], fact full[unfolded de fe])
  have rp: "[] \<in> ri_roles (RILeaf a)" by simp
  have im: "ri_mu k (RILeaf a) [] \<in> ri_mu k (RILeaf a) ` ri_roles (RILeaf a)"
    by (rule imageI, fact rp)
  have res: "ri_mu k (RILeaf a) [] \<in> ri_resources k (RILeaf a)"
    by (fact im[unfolded ri_mu_image])
  have mu: "ri_mu k (RILeaf a) [] = {[]}" using res unfolding ri_rc_a_leaf_resources by simp
  have dom: "dom delta = {z {[]}}" unfolding de fe ri_canonical_demand_dom ri_rc_a_leaf_resources by simp
  have vz: "u (z {[]}) = v" using vals unfolding dom by simp
  have agg: "ri_aggregate k (RILeaf a) (u \<circ> z) = v"
    by (simp only: ri_aggregate_def ri_aggregate_Leaf comp_apply mu vz)
  have alpha: "RIPVIn (RILeaf a) x P = RIPVIn (RILeaf a) y ((atom x \<rightleftharpoons> atom y) \<bullet> P)"
    by (rule ri_vin_typed_alpha, fact pw, fact yf)
  have aligned: "RIPVIn (RILeaf a) y C = RIPVIn (RILeaf a) y ((atom x \<rightleftharpoons> atom y) \<bullet> P)"
    by (rule trans, fact eq[symmetric, unfolded fe], fact alpha)
  have body: "(atom x \<rightleftharpoons> atom y) \<bullet> P = C" using aligned by (simp add: ri_proc.eq_iff Abs1_eq)
  have gp: "ri_proc_subst G (T(y := Some D)) G T id (RI_X(y := v)) C A"
    by (fact ri_boundary_receive_refresh(2)[OF graph xf yf adm, unfolded body])
  have same: "U = A" by (rule ri_proc_subst_unique, fact receive[unfolded agg], fact gp)
  show ?thesis by (fact ysc[unfolded same])
qed

text \<open>Only the two outer prefixes can be selected in a primitive of an
actual reduction. The pre-route is functional, so even if the actual leaf
has been rewritten by SC, two distinct provider slots cannot originate
from the single outer provider.\<close>
lemma ri_rc_a_leaf_parallel_residual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dim: "ri_input_dim G (RILeaf a) D" and xf: "x \<notin> dom T"
    and adm: "ri_value_adm T v D"
    and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
    and red: "ri_red k G T (RIPPar (RIPVOut a v) (RIPVIn (RILeaf a) x P)) V"
  shows "ri_sc G T V A"
proof -
  let ?O = "RIPVOut a v :: 'd ri_proc"
  let ?I = "RIPVIn (RILeaf a) x P"
  from ri_red_cert_iff[THEN iffD1, OF red] obtain r where rec: "ri_red_cert k G T (RIPPar ?O ?I) V r" by (elim exE)
  from ri_red_cert_normalize[OF rec] obtain J U L R p c0 q0 where leaf: "ri_red_leaf r = (J,U,L,R,p)"
    unfolding ri_red_routed_exposure_def by (elim exE conjE)
  have tags: "\<forall>(t,i)\<in>set (ri_primitive_slots p). t = RITagVOut \<or> t = RITagVIn"
  proof (rule ballI)
    fix ti assume ti: "ti \<in> set (ri_primitive_slots p)"
    obtain t i where ti_eq: "ti = (t,i)" by (cases ti) auto
    have at: "(t,i) \<in> set (ri_primitive_slots p)" by (fact ti[unfolded ti_eq])
    have mem: "ri_record_prefix_origin r t i \<in> ri_prefix_positions t (RIPPar ?O ?I)"
      by (rule ri_record_prefix_slot_pair(3)[OF rec leaf at])
    show "case ti of (t,i) \<Rightarrow> t = RITagVOut \<or> t = RITagVIn"
      unfolding ti_eq using mem by (auto simp: ri_prefix_positions_par ri_path_prefix_def split: if_splits)
  qed
  from tags obtain e F y C W rs w where pp: "p = RIBPVSync e F y C W rs w" by (cases p) auto
  have leafV: "ri_red_leaf r = (J,U,L,R,RIBPVSync e F y C W rs w)" by (fact leaf[unfolded pp])
  from ri_red_cert_normalize_fixed_leaf[OF rec leafV] obtain c q where
    prim: "ri_prim_cert k J U L R (RIBPVSync e F y C W rs w)" by (elim exE conjE)
  have en: "ri_provider_enum k e rs" using ri_prim_cert_vsync_data[OF prim] by blast
  have sets: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by blast
  have nz: "rs \<noteq> []" using sets ri_resources_nonempty[where k=k and e=e] by auto
  have pos: "0 < length rs" using nz by simp
  have recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # []"
  proof -
    have slot: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e F y C W rs w))" by simp
    have mem: "ri_record_prefix_origin r RITagVIn [RIBRight] \<in> ri_prefix_positions RITagVIn (RIPPar ?O ?I)"
      by (rule ri_record_prefix_slot_pair(3)[OF rec leafV slot])
    show ?thesis using mem by (simp add: ri_prefix_positions_par ri_path_prefix_def)
  qed
  have selected: "(RITagVOut,ri_boundary_slot n) \<in> set (ri_primitive_slots (RIBPVSync e F y C W rs w))" if "n < length rs" for n
    using that by (auto simp: ri_boundary_enum_set)
  have origin: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = [RIBLeft]" if n: "n < length rs" for n
  proof -
    have mem: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) \<in> ri_prefix_positions RITagVOut (RIPPar ?O ?I)"
      by (rule ri_record_prefix_slot_pair(3)[OF rec leafV selected[OF n]])
    show ?thesis using mem by (simp add: ri_prefix_positions_par ri_path_prefix_def)
  qed
  have functional: "ri_route_functional (ri_red_prefix_pre RITagVOut r)"
    by (rule ri_route_bij_parts(3), rule ri_red_prefix_pre_bij, fact rec)
  have point: "([RIBLeft],ri_active_address (ri_red_path r) @ ri_boundary_slot n) \<in> ri_red_prefix_pre RITagVOut r" if n: "n < length rs" for n
    by (fact ri_record_prefix_slot_pair(1)[OF rec leafV selected[OF n], unfolded origin[OF n]])
  have unique: "n = 0" if n: "n < length rs" for n
  proof -
    have eq: "ri_active_address (ri_red_path r) @ ri_boundary_slot n = ri_active_address (ri_red_path r) @ ri_boundary_slot 0"
      by (rule ri_route_functional_at[OF functional point[OF n] point[OF pos]])
    have slot: "ri_boundary_slot n = ri_boundary_slot 0" using eq by simp
    show ?thesis by (rule inj_onD[OF ri_boundary_slot_inj[where A=UNIV] slot], simp_all)
  qed
  have one: "length rs = 1"
  proof (rule ccontr)
    assume ne: "length rs \<noteq> 1"
    have "1 < length rs" using ne pos by arith
    from unique[OF this] show False by simp
  qed
  have idx: "\<forall>n\<in>set [0::nat]. n < length rs" using pos by simp
  have dis: "distinct [0::nat]" by simp
  have nonempty: "[0::nat] \<noteq> []" by simp
  have left: "\<forall>n\<in>set [0::nat]. \<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j"
    using origin[OF pos] by simp
  have right: "\<forall>n<length rs. n \<notin> set [0::nat] \<longrightarrow> (\<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j)"
  proof (intro allI impI)
    fix n
    assume bound: "n < length rs" and outside: "n \<notin> set [0::nat]"
    have zero: "n = 0" by (rule unique[OF bound])
    have impossible: False using outside unfolding zero by simp
    show "\<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j"
      by (rule FalseE[OF impossible])
  qed
  from ri_causal_record_fresh_coordinates[OF rec leafV] obtain z where inj: "inj_on z (ri_resources k e)" and fresh: "z ` ri_resources k e \<inter> insert y (dom U) = {}" by (elim exE conjE)
  let ?delta = "ri_demand_restrict (ri_canonical_demand k e z) (z ` set (map ((!) rs) [0]))"
  let ?zs = "map z (map ((!) rs) [0])"
  have assembled: "\<exists>nu F0 C0 B Y0 Y Z d M ps q.
    ri_demand_ok G T ?delta \<and> ri_demand_assignment G T ?delta nu \<and>
    distinct ?zs \<and> set ?zs = dom ?delta \<and> dom ?delta \<noteq> {} \<and>
    ri_boundary_cuts G T ?O (ri_cpar_left_paths (ri_cpar_vsync_sources r [0])) F0 \<and>
    ri_sc G T ?O (RIPPar (ri_demand_providers ?delta nu ?zs) F0) \<and>
    (\<forall>n\<in>set [0]. ri_public_output_at ?O
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)))
      (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (w (rs ! n)))) \<and>
    ri_all_sc_route G T (RIPPar F0 ?I) Z d M \<and>
    ri_act_wf G T C0 J U \<and> ri_active_address C0 = ri_active_address (ri_red_path r) \<and>
    distinct ps \<and> set ps = ri_all_positions F0 \<and>
    (\<forall>B. ri_proc_wf J U B \<longrightarrow> ri_all_cuts G T (ri_act_plug (ri_red_path r) B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C0 B)) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    ri_lts k G T ?I (RIADemand ?delta) B \<and>
    ri_proc_subst G (ri_demand_target G T ?delta) G T id (ri_demand_subst (dom ?delta) (w \<circ> inv_into (ri_resources k e) z)) B Y0 \<and>
    ri_proc_subst G (ri_demand_target G T ?delta) G T id (ri_demand_subst (dom ?delta) nu) B Y \<and>
    ri_sc G T Y Y0 \<and> ri_sc G T Y0 (ri_act_plug C0 W) \<and>
    ri_sc G T (RIPPar F0 Y) V"
    by (rule ri_cpar_record_vsync_localized_demand_recombined[OF rec leafV idx dis nonempty recv left right inj fresh]; (rule reflexive | rule refl))
  from assembled obtain nu F0 B Y where pay: "ri_demand_assignment G T ?delta nu"
    and ids: "set ?zs = dom ?delta"
    and cuts: "ri_boundary_cuts G T ?O (ri_cpar_left_paths (ri_cpar_vsync_sources r [0])) F0"
    and outputs: "\<forall>n\<in>set [0]. ri_public_output_at ?O
       (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
       (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (w (rs ! n)))"
    and edge: "ri_lts k G T ?I (RIADemand ?delta) B"
    and actual: "ri_proc_subst G (ri_demand_target G T ?delta) G T id (ri_demand_subst (dom ?delta) nu) B Y"
    and terminal: "ri_sc G T (RIPPar F0 Y) V"
    by (elim exE conjE) 
  have vv: "nu (z (rs ! 0)) = v" using outputs by (simp add: origin[OF pos])
  have dom: "dom ?delta = {z (rs ! 0)}" using ids by simp
  have vals: "\<forall>i\<in>dom ?delta. nu i = v" unfolding dom using vv by simp
  have ya: "ri_sc G T Y A" by (rule ri_rc_a_leaf_receive_exact[OF dim xf adm graph edge pay vals actual])
  have source: "ri_cpar_vsync_sources r [0] = map (\<lambda>n. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)) [0]"
    unfolding ri_cpar_vsync_sources_def ri_cpar_vsync_slots_def
    by (simp add: map_map comp_def ri_record_provider_origin_exact[OF rec])
  have paths: "ri_cpar_left_paths (ri_cpar_vsync_sources r [0]) = [[]]"
    unfolding source by (simp add: ri_cpar_left_paths_def origin[OF pos])
  have sw: "ri_proc_wf G T (RIPPar ?O ?I)" by (rule ri_red_source, fact red)
  have ow: "ri_proc_wf G T ?O" by (rule ri_completion_wf_par_components[OF sw, THEN conjunct1])
  note fin = ri_proc_wf_finite[OF ow]
  have zw: "ri_proc_wf G T (RIPZero :: 'd ri_proc)" by (rule ri_proc_wf.WFZero, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  have cut0: "ri_boundary_cuts G T ?O [[]] RIPZero"
    by (rule ri_boundary_cuts.BCCons, rule ri_boundary_cut_root, fact ow, rule ri_boundary_cuts.BCNil, fact zw)
  have zero: "F0 = RIPZero" by (rule ri_boundary_cuts_unique, fact cuts[unfolded paths], fact cut0)
  have yw: "ri_proc_wf G T Y" by (rule ri_proc_subst_target, fact actual)
  have unit: "ri_sc G T (RIPPar RIPZero Y) Y"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact zw, fact yw, rule ri_sc_par_unit, fact yw)
  show ?thesis by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact terminal[unfolded zero], rule ri_sc.SCTrans, fact unit, fact ya)
qed

lemma ri_rc_a_vbeta_residual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes xf: "x \<notin> dom T" and df: "d \<notin> dom G"
    and adm: "ri_value_adm T v D"
    and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
    and red: "ri_red k G T (ri_rc_a_vbeta d D v x P) V"
  shows "ri_sc G T V A"
proof -
  let ?J = "G(d := Some (RIValueKind D))"
  let ?O = "RIPVOut d v :: 'd ri_proc"
  let ?I = "RIPVIn (RILeaf d) x P"
  have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
  note fin = ri_proc_wf_finite[OF aw]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact fg)
  have ext: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact df)
  have dim: "ri_input_dim ?J (RILeaf d) D" by (rule ri_input_dim.Leaf, simp)
  have g: "ri_proc_subst ?J (T(x := Some D)) ?J T id (RI_X(x := v)) P A"
    by (rule ri_value_receive_weaken, fact graph, fact fj, fact ft, fact ext,
        simp add: ri_ctx_extends_def, fact xf, fact adm)
  have ow: "ri_proc_wf ?J T ?O" by (rule ri_proc_wf.WFVOut, fact fj, fact ft, simp, fact adm)
  have iw: "ri_proc_wf ?J T ?I" by (rule ri_proc_wf.WFVIn, fact fj, fact ft, fact dim, fact xf, rule ri_proc_subst_source, fact g)
  have bw: "ri_proc_wf ?J T (RIPPar ?O ?I)" by (rule ri_proc_wf.WFPar, fact fj, fact ft, fact ow, fact iw)
  have own: "ri_owner_extract G T d (RIValueKind D) (ri_rc_a_vbeta d D v x P) (RIPPar ?O ?I)"
    unfolding ri_rc_a_vbeta_def by (rule ri_owner_extract.OEHere, fact df, fact bw)
  from ri_owner_red_transport_at[OF ri_owner_red_transport_all[OF red] own]
  obtain B where step: "ri_red k ?J T (RIPPar ?O ?I) B" and outer: "ri_sc G T V (RIPNew d (RIValueKind D) B)"
    by (elim exE conjE)
  have ba: "ri_sc ?J T B A" by (rule ri_rc_a_leaf_parallel_residual[OF dim xf adm g step])
  have wrap: "ri_sc G T (RIPNew d (RIValueKind D) B) (RIPNew d (RIValueKind D) A)"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact df, fact ba)
  show ?thesis by (rule ri_sc.SCTrans, fact outer, rule ri_sc.SCTrans, fact wrap, rule ri_sc_vacuous_new, fact aw, fact df)
qed

lemma ri_rc_a_value_witness_residual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes w: "ri_rc_a_value_witness G T U A" and red: "ri_red k G T U V"
  shows "ri_sc G T V A"
proof -
  from w obtain d D v x P where u: "U = ri_rc_a_vbeta d D v x P"
    and xf: "x \<notin> dom T" and df: "d \<notin> dom G" and adm: "ri_value_adm T v D"
    and g: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
    unfolding ri_rc_a_value_witness_def by (elim exE conjE)
  show ?thesis by (rule ri_rc_a_vbeta_residual[OF xf df adm g red[unfolded u]])
qed

end
