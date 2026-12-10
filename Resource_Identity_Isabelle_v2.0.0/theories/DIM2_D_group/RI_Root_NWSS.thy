theory RI_Root_NWSS
  imports RI_NWSS_Composition
    RI_NWSS_Barb_Preservation
    RI_Weak_Contextual_Equivalence
begin

text \<open>Empty-handle pullback of the greatest semantic NWSS. A fixed
chart is only a representative at the empty handle domain; no canonical
chart is chosen at a nonempty world.\<close>
definition ri_root_chart :: ri_chart where
  "ri_root_chart = (\<lambda>_. undefined)"

lemma ri_root_chart_ok [simp]: "ri_chart_ok G Map.empty c"
  unfolding ri_chart_ok_def by simp

lemma ri_root_env [simp]: "ri_chart_env G Map.empty c = G"
proof (rule ext)
  fix a
  show "ri_chart_env G Map.empty c a = G a"
    unfolding ri_chart_env_def dom_def by auto
qed

lemma ri_root_rep_iff [simp]:
  "ri_config_rep G Map.empty T c P \<longleftrightarrow> ri_proc_wf G T P"
proof (rule iffI)
  assume rep: "ri_config_rep G Map.empty T c P"
  from ri_config_rep_proc[OF rep] show "ri_proc_wf G T P" by simp
next
  assume wf: "ri_proc_wf G T P"
  note fin = ri_proc_wf_finite[OF wf]
  show "ri_config_rep G Map.empty T c P"
    unfolding ri_config_rep_def ri_world_wf_def using wf fin by simp
qed

lemma ri_root_carrier_rep:
  assumes car: "ri_config_class G Map.empty T c P \<in> ri_config_carrier G Map.empty T"
  shows "ri_proc_wf G T P"
proof -
  from car obtain d Q where dq: "ri_config_rep G Map.empty T d Q"
    and eq: "ri_config_class G Map.empty T c P = ri_config_class G Map.empty T d Q"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have refl_at: "ri_config_orbit G Map.empty T d Q d Q" by (rule ri_config_orbit_refl, fact dq)
  have mem: "(d,Q) \<in> ri_config_class G Map.empty T d Q"
    unfolding ri_config_class_def using refl_at by simp
  have mem': "(d,Q) \<in> ri_config_class G Map.empty T c P" unfolding eq by (fact mem)
  have orb: "ri_config_orbit G Map.empty T c P d Q" using mem' unfolding ri_config_class_def by simp
  have cp: "ri_config_rep G Map.empty T c P" by (rule ri_config_orbit_rep(1), fact orb)
  show ?thesis by (rule ri_root_rep_iff[THEN iffD1], fact cp)
qed

lemma ri_root_orbit_iff:
  assumes p: "ri_proc_wf G T P" and q: "ri_proc_wf G T Q"
  shows "ri_config_orbit G Map.empty T c P d Q \<longleftrightarrow> ri_sc G T P Q"
proof (rule iffI)
  assume orb: "ri_config_orbit G Map.empty T c P d Q"
  from orb obtain pi where refresh: "ri_chart_refresh G Map.empty T c d pi"
    and sc_at: "ri_sc (ri_chart_env G Map.empty d) T (pi \<bullet> P) Q" unfolding ri_config_orbit_def by (elim conjE exE)
  have fixes_at: "ri_base_fixes pi G T" by (fact refresh[unfolded ri_chart_refresh_def, THEN conjunct1])
  have pp: "pi \<bullet> P = P" by (rule ri_base_proc_fixed, fact fixes_at, fact p)
  show "ri_sc G T P Q" by (fact sc_at[unfolded ri_root_env pp])
next
  assume sc_at: "ri_sc G T P Q"
  have cp: "ri_config_rep G Map.empty T c P" by (rule ri_root_rep_iff[THEN iffD2], fact p)
  have dq: "ri_config_rep G Map.empty T d Q" by (rule ri_root_rep_iff[THEN iffD2], fact q)
  have refresh: "ri_chart_refresh G Map.empty T c d 0"
    unfolding ri_chart_refresh_def by (simp add: ri_base_fixes_zero ri_name_only_zero)
  have moved: "ri_sc (ri_chart_env G Map.empty d) T (0 \<bullet> P) Q"
    unfolding ri_root_env permute_zero by (fact sc_at)
  show "ri_config_orbit G Map.empty T c P d Q" unfolding ri_config_orbit_def
    by (rule conjI, fact cp, rule conjI, fact dq, rule exI[where x=0], rule conjI, fact refresh, fact moved)
qed

lemma ri_root_class_exact:
  assumes p: "ri_proc_wf G T P" and q: "ri_proc_wf G T Q"
  shows "ri_config_class G Map.empty T c P = ri_config_class G Map.empty T d Q \<longleftrightarrow> ri_sc G T P Q"
proof -
  have cp: "ri_config_rep G Map.empty T c P" by (rule ri_root_rep_iff[THEN iffD2], fact p)
  have dq: "ri_config_rep G Map.empty T d Q" by (rule ri_root_rep_iff[THEN iffD2], fact q)
  have eq: "ri_config_class G Map.empty T c P = ri_config_class G Map.empty T d Q \<longleftrightarrow> ri_config_orbit G Map.empty T c P d Q"
    by (rule ri_config_class_eq, fact cp, fact dq)
  have orb: "ri_config_orbit G Map.empty T c P d Q \<longleftrightarrow> ri_sc G T P Q" by (rule ri_root_orbit_iff, fact p, fact q)
  show ?thesis by (rule trans, fact eq, fact orb)
qed

definition ri_root_class where
  "ri_root_class G T P = ri_config_class G Map.empty T ri_root_chart P"

definition ri_root_nwss where
  "ri_root_nwss k G T P Q \<longleftrightarrow> ri_nwss_equiv k G Map.empty T (ri_root_class G T P) (ri_root_class G T Q)"

lemma ri_root_nwss_typed:
  assumes rel: "ri_root_nwss k G T P Q"
  shows "ri_proc_wf G T P" "ri_proc_wf G T Q"
proof -
  note r = rel[unfolded ri_root_nwss_def ri_root_class_def]
  have pc: "ri_config_class G Map.empty T ri_root_chart P \<in> ri_config_carrier G Map.empty T" by (rule ri_nwss_equiv_parts(1), fact r)
  have qc: "ri_config_class G Map.empty T ri_root_chart Q \<in> ri_config_carrier G Map.empty T" by (rule ri_nwss_equiv_parts(2), fact r)
  show "ri_proc_wf G T P" by (rule ri_root_carrier_rep, fact pc)
  show "ri_proc_wf G T Q" by (rule ri_root_carrier_rep, fact qc)
qed

lemma ri_root_nwss_sym:
  assumes rel: "ri_root_nwss k G T P Q"
  shows "ri_root_nwss k G T Q P"
  unfolding ri_root_nwss_def by (rule ri_nwss_equiv_parts(3), fact rel[unfolded ri_root_nwss_def])

lemma ri_root_nwss_trans:
  assumes pq: "ri_root_nwss k G T P Q" and qr: "ri_root_nwss k G T Q R"
  shows "ri_root_nwss k G T P R"
  unfolding ri_root_nwss_def by (rule ri_nwss_equiv_trans, fact pq[unfolded ri_root_nwss_def], fact qr[unfolded ri_root_nwss_def])

lemma ri_root_nwss_refl:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_root_nwss k G T P P"
  unfolding ri_root_nwss_def ri_root_class_def
  by (rule ri_nwss_equiv_refl, rule ri_config_class_member, rule ri_root_rep_iff[THEN iffD2], fact wf)

lemma ri_root_sc_class:
  assumes sc: "ri_sc G T P Q"
  shows "ri_root_class G T P = ri_root_class G T Q"
proof -
  have cp: "ri_config_rep G Map.empty T ri_root_chart P"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_sc_source, fact sc)
  have sc_at: "ri_sc (ri_chart_env G Map.empty ri_root_chart) T P Q" unfolding ri_root_env by (fact sc)
  show ?thesis unfolding ri_root_class_def by (rule ri_cpar_sc_class, fact cp, fact sc_at)
qed

lemma ri_root_nwss_red:
  assumes rel: "ri_root_nwss k G T P Q" and red: "ri_red k G T P A"
  shows "\<exists>B. ri_red_star k G T Q B \<and> ri_root_nwss k G T A B"
proof -
  let ?c = ri_root_chart
  have cp: "ri_config_rep G Map.empty T ?c P" by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel)
  have cq: "ri_config_rep G Map.empty T ?c Q" by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel)
  have red_at: "ri_red k (ri_chart_env G Map.empty ?c) T P A" unfolding ri_root_env by (fact red)
  have step_at: "ri_sem_tau k G Map.empty T (ri_root_class G T P) (ri_root_class G T A)"
    unfolding ri_root_class_def
    by (rule ri_sem_tau_rep[THEN iffD2], fact cp, rule exI[where x=A], rule conjI, fact red_at, rule refl)
  have ex_at: "\<exists>Z. ri_sem_tau_star k G Map.empty T (ri_root_class G T Q) Z \<and>
    ri_nwss_equiv k G Map.empty T (ri_root_class G T A) Z"
    by (rule ri_nwss_tau_match, rule ri_nwss_equiv_is_nwss, fact rel[unfolded ri_root_nwss_def], fact step_at)
  from ex_at obtain Z where run: "ri_sem_tau_star k G Map.empty T (ri_root_class G T Q) Z"
    and end_rel: "ri_nwss_equiv k G Map.empty T (ri_root_class G T A) Z" by (elim exE conjE)
  from ri_sem_tau_star_rep[OF cq, THEN iffD1, OF run[unfolded ri_root_class_def]] obtain B where
    path: "ri_red_star k (ri_chart_env G Map.empty ?c) T Q B" and eq: "Z = ri_config_class G Map.empty T ?c B" by (elim exE conjE)
  have raw: "ri_red_star k G T Q B" by (fact path[unfolded ri_root_env])
  have related: "ri_root_nwss k G T A B" unfolding ri_root_nwss_def ri_root_class_def
    by (fact end_rel[unfolded eq ri_root_class_def])
  show ?thesis by (rule exI[where x=B], rule conjI, fact raw, fact related)
qed

lemma ri_root_nwss_barb:
  assumes rel: "ri_root_nwss k G T P Q" and hit: "ri_barb G T P a"
  shows "ri_weak_barb k G T Q a"
proof -
  let ?c = ri_root_chart
  have cp: "ri_config_rep G Map.empty T ?c P" by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel)
  have cq: "ri_config_rep G Map.empty T ?c Q" by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel)
  have am: "a \<in> dom G" using hit unfolding ri_barb_def by blast
  have um: "RIPublic a \<in> ri_refs G Map.empty" unfolding ri_refs_def using am by auto
  have hit_at: "ri_barb (ri_chart_env G Map.empty ?c) T P (ri_realize_ref ?c (RIPublic a))" unfolding ri_root_env ri_realize_ref.simps by (fact hit)
  have semantic: "ri_sem_barb G Map.empty T (ri_root_class G T P) (RIPublic a)"
    unfolding ri_root_class_def by (rule ri_sem_barb_rep[THEN iffD2], fact cp, fact um, fact hit_at)
  have weak: "ri_sem_weak_barb k G Map.empty T (ri_root_class G T Q) (RIPublic a)"
    by (rule ri_nwss_barb_match, rule ri_nwss_equiv_is_nwss, fact rel[unfolded ri_root_nwss_def], fact semantic)
  have hit_def: "ri_weak_barb k (ri_chart_env G Map.empty ?c) T Q (ri_realize_ref ?c (RIPublic a))"
    by (rule ri_sem_weak_barb_rep[THEN iffD1], fact cq, fact um, fact weak[unfolded ri_root_class_def])
  show ?thesis by (fact hit_def[unfolded ri_root_env ri_realize_ref.simps])
qed

lemma ri_root_nwss_ext:
  assumes rel: "ri_root_nwss k G T P Q" and fj: "finite (dom J)" and incl: "ri_ctx_extends G J"
  shows "ri_root_nwss k J T P Q"
proof -
  let ?c = ri_root_chart
  have cp: "ri_config_rep G Map.empty T ?c P" by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel)
  have cq: "ri_config_rep G Map.empty T ?c Q" by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel)
  have chart_at: "ri_chart_ok J Map.empty ?c" by simp
  have xp: "ri_public_extension G Map.empty T J (ri_root_class G T P) (ri_root_class J T P)"
    unfolding ri_root_class_def ri_public_extension_def
    by (rule conjI, fact incl, rule conjI, fact fj, rule exI[where x="?c"], rule exI[where x=P], rule conjI, fact cp, rule conjI, fact chart_at, rule conjI, rule refl, rule refl)
  have xq: "ri_public_extension G Map.empty T J (ri_root_class G T Q) (ri_root_class J T Q)"
    unfolding ri_root_class_def ri_public_extension_def
    by (rule conjI, fact incl, rule conjI, fact fj, rule exI[where x="?c"], rule exI[where x=Q], rule conjI, fact cq, rule conjI, fact chart_at, rule conjI, rule refl, rule refl)
  show ?thesis unfolding ri_root_nwss_def
    by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact rel[unfolded ri_root_nwss_def], fact xp, fact xq)
qed

lemma ri_root_nwss_par_right:
  assumes rel: "ri_root_nwss k G T P Q" and wf: "ri_proc_wf G T F"
  shows "ri_root_nwss k G T (RIPPar F P) (RIPPar F Q)"
  unfolding ri_root_nwss_def ri_root_class_def
  by (rule ri_nwss_equiv_common_par, rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel,
    rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel,
    rule ri_root_rep_iff[THEN iffD2], fact wf, fact rel[unfolded ri_root_nwss_def ri_root_class_def])

lemma ri_root_nwss_par_left:
  assumes rel: "ri_root_nwss k G T P Q" and wf: "ri_proc_wf G T F"
  shows "ri_root_nwss k G T (RIPPar P F) (RIPPar Q F)"
proof -
  have mid: "ri_root_nwss k G T (RIPPar F P) (RIPPar F Q)" by (rule ri_root_nwss_par_right, fact rel, fact wf)
  have psc: "ri_sc G T (RIPPar P F) (RIPPar F P)" by (rule ri_sc_par_comm_wf, rule ri_root_nwss_typed(1), fact rel, fact wf)
  have qsc: "ri_sc G T (RIPPar Q F) (RIPPar F Q)" by (rule ri_sc_par_comm_wf, rule ri_root_nwss_typed(2), fact rel, fact wf)
  have ep: "ri_root_class G T (RIPPar P F) = ri_root_class G T (RIPPar F P)" by (rule ri_root_sc_class, fact psc)
  have eq: "ri_root_class G T (RIPPar Q F) = ri_root_class G T (RIPPar F Q)" by (rule ri_root_sc_class, fact qsc)
  show ?thesis unfolding ri_root_nwss_def ep eq by (fact mid[unfolded ri_root_nwss_def])
qed

lemma ri_root_nwss_new:
  assumes nf: "n \<notin> dom G" and rel: "ri_root_nwss k (G(n := Some K)) T P Q"
  shows "ri_root_nwss k G T (RIPNew n K P) (RIPNew n K Q)"
  unfolding ri_root_nwss_def ri_root_class_def
  by (rule ri_nwss_equiv_close_rep, fact nf,
    rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel,
    rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel,
    fact rel[unfolded ri_root_nwss_def ri_root_class_def])

lemma ri_root_nwss_active_ctx:
  assumes ctx: "ri_act_wf G T C J U" and rel: "ri_root_nwss k J U P Q"
  shows "ri_root_nwss k G T (ri_act_plug C P) (ri_act_plug C Q)"
  using ctx rel
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (fact AHole.prems)
next
  case ALeft
  show ?case unfolding ri_act_plug.simps by (rule ri_root_nwss_par_left, rule ALeft.IH, fact ALeft.prems, fact ALeft.hyps(2))
next
  case ARight
  show ?case unfolding ri_act_plug.simps by (rule ri_root_nwss_par_right, rule ARight.IH, fact ARight.prems, fact ARight.hyps(1))
next
  case ANew
  show ?case unfolding ri_act_plug.simps by (rule ri_root_nwss_new, fact ANew.hyps(3), rule ANew.IH, fact ANew.prems)
qed

end
