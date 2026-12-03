theory RI_Owner_SC_Compatible_Transport
  imports RI_Owner_Live_Transport
begin

text \<open>Compatible restriction transport, at arbitrary nominal
  representatives. The root-selected case moves the actual SC body
  to the requested opening coordinate. The deeper case uses the
  supplied child transport and recloses only the retained restriction.\<close>

lemma ri_owner_transfer_new:
  fixes G :: "'d::fs ri_nctx"
  assumes mf: "m \<notin> dom G" and fg: "finite (dom G)" and ft: "finite (dom T)"
    and child_sc: "ri_sc (G(m := Some L)) T P Q"
    and child_tr: "ri_owner_transfer (G(m := Some L)) T P Q"
  shows "ri_owner_transfer G T (RIPNew m L P) (RIPNew m L Q)"
proof (rule ri_owner_transfer_finite_avoidance[where F="{m}"])
  show "finite {m}" by simp
  show "ri_sc G T (RIPNew m L P) (RIPNew m L Q)"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact mf, fact child_sc)
  fix n K A assume outside_at: "n \<notin> {m}" and ext_at: "ri_owner_extract G T n K (RIPNew m L P) A"
    and live_at: "n \<in> ri_proc_names A"
  have mn: "m \<noteq> n" using outside_at by simp
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  from ri_owner_extract_new_inv[OF ext_at mf mn]
  show "\<exists>B. ri_owner_extract G T n K (RIPNew m L Q) B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    let ?p = "(atom m \<rightleftharpoons> atom n)"
    assume here_at: "K = L \<and> A = ?p \<bullet> P"
    note kind_at = here_at[THEN conjunct1]
    note eq_at = here_at[THEN conjunct2]
    note fixed_at = ri_name_swap_outer[OF fg ft mf nf]
    have pm: "?p \<bullet> m = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    have env_at: "?p \<bullet> (G(m := Some L)) = G(n := Some L)"
      by (simp only: ri_ctx_update_perm fixed_at pm)
    have qw: "ri_proc_wf (G(m := Some L)) T Q" by (rule ri_sc_target, fact child_sc)
    have base_at: "ri_owner_extract G T m L (RIPNew m L Q) Q"
      by (rule ri_owner_extract.OEHere, fact mf, fact qw)
    have new_at: "ri_owner_extract G T n L (RIPNew m L Q) (?p \<bullet> Q)"
      by (rule ri_owner_extract_refresh, fact base_at, fact nf)
    have out_at: "ri_owner_extract G T n K (RIPNew m L Q) (?p \<bullet> Q)"
      unfolding kind_at by (fact new_at)
    have moved: "ri_sc (?p \<bullet> (G(m := Some L))) (?p \<bullet> T) (?p \<bullet> P) (?p \<bullet> Q)"
      by (rule ri_sc_perm_forward, fact child_sc)
    have lower: "ri_sc (G(n := Some K)) T A (?p \<bullet> Q)"
      unfolding kind_at eq_at by (fact moved[unfolded env_at fixed_at(2)])
    show ?thesis by (rule exI[where x="?p \<bullet> Q"], rule conjI, fact out_at, fact lower)
  next
    assume deep_at: "\<exists>D. A = RIPNew m L D \<and> ri_owner_extract (G(m := Some L)) T n K P D"
    from deep_at obtain D where eq_at: "A = RIPNew m L D"
      and ext_d: "ri_owner_extract (G(m := Some L)) T n K P D" by (elim exE conjE)
    have live_d: "n \<in> ri_proc_names D" using live_at unfolding eq_at ri_names_new by blast
    from ri_owner_transfer_at[OF child_tr ext_d live_d] obtain E where
      ext_e: "ri_owner_extract (G(m := Some L)) T n K Q E"
      and de: "ri_sc ((G(m := Some L))(n := Some K)) T D E" by (elim exE conjE)
    have env_at: "(G(m := Some L))(n := Some K) = (G(n := Some K))(m := Some L)"
      by (rule ri_sc_update_comm, fact mn)
    have mf_big: "m \<notin> dom (G(n := Some K))" using mf mn unfolding ri_scope_dom_update by auto
    have out_at: "ri_owner_extract G T n K (RIPNew m L Q) (RIPNew m L E)"
      by (rule ri_owner_extract.OENew, fact fg, fact ft, fact mf, fact ext_e)
    have lower: "ri_sc (G(n := Some K)) T A (RIPNew m L E)" unfolding eq_at
      by (rule ri_sc.SCNew, rule ri_ctx_update_finite, fact fg, fact ft, fact mf_big, fact de[unfolded env_at])
    show ?thesis by (rule exI[where x="RIPNew m L E"], rule conjI, fact out_at, fact lower)
  qed
qed

lemma ri_owner_transfer_new_unit:
  fixes G :: "'d::fs ri_nctx"
  assumes mf: "m \<notin> dom G" and fg: "finite (dom G)" and ft: "finite (dom T)"
  shows "ri_owner_transfer G T (RIPNew m L RIPZero) RIPZero"
proof (rule ri_owner_transfer_finite_avoidance[where F="{m}"])
  show "finite {m}" by simp
  show "ri_sc G T (RIPNew m L RIPZero) RIPZero" by (rule ri_sc_new_unit, fact fg, fact ft, fact mf)
  fix n K A assume outside_at: "n \<notin> {m}" and ext_at: "ri_owner_extract G T n K (RIPNew m L RIPZero) A"
    and live_at: "n \<in> ri_proc_names A"
  have mn: "m \<noteq> n" using outside_at by simp
  have no: "n \<notin> ri_proc_names A"
    by (rule ri_owner_extract_new_zero_not_live, fact ext_at, fact mf, fact mn)
  from no live_at show "\<exists>B. ri_owner_extract G T n K RIPZero B \<and> ri_sc (G(n := Some K)) T A B" by (rule notE)
qed

lemma ri_owner_transfer_zero:
  "ri_owner_transfer G T RIPZero Q"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K RIPZero A" and live_at: "n \<in> ri_proc_names A"
  from ri_owner_extract_zero_impossible ext_at
  show "\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B" by (rule notE)
qed

lemma ri_owner_transfer_par_comm:
  assumes pw: "ri_proc_wf G T P" and qw: "ri_proc_wf G T Q"
  shows "ri_owner_transfer G T (RIPPar P Q) (RIPPar Q P)"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar P Q) A" and live_at: "n \<in> ri_proc_names A"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  from ri_owner_extract_par_inv[OF ext_at] show "\<exists>B. ri_owner_extract G T n K (RIPPar Q P) B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume ex_at: "\<exists>D. A = RIPPar D Q \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "A = RIPPar D Q" and de: "ri_owner_extract G T n K P D" by (elim exE conjE)
    have out_at: "ri_owner_extract G T n K (RIPPar Q P) (RIPPar Q D)"
      by (rule ri_owner_extract.OERight, fact qw, fact de)
    have lower: "ri_sc (G(n := Some K)) T A (RIPPar Q D)" unfolding eq_at
      by (rule ri_sc_par_comm_wf, rule ri_owner_extract_target, fact de, rule ri_owner_weaken_one, fact qw, fact nf)
    show ?thesis by (rule exI[where x="RIPPar Q D"], rule conjI, fact out_at, fact lower)
  next
    assume ex_at: "\<exists>D. A = RIPPar P D \<and> ri_owner_extract G T n K Q D"
    from ex_at obtain D where eq_at: "A = RIPPar P D" and de: "ri_owner_extract G T n K Q D" by (elim exE conjE)
    have out_at: "ri_owner_extract G T n K (RIPPar Q P) (RIPPar D P)"
      by (rule ri_owner_extract.OELeft, fact de, fact pw)
    have lower: "ri_sc (G(n := Some K)) T A (RIPPar D P)" unfolding eq_at
      by (rule ri_sc_par_comm_wf, rule ri_owner_weaken_one, fact pw, fact nf, rule ri_owner_extract_target, fact de)
    show ?thesis by (rule exI[where x="RIPPar D P"], rule conjI, fact out_at, fact lower)
  qed
qed

lemma ri_owner_transfer_par_unit:
  "ri_owner_transfer G T (RIPPar P RIPZero) P"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar P RIPZero) A" and live_at: "n \<in> ri_proc_names A"
  from ri_owner_extract_par_inv[OF ext_at] show "\<exists>B. ri_owner_extract G T n K P B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume ex_at: "\<exists>D. A = RIPPar D RIPZero \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "A = RIPPar D RIPZero" and de: "ri_owner_extract G T n K P D" by (elim exE conjE)
    show ?thesis unfolding eq_at by (rule exI[where x=D], rule conjI, fact de, rule ri_sc_par_unit, rule ri_owner_extract_target, fact de)
  next
    assume ex_at: "\<exists>D. A = RIPPar P D \<and> ri_owner_extract G T n K RIPZero D"
    from ex_at obtain D where de: "ri_owner_extract G T n K RIPZero D" by (elim exE conjE)
    from ri_owner_extract_zero_impossible de show ?thesis by (rule notE)
  qed
qed

lemma ri_owner_transfer_par_unit_reverse:
  "ri_owner_transfer G T P (RIPPar P RIPZero)"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K P A" and live_at: "n \<in> ri_proc_names A"
  note fin_at = ri_proc_wf_finite[OF ri_owner_extract_source[OF ext_at]]
  have zw: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2])
  show "\<exists>B. ri_owner_extract G T n K (RIPPar P RIPZero) B \<and> ri_sc (G(n := Some K)) T A B"
    by (rule exI[where x="RIPPar A RIPZero"], rule conjI, rule ri_owner_extract.OELeft, fact ext_at, fact zw,
        rule ri_sc.SCSym, rule ri_sc_par_unit, rule ri_owner_extract_target, fact ext_at)
qed

end
