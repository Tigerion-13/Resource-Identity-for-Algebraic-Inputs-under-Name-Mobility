theory RI_Replication_Image
  imports RI_Replication_Tau
begin

text \<open>Same-chart replication image. The finite fronts and the
retained templates are separately related by the already established E.
No unfolding of replication is a structural congruence rule.\<close>
definition ri_rep_image :: "ri_discipline \<Rightarrow> 'd::fs ri_nwss_family" where
  "ri_rep_image k G H T X Y \<longleftrightarrow>
    (\<exists>c P Q F L. ri_config_rep G H T c P \<and> ri_config_rep G H T c Q \<and>
      ri_config_rep G H T c F \<and> ri_config_rep G H T c L \<and>
      ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q) \<and>
      ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L) \<and>
      X = ri_config_class G H T c (RIPPar (RIPRep P) F) \<and>
      Y = ri_config_class G H T c (RIPPar (RIPRep Q) L))"

lemma ri_rep_imageI:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_rep_image k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class G H T c (RIPPar (RIPRep Q) L))"
  unfolding ri_rep_image_def
  by (rule exI[where x=c], rule exI[where x=P], rule exI[where x=Q], rule exI[where x=F], rule exI[where x=L],
      rule conjI, fact cp, rule conjI, fact cq, rule conjI, fact cf, rule conjI, fact cl,
      rule conjI, fact bodies, rule conjI, fact fronts, rule conjI, rule refl, rule refl)

lemma ri_rep_image_carriers:
  assumes at: "ri_rep_image k G H T X Y"
  shows "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
proof -
  from at obtain c P Q F L where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and x: "X = ri_config_class G H T c (RIPPar (RIPRep P) F)" and y: "Y = ri_config_class G H T c (RIPPar (RIPRep Q) L)"
    unfolding ri_rep_image_def by (elim exE conjE)
  show ?thesis unfolding x y
    by (rule conjI, rule ri_config_class_member, rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf,
      rule ri_config_class_member, rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
qed

lemma ri_rep_image_sym:
  assumes at: "ri_rep_image k G H T X Y"
  shows "ri_rep_image k G H T Y X"
proof -
  from at obtain c P Q F L where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and xe: "X = ri_config_class G H T c (RIPPar (RIPRep P) F)" and ye: "Y = ri_config_class G H T c (RIPPar (RIPRep Q) L)"
    unfolding ri_rep_image_def by (elim exE conjE)
  show ?thesis unfolding xe ye
    by (rule ri_rep_imageI, fact cq, fact cp, fact cl, fact cf,
      rule ri_nwss_equiv_parts(3), fact bodies, rule ri_nwss_equiv_parts(3), fact fronts)
qed

lemma ri_rep_tau_field:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
  shows "ri_nwss_tau_at k (ri_rep_image k) G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) (ri_config_class G H T c (RIPPar (RIPRep Q) L))"
  unfolding ri_nwss_tau_at_def
proof (intro allI impI)
  fix X assume attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) X"
  from ri_rep_tau_match_components[OF cp cq cf cl bodies fronts attack] obtain F' L' where
    cf': "ri_config_rep G H T c F'" and cl': "ri_config_rep G H T c L'"
    and rel: "ri_nwss_equiv k G H T (ri_config_class G H T c F') (ri_config_class G H T c L')"
    and eq: "X = ri_config_class G H T c (RIPPar (RIPRep P) F')"
    and run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) (ri_config_class G H T c (RIPPar (RIPRep Q) L'))"
    by (elim exE conjE)
  show "\<exists>Y. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) L)) Y \<and> ri_rep_image k G H T X Y"
    by (rule exI, rule conjI, fact run, unfold eq, rule ri_rep_imageI, fact cp, fact cq, fact cf', fact cl', fact bodies, fact rel)
qed

lemma ri_rep_supplied_tau:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and cs: "ri_config_rep G H T c S"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar S (RIPPar (RIPRep P) F))) X"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar S (RIPPar (RIPRep Q) L))) Z \<and> ri_rep_image k G H T X Z"
proof -
  note rp = ri_rep_config[OF cp]
  note rq = ri_rep_config[OF cq]
  note sf = ri_cpar_rep[OF cs cf]
  note sl = ri_cpar_rep[OF cs cl]
  have rel: "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPPar S F)) (ri_config_class G H T c (RIPPar S L))"
    by (rule ri_nwss_equiv_common_par, fact cf, fact cl, fact cs, fact fronts)
  have a: "ri_config_class G H T c (RIPPar S (RIPPar (RIPRep P) F)) = ri_config_class G H T c (RIPPar (RIPRep P) (RIPPar S F))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cs, rule ri_cpar_rep, fact rp, fact cf,
      rule ri_sc_par_swap_heads, rule ri_config_rep_proc, fact cs, rule ri_config_rep_proc, fact rp, rule ri_config_rep_proc, fact cf)
  have b: "ri_config_class G H T c (RIPPar S (RIPPar (RIPRep Q) L)) = ri_config_class G H T c (RIPPar (RIPRep Q) (RIPPar S L))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cs, rule ri_cpar_rep, fact rq, fact cl,
      rule ri_sc_par_swap_heads, rule ri_config_rep_proc, fact cs, rule ri_config_rep_proc, fact rq, rule ri_config_rep_proc, fact cl)
  have field: "ri_nwss_tau_at k (ri_rep_image k) G H T (ri_config_class G H T c (RIPPar (RIPRep P) (RIPPar S F))) (ri_config_class G H T c (RIPPar (RIPRep Q) (RIPPar S L)))"
    by (rule ri_rep_tau_field, fact cp, fact cq, fact sf, fact sl, fact bodies, fact rel)
  have attack': "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPRep P) (RIPPar S F))) X"
    by (fact attack[unfolded a])
  have all_at: "\<forall>Z. ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPRep P) (RIPPar S F))) Z \<longrightarrow>
      (\<exists>V. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar (RIPRep Q) (RIPPar S L))) V \<and> ri_rep_image k G H T Z V)"
    by (fact field[unfolded ri_nwss_tau_at_def])
  show ?thesis unfolding b by (rule mp[OF all_at[THEN spec] attack'])
qed

end
