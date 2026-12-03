theory RI_Causal_Private_Close
  imports RI_Causal_Private_NCom
begin

text \<open>A shared private owner is closed only AFTER common parallel
composition in its opened world. This is a constructor result for the
causal family, not an assertion that the family already is NWSS.\<close>
lemma ri_causal_common_close:
  fixes G :: "'d::fs ri_nctx"
  assumes rel_at: "ri_causal R (G(n := Some K)) H T X Y"
    and cx: "ri_name_close_at G H T n K X U" and cy: "ri_name_close_at G H T n K Y V"
  shows "ri_causal R G H T U V"
proof -
  have xc: "X \<in> ri_config_carrier (G(n := Some K)) H T"
    by (rule conjunct1, rule ri_causal_carriers, fact rel_at)
  have wf: "ri_world_wf (G(n := Some K)) H T" by (rule ri_config_carrier_world, fact xc)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), fact wf)
  have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
  obtain h :: ri_handle where ah: "atom h \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
  have hf: "h \<notin> dom H" using ah by auto
  from ri_close_prom_seal_reverse[OF cx hf] obtain A where px: "ri_promotion G H T n h K X A"
    and sx: "ri_handle_seal G H T h K A U" by (elim exE conjE)
  from ri_close_prom_seal_reverse[OF cy hf] obtain B where py: "ri_promotion G H T n h K Y B"
    and sy: "ri_handle_seal G H T h K B V" by (elim exE conjE)
  have middle: "ri_causal R G (H(h := Some K)) T A B"
    by (rule ri_causal.CProm, fact rel_at, fact px, fact py)
  show ?thesis by (rule ri_causal.CSeal, fact middle, fact sx, fact sy)
qed

lemma ri_causal_common_par_close:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and cq: "ri_config_rep (G(n := Some K)) H T c Q"
    and cf: "ri_config_rep (G(n := Some K)) H T c F"
    and rel_at: "ri_causal R (G(n := Some K)) H T
      (ri_config_class (G(n := Some K)) H T c P) (ri_config_class (G(n := Some K)) H T c Q)"
  shows "ri_causal R G H T (ri_config_class G H T c (RIPNew n K (RIPPar F P)))
    (ri_config_class G H T c (RIPNew n K (RIPPar F Q)))"
proof -
  have par_at: "ri_causal R (G(n := Some K)) H T
    (ri_config_class (G(n := Some K)) H T c (RIPPar F P))
    (ri_config_class (G(n := Some K)) H T c (RIPPar F Q))"
    by (rule ri_causal.CPar, fact rel_at, fact cp, fact cq, fact cf)
  have cx: "ri_name_close_at G H T n K
    (ri_config_class (G(n := Some K)) H T c (RIPPar F P))
    (ri_config_class G H T c (RIPNew n K (RIPPar F P)))"
    by (rule ri_name_close_atI, fact nf, rule ri_cpar_rep, fact cf, fact cp)
  have cy: "ri_name_close_at G H T n K
    (ri_config_class (G(n := Some K)) H T c (RIPPar F Q))
    (ri_config_class G H T c (RIPNew n K (RIPPar F Q)))"
    by (rule ri_name_close_atI, fact nf, rule ri_cpar_rep, fact cf, fact cq)
  show ?thesis by (rule ri_causal_common_close, fact par_at, fact cx, fact cy)
qed

end
