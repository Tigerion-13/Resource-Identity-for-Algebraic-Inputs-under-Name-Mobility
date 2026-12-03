theory RI_NWSS_Challenge_Congruence
  imports RI_Causal_Closure_Complete
begin

text \<open>Fixed-challenge preservation for greatest NWSS, at arbitrary handle worlds.
No transitivity is assumed. Both challenge graphs use the same semantic data.\<close>
lemma ri_nwss_equiv_common_par:
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F"
    and rel: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPPar F P))
    (ri_config_class G H T c (RIPPar F Q))"
  by (rule ri_cpar_equiv_closed, rule ri_cpar_imageI, fact cf, fact cp, fact cq, fact rel)

lemma ri_nwss_equiv_common_chart:
  assumes rel: "ri_nwss_equiv k G H T X Y"
  shows "\<exists>c P Q. ri_config_rep G H T c P \<and> ri_config_rep G H T c Q \<and>
    X = ri_config_class G H T c P \<and> Y = ri_config_class G H T c Q"
proof -
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nwss_equiv_parts(1), fact rel)
  have yc: "Y \<in> ri_config_carrier G H T" by (rule ri_nwss_equiv_parts(2), fact rel)
  from xc obtain c P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  from ri_nwss_config_at_chart[OF yc ri_config_rep_chart[OF cp]] obtain Q where
    cq: "ri_config_rep G H T c Q" and yy: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  show ?thesis by (rule exI[where x=c], rule exI[where x=P], rule exI[where x=Q],
    rule conjI, fact cp, rule conjI, fact cq, rule conjI, fact xx, fact yy)
qed

lemma ri_nwss_equiv_known_challenge:
  assumes rel: "ri_nwss_equiv k G H T X Y"
    and chx: "ri_known_challenge G H T u w K X A"
    and chy: "ri_known_challenge G H T u w K Y B"
  shows "ri_nwss_equiv k G H T A B"
proof -
  from ri_nwss_equiv_common_chart[OF rel] obtain c P Q where cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and xx: "X = ri_config_class G H T c P"
    and yy: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  let ?F = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)"
  have aa: "A = ri_config_class G H T c (RIPPar ?F P)" by (rule ri_known_challenge_rep, fact chx, fact cp, fact xx)
  have bb: "B = ri_config_class G H T c (RIPPar ?F Q)" by (rule ri_known_challenge_rep, fact chy, fact cq, fact yy)
  have chan: "ri_ref_kind G H u = Some RINameKind" and val: "ri_ref_kind G H w = Some K"
    using chx unfolding ri_known_challenge_def by blast+
  have full: "ri_config_rep G H T c (RIPPar ?F P)" by (rule ri_known_challenge_rep_wf, fact cp, fact chan, fact val)
  have cf: "ri_config_rep G H T c ?F"
    by (rule ri_causal_rep_from_wf, fact cp, rule ri_completion_wf_par_components[THEN conjunct1], rule ri_config_rep_proc, fact full)
  show ?thesis unfolding aa bb by (rule ri_nwss_equiv_common_par, fact cp, fact cq, fact cf, fact rel[unfolded xx yy])
qed

lemma ri_nwss_equiv_demand_challenge:
  assumes rel: "ri_nwss_equiv k G H T X Y"
    and chx: "ri_demand_challenge G H T d v X A"
    and chy: "ri_demand_challenge G H T d v Y B"
  shows "ri_nwss_equiv k G H T A B"
proof -
  from ri_nwss_equiv_common_chart[OF rel] obtain c P Q where cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and xx: "X = ri_config_class G H T c P"
    and yy: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  from chx obtain zs where dem: "ri_sem_demand_ok G H T d" and pay: "ri_sem_supply_ok G H T d v"
    and dist: "distinct zs" and sets: "set zs = dom d" unfolding ri_demand_challenge_def by blast
  let ?F = "ri_demand_providers (ri_realize_demand c d) v zs"
  have aa: "A = ri_config_class G H T c (RIPPar ?F P)"
    by (rule ri_demand_challenge_rep, fact chx, fact cp, fact xx, fact dist, fact sets)
  have bb: "B = ri_config_class G H T c (RIPPar ?F Q)"
    by (rule ri_demand_challenge_rep, fact chy, fact cq, fact yy, fact dist, fact sets)
  have cf: "ri_config_rep G H T c ?F"
    by (rule ri_sem_provider_rep, rule ri_config_rep_world, fact cp, rule ri_config_rep_chart, fact cp, fact dem, fact pay, fact sets)
  show ?thesis unfolding aa bb by (rule ri_nwss_equiv_common_par, fact cp, fact cq, fact cf, fact rel[unfolded xx yy])
qed

lemma ri_nwss_equiv_fresh_challenge:
  assumes rel: "ri_nwss_equiv k G H T X Y"
    and chx: "ri_fresh_challenge G H T u d K X A"
    and chy: "ri_fresh_challenge G H T u d K Y B"
  shows "ri_nwss_equiv k G H T A B"
proof -
  let ?J = "G(d := Some K)"
  from chx obtain U M where ex: "ri_public_extension G H T ?J X U"
    and kx: "ri_known_challenge ?J H T u (RIPublic d) K U M"
    and cx: "ri_name_close_at G H T d K M A" unfolding ri_fresh_challenge_def by (elim conjE exE)
  from chy obtain V N where ey: "ri_public_extension G H T ?J Y V"
    and ky: "ri_known_challenge ?J H T u (RIPublic d) K V N"
    and cy: "ri_name_close_at G H T d K N B" unfolding ri_fresh_challenge_def by (elim conjE exE)
  have mid: "ri_nwss_equiv k ?J H T U V" by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact rel, fact ex, fact ey)
  have supplied: "ri_nwss_equiv k ?J H T M N" by (rule ri_nwss_equiv_known_challenge, fact mid, fact kx, fact ky)
  show ?thesis by (rule ri_nwss_equiv_close, fact supplied, fact cx, fact cy)
qed

end
