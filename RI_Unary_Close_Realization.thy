theory RI_Unary_Close_Realization
  imports RI_NWSS_Seal_Closure RI_NWSS_Promotion_Closure
begin

text \<open>FV157 Close-Realization and C.212. The comparison is of actual
class graph endpoints, not chosen syntactic representatives of a function.
Promotion changes only the classification of the very same concrete name.\<close>
lemma ri_close_prom_seal_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes px: "ri_promotion G H T n h K X U"
    and sx: "ri_handle_seal G H T h K U V"
  shows "ri_name_close_at G H T n K X V"
proof -
  from px obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and at: "c h = n" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have promoted: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact at, fact cp)
  have vv0: "V = ri_config_class G H T c (RIPNew (c h) K P)"
    by (rule ri_handle_seal_rep, fact sx, fact promoted, fact uu)
  have vv: "V = ri_config_class G H T c (RIPNew n K P)"
    by (fact vv0[unfolded at])
  show ?thesis unfolding xx vv by (rule ri_name_close_atI, fact nf, fact cp)
qed

lemma ri_close_prom_seal_reverse:
  fixes G :: "'d::fs ri_nctx"
  assumes cl: "ri_name_close_at G H T n K X V" and hf: "h \<notin> dom H"
  shows "\<exists>U. ri_promotion G H T n h K X U \<and> ri_handle_seal G H T h K U V"
proof -
  from cl obtain c P where nf: "n \<notin> dom G" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    unfolding ri_name_close_at_def by (elim conjE exE)
  have xc: "X \<in> ri_config_carrier (G(n := Some K)) H T"
    unfolding xx by (rule ri_config_class_member, fact cp)
  from ri_promotion_total[OF nf hf xc] obtain U where px: "ri_promotion G H T n h K X U" by (elim exE)
  have uc: "U \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_promotion_carriers(2), fact px)
  from ri_handle_seal_total[OF hf uc] obtain W where sw: "ri_handle_seal G H T h K U W" by (elim exE)
  have cw: "ri_name_close_at G H T n K X W" by (rule ri_close_prom_seal_forward, fact px, fact sw)
  have eq: "W = V" by (rule ri_name_close_at_unique, fact cw, fact cl)
  have sv: "ri_handle_seal G H T h K U V" by (fact sw[unfolded eq])
  show ?thesis by (rule exI[where x=U], rule conjI, fact px, fact sv)
qed

lemma ri_close_prom_seal_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes hf: "h \<notin> dom H"
  shows "ri_name_close_at G H T n K X V \<longleftrightarrow>
    (\<exists>U. ri_promotion G H T n h K X U \<and> ri_handle_seal G H T h K U V)"
proof (rule iffI)
  assume cl: "ri_name_close_at G H T n K X V"
  show "\<exists>U. ri_promotion G H T n h K X U \<and> ri_handle_seal G H T h K U V"
    by (rule ri_close_prom_seal_reverse, fact cl, fact hf)
next
  assume ex_at: "\<exists>U. ri_promotion G H T n h K X U \<and> ri_handle_seal G H T h K U V"
  from ex_at obtain U where px: "ri_promotion G H T n h K X U"
    and sx: "ri_handle_seal G H T h K U V" by (elim exE conjE)
  show "ri_name_close_at G H T n K X V" by (rule ri_close_prom_seal_forward, fact px, fact sx)
qed

lemma ri_close_handle_independence:
  fixes G :: "'d::fs ri_nctx"
  assumes ph: "ri_promotion G H T n h K X A" and sh: "ri_handle_seal G H T h K A U"
    and pj: "ri_promotion G H T n j K X B" and sj: "ri_handle_seal G H T j K B V"
  shows "U = V"
proof -
  have cu: "ri_name_close_at G H T n K X U" by (rule ri_close_prom_seal_forward, fact ph, fact sh)
  have cv: "ri_name_close_at G H T n K X V" by (rule ri_close_prom_seal_forward, fact pj, fact sj)
  show ?thesis by (rule ri_name_close_at_unique, fact cu, fact cv)
qed

text \<open>C.227: actual public Close edges on both sides, no CP or
transitivity. A single common fresh handle is chosen from the finite world.\<close>
lemma ri_nwss_equiv_close:
  fixes G :: "'d::fs ri_nctx"
  assumes rel_at: "ri_nwss_equiv k (G(n := Some K)) H T X Y"
    and cx: "ri_name_close_at G H T n K X U" and cy: "ri_name_close_at G H T n K Y V"
  shows "ri_nwss_equiv k G H T U V"
proof -
  have xc: "X \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_nwss_equiv_parts(1), fact rel_at)
  have wf: "ri_world_wf (G(n := Some K)) H T" by (rule ri_config_carrier_world, fact xc)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), fact wf)
  have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
  obtain h :: ri_handle where ah: "atom h \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
  have hf: "h \<notin> dom H" using ah by auto
  from ri_close_prom_seal_reverse[OF cx hf] obtain A where px: "ri_promotion G H T n h K X A"
    and sx: "ri_handle_seal G H T h K A U" by (elim exE conjE)
  from ri_close_prom_seal_reverse[OF cy hf] obtain B where py: "ri_promotion G H T n h K Y B"
    and sy: "ri_handle_seal G H T h K B V" by (elim exE conjE)
  have middle: "ri_nwss_equiv k G (H(h := Some K)) T A B"
    by (rule ri_nwss_equiv_promotion, fact rel_at, fact px, fact py)
  show ?thesis by (rule ri_nwss_equiv_sealing, fact middle, fact sx, fact sy)
qed

lemma ri_nwss_equiv_close_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and cq: "ri_config_rep (G(n := Some K)) H T c Q"
    and rel_at: "ri_nwss_equiv k (G(n := Some K)) H T
      (ri_config_class (G(n := Some K)) H T c P) (ri_config_class (G(n := Some K)) H T c Q)"
  shows "ri_nwss_equiv k G H T (ri_config_class G H T c (RIPNew n K P))
    (ri_config_class G H T c (RIPNew n K Q))"
  by (rule ri_nwss_equiv_close, fact rel_at,
      rule ri_name_close_atI, fact nf, fact cp, rule ri_name_close_atI, fact nf, fact cq)

end
