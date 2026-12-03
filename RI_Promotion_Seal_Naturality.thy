theory RI_Promotion_Seal_Naturality
  imports RI_Promotion_NB
begin

text \<open>The binding raw actions also retain exactly the same concrete
step. This is not yet a map on the NRes/HRes/DRes quotient carriers.\<close>
lemma ri_prom_nin_raw_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n" and ok: "ri_chart_ok (G(n := Some K)) H c"
  shows "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (RIANIn (ri_realize_ref c u) m L) Q \<longleftrightarrow>
    ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (RIANIn (ri_realize_ref c (ri_prom_ref n h u)) m L) Q"
  unfolding ri_prom_chart_env[OF n h at ok] ri_prom_ref_realize[where c=c and h=h and n=n, OF at] by (rule refl)

lemma ri_prom_bout_raw_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes n: "n \<notin> dom G" and h: "h \<notin> dom H" and at: "c h = n" and ok: "ri_chart_ok (G(n := Some K)) H c"
  shows "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (RIABOut (ri_realize_ref c u) m L) Q \<longleftrightarrow>
    ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (RIABOut (ri_realize_ref c (ri_prom_ref n h u)) m L) Q"
  unfolding ri_prom_chart_env[OF n h at ok] ri_prom_ref_realize[where c=c and h=h and n=n, OF at] by (rule refl)

text \<open>Seal--extension naturality (FV157 B.97). The extended-world
representative is selected by the actual public-extension graph; hence
its sealed name already avoids the enlarged public domain. No freshness
assumption on an arbitrary old chart is needed.\<close>
lemma ri_seal_extension_naturality:
  fixes G J :: "'d::fs ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X Y"
    and ext_first: "ri_public_extension G (H(h := Some K)) T J X U"
    and ext_after: "ri_public_extension G H T J Y V"
    and seal_after: "ri_handle_seal J H T h K U Z"
  shows "V = Z"
proof -
  from ext_first obtain c P where ext: "ri_ctx_extends G J" and fj: "finite (dom J)"
    and cp: "ri_config_rep G (H(h := Some K)) T c P" and chart: "ri_chart_ok J (H(h := Some K)) c"
    and x: "X = ri_config_class G (H(h := Some K)) T c P" and u: "U = ri_config_class J (H(h := Some K)) T c P"
    unfolding ri_public_extension_def by (elim conjE exE)
  have h: "h \<notin> dom H" by (fact sealed[unfolded ri_handle_seal_def, THEN conjunct1])
  have jp: "ri_config_rep J (H(h := Some K)) T c P" by (rule ri_config_public_rep, fact cp, fact ext, fact fj, fact chart)
  have y: "Y = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sealed, fact cp, fact x)
  have z: "Z = ri_config_class J H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact seal_after, fact jp, fact u)
  have sr: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact h)
  have small: "ri_chart_ok J H c" by (rule ri_chart_handle_shrink, fact chart)
  have graph: "ri_public_extension G H T J Y Z"
    unfolding y z ri_public_extension_def
    by (rule conjI, fact ext, rule conjI, fact fj, rule exI[where x=c], rule exI[where x="RIPNew (c h) K P"],
        rule conjI, fact sr, rule conjI, fact small, rule conjI, rule refl, rule refl)
  show ?thesis by (rule ri_public_extension_unique, fact ext_after, fact graph)
qed

end
