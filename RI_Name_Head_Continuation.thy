theory RI_Name_Head_Continuation
  imports RI_Free_Active_Leaf
begin

text \<open>Direct congruence of two name-input abstractions. This is not
SC cancellation: the witness is an original SC proof of the continuations
in the same extended environment. The following alignment and route
lemmas derive precisely the cancellation needed for isolated inputs.\<close>
definition ri_nin_head_eq :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_nin_head_eq G T L M \<longleftrightarrow>
    (\<exists>a n K P Q. L = RIPNIn a n K P \<and> M = RIPNIn a n K Q \<and>
      G a = Some RINameKind \<and> n \<notin> dom G \<and> ri_sc (G(n := Some K)) T P Q)"

lemma ri_nin_head_eqI:
  assumes ch: "G a = Some RINameKind" and nf: "n \<notin> dom G" and sc: "ri_sc (G(n := Some K)) T P Q"
  shows "ri_nin_head_eq G T (RIPNIn a n K P) (RIPNIn a n K Q)"
  unfolding ri_nin_head_eq_def
  by (rule exI[where x=a], rule exI[where x=n], rule exI[where x=K], rule exI[where x=P], rule exI[where x=Q],
      rule conjI, rule refl, rule conjI, rule refl, rule conjI, fact ch, rule conjI, fact nf, fact sc)

lemma ri_nin_head_eq_sc:
  assumes rel: "ri_nin_head_eq G T L M"
  shows "ri_sc G T L M"
proof -
  from rel obtain a n K P Q where eq: "L = RIPNIn a n K P" "M = RIPNIn a n K Q"
    and ch: "G a = Some RINameKind" and nf: "n \<notin> dom G" and sc: "ri_sc (G(n := Some K)) T P Q"
    unfolding ri_nin_head_eq_def by (elim exE conjE)
  note fin = ri_sc_finite[OF sc]
  have fg: "finite (dom G)" using fin[THEN conjunct1] unfolding ri_scope_dom_update by simp
  show ?thesis unfolding eq by (rule ri_sc.SCNIn, fact fg, fact fin[THEN conjunct2], fact ch, fact nf, fact sc)
qed

lemma ri_nin_head_eq_sym:
  assumes h: "ri_nin_head_eq G T L M"
  shows "ri_nin_head_eq G T M L"
proof -
  from h obtain a n K P Q where eq: "L = RIPNIn a n K P" "M = RIPNIn a n K Q"
    and ch: "G a = Some RINameKind" and nf: "n \<notin> dom G" and sc: "ri_sc (G(n := Some K)) T P Q"
    unfolding ri_nin_head_eq_def by (elim exE conjE)
  have rev_sc: "ri_sc (G(n := Some K)) T Q P"
    by (rule ri_sc.SCSym, fact sc)
  show ?thesis unfolding eq(1) eq(2)
    by (rule ri_nin_head_eqI, fact ch, fact nf, fact rev_sc)
qed

lemma ri_nin_head_eq_align:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_nin_head_eq G T (RIPNIn a b K P) L" and bf: "b \<notin> dom G"
  shows "\<exists>Q. L = RIPNIn a b K Q \<and> ri_sc (G(b := Some K)) T P Q"
proof -
  from rel obtain u n D X Y where first: "RIPNIn a b K P = RIPNIn u n D X"
    and second: "L = RIPNIn u n D Y" and ch: "G u = Some RINameKind"
    and nf: "n \<notin> dom G" and sc: "ri_sc (G(n := Some D)) T X Y"
    unfolding ri_nin_head_eq_def by (elim exE conjE)
  note fin = ri_sc_finite[OF sc]
  have fg: "finite (dom G)" using fin[THEN conjunct1] unfolding ri_scope_dom_update by simp
  let ?p = "(atom n \<rightleftharpoons> atom b)"
  have al: "RIPNIn u n D X = RIPNIn u b D (?p \<bullet> X)"
    by (rule ri_nin_typed_alpha, rule ri_sc_source, fact sc, fact bf)
  have ar: "RIPNIn u n D Y = RIPNIn u b D (?p \<bullet> Y)"
    by (rule ri_nin_typed_alpha, rule ri_sc_target, fact sc, fact bf)
  have aligned: "RIPNIn a b K P = RIPNIn u b D (?p \<bullet> X)"
    by (rule trans, fact first, fact al)
  have au: "u = a" and kd: "D = K" and px: "?p \<bullet> X = P"
    using aligned by (simp_all add: ri_proc.eq_iff Abs1_eq)
  note fix_at = ri_name_swap_outer[OF fg fin[THEN conjunct2] nf bf]
  have pn: "?p \<bullet> n = b" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env: "?p \<bullet> (G(n := Some D)) = G(b := Some D)"
    by (simp only: ri_ctx_update_perm fix_at(1) pn)
  have moved_raw: "ri_sc (?p \<bullet> (G(n := Some D))) (?p \<bullet> T) (?p \<bullet> X) (?p \<bullet> Y)"
    by (rule ri_sc_perm_forward, fact sc)
  have moved_at_b: "ri_sc (G(b := Some D)) T (?p \<bullet> X) (?p \<bullet> Y)"
    by (rule moved_raw[unfolded env fix_at(2)])
  have moved: "ri_sc (G(b := Some K)) T P (?p \<bullet> Y)"
    using moved_at_b by (simp only: kd px)
  have eq_raw: "L = RIPNIn u b D (?p \<bullet> Y)"
    by (rule trans[OF second ar])
  have eq: "L = RIPNIn a b K (?p \<bullet> Y)"
    using eq_raw by (simp only: au kd)
  show ?thesis by (rule exI[where x="?p \<bullet> Y"], rule conjI, fact eq, fact moved)
qed

lemma ri_nin_head_eq_trans:
  assumes l: "ri_nin_head_eq G T L M" and r: "ri_nin_head_eq G T M N"
  shows "ri_nin_head_eq G T L N"
proof -
  from l obtain a n K P Q where eq: "L = RIPNIn a n K P" "M = RIPNIn a n K Q"
    and ch: "G a = Some RINameKind" and nf: "n \<notin> dom G" and sc: "ri_sc (G(n := Some K)) T P Q"
    unfolding ri_nin_head_eq_def by (elim exE conjE)
  have ex: "\<exists>A. N = RIPNIn a n K A \<and> ri_sc (G(n := Some K)) T Q A"
    by (rule ri_nin_head_eq_align, fact r[unfolded eq(2)], fact nf)
  from ex obtain A where n: "N = RIPNIn a n K A" and qa: "ri_sc (G(n := Some K)) T Q A" by (elim exE conjE)
  show ?thesis unfolding eq(1) n by (rule ri_nin_head_eqI, fact ch, fact nf, rule ri_sc.SCTrans, fact sc, fact qa)
qed

lemma ri_nin_head_eq_body:
  assumes h: "ri_nin_head_eq G T (RIPNIn a b K P) (RIPNIn a b K Q)" and bf: "b \<notin> dom G"
  shows "ri_sc (G(b := Some K)) T P Q"
proof -
  from ri_nin_head_eq_align[OF h bf] obtain A where eq: "RIPNIn a b K Q = RIPNIn a b K A"
    and sc: "ri_sc (G(b := Some K)) T P A" by (elim exE conjE)
  have same: "A = Q" using eq by (simp add: ri_proc.eq_iff Abs1_eq)
  show ?thesis by (fact sc[unfolded same])
qed

text \<open>Only the source leaf is required to be typed in the smaller
public environment. Strengthening follows the actual body SC, whose free
names are retained. No restriction around a continuation is moved into it.\<close>
lemma ri_nin_head_eq_local:
  fixes G :: "'d::fs ri_nctx"
  assumes ext: "ri_ctx_extends B G" and nf: "n \<notin> dom G"
    and ch_big: "G a = Some RINameKind" and sc: "ri_sc (G(n := Some K)) T P Q"
    and wf: "ri_proc_wf B T (RIPNIn a n K P)"
  shows "ri_nin_head_eq B T (RIPNIn a n K P) (RIPNIn a n K Q)"
proof -
  have names: "ri_proc_names (RIPNIn a n K P) \<subseteq> dom B" by (rule ri_proc_wf_names, fact wf)
  have am: "a \<in> dom B" using names unfolding ri_names_nin by auto
  have ch: "B a = Some RINameKind"
  proof -
    from am obtain D where dec: "B a = Some D" unfolding dom_def by blast
    have eq: "G a = Some D" by (rule ri_ctx_extends_at, fact ext, fact dec)
    have kd: "D = RINameKind" using eq ch_big by simp
    show ?thesis by (fact dec[unfolded kd])
  qed
  have nb: "n \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact ext, fact nf)
  have sub: "ri_proc_names P \<subseteq> dom (B(n := Some K))"
    using names unfolding ri_names_nin ri_scope_dom_update by auto
  have small: "ri_sc (B(n := Some K)) T P Q"
    by (rule ri_sc_strengthen_names, fact sc, rule ri_ctx_extends_update_same, fact ext, fact sub)
  show ?thesis by (rule ri_nin_head_eqI, fact ch, fact nb, fact small)
qed

end
