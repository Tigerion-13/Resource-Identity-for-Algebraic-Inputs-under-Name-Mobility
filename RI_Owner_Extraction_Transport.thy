theory RI_Owner_Extraction_Transport
  imports RI_Active_Owner_Extraction
begin

lemma ri_owner_extract_perm:
  assumes at: "ri_owner_extract G T n K P A"
  shows "ri_owner_extract (p \<bullet> G) (p \<bullet> T) (p \<bullet> n) K (p \<bullet> P) (p \<bullet> A)"
  using at
proof (induction rule: ri_owner_extract.induct)
  case OEHere
  note wf_at = ri_proc_wf_perm_forward[where p=p, OF OEHere.hyps(2), unfolded ri_ctx_update_perm]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_owner_extract.OEHere, rule ri_ctx_absent_perm, fact OEHere.hyps(1), fact wf_at)
next
  case OELeft
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_owner_extract.OELeft, fact OELeft.IH, rule ri_proc_wf_perm_forward, fact OELeft.hyps(2))
next
  case OERight
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_owner_extract.OERight, rule ri_proc_wf_perm_forward, fact OERight.hyps(1), fact OERight.IH)
next
  case OENew
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_owner_extract.OENew, rule ri_ctx_perm_finite, fact OENew.hyps(1),
        rule ri_ctx_perm_finite, fact OENew.hyps(2), rule ri_ctx_absent_perm, fact OENew.hyps(3),
        fact OENew.IH[unfolded ri_ctx_update_perm])
qed

lemma ri_owner_extract_refresh:
  assumes at: "ri_owner_extract G T n K P A" and mf: "m \<notin> dom G"
  shows "ri_owner_extract G T m K P ((atom n \<rightleftharpoons> atom m) \<bullet> A)"
proof -
  have wf_at: "ri_proc_wf G T P" by (rule ri_owner_extract_source, fact at)
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact at)
  note fin_at = ri_proc_wf_finite[OF wf_at]
  let ?p = "(atom n \<rightleftharpoons> atom m)"
  note fixed_at = ri_name_swap_outer[OF fin_at[THEN conjunct1] fin_at[THEN conjunct2] nf mf]
  have fixed_p: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, fact wf_at, fact nf, fact mf)
  have pn: "?p \<bullet> n = m" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have moved_at: "ri_owner_extract (?p \<bullet> G) (?p \<bullet> T) (?p \<bullet> n) K (?p \<bullet> P) (?p \<bullet> A)"
    by (rule ri_owner_extract_perm, fact at)
  show ?thesis by (fact moved_at[unfolded fixed_at pn fixed_p])
qed

text \<open>Strengthening follows the selected path, rather than choosing
  a different owner in a newly typed representative. The source names
  exclude the selected binder; the opened body may use that name.\<close>
lemma ri_owner_extract_strengthen:
  assumes at: "ri_owner_extract G T n K P A" and ext_at: "ri_ctx_extends H G"
    and names_at: "ri_proc_names P \<subseteq> dom H"
  shows "ri_owner_extract H T n K P A"
  using at ext_at names_at
proof (induction arbitrary: H rule: ri_owner_extract.induct)
  case (OEHere n G K T P)
  have nf: "n \<notin> dom H" by (rule ri_ctx_extends_absent_small, fact OEHere.prems(1), fact OEHere.hyps(1))
  have ext_big: "ri_ctx_extends (H(n := Some K)) (G(n := Some K))"
    by (rule ri_ctx_extends_update_same, fact OEHere.prems(1))
  have sub_at: "ri_proc_names P \<subseteq> dom (H(n := Some K))"
    using OEHere.prems(2) unfolding ri_names_new ri_scope_dom_update by auto
  show ?case by (rule ri_owner_extract.OEHere, fact nf, rule ri_proc_wf_restrict_names,
      fact OEHere.hyps(2), fact ext_big, fact sub_at)
next
  case (OELeft G T n K P A Q)
  have p_at: "ri_proc_names P \<subseteq> dom H" and q_at: "ri_proc_names Q \<subseteq> dom H"
    using OELeft.prems(2) unfolding ri_names_par by auto+
  show ?case by (rule ri_owner_extract.OELeft, rule OELeft.IH, fact OELeft.prems(1), fact p_at,
      rule ri_proc_wf_restrict_names, fact OELeft.hyps(2), fact OELeft.prems(1), fact q_at)
next
  case (OERight G T P n K Q B)
  have p_at: "ri_proc_names P \<subseteq> dom H" and q_at: "ri_proc_names Q \<subseteq> dom H"
    using OERight.prems(2) unfolding ri_names_par by auto+
  show ?case by (rule ri_owner_extract.OERight, rule ri_proc_wf_restrict_names,
      fact OERight.hyps(1), fact OERight.prems(1), fact p_at, rule OERight.IH, fact OERight.prems(1), fact q_at)
next
  case (OENew G T m L n K P A)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small, fact OENew.prems(1), fact OENew.hyps(1))
  have mf: "m \<notin> dom H" by (rule ri_ctx_extends_absent_small, fact OENew.prems(1), fact OENew.hyps(3))
  have ext_big: "ri_ctx_extends (H(m := Some L)) (G(m := Some L))"
    by (rule ri_ctx_extends_update_same, fact OENew.prems(1))
  have sub_at: "ri_proc_names P \<subseteq> dom (H(m := Some L))"
    using OENew.prems(2) unfolding ri_names_new ri_scope_dom_update by auto
  show ?case by (rule ri_owner_extract.OENew, fact fh, fact OENew.hyps(2), fact mf,
      rule OENew.IH, fact ext_big, fact sub_at)
qed

text \<open>Weakening allows arbitrary clashes with *retained* printed
  binders. The induction is generalized over the permutation of the
  entire current subtree, so a retained binder can be refreshed before
  applying the very same induction hypothesis. The selected coordinate
  is held fixed in this refresh.\<close>
lemma ri_owner_extract_weaken_perm:
  assumes at: "ri_owner_extract G T n K P A"
    and ext_at: "ri_ctx_extends (p \<bullet> G) H"
    and nf: "p \<bullet> n \<notin> dom H" and fh: "finite (dom H)"
  shows "ri_owner_extract H (p \<bullet> T) (p \<bullet> n) K (p \<bullet> P) (p \<bullet> A)"
  using at ext_at nf fh
proof (induction arbitrary: H p rule: ri_owner_extract.induct)
  case OEHere
  note wf_at = ri_proc_wf_perm_forward[where p=p, OF OEHere.hyps(2), unfolded ri_ctx_update_perm]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_owner_extract.OEHere, fact OEHere.prems(2), rule ri_proc_wf_weaken, fact wf_at,
        rule ri_ctx_update_finite, fact OEHere.prems(3), rule ri_proc_wf_finite[THEN conjunct2], fact wf_at,
        rule ri_ctx_extends_update_same, fact OEHere.prems(1), simp add: ri_ctx_extends_def)
next
  case OELeft
  note wf_at = ri_proc_wf_perm_forward[where p=p, OF OELeft.hyps(2)]
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_owner_extract.OELeft, rule OELeft.IH, fact OELeft.prems(1), fact OELeft.prems(2), fact OELeft.prems(3),
        rule ri_proc_wf_weaken, fact wf_at, fact OELeft.prems(3), rule ri_proc_wf_finite[THEN conjunct2], fact wf_at,
        fact OELeft.prems(1), simp add: ri_ctx_extends_def)
next
  case OERight
  note wf_at = ri_proc_wf_perm_forward[where p=p, OF OERight.hyps(1)]
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_owner_extract.OERight, rule ri_proc_wf_weaken, fact wf_at, fact OERight.prems(3),
        rule ri_proc_wf_finite[THEN conjunct2], fact wf_at, fact OERight.prems(1), simp add: ri_ctx_extends_def,
        rule OERight.IH, fact OERight.prems(1), fact OERight.prems(2), fact OERight.prems(3))
next
  case (OENew G T m L n K P A)
  let ?E = "p \<bullet> G"
  let ?U = "p \<bullet> T"
  let ?b = "p \<bullet> m"
  let ?c = "p \<bullet> n"
  have fe: "finite (dom ?E)" by (rule ri_ctx_perm_finite, fact OENew.hyps(1))
  have fu: "finite (dom ?U)" by (rule ri_ctx_perm_finite, fact OENew.hyps(2))
  have bf: "?b \<notin> dom ?E" by (rule ri_ctx_absent_perm, fact OENew.hyps(3))
  have fresh_big: "n \<notin> dom (G(m := Some L))" by (rule ri_owner_extract_fresh, fact OENew.hyps(4))
  have cf_mid: "?c \<notin> dom (p \<bullet> (G(m := Some L)))"
    by (rule ri_ctx_absent_perm, fact fresh_big)
  have cf: "?c \<notin> dom (?E(?b := Some L))"
    by (fact cf_mid[unfolded ri_ctx_update_perm])
  have bc: "?b \<noteq> ?c" using cf unfolding ri_scope_dom_update by auto
  have finite_at: "finite (atom ` insert ?c (dom H))" using OENew.prems(3) by simp
  obtain d :: ri_name where outside_at: "atom d \<notin> atom ` insert ?c (dom H)"
    by (rule obtain_at_base[OF finite_at])
  have dh: "d \<notin> dom H" and dc: "d \<noteq> ?c" using outside_at by auto+
  have de: "d \<notin> dom ?E" by (rule ri_ctx_extends_absent_small, fact OENew.prems(1), fact dh)
  let ?q = "(atom ?b \<rightleftharpoons> atom d)"
  note fixed_at = ri_name_swap_outer[OF fe fu bf de]
  have qb: "?q \<bullet> ?b = d" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have bca: "atom ?b \<noteq> atom ?c" using bc by simp
  have dca: "atom d \<noteq> atom ?c" using dc by simp
  have qc: "?q \<bullet> ?c = ?c" by (rule ri_swap_fix_atom, fact bca, fact dca)
  have env_at: "(?q + p) \<bullet> (G(m := Some L)) = ?E(d := Some L)"
    by (simp only: permute_plus ri_ctx_update_perm fixed_at qb)
  have val_at: "(?q + p) \<bullet> T = ?U" by (simp only: permute_plus fixed_at)
  have name_at: "(?q + p) \<bullet> n = ?c" by (simp only: permute_plus qc)
  have ext_big: "ri_ctx_extends ((?q + p) \<bullet> (G(m := Some L))) (H(d := Some L))"
    unfolding env_at by (rule ri_ctx_extends_update_same, fact OENew.prems(1))
  have fresh_h: "(?q + p) \<bullet> n \<notin> dom (H(d := Some L))"
    using OENew.prems(2) dc unfolding name_at ri_scope_dom_update by simp
  have finite_h: "finite (dom (H(d := Some L)))" by (rule ri_ctx_update_finite, fact OENew.prems(3))
  have inner_at: "ri_owner_extract (H(d := Some L)) ((?q + p) \<bullet> T) ((?q + p) \<bullet> n) K
      ((?q + p) \<bullet> P) ((?q + p) \<bullet> A)"
    by (rule OENew.IH, fact ext_big, fact fresh_h, fact finite_h)
  have inner_mid: "ri_owner_extract (H(d := Some L)) ?U ?c K
      ((?q + p) \<bullet> P) ((?q + p) \<bullet> A)"
    by (fact inner_at[unfolded val_at name_at])
  have inner_new: "ri_owner_extract (H(d := Some L)) ?U ?c K (?q \<bullet> (p \<bullet> P)) (?q \<bullet> (p \<bullet> A))"
    by (fact inner_mid[unfolded permute_plus])
  have out_at: "ri_owner_extract H ?U ?c K (RIPNew d L (?q \<bullet> (p \<bullet> P))) (RIPNew d L (?q \<bullet> (p \<bullet> A)))"
    by (rule ri_owner_extract.OENew, fact OENew.prems(3), fact fu, fact dh, fact inner_new)
  have source_at: "ri_proc_wf (?E(?b := Some L)) ?U (p \<bullet> P)"
    by (rule ri_proc_wf_perm_forward[OF ri_owner_extract_source[OF OENew.hyps(4)], unfolded ri_ctx_update_perm])
  have target_at: "ri_proc_wf ((?E(?b := Some L))(?c := Some K)) ?U (p \<bullet> A)"
    by (rule ri_proc_wf_perm_forward[OF ri_owner_extract_target[OF OENew.hyps(4)], unfolded ri_ctx_update_perm])
  have env_comm: "(?E(?b := Some L))(?c := Some K) = (?E(?c := Some K))(?b := Some L)"
    by (rule ri_sc_update_comm, fact bc)
  have df_big: "d \<notin> dom (?E(?c := Some K))" using de dc unfolding ri_scope_dom_update by auto
  have alpha_p: "RIPNew ?b L (p \<bullet> P) = RIPNew d L (?q \<bullet> (p \<bullet> P))"
    by (rule ri_new_typed_alpha, fact source_at, fact de)
  have alpha_a: "RIPNew ?b L (p \<bullet> A) = RIPNew d L (?q \<bullet> (p \<bullet> A))"
    by (rule ri_new_typed_alpha, fact target_at[unfolded env_comm], fact df_big)
  show ?case unfolding ri_proc.perm_simps permute_pure alpha_p alpha_a by (fact out_at)
qed

lemma ri_owner_extract_weaken:
  assumes at: "ri_owner_extract G T n K P A" and ext_at: "ri_ctx_extends G H"
    and nf: "n \<notin> dom H" and fh: "finite (dom H)"
  shows "ri_owner_extract H T n K P A"
proof -
  have ext0: "ri_ctx_extends ((0::perm) \<bullet> G) H" by (simp only: permute_zero, fact ext_at)
  have nf0: "(0::perm) \<bullet> n \<notin> dom H" by (simp only: permute_zero, fact nf)
  have moved_at: "ri_owner_extract H ((0::perm) \<bullet> T) ((0::perm) \<bullet> n) K ((0::perm) \<bullet> P) ((0::perm) \<bullet> A)"
    by (rule ri_owner_extract_weaken_perm, fact at, fact ext0, fact nf0, fact fh)
  show ?thesis by (fact moved_at[unfolded permute_zero])
qed

end
