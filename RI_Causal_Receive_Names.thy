theory RI_Causal_Receive_Names
  imports RI_Causal_Routed_Recombination
begin

lemma ri_causal_update_image_diff:
  "(g(n := m) ` A) - {m} \<subseteq> g ` (A - {n})"
proof (rule subsetI)
  fix y assume y: "y \<in> (g(n := m) ` A) - {m}"
  from y obtain x where x: "x \<in> A" and eq: "y = (g(n := m)) x" and ne: "y \<noteq> m" by auto
  have xn: "x \<noteq> n" using eq ne by auto
  have im: "g x \<in> g ` (A - {n})" by (rule imageI, use x xn in auto)
  have e: "y = g x" using eq xn by simp
  show "y \<in> g ` (A - {n})" unfolding e by (fact im)
qed

text \<open>Value substitution introduces no names; a general simultaneous
substitution introduces only images of free names. Binder updates are
removed at the abstraction, without assuming injectivity of g.\<close>
lemma ri_causal_subst_names_subset:
  assumes h: "ri_proc_subst G T H U g s P Q"
  shows "ri_proc_names Q \<subseteq> g ` ri_proc_names P"
  using h
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case by (simp add: ri_names_zero)
next
  case PSPar
  show ?case using PSPar.IH by (auto simp: ri_names_par)
next
  case PSRep
  show ?case using PSRep.IH by (simp only: ri_names_rep)
next
  case (PSNew G T H U g s a b K P P')
  have shrink: "ri_proc_names P' - {b} \<subseteq> (g(a := b) ` ri_proc_names P) - {b}"
    using PSNew.IH by blast
  show ?case unfolding ri_names_new by (rule subset_trans, fact shrink, rule ri_causal_update_image_diff)
next
  case (PSNIn G T H U g s a n m K P P')
  have shrink: "ri_proc_names P' - {m} \<subseteq> (g(n := m) ` ri_proc_names P) - {m}"
    using PSNIn.IH by blast
  have sub: "ri_proc_names P' - {m} \<subseteq> g ` (ri_proc_names P - {n})"
    by (rule subset_trans, fact shrink, rule ri_causal_update_image_diff)
  show ?case unfolding ri_names_nin image_Un image_insert image_empty using sub by blast
next
  case PSNOut
  show ?case by (simp add: ri_names_nout)
next
  case PSVIn
  show ?case using PSVIn.IH by (auto simp: ri_names_vin ri_input_names_support ri_names_mobility)
next
  case PSVOut
  show ?case by (simp add: ri_names_vout)
next
  case PSNGuard
  show ?case using PSNGuard.IH by (auto simp: ri_names_ng ri_ncond_names_rename)
next
  case PSVGuard
  show ?case using PSVGuard.IH by (simp only: ri_names_vg)
qed

lemma ri_causal_receive_names_subset:
  assumes prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)"
  shows "ri_proc_wf H U W" and "ri_proc_names W \<subseteq> ri_proc_names (RIPPar Packet (RIPVIn e x A))"
proof -
  note data = ri_prim_cert_vsync_data[OF prim]
  note graph = data[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  show "ri_proc_wf H U W" by (rule ri_proc_subst_target, fact graph)
  have names: "ri_proc_names W \<subseteq> ri_proc_names A"
    using ri_causal_subst_names_subset[OF graph] by simp
  show "ri_proc_names W \<subseteq> ri_proc_names (RIPPar Packet (RIPVIn e x A))"
    unfolding ri_names_par ri_names_vin using names by blast
qed

end
