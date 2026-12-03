theory RI_Owner_Extraction_Inversion
  imports RI_Owner_SC_Local_Squares
begin

text \<open>Constructor inversion on the alpha quotient. In the New case,
  the requested retained representative must differ from the opening
  coordinate. This is not a global freshness assumption: later transport
  refreshes the opening coordinate and returns it after the square.
  Here and deeper extraction are alternatives, not an assertion of a
  unique physical owner in the quotient.\<close>

lemma ri_owner_extract_par_inv:
  assumes at: "ri_owner_extract G T n K (RIPPar P Q) A"
  shows "(\<exists>B. A = RIPPar B Q \<and> ri_owner_extract G T n K P B) \<or>
    (\<exists>B. A = RIPPar P B \<and> ri_owner_extract G T n K Q B)"
  using at by (cases rule: ri_owner_extract.cases) (auto simp: ri_proc.eq_iff)

lemma ri_owner_extract_zero_impossible:
  "\<not> ri_owner_extract G T n K RIPZero A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_rep_impossible:
  "\<not> ri_owner_extract G T n K (RIPRep P) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_nin_impossible:
  "\<not> ri_owner_extract G T n K (RIPNIn a b L P) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_vin_impossible:
  "\<not> ri_owner_extract G T n K (RIPVIn e x P) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_nout_impossible:
  "\<not> ri_owner_extract G T n K (RIPNOut a b) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_vout_impossible:
  "\<not> ri_owner_extract G T n K (RIPVOut a v) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_ng_impossible:
  "\<not> ri_owner_extract G T n K (RIPNGuard c P) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_vg_impossible:
  "\<not> ri_owner_extract G T n K (RIPVGuard c P) A"
  by (intro notI, erule ri_owner_extract.cases) (simp_all add: ri_proc.eq_iff)

lemma ri_owner_extract_new_shape:
  assumes at: "ri_owner_extract G T n K S A" and eq_at: "S = RIPNew m L P"
    and mf: "m \<notin> dom G" and mn: "m \<noteq> n"
  shows "(K = L \<and> A = (atom m \<rightleftharpoons> atom n) \<bullet> P) \<or>
    (\<exists>B. A = RIPNew m L B \<and> ri_owner_extract (G(m := Some L)) T n K P B)"
  using at eq_at mf mn
proof (induction arbitrary: m L P rule: ri_owner_extract.induct)
  case (OEHere n G K T A)
  have src: "ri_proc_wf G T (RIPNew n K A)"
    by (rule ri_owner_close_wf, fact OEHere.hyps(1), fact OEHere.hyps(2))
  have given: "ri_proc_wf G T (RIPNew m L P)" by (fact src[unfolded OEHere.prems(1)])
  have body_at: "ri_proc_wf (G(m := Some L)) T P"
    by (rule ri_boundary_wf_new_body, fact given, fact OEHere.prems(2))
  let ?p = "(atom m \<rightleftharpoons> atom n)"
  have alpha_at: "RIPNew m L P = RIPNew n L (?p \<bullet> P)"
    by (rule ri_new_typed_alpha, fact body_at, fact OEHere.hyps(1))
  have same: "RIPNew n K A = RIPNew n L (?p \<bullet> P)"
    by (rule trans, fact OEHere.prems(1), fact alpha_at)
  have kinds: "K = L" and bodies: "A = ?p \<bullet> P"
    using same by (simp_all add: ri_proc.eq_iff Abs1_eq)
  show ?case by (rule disjI1, rule conjI, fact kinds, fact bodies)
next
  case OELeft
  show ?case using OELeft.prems(1) by (simp add: ri_proc.eq_iff)
next
  case OERight
  show ?case using OERight.prems(1) by (simp add: ri_proc.eq_iff)
next
  case (OENew G T b J n K C D)
  have nf_big: "n \<notin> dom (G(b := Some J))"
    by (rule ri_owner_extract_fresh, fact OENew.hyps(4))
  have bn: "b \<noteq> n" using nf_big unfolding ri_scope_dom_update by auto
  let ?p = "(atom b \<rightleftharpoons> atom m)"
  have kinds: "J = L" using OENew.prems(1) by (simp add: ri_proc.eq_iff)
  have cw: "ri_proc_wf (G(b := Some J)) T C"
    by (rule ri_owner_extract_source, fact OENew.hyps(4))
  have dw: "ri_proc_wf ((G(b := Some J))(n := Some K)) T D"
    by (rule ri_owner_extract_target, fact OENew.hyps(4))
  have alpha_c: "RIPNew b J C = RIPNew m J (?p \<bullet> C)"
    by (rule ri_new_typed_alpha, fact cw, fact OENew.prems(2))
  have same: "RIPNew m J (?p \<bullet> C) = RIPNew m L P"
    by (rule trans, fact alpha_c[symmetric], fact OENew.prems(1))
  have body_c: "?p \<bullet> C = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
  note fixed_at = ri_name_swap_outer[OF OENew.hyps(1) OENew.hyps(2) OENew.hyps(3) OENew.prems(2)]
  have pb: "?p \<bullet> b = m" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have ba: "atom b \<noteq> atom n" using bn by simp
  have ma: "atom m \<noteq> atom n" using OENew.prems(3) by simp
  have pn: "?p \<bullet> n = n" by (rule ri_swap_fix_atom, fact ba, fact ma)
  have env_at: "?p \<bullet> (G(b := Some J)) = G(m := Some J)"
    by (simp only: ri_ctx_update_perm fixed_at pb)
  have moved: "ri_owner_extract (?p \<bullet> (G(b := Some J))) (?p \<bullet> T) (?p \<bullet> n) K (?p \<bullet> C) (?p \<bullet> D)"
    by (rule ri_owner_extract_perm, fact OENew.hyps(4))
  have moved_body: "ri_owner_extract (G(m := Some J)) T n K P (?p \<bullet> D)"
    by (fact moved[unfolded env_at fixed_at(2) pn body_c])
  have inner_at: "ri_owner_extract (G(m := Some L)) T n K P (?p \<bullet> D)"
    by (fact moved_body[unfolded kinds])
  have comm_at: "(G(b := Some J))(n := Some K) = (G(n := Some K))(b := Some J)"
    by (rule ri_sc_update_comm, fact bn)
  have mf_big: "m \<notin> dom (G(n := Some K))"
    using OENew.prems(2,3) unfolding ri_scope_dom_update by auto
  have alpha_d: "RIPNew b J D = RIPNew m J (?p \<bullet> D)"
    by (rule ri_new_typed_alpha, fact dw[unfolded comm_at], fact mf_big)
  have kind_d: "RIPNew m J (?p \<bullet> D) = RIPNew m L (?p \<bullet> D)"
    by (simp only: kinds)
  have eq_d: "RIPNew b J D = RIPNew m L (?p \<bullet> D)"
    by (rule trans, fact alpha_d, fact kind_d)
  show ?case by (rule disjI2, rule exI[where x="?p \<bullet> D"], rule conjI, fact eq_d, fact inner_at)
qed

lemma ri_owner_extract_new_inv:
  assumes at: "ri_owner_extract G T n K (RIPNew m L P) A"
    and mf: "m \<notin> dom G" and mn: "m \<noteq> n"
  shows "(K = L \<and> A = (atom m \<rightleftharpoons> atom n) \<bullet> P) \<or>
    (\<exists>B. A = RIPNew m L B \<and> ri_owner_extract (G(m := Some L)) T n K P B)"
  by (rule ri_owner_extract_new_shape, fact at, rule refl, fact mf, fact mn)

lemma ri_owner_extract_new_zero_not_live:
  assumes at: "ri_owner_extract G T n K (RIPNew m L RIPZero) A"
    and mf: "m \<notin> dom G" and mn: "m \<noteq> n"
  shows "n \<notin> ri_proc_names A"
proof -
  have split_at: "(K = L \<and> A = (atom m \<rightleftharpoons> atom n) \<bullet> RIPZero) \<or>
    (\<exists>B. A = RIPNew m L B \<and> ri_owner_extract (G(m := Some L)) T n K RIPZero B)"
    by (rule ri_owner_extract_new_inv, fact at, fact mf, fact mn)
  from split_at show ?thesis
  proof (rule disjE)
    assume here_at: "K = L \<and> A = (atom m \<rightleftharpoons> atom n) \<bullet> RIPZero"
    have eq_at: "A = RIPZero" by (fact here_at[THEN conjunct2, unfolded ri_proc.perm_simps])
    show ?thesis unfolding eq_at ri_names_zero by simp
  next
    assume deep_at: "\<exists>B. A = RIPNew m L B \<and> ri_owner_extract (G(m := Some L)) T n K RIPZero B"
    from deep_at obtain B where inner_at: "ri_owner_extract (G(m := Some L)) T n K RIPZero B" by blast
    from ri_owner_extract_zero_impossible inner_at show ?thesis by (rule notE)
  qed
qed

end
