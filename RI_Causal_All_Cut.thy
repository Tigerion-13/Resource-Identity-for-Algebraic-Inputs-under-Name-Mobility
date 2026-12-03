theory RI_Causal_All_Cut
imports RI_Causal_All_Positions
begin

text \<open>Erasure of any single active leaf. The root test forbids
  erasure of a parallel or restriction subtree. Zero replacement does
  not alter any surviving address.\<close>
definition ri_all_cut where
  "ri_all_cut G T P i Q \<longleftrightarrow>
    (\<exists>C H U B. ri_act_wf G T C H U \<and> ri_proc_wf H U B \<and>
      [] \<in> ri_all_positions B \<and> P = ri_act_plug C B \<and>
      i = ri_active_address C \<and> Q = ri_act_plug C RIPZero)"

lemma ri_all_cut_exists:
  assumes wf: "ri_proc_wf G T P" and pos: "i \<in> ri_all_positions P"
  shows "\<exists>Q. ri_all_cut G T P i Q"
proof -
  from pos obtain t where at: "i \<in> ri_prefix_positions t P" unfolding ri_all_positions_member by blast
  have ex: "ri_prefix_exposed_at t G T P i" by (rule ri_prefix_exposed_total, fact wf, fact at)
  from ex obtain C H U B where c: "ri_act_wf G T C H U" and w: "ri_proc_wf H U B"
    and r: "[] \<in> ri_prefix_positions t B" and p: "P = ri_act_plug C B" and ix: "i = ri_active_address C"
    unfolding ri_prefix_exposed_at_def by (elim exE conjE)
  have root: "[] \<in> ri_all_positions B" unfolding ri_all_positions_member by (rule exI[where x=t], fact r)
  show ?thesis unfolding ri_all_cut_def
    by (rule exI[where x="ri_act_plug C RIPZero"], rule exI[where x=C], rule exI[where x=H],
      rule exI[where x=U], rule exI[where x=B], rule conjI, fact c, rule conjI, fact w,
      rule conjI, fact root, rule conjI, fact p, rule conjI, fact ix, rule refl)
qed

lemma ri_all_cut_typed:
  assumes h: "ri_all_cut G T P i Q"
  shows "ri_proc_wf G T Q"
proof -
  obtain C H U B where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U B"
    and q: "Q = ri_act_plug C RIPZero" using h unfolding ri_all_cut_def by (elim exE conjE)
  note fin = ri_act_hole_finite[OF c]
  have z: "ri_proc_wf H U RIPZero" by (rule ri_proc_wf.WFZero, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  show ?thesis unfolding q by (rule ri_act_plug_wf[OF c z])
qed

lemma ri_all_cut_source:
  assumes h: "ri_all_cut G T P i Q"
  shows "ri_proc_wf G T P"
proof -
  obtain C H U B where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U B"
    and p: "P = ri_act_plug C B" using h unfolding ri_all_cut_def by (elim exE conjE)
  show ?thesis unfolding p by (rule ri_act_plug_wf[OF c o])
qed


lemma ri_all_plug_insert_positions:
  assumes root: "[] \<in> ri_all_positions B"
  shows "ri_all_positions (ri_act_plug C B) =
    insert (ri_active_address C) (ri_all_positions (ri_act_plug C RIPZero))"
proof (induction C)
  case Nil
  show ?case using ri_all_positions_root[OF root] by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: ri_all_positions_par ri_all_positions_new ri_path_prefix_def Cons.IH image_insert insert_absorb)
qed

lemma ri_all_plug_cut_absent:
  "ri_active_address C \<notin> ri_all_positions (ri_act_plug C RIPZero)"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (auto simp: ri_all_positions_par ri_all_positions_new ri_path_prefix_def Cons.IH)
qed


lemma ri_all_plug_cut_support:
  "supp (ri_act_plug C RIPZero) \<subseteq> supp (ri_act_plug C B)"
proof (induction C)
  case Nil
  show ?case by (simp add: ri_proc_supp_zero)
next
  case (Cons f C)
  show ?case using Cons.IH
    by (cases f) (auto simp: ri_proc_supp_par ri_proc_supp_new)
qed


lemma ri_all_cut_positions:
  assumes h: "ri_all_cut G T P i Q"
  shows "ri_all_positions Q = ri_all_positions P - {i}"
proof -
  from h obtain C H U B where root: "[] \<in> ri_all_positions B" and p: "P = ri_act_plug C B"
    and ix: "i = ri_active_address C" and q: "Q = ri_act_plug C RIPZero"
    unfolding ri_all_cut_def by (elim exE conjE)
  show ?thesis unfolding p q ix ri_all_plug_insert_positions[OF root]
    using ri_all_plug_cut_absent[where C=C] by auto
qed

lemma ri_all_cut_support:
  assumes h: "ri_all_cut G T P i Q"
  shows "supp Q \<subseteq> supp P"
proof -
  obtain C H U B where c: "ri_act_wf G T C H U" and p: "P = ri_act_plug C B"
    and q: "Q = ri_act_plug C RIPZero" using h unfolding ri_all_cut_def by (elim exE conjE)
  show ?thesis unfolding p q by (rule ri_all_plug_cut_support)
qed


lemma ri_all_cut_selected:
  assumes h: "ri_all_cut G T P i Q"
  shows "i \<in> ri_all_positions P"
proof -
  from h obtain C H U B where root: "[] \<in> ri_all_positions B" and p: "P = ri_act_plug C B"
    and ix: "i = ri_active_address C" unfolding ri_all_cut_def by (elim exE conjE)
  show ?thesis unfolding p ix ri_all_plug_insert_positions[OF root] by (rule insertI1)
qed

lemma ri_all_cut_root:
  assumes wf: "ri_proc_wf G T P" and root: "[] \<in> ri_all_positions P"
  shows "ri_all_cut G T P [] RIPZero"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have c: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  show ?thesis unfolding ri_all_cut_def
    by (rule exI[where x="[]"], rule exI[where x=G], rule exI[where x=T], rule exI[where x=P],
      rule conjI, fact c, rule conjI, fact wf, rule conjI, fact root, simp)
qed

lemma ri_all_cut_new_align:
  fixes C D :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list"
  assumes src_eq: "RIPNew n K (ri_act_plug C X) = RIPNew m L (ri_act_plug D Y)"
    and path_eq: "ri_active_address C = ri_active_address D"
    and ih: "\<And>E Y'. ri_act_plug C X = ri_act_plug E Y' \<Longrightarrow>
      ri_active_address C = ri_active_address E \<Longrightarrow> ri_act_plug C RIPZero = ri_act_plug E RIPZero"
  shows "RIPNew n K (ri_act_plug C RIPZero) = RIPNew m L (ri_act_plug D RIPZero)"
proof -
  have kind: "L = K" using src_eq by (simp add: ri_proc.eq_iff)
  show ?thesis
  proof (cases "n = m")
    case True
    have body: "ri_act_plug C X = ri_act_plug D Y"
      using src_eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    have cut: "ri_act_plug C RIPZero = ri_act_plug D RIPZero" by (rule ih[OF body path_eq])
    show ?thesis by (simp only: cut True kind)
  next
    case False
    let ?p = "(atom m \<rightleftharpoons> atom n)"
    let ?B = "ri_act_plug D Y"
    have fresh: "atom n \<sharp> RIPNew n K (ri_act_plug C X)"
      by (simp add: fresh_def ri_proc_supp_new)
    have fresh': "atom n \<sharp> RIPNew m L ?B" by (fact fresh[unfolded src_eq])
    have fb: "atom n \<sharp> ?B" using fresh' False by (auto simp: fresh_def ri_proc_supp_new)
    have alpha: "RIPNew m L ?B = RIPNew n L (?p \<bullet> ?B)" by (rule ri_proc_new_alpha[OF fb])
    have aligned: "RIPNew n K (ri_act_plug C X) = RIPNew n L (?p \<bullet> ?B)"
      by (rule trans[OF src_eq alpha])
    have body0: "ri_act_plug C X = ?p \<bullet> ?B"
      using aligned by (simp add: ri_proc.eq_iff Abs1_eq)
    have moved: "ri_act_plug (ri_act_transport ?p D) (?p \<bullet> Y) = ?p \<bullet> ?B"
      using ri_act_plug_perm[where p="?p" and A=D and P=Y]
      by (simp only: ri_proc.perm_simps)
    have body: "ri_act_plug C X = ri_act_plug (ri_act_transport ?p D) (?p \<bullet> Y)"
      by (rule trans[OF body0 moved[symmetric]])
    have path': "ri_active_address C = ri_active_address (ri_act_transport ?p D)"
      by (simp only: ri_active_address_transport path_eq)
    have cut: "ri_act_plug C RIPZero = ri_act_plug (ri_act_transport ?p D) RIPZero"
      by (rule ih[OF body path'])
    have move0: "ri_act_plug (ri_act_transport ?p D) RIPZero = ?p \<bullet> ri_act_plug D RIPZero"
      using ri_act_plug_perm[where p="?p" and A=D and P="RIPZero :: 'd ri_proc"]
      by (simp only: ri_proc.perm_simps)
    have cut0: "ri_act_plug C RIPZero = ?p \<bullet> ri_act_plug D RIPZero" by (rule trans[OF cut move0])
    have shrink: "supp (ri_act_plug D RIPZero) \<subseteq> supp ?B" by (rule ri_all_plug_cut_support)
    have fz: "atom n \<sharp> ri_act_plug D RIPZero" using fb shrink unfolding fresh_def by auto
    have alpha0: "RIPNew m L (ri_act_plug D RIPZero) = RIPNew n L (?p \<bullet> ri_act_plug D RIPZero)"
      by (rule ri_proc_new_alpha[OF fz])
    have lhs: "RIPNew n K (ri_act_plug C RIPZero) = RIPNew n L (?p \<bullet> ri_act_plug D RIPZero)"
      by (simp only: cut0 kind)
    show ?thesis by (rule trans[OF lhs alpha0[symmetric]])
  qed
qed

lemma ri_all_cut_context_unique:
  fixes C D :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list"
  assumes src_eq: "ri_act_plug C X = ri_act_plug D Y"
    and path_eq: "ri_active_address C = ri_active_address D"
  shows "ri_act_plug C RIPZero = ri_act_plug D RIPZero"
  using src_eq path_eq
proof (induction C arbitrary: D Y)
  case Nil
  note addr_eq = Nil.prems(2)
  show ?case
  proof (cases D)
    case Nil
    show ?thesis unfolding Nil by (rule refl)
  next
    case (Cons g E)
    show ?thesis using addr_eq unfolding Cons by (cases g) simp_all
  qed
next
  case (Cons f C)
  note ih = Cons.IH
  note src = Cons.prems(1)
  note addr_eq = Cons.prems(2)
  show ?case
  proof (cases D)
    case Nil
    show ?thesis using addr_eq unfolding Nil by (cases f) simp_all
  next
    case (Cons g E)
    note ds = Cons
    show ?thesis
    proof (cases f)
      case (RIAParL R)
      note lf = RIAParL
      show ?thesis
      proof (cases g)
        case (RIAParL S)
        have se: "RIPPar (ri_act_plug C X) R = RIPPar (ri_act_plug E Y) S"
          using src by (simp only: lf ds RIAParL ri_act_plug.simps)
        have body: "ri_act_plug C X = ri_act_plug E Y"
          using se by (simp add: ri_proc.eq_iff)
        have sib: "R = S" using se by (simp add: ri_proc.eq_iff)
        have addr: "ri_active_address C = ri_active_address E" using addr_eq by (simp add: lf ds RIAParL)
        have cut: "ri_act_plug C RIPZero = ri_act_plug E RIPZero" by (rule ih[OF body addr])
        show ?thesis by (simp only: lf ds RIAParL ri_act_plug.simps cut sib)
      next
        case (RIAParR S)
        show ?thesis using addr_eq by (simp add: lf ds RIAParR)
      next
        case (RIANew n K)
        show ?thesis using addr_eq by (simp add: lf ds RIANew)
      qed
    next
      case (RIAParR R)
      note lf = RIAParR
      show ?thesis
      proof (cases g)
        case (RIAParL S)
        show ?thesis using addr_eq by (simp add: lf ds RIAParL)
      next
        case (RIAParR S)
        have se: "RIPPar R (ri_act_plug C X) = RIPPar S (ri_act_plug E Y)"
          using src by (simp only: lf ds RIAParR ri_act_plug.simps)
        have body: "ri_act_plug C X = ri_act_plug E Y" using se by (simp add: ri_proc.eq_iff)
        have sib: "R = S" using se by (simp add: ri_proc.eq_iff)
        have addr: "ri_active_address C = ri_active_address E" using addr_eq by (simp add: lf ds RIAParR)
        have cut: "ri_act_plug C RIPZero = ri_act_plug E RIPZero" by (rule ih[OF body addr])
        show ?thesis by (simp only: lf ds RIAParR ri_act_plug.simps cut sib)
      next
        case (RIANew n K)
        show ?thesis using addr_eq by (simp add: lf ds RIANew)
      qed
    next
      case (RIANew n K)
      note lf = RIANew
      show ?thesis
      proof (cases g)
        case (RIAParL S)
        show ?thesis using addr_eq by (simp add: lf ds RIAParL)
      next
        case (RIAParR S)
        show ?thesis using addr_eq by (simp add: lf ds RIAParR)
      next
        case (RIANew m L)
        have se: "RIPNew n K (ri_act_plug C X) = RIPNew m L (ri_act_plug E Y)"
          using src by (simp only: lf ds RIANew ri_act_plug.simps)
        have addr: "ri_active_address C = ri_active_address E" using addr_eq by (simp add: lf ds RIANew)
        have cut: "RIPNew n K (ri_act_plug C RIPZero) = RIPNew m L (ri_act_plug E RIPZero)"
        proof (rule ri_all_cut_new_align[OF se addr])
          fix F Y'
          assume e: "ri_act_plug C X = ri_act_plug F Y'"
            and p: "ri_active_address C = ri_active_address F"
          show "ri_act_plug C RIPZero = ri_act_plug F RIPZero" by (rule ih[OF e p])
        qed
        show ?thesis by (simp only: lf ds RIANew ri_act_plug.simps cut)
      qed
    qed
  qed
qed


lemma ri_all_cut_unique:
  assumes h: "ri_all_cut G T P i Q" and k: "ri_all_cut H U P i R"
  shows "Q = R"
proof -
  from h obtain C X where p: "P = ri_act_plug C X" and i: "i = ri_active_address C"
    and q: "Q = ri_act_plug C RIPZero" unfolding ri_all_cut_def by (elim exE conjE)
  from k obtain D Y where p': "P = ri_act_plug D Y" and i': "i = ri_active_address D"
    and r: "R = ri_act_plug D RIPZero" unfolding ri_all_cut_def by (elim exE conjE)
  have eq: "ri_act_plug C X = ri_act_plug D Y" by (rule trans[OF p[symmetric] p'])
  have addr: "ri_active_address C = ri_active_address D" by (rule trans[OF i[symmetric] i'])
  show ?thesis unfolding q r by (rule ri_all_cut_context_unique[OF eq addr])
qed

lemma ri_all_cut_retype:
  assumes cut: "ri_all_cut G T P i A" and wf: "ri_proc_wf H U P"
  shows "ri_all_cut H U P i A"
proof -
  have pos: "i \<in> ri_all_positions P" by (rule ri_all_cut_selected[OF cut])
  obtain B where b: "ri_all_cut H U P i B"
    using ri_all_cut_exists[OF wf pos] by (elim exE)
  have eq: "B = A" by (rule ri_all_cut_unique[OF b cut])
  show ?thesis by (fact b[unfolded eq])
qed

lemma ri_all_cut_fresh_name:
  assumes cut: "ri_all_cut G T P i A" and fresh: "n \<notin> ri_proc_names P"
  shows "n \<notin> ri_proc_names A"
  using ri_all_cut_support[OF cut] fresh unfolding ri_proc_names_def by auto


lemma ri_all_cut_frame:
  assumes cut: "ri_all_cut H U P i A" and ctx: "ri_act_wf G T [f] H U"
  shows "ri_all_cut G T (ri_act_plug [f] P) (ri_active_address [f] @ i) (ri_act_plug [f] A)"
proof -
  obtain C I V B where c: "ri_act_wf H U C I V" and out: "ri_proc_wf I V B"
    and root: "[] \<in> ri_all_positions B"
    and p: "P = ri_act_plug C B" and ix: "i = ri_active_address C"
    and q: "A = ri_act_plug C RIPZero" using cut unfolding ri_all_cut_def by (elim exE conjE)
  have cc: "ri_act_wf G T (f # C) I V"
    using ri_act_append[OF ctx c] by (simp only: append_Cons append_Nil)
  have pp: "ri_act_plug [f] P = ri_act_plug (f # C) B" unfolding p by (cases f) simp_all
  have qq: "ri_act_plug [f] A = ri_act_plug (f # C) RIPZero" unfolding q by (cases f) simp_all
  have ii: "ri_active_address [f] @ i = ri_active_address (f # C)" unfolding ix by (cases f) simp_all
  show ?thesis unfolding ri_all_cut_def
    by (rule exI[where x="f # C"], rule exI[where x=I], rule exI[where x=V],
        rule exI[where x=B], rule conjI, rule cc, rule conjI, rule out, rule conjI, fact root,
        rule conjI, rule pp, rule conjI, rule ii, rule qq)
qed

lemma ri_all_cut_left:
  assumes cut: "ri_all_cut G T P i A" and wf: "ri_proc_wf G T Q"
  shows "ri_all_cut G T (RIPPar P Q) (RIBLeft # i) (RIPPar A Q)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have h: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have c: "ri_act_wf G T [RIAParL Q] G T" by (rule ri_act_wf.ALeft[OF h wf])
  show ?thesis using ri_all_cut_frame[OF cut c] by simp
qed
lemma ri_all_cut_right:
  assumes cut: "ri_all_cut G T Q i B" and wf: "ri_proc_wf G T P"
  shows "ri_all_cut G T (RIPPar P Q) (RIBRight # i) (RIPPar P B)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have h: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have c: "ri_act_wf G T [RIAParR P] G T" by (rule ri_act_wf.ARight[OF wf h])
  show ?thesis using ri_all_cut_frame[OF cut c] by simp
qed
lemma ri_all_cut_new:
  assumes cut: "ri_all_cut (G(a := Some K)) T P i A"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fresh: "a \<notin> dom G"
  shows "ri_all_cut G T (RIPNew a K P) (RIBBody # i) (RIPNew a K A)"
proof -
  have h: "ri_act_wf (G(a := Some K)) T [] (G(a := Some K)) T"
    by (rule ri_act_wf.AHole, rule ri_ctx_update_finite[OF fg], rule ft)
  have c: "ri_act_wf G T [RIANew a K] (G(a := Some K)) T"
    by (rule ri_act_wf.ANew[OF fg ft fresh h])
  show ?thesis using ri_all_cut_frame[OF cut c] by simp
qed

end
