theory RI_Boundary_Cut_Alignment
  imports RI_Boundary_Typed_Provenance
begin

text \<open>Two presentations of the same active occurrence may choose
  different representatives of a restriction. Align the actual bodies
  before comparing the erased bodies. Support shrinkage is essential:
  freshness for the original body implies freshness for the erased one.\<close>

lemma ri_active_address_transport:
  "ri_active_address (ri_act_transport p C) = ri_active_address C"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all only: ri_act_transport.simps ri_active_address.simps Cons.IH)
qed

lemma ri_boundary_cut_new_align:
  fixes C D :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list"
  assumes src_eq: "RIPNew n K (ri_act_plug C (RIPVOut a v)) = RIPNew m L (ri_act_plug D (RIPVOut b w))"
    and path_eq: "ri_active_address C = ri_active_address D"
    and ih: "\<And>E b' w'. ri_act_plug C (RIPVOut a v) = ri_act_plug E (RIPVOut b' w') \<Longrightarrow>
      ri_active_address C = ri_active_address E \<Longrightarrow> ri_act_plug C RIPZero = ri_act_plug E RIPZero"
  shows "RIPNew n K (ri_act_plug C RIPZero) = RIPNew m L (ri_act_plug D RIPZero)"
proof -
  have kind: "L = K" using src_eq by (simp add: ri_proc.eq_iff)
  show ?thesis
  proof (cases "n = m")
    case True
    have body: "ri_act_plug C (RIPVOut a v) = ri_act_plug D (RIPVOut b w)"
      using src_eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    have cut: "ri_act_plug C RIPZero = ri_act_plug D RIPZero" by (rule ih[OF body path_eq])
    show ?thesis by (simp only: cut True kind)
  next
    case False
    let ?p = "(atom m \<rightleftharpoons> atom n)"
    let ?B = "ri_act_plug D (RIPVOut b w)"
    have fresh: "atom n \<sharp> RIPNew n K (ri_act_plug C (RIPVOut a v))"
      by (simp add: fresh_def ri_proc_supp_new)
    have fresh': "atom n \<sharp> RIPNew m L ?B" by (fact fresh[unfolded src_eq])
    have fb: "atom n \<sharp> ?B" using fresh' False by (auto simp: fresh_def ri_proc_supp_new)
    have alpha: "RIPNew m L ?B = RIPNew n L (?p \<bullet> ?B)" by (rule ri_proc_new_alpha[OF fb])
    have aligned: "RIPNew n K (ri_act_plug C (RIPVOut a v)) = RIPNew n L (?p \<bullet> ?B)"
      by (rule trans[OF src_eq alpha])
    have body0: "ri_act_plug C (RIPVOut a v) = ?p \<bullet> ?B"
      using aligned by (simp add: ri_proc.eq_iff Abs1_eq)
    have moved: "ri_act_plug (ri_act_transport ?p D) (RIPVOut (?p \<bullet> b) (?p \<bullet> w)) = ?p \<bullet> ?B"
      using ri_act_plug_perm[where p="?p" and A=D and P="RIPVOut b w :: 'd ri_proc"]
      by (simp only: ri_proc.perm_simps)
    have body: "ri_act_plug C (RIPVOut a v) = ri_act_plug (ri_act_transport ?p D) (RIPVOut (?p \<bullet> b) (?p \<bullet> w))"
      by (rule trans[OF body0 moved[symmetric]])
    have path': "ri_active_address C = ri_active_address (ri_act_transport ?p D)"
      by (simp only: ri_active_address_transport path_eq)
    have cut: "ri_act_plug C RIPZero = ri_act_plug (ri_act_transport ?p D) RIPZero"
      by (rule ih[OF body path'])
    have move0: "ri_act_plug (ri_act_transport ?p D) RIPZero = ?p \<bullet> ri_act_plug D RIPZero"
      using ri_act_plug_perm[where p="?p" and A=D and P="RIPZero :: 'd ri_proc"]
      by (simp only: ri_proc.perm_simps)
    have cut0: "ri_act_plug C RIPZero = ?p \<bullet> ri_act_plug D RIPZero" by (rule trans[OF cut move0])
    have shrink: "supp (ri_act_plug D RIPZero) \<subseteq> supp ?B" by (rule ri_boundary_plug_cut_support)
    have fz: "atom n \<sharp> ri_act_plug D RIPZero" using fb shrink unfolding fresh_def by auto
    have alpha0: "RIPNew m L (ri_act_plug D RIPZero) = RIPNew n L (?p \<bullet> ri_act_plug D RIPZero)"
      by (rule ri_proc_new_alpha[OF fz])
    have lhs: "RIPNew n K (ri_act_plug C RIPZero) = RIPNew n L (?p \<bullet> ri_act_plug D RIPZero)"
      by (simp only: cut0 kind)
    show ?thesis by (rule trans[OF lhs alpha0[symmetric]])
  qed
qed

lemma ri_boundary_cut_context_unique:
  fixes C D :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list"
  assumes src_eq: "ri_act_plug C (RIPVOut a v) = ri_act_plug D (RIPVOut b w)"
    and path_eq: "ri_active_address C = ri_active_address D"
  shows "ri_act_plug C RIPZero = ri_act_plug D RIPZero"
  using src_eq path_eq
proof (induction C arbitrary: D b w)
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
        have se: "RIPPar (ri_act_plug C (RIPVOut a v)) R = RIPPar (ri_act_plug E (RIPVOut b w)) S"
          using src by (simp only: lf ds RIAParL ri_act_plug.simps)
        have body: "ri_act_plug C (RIPVOut a v) = ri_act_plug E (RIPVOut b w)"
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
        have se: "RIPPar R (ri_act_plug C (RIPVOut a v)) = RIPPar S (ri_act_plug E (RIPVOut b w))"
          using src by (simp only: lf ds RIAParR ri_act_plug.simps)
        have body: "ri_act_plug C (RIPVOut a v) = ri_act_plug E (RIPVOut b w)" using se by (simp add: ri_proc.eq_iff)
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
        have se: "RIPNew n K (ri_act_plug C (RIPVOut a v)) = RIPNew m L (ri_act_plug E (RIPVOut b w))"
          using src by (simp only: lf ds RIANew ri_act_plug.simps)
        have addr: "ri_active_address C = ri_active_address E" using addr_eq by (simp add: lf ds RIANew)
        have cut: "RIPNew n K (ri_act_plug C RIPZero) = RIPNew m L (ri_act_plug E RIPZero)"
        proof (rule ri_boundary_cut_new_align[OF se addr])
          fix F b' w'
          assume e: "ri_act_plug C (RIPVOut a v) = ri_act_plug F (RIPVOut b' w')"
            and p: "ri_active_address C = ri_active_address F"
          show "ri_act_plug C RIPZero = ri_act_plug F RIPZero" by (rule ih[OF e p])
        qed
        show ?thesis by (simp only: lf ds RIANew ri_act_plug.simps cut)
      qed
    qed
  qed
qed

lemma ri_boundary_cut_unique:
  assumes h: "ri_boundary_cut G T P i Q" and k: "ri_boundary_cut H U P i R"
  shows "Q = R"
proof -
  obtain C a v where p: "P = ri_act_plug C (RIPVOut a v)" and i: "i = ri_active_address C"
    and q: "Q = ri_act_plug C RIPZero" using h unfolding ri_boundary_cut_def by (elim exE conjE)
  obtain D b w where p': "P = ri_act_plug D (RIPVOut b w)" and i': "i = ri_active_address D"
    and r: "R = ri_act_plug D RIPZero" using k unfolding ri_boundary_cut_def by (elim exE conjE)
  have eq: "ri_act_plug C (RIPVOut a v) = ri_act_plug D (RIPVOut b w)" by (rule trans[OF p[symmetric] p'])
  have addr: "ri_active_address C = ri_active_address D" by (rule trans[OF i[symmetric] i'])
  show ?thesis unfolding q r by (rule ri_boundary_cut_context_unique[OF eq addr])
qed

end
