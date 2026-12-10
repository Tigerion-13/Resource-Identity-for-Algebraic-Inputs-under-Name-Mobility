theory RI_SC_Substitution
  imports RI_SC_Transport
begin

section \<open>SC Substitution Inversion\<close>

(* Source theory: RI_SC_Substitution_Inversion (v1.1.0). Original body follows. *)

text \<open>Aligned elimination at prescribed fresh representatives. No
injectivity or finite support of the total substitution maps is needed.\<close>
lemma ri_subst_new_at:
  assumes r: "ri_proc_subst G T H U g s (RIPNew a K P) R"
    and a: "a \<notin> dom G" and b: "b \<notin> dom H"
  obtains A where "R = RIPNew b K A"
    "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P A"
proof -
  obtain a' b' K' X Y where same: "RIPNew a K P = RIPNew a' K' X"
    and shape: "R = RIPNew b' K' Y" and src: "a' \<notin> dom G" and dst: "b' \<notin> dom H"
    and body: "ri_proc_subst (G(a' := Some K')) T (H(b' := Some K')) U (g(a' := b')) s X Y"
    using r by (elim ri_subst_new_raw)
  note aligned_body = ri_subst_new_align(1)[OF ri_proc_subst_pair[OF r] a src b dst same body]
  note aligned_shape = ri_subst_new_align(2)[OF ri_proc_subst_pair[OF r] a src b dst same body]
  show thesis by (rule that, rule trans[OF shape aligned_shape], rule aligned_body)
qed

lemma ri_subst_nin_at:
  assumes r: "ri_proc_subst G T H U g s (RIPNIn a n K P) R"
    and n: "n \<notin> dom G" and m: "m \<notin> dom H"
  obtains A where "R = RIPNIn (g a) m K A"
    "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P A"
proof -
  obtain a' n' m' K' X Y where same: "RIPNIn a n K P = RIPNIn a' n' K' X"
    and shape: "R = RIPNIn (g a') m' K' Y" and src: "n' \<notin> dom G" and dst: "m' \<notin> dom H"
    and body: "ri_proc_subst (G(n' := Some K')) T (H(m' := Some K')) U (g(n' := m')) s X Y"
    using r by (elim ri_subst_nin_raw)
  note aligned_body = ri_subst_nin_align(1)[OF ri_proc_subst_pair[OF r] n src m dst same body]
  note aligned_shape = ri_subst_nin_align(2)[OF ri_proc_subst_pair[OF r] n src m dst same body]
  show thesis by (rule that, rule trans[OF shape aligned_shape], rule aligned_body)
qed

lemma ri_subst_vin_at:
  assumes r: "ri_proc_subst G T H U g s (RIPVIn e x P) R"
    and dim: "ri_input_dim G e D" and x: "x \<notin> dom T" and y: "y \<notin> dom U"
  obtains A where "R = RIPVIn (ri_rename g e) y A"
    "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P A"
proof -
  obtain e' x' y' D' X Y where same: "RIPVIn e x P = RIPVIn e' x' X"
    and shape: "R = RIPVIn (ri_rename g e') y' Y" and dim': "ri_input_dim G e' D'"
    and src: "x' \<notin> dom T" and dst: "y' \<notin> dom U"
    and body: "ri_proc_subst G (T(x' := Some D')) H (U(y' := Some D')) g (s(x' := RI_X y')) X Y"
    using r by (elim ri_subst_vin_raw)
  note aligned_body = ri_subst_vin_align(1)[OF ri_proc_subst_pair[OF r] x src y dst dim dim' same body]
  note aligned_shape = ri_subst_vin_align(2)[OF ri_proc_subst_pair[OF r] x src y dst dim dim' same body]
  show thesis by (rule that, rule trans[OF shape aligned_shape], rule aligned_body)
qed

lemma ri_subst_target_fresh_name:
  assumes r: "ri_proc_subst G T H U g s P Q" and b: "b \<notin> dom H"
  shows "b \<notin> ri_proc_names Q"
  using ri_proc_wf_names[OF ri_proc_subst_target[OF r]] b by auto

lemma ri_subst_two_fresh_names:
  fixes H :: "'d ri_nctx"
  assumes fin: "finite (dom H)"
  obtains b c where "b \<notin> dom H" "c \<notin> dom H" "b \<noteq> c"
proof -
  obtain b where b: "b \<notin> dom H" using ri_subst_fresh_decl[OF fin] by (elim exE)
  have f: "finite (dom (H(b := Some RINameKind)))" by (rule ri_ctx_update_finite[OF fin])
  obtain c where c: "c \<notin> dom (H(b := Some RINameKind))"
    using ri_subst_fresh_decl[OF f] by (elim exE)
  have c': "c \<notin> dom H" and ne: "b \<noteq> c" using c unfolding ri_scope_dom_update by auto
  show thesis by (rule that[OF b c' ne])
qed

lemma ri_sc_update_comm:
  assumes "a \<noteq> b"
  shows "(f(a := x))(b := y) = (f(b := y))(a := x)"
proof (rule ext)
  fix z
  show "((f(a := x))(b := y)) z = ((f(b := y))(a := x)) z"
  proof (cases "z = a")
    case True
    with assms show ?thesis by (simp add: fun_upd_apply)
  next
    case False
    then show ?thesis by (simp add: fun_upd_apply)
  qed
qed


section \<open>SC Substitution\<close>

(* Source theory: RI_SC_Substitution (v1.1.0). Original body follows. *)

text \<open>Transport every original SC generator along two actual
substitution derivations. The output classes need not have been produced
with the same binder choices. Align them before using the original rules.\<close>
lemma ri_sc_subst:
  assumes sc: "ri_sc G T P Q"
    and l: "ri_proc_subst G T H U g s P A"
    and r: "ri_proc_subst G T H U g s Q B"
  shows "ri_sc H U A B"
  using sc l r
proof (induction arbitrary: H U g s A B rule: ri_sc.induct)
  case SCRef
  have eq: "A = B" by (rule ri_proc_subst_unique[OF SCRef.prems])
  show ?case unfolding eq by (rule ri_sc.SCRef, rule ri_proc_subst_target[OF SCRef.prems(2)])
next
  case SCSym
  show ?case by (rule ri_sc.SCSym, rule SCSym.IH, rule SCSym.prems(2), rule SCSym.prems(1))
next
  case (SCTrans G T P Q R)
  have wf: "ri_proc_wf G T Q" by (rule ri_sc_target[OF SCTrans.hyps(1)])
  obtain C where c: "ri_proc_subst G T H U g s Q C"
    using ri_proc_subst_total[OF wf ri_proc_subst_pair[OF SCTrans.prems(1)]] by (elim exE)
  show ?case by (rule ri_sc.SCTrans, rule SCTrans.IH(1), rule SCTrans.prems(1), rule c,
    rule SCTrans.IH(2), rule c, rule SCTrans.prems(2))
next
  case (SCParUnit G T P)
  obtain X Z where shape: "A = RIPPar X Z" and x: "ri_proc_subst G T H U g s P X"
    and z: "ri_proc_subst G T H U g s RIPZero Z"
    using SCParUnit.prems(1) by (elim ri_subst_par_inv)
  have ez: "Z = RIPZero" by (rule ri_subst_zero_inv[OF z])
  have ex: "X = B" by (rule ri_proc_subst_unique[OF x SCParUnit.prems(2)])
  have lhs: "ri_proc_wf H U (RIPPar B RIPZero)"
    by (rule ri_proc_subst_target[OF SCParUnit.prems(1), unfolded shape ez ex])
  show ?case unfolding shape ez ex
    by (rule ri_sc.SCParUnit[OF lhs ri_proc_subst_target[OF SCParUnit.prems(2)]])
next
  case (SCParComm G T P Q)
  obtain X Y where a: "A = RIPPar X Y" and x: "ri_proc_subst G T H U g s P X"
    and y: "ri_proc_subst G T H U g s Q Y" using SCParComm.prems(1) by (elim ri_subst_par_inv)
  obtain Y' X' where b: "B = RIPPar Y' X'" and y': "ri_proc_subst G T H U g s Q Y'"
    and x': "ri_proc_subst G T H U g s P X'" using SCParComm.prems(2) by (elim ri_subst_par_inv)
  have ex: "X' = X" by (rule ri_proc_subst_unique[OF x' x])
  have ey: "Y' = Y" by (rule ri_proc_subst_unique[OF y' y])
  have lhs: "ri_proc_wf H U (RIPPar X Y)" by (rule ri_proc_subst_target[OF SCParComm.prems(1), unfolded a])
  have rhs: "ri_proc_wf H U (RIPPar Y X)" by (rule ri_proc_subst_target[OF SCParComm.prems(2), unfolded b ex ey])
  show ?case unfolding a b ex ey by (rule ri_sc.SCParComm[OF lhs rhs])
next
  case (SCParAssoc G T P Q R)
  obtain XY Z where a: "A = RIPPar XY Z" and xy: "ri_proc_subst G T H U g s (RIPPar P Q) XY"
    and z: "ri_proc_subst G T H U g s R Z" by (rule ri_subst_par_inv[OF SCParAssoc.prems(1)])
  obtain X Y where aa: "XY = RIPPar X Y" and x: "ri_proc_subst G T H U g s P X"
    and y: "ri_proc_subst G T H U g s Q Y" using xy by (elim ri_subst_par_inv)
  obtain X' YZ where b: "B = RIPPar X' YZ" and x': "ri_proc_subst G T H U g s P X'"
    and yz: "ri_proc_subst G T H U g s (RIPPar Q R) YZ" by (rule ri_subst_par_inv[OF SCParAssoc.prems(2)])
  obtain Y' Z' where bb: "YZ = RIPPar Y' Z'" and y': "ri_proc_subst G T H U g s Q Y'"
    and z': "ri_proc_subst G T H U g s R Z'" using yz by (elim ri_subst_par_inv)
  have ex: "X' = X" by (rule ri_proc_subst_unique[OF x' x])
  have ey: "Y' = Y" by (rule ri_proc_subst_unique[OF y' y])
  have ez: "Z' = Z" by (rule ri_proc_subst_unique[OF z' z])
  have lhs: "ri_proc_wf H U (RIPPar (RIPPar X Y) Z)" by (rule ri_proc_subst_target[OF SCParAssoc.prems(1), unfolded a aa])
  have rhs: "ri_proc_wf H U (RIPPar X (RIPPar Y Z))" by (rule ri_proc_subst_target[OF SCParAssoc.prems(2), unfolded b bb ex ey ez])
  show ?case unfolding a aa b bb ex ey ez by (rule ri_sc.SCParAssoc[OF lhs rhs])
next
  case (SCNewUnit n G T K)
  note pair = ri_proc_subst_pair[OF SCNewUnit.prems(1)]
  obtain m where m: "m \<notin> dom H" using ri_subst_fresh_decl[OF ri_subst_pair_finite(3)[OF pair]] by (elim exE)
  obtain X where a: "A = RIPNew m K X" and x: "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s RIPZero X"
    by (rule ri_subst_new_at[OF SCNewUnit.prems(1) SCNewUnit.hyps(1) m]) 
  have ex: "X = RIPZero" by (rule ri_subst_zero_inv[OF x])
  have eb: "B = RIPZero" by (rule ri_subst_zero_inv[OF SCNewUnit.prems(2)])
  show ?case unfolding a ex eb by (rule ri_sc_new_unit[OF ri_subst_pair_finite(3,4)[OF pair] m])
next
  case (SCNewComm a G b T K L P)
  note pair = ri_proc_subst_pair[OF SCNewComm.prems(1)]
  obtain c d where c: "c \<notin> dom H" and d: "d \<notin> dom H" and cd: "c \<noteq> d"
    using ri_subst_pair_finite(3)[OF pair] by (elim ri_subst_two_fresh_names)
  obtain X where sa: "A = RIPNew c K X"
    and rx: "ri_proc_subst (G(a := Some K)) T (H(c := Some K)) U (g(a := c)) s (RIPNew b L P) X"
    by (rule ri_subst_new_at[OF SCNewComm.prems(1) SCNewComm.hyps(1) c])
  have sb: "b \<notin> dom (G(a := Some K))" using SCNewComm.hyps(2,3) unfolding ri_scope_dom_update by auto
  have sd: "d \<notin> dom (H(c := Some K))" using d cd unfolding ri_scope_dom_update by auto
  obtain Y where sx: "X = RIPNew d L Y"
    and ry: "ri_proc_subst ((G(a := Some K))(b := Some L)) T ((H(c := Some K))(d := Some L)) U ((g(a := c))(b := d)) s P Y"
    by (rule ri_subst_new_at[OF rx sb sd])
  obtain X' where sB: "B = RIPNew d L X'"
    and rx': "ri_proc_subst (G(b := Some L)) T (H(d := Some L)) U (g(b := d)) s (RIPNew a K P) X'"
    by (rule ri_subst_new_at[OF SCNewComm.prems(2) SCNewComm.hyps(2) d])
  have sa': "a \<notin> dom (G(b := Some L))" using SCNewComm.hyps(1,3) unfolding ri_scope_dom_update by auto
  have sc': "c \<notin> dom (H(d := Some L))" using c cd unfolding ri_scope_dom_update by auto
  obtain Y' where sx': "X' = RIPNew c K Y'"
    and ry': "ri_proc_subst ((G(b := Some L))(a := Some K)) T ((H(d := Some L))(c := Some K)) U ((g(b := d))(a := c)) s P Y'"
    by (rule ri_subst_new_at[OF rx' sa' sc'])
  have ge: "(G(a := Some K))(b := Some L) = (G(b := Some L))(a := Some K)"
    by (rule ri_sc_update_comm[OF SCNewComm.hyps(3)])
  have he: "(H(c := Some K))(d := Some L) = (H(d := Some L))(c := Some K)" by (rule ri_sc_update_comm[OF cd])
  have me: "(g(a := c))(b := d) = (g(b := d))(a := c)" by (rule ri_sc_update_comm[OF SCNewComm.hyps(3)])
  have eq: "Y' = Y" by (rule ri_proc_subst_unique[OF ry' ry[unfolded ge he me]])
  have lhs: "ri_proc_wf H U (RIPNew c K (RIPNew d L Y))" by (rule ri_proc_subst_target[OF SCNewComm.prems(1), unfolded sa sx])
  have rhs: "ri_proc_wf H U (RIPNew d L (RIPNew c K Y))" by (rule ri_proc_subst_target[OF SCNewComm.prems(2), unfolded sB sx' eq])
  show ?case unfolding sa sx sB sx' eq by (rule ri_sc.SCNewComm[OF c d cd lhs rhs])
next
  case (SCExtr a G P T K Q)
  note pair = ri_proc_subst_pair[OF SCExtr.prems(1)]
  obtain b where b: "b \<notin> dom H" using ri_subst_fresh_decl[OF ri_subst_pair_finite(3)[OF pair]] by (elim exE)
  obtain Z where sa: "A = RIPNew b K Z"
    and rz: "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s (RIPPar P Q) Z"
    by (rule ri_subst_new_at[OF SCExtr.prems(1) SCExtr.hyps(1) b])
  obtain X Y where sz: "Z = RIPPar X Y"
    and x: "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P X"
    and y: "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s Q Y"
    using rz by (elim ri_subst_par_inv)
  obtain X' V where sB: "B = RIPPar X' V" and x': "ri_proc_subst G T H U g s P X'"
    and v: "ri_proc_subst G T H U g s (RIPNew a K Q) V"
    using SCExtr.prems(2) by (elim ri_subst_par_inv)
  obtain Y' where sv: "V = RIPNew b K Y'"
    and y': "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s Q Y'"
    by (rule ri_subst_new_at[OF v SCExtr.hyps(1) b])
  have lift: "ri_subst_pair (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s"
    by (rule ri_subst_pair_name_lift[OF pair SCExtr.hyps(1) b])
  have eg: "ri_ctx_extends G (G(a := Some K))" by (rule ri_ctx_fresh_extend[OF SCExtr.hyps(1)])
  have eh: "ri_ctx_extends H (H(b := Some K))" by (rule ri_ctx_fresh_extend[OF b])
  have et: "ri_ctx_extends T T" and eu: "ri_ctx_extends U U" by (simp_all add: ri_ctx_extends_def)
  have ag: "ri_maps_agree G T g s (g(a := b)) s" using SCExtr.hyps(1) unfolding ri_maps_agree_def by auto
  have xx: "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P X'"
    by (rule ri_proc_subst_context_extension[OF x' lift eg et eh eu ag])
  have ex: "X = X'" by (rule ri_proc_subst_unique[OF x xx])
  have ey: "Y = Y'" by (rule ri_proc_subst_unique[OF y y'])
  have unused: "b \<notin> ri_proc_names X'" by (rule ri_subst_target_fresh_name[OF x' b])
  have lhs: "ri_proc_wf H U (RIPNew b K (RIPPar X' Y'))"
    by (rule ri_proc_subst_target[OF SCExtr.prems(1), unfolded sa sz ex ey])
  have rhs: "ri_proc_wf H U (RIPPar X' (RIPNew b K Y'))"
    by (rule ri_proc_subst_target[OF SCExtr.prems(2), unfolded sB sv])
  show ?case unfolding sa sz sB sv ex ey by (rule ri_sc.SCExtr[OF b unused lhs rhs])
next
  case (SCAlgOut G a D T v w)
  note pair = ri_proc_subst_pair[OF SCAlgOut.prems(1)]
  have sa: "A = RIPVOut (g a) (ri_subst_expr s id v)" by (rule ri_subst_vout_inv[OF SCAlgOut.prems(1)])
  have sb: "B = RIPVOut (g a) (ri_subst_expr s id w)" by (rule ri_subst_vout_inv[OF SCAlgOut.prems(2)])
  have decl: "H (g a) = Some (RIValueKind D)" by (rule ri_typed_map_kind[OF ri_subst_pair_name[OF pair] SCAlgOut.hyps(1)])
  have eq: "ri_value_eq U D (ri_subst_expr s id v) (ri_subst_expr s id w)"
    by (rule ri_value_eq_subst[OF SCAlgOut.hyps(2) ri_subst_pair_value[OF pair]])
  show ?case unfolding sa sb by (rule ri_sc.SCAlgOut[OF decl eq
    ri_proc_subst_target[OF SCAlgOut.prems(1), unfolded sa]
    ri_proc_subst_target[OF SCAlgOut.prems(2), unfolded sb]])
next
  case (SCAlgNGuard G c d T P)
  obtain X where sa: "A = RIPNGuard (ri_ncond_rename g c) X" and x: "ri_proc_subst G T H U g s P X"
    using SCAlgNGuard.prems(1) by (elim ri_subst_ng_inv)
  obtain Y where sb: "B = RIPNGuard (ri_ncond_rename g d) Y" and y: "ri_proc_subst G T H U g s P Y"
    using SCAlgNGuard.prems(2) by (elim ri_subst_ng_inv)
  have eq: "Y = X" by (rule ri_proc_subst_unique[OF y x])
  note pair = ri_proc_subst_pair[OF SCAlgNGuard.prems(1)]
  note cond = ri_ncond_eq_rename[OF SCAlgNGuard.hyps(1) ri_subst_pair_name[OF pair]]
  show ?case unfolding sa sb eq by (rule ri_sc.SCAlgNGuard[OF cond
    ri_proc_subst_target[OF SCAlgNGuard.prems(1), unfolded sa]
    ri_proc_subst_target[OF SCAlgNGuard.prems(2), unfolded sb eq]])
next
  case (SCAlgVGuard T c d G P)
  obtain X where sa: "A = RIPVGuard (ri_vcond_subst s c) X" and x: "ri_proc_subst G T H U g s P X"
    using SCAlgVGuard.prems(1) by (elim ri_subst_vg_inv)
  obtain Y where sb: "B = RIPVGuard (ri_vcond_subst s d) Y" and y: "ri_proc_subst G T H U g s P Y"
    using SCAlgVGuard.prems(2) by (elim ri_subst_vg_inv)
  have eq: "Y = X" by (rule ri_proc_subst_unique[OF y x])
  note pair = ri_proc_subst_pair[OF SCAlgVGuard.prems(1)]
  note cond = ri_vcond_eq_subst[OF SCAlgVGuard.hyps(1) ri_subst_pair_value[OF pair]]
  show ?case unfolding sa sb eq by (rule ri_sc.SCAlgVGuard[OF cond
    ri_proc_subst_target[OF SCAlgVGuard.prems(1), unfolded sa]
    ri_proc_subst_target[OF SCAlgVGuard.prems(2), unfolded sb eq]])
next
  case (SCPar G T P P' Q Q')
  obtain X Y where sa: "A = RIPPar X Y" and x: "ri_proc_subst G T H U g s P X" and y: "ri_proc_subst G T H U g s Q Y"
    using SCPar.prems(1) by (elim ri_subst_par_inv)
  obtain X' Y' where sb: "B = RIPPar X' Y'" and x': "ri_proc_subst G T H U g s P' X'" and y': "ri_proc_subst G T H U g s Q' Y'"
    using SCPar.prems(2) by (elim ri_subst_par_inv)
  show ?case unfolding sa sb by (rule ri_sc.SCPar, rule SCPar.IH(1), rule x, rule x', rule SCPar.IH(2), rule y, rule y')
next
  case (SCRep G T P Q)
  obtain X where sa: "A = RIPRep X" and x: "ri_proc_subst G T H U g s P X" using SCRep.prems(1) by (elim ri_subst_rep_inv)
  obtain Y where sb: "B = RIPRep Y" and y: "ri_proc_subst G T H U g s Q Y" using SCRep.prems(2) by (elim ri_subst_rep_inv)
  show ?case unfolding sa sb by (rule ri_sc.SCRep, rule SCRep.IH, rule x, rule y)
next
  case (SCNew G T a K P Q)
  note pair = ri_proc_subst_pair[OF SCNew.prems(1)]
  note fin = ri_subst_pair_finite[OF pair]
  obtain b where b: "b \<notin> dom H" using ri_subst_fresh_decl[OF fin(3)] by (elim exE)
  obtain X where sa: "A = RIPNew b K X" and x: "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P X"
    by (rule ri_subst_new_at[OF SCNew.prems(1) SCNew.hyps(3) b])
  obtain Y where sb: "B = RIPNew b K Y" and y: "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s Q Y"
    by (rule ri_subst_new_at[OF SCNew.prems(2) SCNew.hyps(3) b])
  show ?case unfolding sa sb by (rule ri_sc.SCNew[OF fin(3,4) b], rule SCNew.IH, rule x, rule y)
next
  case (SCNIn G T a n K P Q)
  note pair = ri_proc_subst_pair[OF SCNIn.prems(1)]
  note fin = ri_subst_pair_finite[OF pair]
  obtain m where m: "m \<notin> dom H" using ri_subst_fresh_decl[OF fin(3)] by (elim exE)
  obtain X where sa: "A = RIPNIn (g a) m K X" and x: "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P X"
    by (rule ri_subst_nin_at[OF SCNIn.prems(1) SCNIn.hyps(4) m])
  obtain Y where sb: "B = RIPNIn (g a) m K Y" and y: "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s Q Y"
    by (rule ri_subst_nin_at[OF SCNIn.prems(2) SCNIn.hyps(4) m])
  have decl: "H (g a) = Some RINameKind" by (rule ri_typed_map_kind[OF ri_subst_pair_name[OF pair] SCNIn.hyps(3)])
  show ?case unfolding sa sb by (rule ri_sc.SCNIn[OF fin(3,4) decl m], rule SCNIn.IH, rule x, rule y)
next
  case (SCVIn G T e D x P Q)
  note pair = ri_proc_subst_pair[OF SCVIn.prems(1)]
  note fin = ri_subst_pair_finite[OF pair]
  obtain y where y: "y \<notin> dom U" using ri_subst_fresh_decl[OF fin(4)] by (elim exE)
  obtain X where sa: "A = RIPVIn (ri_rename g e) y X" and rx: "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P X"
    by (rule ri_subst_vin_at[OF SCVIn.prems(1) SCVIn.hyps(3,4) y])
  obtain Y where sb: "B = RIPVIn (ri_rename g e) y Y" and ry: "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) Q Y"
    by (rule ri_subst_vin_at[OF SCVIn.prems(2) SCVIn.hyps(3,4) y])
  have dim: "ri_input_dim H (ri_rename g e) D" by (rule ri_input_dim_rename[OF SCVIn.hyps(3) ri_subst_pair_name[OF pair]])
  show ?case unfolding sa sb by (rule ri_sc.SCVIn[OF fin(3,4) dim y], rule SCVIn.IH, rule rx, rule ry)
next
  case (SCNGuard G T c P Q)
  obtain X where sa: "A = RIPNGuard (ri_ncond_rename g c) X" and x: "ri_proc_subst G T H U g s P X"
    using SCNGuard.prems(1) by (elim ri_subst_ng_inv)
  obtain Y where sb: "B = RIPNGuard (ri_ncond_rename g c) Y" and y: "ri_proc_subst G T H U g s Q Y"
    using SCNGuard.prems(2) by (elim ri_subst_ng_inv)
  note pair = ri_proc_subst_pair[OF SCNGuard.prems(1)]
  note fin = ri_subst_pair_finite[OF pair]
  note cond = ri_ncond_wf_rename[OF SCNGuard.hyps(3) ri_subst_pair_name[OF pair]]
  show ?case unfolding sa sb by (rule ri_sc.SCNGuard[OF fin(3,4) cond], rule SCNGuard.IH, rule x, rule y)
next
  case (SCVGuard G T c P Q)
  obtain X where sa: "A = RIPVGuard (ri_vcond_subst s c) X" and x: "ri_proc_subst G T H U g s P X"
    using SCVGuard.prems(1) by (elim ri_subst_vg_inv)
  obtain Y where sb: "B = RIPVGuard (ri_vcond_subst s c) Y" and y: "ri_proc_subst G T H U g s Q Y"
    using SCVGuard.prems(2) by (elim ri_subst_vg_inv)
  note pair = ri_proc_subst_pair[OF SCVGuard.prems(1)]
  note fin = ri_subst_pair_finite[OF pair]
  note cond = ri_vcond_wf_subst[OF SCVGuard.hyps(3) ri_subst_pair_value[OF pair]]
  show ?case unfolding sa sb by (rule ri_sc.SCVGuard[OF fin(3,4) cond], rule SCVGuard.IH, rule x, rule y)
qed

lemma ri_sc_psubst:
  assumes sc: "ri_sc G T P Q" and pair: "ri_subst_pair G T H U g s"
  shows "ri_sc H U (ri_psubst G T H U g s P) (ri_psubst G T H U g s Q)"
  by (rule ri_sc_subst[OF sc ri_psubst_graph[OF ri_sc_source[OF sc] pair] ri_psubst_graph[OF ri_sc_target[OF sc] pair]])

lemma ri_sc_weaken:
  assumes sc: "ri_sc G T P Q" and fh: "finite (dom H)" and fu: "finite (dom U)"
    and eg: "ri_ctx_extends G H" and et: "ri_ctx_extends T U"
  shows "ri_sc H U P Q"
  by (rule ri_sc_subst[OF sc ri_proc_subst_extension_id[OF ri_sc_source[OF sc] fh fu eg et]
    ri_proc_subst_extension_id[OF ri_sc_target[OF sc] fh fu eg et]])

end
