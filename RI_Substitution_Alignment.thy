theory RI_Substitution_Alignment
  imports RI_Substitution_Refresh
begin

text \<open>Convert a typed binder representative to any other name absent
  from the outer context. The same-binder case is included: the name
  need not be fresh for the body if it is already the bound name.\<close>

lemma ri_name_body_fresh:
  assumes wf: "ri_proc_wf (G(a := Some K)) T P"
    and absent: "b \<notin> dom G" and ne: "b \<noteq> a"
  shows "atom b \<sharp> P"
proof -
  have sub: "ri_proc_names P \<subseteq> insert a (dom G)"
    by (rule ri_proc_wf_names[OF wf, unfolded ri_scope_dom_update])
  have "b \<notin> ri_proc_names P" using sub absent ne by auto
  then show ?thesis by (rule ri_proc_name_fresh[THEN iffD2])
qed

lemma ri_value_body_fresh:
  assumes wf: "ri_proc_wf G (T(x := Some D)) P"
    and absent: "y \<notin> dom T" and ne: "y \<noteq> x"
  shows "atom y \<sharp> P"
proof -
  have sub: "ri_proc_vars P \<subseteq> insert x (dom T)"
    by (rule ri_proc_wf_vars[OF wf, unfolded ri_scope_dom_update])
  have "y \<notin> ri_proc_vars P" using sub absent ne by auto
  then show ?thesis by (rule ri_proc_var_fresh[THEN iffD2])
qed

lemma ri_new_typed_alpha:
  assumes wf: "ri_proc_wf (G(a := Some K)) T P" and absent: "b \<notin> dom G"
  shows "RIPNew a K P = RIPNew b K ((atom a \<rightleftharpoons> atom b) \<bullet> P)"
proof (cases "b = a")
  case True show ?thesis unfolding True by simp
next
  case False
  have fr: "atom b \<sharp> P" by (rule ri_name_body_fresh[OF wf absent False])
  show ?thesis by (rule ri_proc_new_alpha[OF fr])
qed

lemma ri_nin_typed_alpha:
  assumes wf: "ri_proc_wf (G(n := Some K)) T P" and absent: "m \<notin> dom G"
  shows "RIPNIn a n K P = RIPNIn a m K ((atom n \<rightleftharpoons> atom m) \<bullet> P)"
proof (cases "m = n")
  case True show ?thesis unfolding True by simp
next
  case False
  have fr: "atom m \<sharp> P" by (rule ri_name_body_fresh[OF wf absent False])
  show ?thesis by (rule ri_proc_nin_alpha[OF fr])
qed

lemma ri_vin_typed_alpha:
  assumes wf: "ri_proc_wf G (T(x := Some D)) P" and absent: "y \<notin> dom T"
  shows "RIPVIn e x P = RIPVIn e y ((atom x \<rightleftharpoons> atom y) \<bullet> P)"
proof (cases "y = x")
  case True show ?thesis unfolding True by simp
next
  case False
  have fr: "atom y \<sharp> P" by (rule ri_value_body_fresh[OF wf absent False])
  show ?thesis by (rule ri_proc_vin_alpha[OF fr])
qed

text \<open>Aligned constructor equations for actual substitution bodies.
  The first two premises refer to the fresh binders chosen by the first
  derivation; the input equality compares the alpha classes of two
  presentations. Refresh the second derivation to the first one's
  binders before comparing recursive results. These lemmas do not assume
  determinacy of the relation, nor that the original binders agree.\<close>

lemma ri_subst_new_align:
  assumes pair: "ri_subst_pair G T H U g s"
    and src: "a \<notin> dom G" "a' \<notin> dom G"
    and dst: "b \<notin> dom H" "b' \<notin> dom H"
    and same: "RIPNew a K P = RIPNew a' K' P'"
    and r: "ri_proc_subst (G(a' := Some K')) T (H(b' := Some K')) U (g(a' := b')) s P' Q'"
  shows "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P
             ((atom b' \<rightleftharpoons> atom b) \<bullet> Q')"
    and "RIPNew b' K' Q' = RIPNew b K ((atom b' \<rightleftharpoons> atom b) \<bullet> Q')"
proof -
  let ?p = "(atom a' \<rightleftharpoons> atom a)"
  let ?q = "(atom b' \<rightleftharpoons> atom b)"
  have kind: "K' = K" using same by (simp add: ri_proc.eq_iff)
  have wf: "ri_proc_wf (G(a' := Some K')) T P'" by (rule ri_proc_subst_source[OF r])
  have ae: "RIPNew a' K' P' = RIPNew a K' (?p \<bullet> P')"
    by (rule ri_new_typed_alpha[OF wf src(1)])
  have same_binder: "RIPNew a K P = RIPNew a K (?p \<bullet> P')"
    proof -
    have e: "RIPNew a K P = RIPNew a K' (?p \<bullet> P')"
      by (rule trans[OF same ae])
    show ?thesis by (rule e[unfolded kind])
  qed
  have body_eq: "?p \<bullet> P' = P"
    using same_binder by (simp add: ri_proc.eq_iff Abs1_eq)
  have refreshed: "ri_proc_subst (G(a := Some K')) T (H(b := Some K')) U (g(a := b)) s
      (?p \<bullet> P') (?q \<bullet> Q')"
    by (rule ri_proc_subst_name_refresh[OF pair src(2) src(1) dst(2) dst(1) r])
  show "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P (?q \<bullet> Q')"
    by (rule refreshed[unfolded kind body_eq])
  have wf': "ri_proc_wf (H(b' := Some K')) U Q'" by (rule ri_proc_subst_target[OF r])
  have eq: "RIPNew b' K' Q' = RIPNew b K' (?q \<bullet> Q')"
    by (rule ri_new_typed_alpha[OF wf' dst(1)])
  have rhs_eq: "RIPNew b K' (?q \<bullet> Q') = RIPNew b K (?q \<bullet> Q')"
    by (simp only: kind)
  show "RIPNew b' K' Q' = RIPNew b K (?q \<bullet> Q')"
    by (rule trans[OF eq rhs_eq])
qed

lemma ri_subst_nin_align:
  assumes pair: "ri_subst_pair G T H U g s"
    and src: "n \<notin> dom G" "n' \<notin> dom G"
    and dst: "m \<notin> dom H" "m' \<notin> dom H"
    and same: "RIPNIn a n K P = RIPNIn a' n' K' P'"
    and r: "ri_proc_subst (G(n' := Some K')) T (H(m' := Some K')) U (g(n' := m')) s P' Q'"
  shows "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P
              ((atom m' \<rightleftharpoons> atom m) \<bullet> Q')"
    and "RIPNIn (g a') m' K' Q' = RIPNIn (g a) m K ((atom m' \<rightleftharpoons> atom m) \<bullet> Q')"
proof -
  let ?p = "(atom n' \<rightleftharpoons> atom n)"
  let ?q = "(atom m' \<rightleftharpoons> atom m)"
  have kind: "K' = K" using same by (simp add: ri_proc.eq_iff)
  have subject: "a' = a" using same by (simp add: ri_proc.eq_iff)
  have wf: "ri_proc_wf (G(n' := Some K')) T P'" by (rule ri_proc_subst_source[OF r])
  have ae: "RIPNIn a' n' K' P' = RIPNIn a' n K' (?p \<bullet> P')"
    by (rule ri_nin_typed_alpha[OF wf src(1)])
  have sb: "RIPNIn a n K P = RIPNIn a n K (?p \<bullet> P')"
  proof -
    have e: "RIPNIn a n K P = RIPNIn a' n K' (?p \<bullet> P')"
      by (rule trans[OF same ae])
    show ?thesis by (rule e[unfolded kind subject])
  qed
  have body_eq: "?p \<bullet> P' = P" using sb by (simp add: ri_proc.eq_iff Abs1_eq)
  have refreshed: "ri_proc_subst (G(n := Some K')) T (H(m := Some K')) U (g(n := m)) s
      (?p \<bullet> P') (?q \<bullet> Q')"
    by (rule ri_proc_subst_name_refresh[OF pair src(2) src(1) dst(2) dst(1) r])
  show "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P (?q \<bullet> Q')"
    by (rule refreshed[unfolded kind body_eq])
  have wf': "ri_proc_wf (H(m' := Some K')) U Q'" by (rule ri_proc_subst_target[OF r])
  have eq: "RIPNIn (g a') m' K' Q' = RIPNIn (g a') m K' (?q \<bullet> Q')"
    by (rule ri_nin_typed_alpha[OF wf' dst(1)])
  have res: "RIPNIn (g a') m' K' Q' = RIPNIn (g a) m K (?q \<bullet> Q')"
    using eq kind subject by simp
  show "RIPNIn (g a') m' K' Q' = RIPNIn (g a) m K (?q \<bullet> Q')" by (rule res)
qed

lemma ri_subst_vin_align:
  assumes pair: "ri_subst_pair G T H U g s"
    and src: "x \<notin> dom T" "x' \<notin> dom T"
    and dst: "y \<notin> dom U" "y' \<notin> dom U"
    and dim: "ri_input_dim G e D" "ri_input_dim G e' D'"
    and same: "RIPVIn e x P = RIPVIn e' x' P'"
    and r: "ri_proc_subst G (T(x' := Some D')) H (U(y' := Some D')) g (s(x' := RI_X y')) P' Q'"
  shows "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P
              ((atom y' \<rightleftharpoons> atom y) \<bullet> Q')"
    and "RIPVIn (ri_rename g e') y' Q' = RIPVIn (ri_rename g e) y ((atom y' \<rightleftharpoons> atom y) \<bullet> Q')"
proof -
  let ?p = "(atom x' \<rightleftharpoons> atom x)"
  let ?q = "(atom y' \<rightleftharpoons> atom y)"
  have subject: "e' = e" using same by (simp add: ri_proc.eq_iff)
  have dim': "ri_input_dim G e D'" by (rule dim(2)[unfolded subject])
  have de: "D' = D" by (rule ri_input_dim_unique[OF dim' dim(1)])
  have wf: "ri_proc_wf G (T(x' := Some D')) P'" by (rule ri_proc_subst_source[OF r])
  have ae: "RIPVIn e' x' P' = RIPVIn e' x (?p \<bullet> P')"
    by (rule ri_vin_typed_alpha[OF wf src(1)])
  have sb: "RIPVIn e x P = RIPVIn e x (?p \<bullet> P')"
  proof -
    have eq: "RIPVIn e x P = RIPVIn e' x (?p \<bullet> P')" by (rule trans[OF same ae])
    show ?thesis by (rule eq[unfolded subject])
  qed
  have body_eq: "?p \<bullet> P' = P" using sb by (simp add: ri_proc.eq_iff Abs1_eq)
  have refreshed: "ri_proc_subst G (T(x := Some D')) H (U(y := Some D')) g (s(x := RI_X y))
      (?p \<bullet> P') (?q \<bullet> Q')"
    by (rule ri_proc_subst_value_refresh[OF pair src(2) src(1) dst(2) dst(1) r])
  show "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P (?q \<bullet> Q')"
    by (rule refreshed[unfolded de body_eq])
  have wf': "ri_proc_wf H (U(y' := Some D')) Q'" by (rule ri_proc_subst_target[OF r])
  have eq: "RIPVIn (ri_rename g e') y' Q' = RIPVIn (ri_rename g e') y (?q \<bullet> Q')"
    by (rule ri_vin_typed_alpha[OF wf' dst(1)])
  show "RIPVIn (ri_rename g e') y' Q' = RIPVIn (ri_rename g e) y (?q \<bullet> Q')"
    using eq subject by simp
qed

end
