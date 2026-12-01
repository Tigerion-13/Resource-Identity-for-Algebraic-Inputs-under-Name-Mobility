theory RI_Test_Matching_Recovery
  imports RI_One_Shot_Forward
begin

text \<open>Combinatorial recovery from a multiset of observed provider
  signatures. The input lists enumerate distinct resource and provider
  identifiers, but their signatures need not be distinct. No occurrence
  is selected twice. This lemma does not assert that arbitrary reduction
  exposure preserves the signatures; that is a separate operational
  obligation.\<close>
lemma ri_signature_matching:
  fixes F :: "'r \<Rightarrow> 'a" and J :: "'idx \<Rightarrow> 'a"
  assumes dr: "distinct rs" and ds: "distinct xs"
    and eq: "mset (map F rs) = mset (map J xs)"
  shows "\<exists>i. inj_on i (set rs) \<and> i ` set rs = set xs \<and>
      (\<forall>r\<in>set rs. J (i r) = F r)"
  using dr ds eq
proof (induction rs arbitrary: xs)
  case Nil
  have empty: "xs = []" using Nil.prems(3) by simp
  show ?case unfolding empty
    by (rule exI[where x="\<lambda>_. undefined"], simp)
next
  case (Cons r rs)
  have nr: "r \<notin> set rs" and dr: "distinct rs" using Cons.prems(1) by simp_all
  have in_mset: "F r \<in># mset (map F (r # rs))" by simp
  have in_mset': "F r \<in># mset (map J xs)" by (fact in_mset[unfolded Cons.prems(3)])
  have mem: "F r \<in> J ` set xs" using in_mset' by simp
  from mem obtain j where j: "j \<in> set xs" and sig: "J j = F r" by (elim imageE) simp
  obtain ls bs where shape: "xs = ls @ j # bs" using split_list[OF j] by (elim exE)
  let ?rest = "ls @ bs"
  have dj: "distinct ?rest" and nj: "j \<notin> set ?rest"
    using Cons.prems(2) unfolding shape by (auto simp: distinct_append)
  have left: "mset (map F (r # rs)) = {#F r#} + mset (map F rs)" by simp
  have right: "mset (map J xs) = {#J j#} + mset (map J ?rest)"
    unfolding shape by (simp add: ac_simps)
  have cancel: "{#F r#} + mset (map F rs) = {#F r#} + mset (map J ?rest)"
    by (fact Cons.prems(3)[unfolded left right sig])
  have eq: "mset (map F rs) = mset (map J ?rest)" using cancel by simp
  have rec: "\<exists>i. inj_on i (set rs) \<and> i ` set rs = set ?rest \<and>
      (\<forall>r\<in>set rs. J (i r) = F r)"
    by (rule Cons.IH[OF dr dj eq])
  from rec obtain i where ii: "inj_on i (set rs)" and im: "i ` set rs = set ?rest"
    and keep: "\<forall>r\<in>set rs. J (i r) = F r" by (elim exE conjE)
  let ?h = "i(r := j)"
  have old: "?h ` set rs = i ` set rs" using nr by (auto simp: image_iff)
  have inj: "inj_on ?h (set (r # rs))"
  proof (rule inj_onI)
    fix a b assume a: "a \<in> set (r # rs)" and b: "b \<in> set (r # rs)" and e: "?h a = ?h b"
    show "a = b"
    proof (cases "a = r")
      case True
      show ?thesis
      proof (cases "b = r")
        case True
        with \<open>a = r\<close> show ?thesis by simp
      next
        case False
        have br: "b \<in> set rs" using b False by simp
        have ib: "i b \<in> set ?rest" using im br by (auto intro: imageI)
        have eqj: "j = i b" using e \<open>a = r\<close> False by simp
        show ?thesis using ib nj eqj by simp
      qed
    next
      case False
      have ar: "a \<in> set rs" using a False by simp
      show ?thesis
      proof (cases "b = r")
        case True
        have ia: "i a \<in> set ?rest" using im ar by (auto intro: imageI)
        have eqj: "i a = j" using e \<open>a \<noteq> r\<close> True by simp
        show ?thesis using ia nj eqj by simp
      next
        case False
        have br: "b \<in> set rs" using b False by simp
        have eqi: "i a = i b" using e \<open>a \<noteq> r\<close> False by simp
        show ?thesis by (rule inj_onD[OF ii eqi ar br])
      qed
    qed
  qed
  have cons_set: "set (r # rs) = insert r (set rs)" by simp
  have img_step: "?h ` set (r # rs) = insert (?h r) (?h ` set rs)"
    by (simp only: cons_set image_insert)
  have head: "?h r = j" by (rule fun_upd_same)
  have img0: "?h ` set (r # rs) = insert j (i ` set rs)"
    using img_step by (simp only: head old)
  have img: "?h ` set (r # rs) = set xs"
    unfolding img0 im shape by auto
  have point: "\<forall>a\<in>set (r # rs). J (?h a) = F a"
    using keep sig nr by auto
  show ?case by (rule exI[where x="?h"], rule conjI, rule inj, rule conjI, rule img, rule point)
qed

text \<open>Recovery of the finite test matching after a selected provider
  multiset has been identified by subject and evaluated integer payload.
  Each resource is associated with its own recorded integer, not with a
  set of distinct values.\<close>
lemma ri_recover_integer_matching:
  fixes z :: "'idx \<Rightarrow> int" and w :: "ri_role set \<Rightarrow> int"
  assumes en: "ri_provider_enum k e rs" and ds: "distinct xs"
    and sub: "set xs \<subseteq> Os"
    and eq: "mset (map (\<lambda>r. (ri_rho e r, w r)) rs) =
       mset (map (\<lambda>idx. (subj idx, z idx)) xs)"
    and ev: "ri_eval w (ri_res_expr k e) = c"
  shows "ri_input_models k e Os subj z c"
proof -
  have dr: "distinct rs" and sr: "set rs = ri_resources k e"
    using en unfolding ri_provider_enum_def by auto
  have matches: "\<exists>i. inj_on i (set rs) \<and> i ` set rs = set xs \<and>
      (\<forall>r\<in>set rs. (subj (i r), z (i r)) = (ri_rho e r, w r))"
    by (rule ri_signature_matching[where F="\<lambda>r. (ri_rho e r, w r)" and J="\<lambda>idx. (subj idx, z idx)"],
        rule dr, rule ds, rule eq)
  from matches obtain i where inj: "inj_on i (set rs)" and img: "i ` set rs = set xs"
    and inc: "\<forall>r\<in>set rs. (subj (i r), z (i r)) = (ri_rho e r, w r)"
    by (elim exE conjE)
  have ii: "inj_on i (ri_resources k e)" by (fact inj[unfolded sr])
  have im: "i ` ri_resources k e \<subseteq> Os" unfolding img[unfolded sr] by (fact sub)
  have subjects: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    using inc unfolding sr by auto
  have vals: "ri_eval (z \<circ> i) (ri_res_expr k e) = ri_eval w (ri_res_expr k e)"
  proof (rule ri_eval_cong)
    fix r assume m: "r \<in> ri_expr_vars (ri_res_expr k e)"
    have m': "r \<in> set rs" using m unfolding ri_res_vars sr by assumption
    have pair: "(subj (i r), z (i r)) = (ri_rho e r, w r)" by (rule bspec[OF inc m'])
    show "(z \<circ> i) r = w r" using pair by simp
  qed
  have v: "ri_eval (z \<circ> i) (ri_res_expr k e) = c" by (rule trans[OF vals ev])
  show ?thesis by (rule ri_pres_modelsI[where i=i], rule ii, rule im, rule subjects, rule v)
qed

end
