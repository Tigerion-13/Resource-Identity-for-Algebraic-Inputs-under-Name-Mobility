theory RI_Test_Selected_Matching
  imports RI_One_Shot_Exposure
begin

text \<open>Recover selected original provider identifiers from an actual
  exposed multiset with a remainder. No setification of signatures is
  allowed; the recursive selection removes exactly one occurrence.\<close>
lemma ri_signature_select_list:
  fixes F :: "'r \<Rightarrow> 'a" and J :: "'idx \<Rightarrow> 'a"
  assumes ds: "distinct xs"
    and eq: "mset (map J xs) = mset (map F rs) + B"
  shows "\<exists>ys. distinct ys \<and> set ys \<subseteq> set xs \<and> mset (map J ys) = mset (map F rs)"
  using ds eq
proof (induction rs arbitrary: xs)
  case Nil
  show ?case by (rule exI[where x="[]"], simp)
next
  case (Cons r rs)
  have mem: "F r \<in># mset (map F (r#rs)) + B" by simp
  have mem': "F r \<in># mset (map J xs)" by (fact mem[unfolded Cons.prems(2)[symmetric]])
  have image: "F r \<in> J ` set xs" using mem' by simp
  from image obtain j where j: "j \<in> set xs" and sig: "J j = F r" by (elim imageE) simp
  obtain ls bs where shape: "xs = ls @ j # bs" using split_list[OF j] by (elim exE)
  let ?rest = "ls @ bs"
  have dj: "distinct ?rest" and nj: "j \<notin> set ?rest" using Cons.prems(1) unfolding shape by (auto simp: distinct_append)
  have left: "mset (map J xs) = {#J j#} + mset (map J ?rest)" unfolding shape by (simp add: ac_simps)
  have right: "mset (map F (r#rs)) + B = {#F r#} + (mset (map F rs) + B)" by (simp add: add.assoc)
  have cancel: "{#F r#} + mset (map J ?rest) = {#F r#} + (mset (map F rs) + B)"
    by (fact Cons.prems(2)[unfolded left right sig])
  have rem: "mset (map J ?rest) = mset (map F rs) + B" using cancel by simp
  from Cons.IH[OF dj rem] obtain ys where dy: "distinct ys" and sub: "set ys \<subseteq> set ?rest"
    and e: "mset (map J ys) = mset (map F rs)" by (elim exE conjE)
  have fresh: "j \<notin> set ys" using nj sub by auto
  have d: "distinct (j#ys)" using dy fresh by simp
  have s: "set (j#ys) \<subseteq> set xs" using j sub unfolding shape by auto
  have lhs: "mset (map J (j#ys)) = {#J j#} + mset (map J ys)"
    by simp
  have rhs: "mset (map F (r#rs)) = {#F r#} + mset (map F rs)"
    by simp
  have middle: "{#J j#} + mset (map J ys) = {#F r#} + mset (map F rs)"
    by (simp only: sig e)
  have em: "mset (map J (j#ys)) = mset (map F (r#rs))"
    by (rule trans, rule lhs, rule trans, rule middle, rule rhs[symmetric])
  show ?case by (rule exI[where x="j#ys"], rule conjI, rule d, rule conjI, rule s, rule em)
qed

lemma ri_signature_matching_remainder:
  fixes F :: "'r \<Rightarrow> 'a" and J :: "'idx \<Rightarrow> 'a"
  assumes dr: "distinct rs" and ds: "distinct xs"
    and eq: "mset (map J xs) = mset (map F rs) + B"
  shows "\<exists>i. inj_on i (set rs) \<and> i ` set rs \<subseteq> set xs \<and> (\<forall>r\<in>set rs. J (i r) = F r)"
proof -
  from ri_signature_select_list[OF ds eq] obtain ys where dy: "distinct ys" and sub: "set ys \<subseteq> set xs"
    and e: "mset (map J ys) = mset (map F rs)" by (elim exE conjE)
  from ri_signature_matching[OF dr dy e[symmetric]] obtain i where inj: "inj_on i (set rs)"
    and im: "i ` set rs = set ys" and sig: "\<forall>r\<in>set rs. J (i r) = F r" by (elim exE conjE)
  have s: "i ` set rs \<subseteq> set xs" unfolding im by (fact sub)
  show ?thesis by (rule exI[where x=i], rule conjI, rule inj, rule conjI, rule s, rule sig)
qed

lemma ri_exposed_provider_matching:
  fixes z :: "'idx \<Rightarrow> int"
  assumes en: "ri_provider_enum k f rs" and ds: "distinct os"
    and pub: "\<forall>j\<in>set os. subj j \<in> A"
    and eq: "mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os) =
      mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho f r)) (ri_closed_eval (u r))) rs) + B"
  shows "\<exists>i. inj_on i (ri_resources k f) \<and> i ` ri_resources k f \<subseteq> set os \<and>
    (\<forall>r\<in>ri_resources k f. subj (i r) = ri_rho f r \<and> ri_closed_eval (u r) = of_int (z (i r)))"
proof -
  have dr: "distinct rs" and sr: "set rs = ri_resources k f" using en unfolding ri_provider_enum_def by auto
  let ?F = "\<lambda>r. RITHVOut (ri_test_subject A (ri_rho f r)) (ri_closed_eval (u r))"
  let ?J = "\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))"
  have ex: "\<exists>i. inj_on i (set rs) \<and> i ` set rs \<subseteq> set os \<and> (\<forall>r\<in>set rs. ?J (i r) = ?F r)"
    by (rule ri_signature_matching_remainder[where F="?F" and J="?J" and B=B], rule dr, rule ds, rule eq)
  from ex obtain i where inj: "inj_on i (set rs)" and im: "i ` set rs \<subseteq> set os"
    and sig: "\<forall>r\<in>set rs. ?J (i r) = ?F r" by (elim exE conjE)
  have point: "\<forall>r\<in>set rs. subj (i r) = ri_rho f r \<and> ri_closed_eval (u r) = of_int (z (i r))"
  proof (rule ballI)
    fix r assume r: "r \<in> set rs"
    have mem: "i r \<in> set os" by (rule subsetD, rule im, rule imageI, rule r)
    have a: "subj (i r) \<in> A" by (rule bspec[OF pub mem])
    have h: "?J (i r) = ?F r" by (rule bspec[OF sig r])
    have names: "Some (subj (i r)) = ri_test_subject A (ri_rho f r)" using h a unfolding ri_test_subject_def by auto
    have name: "subj (i r) = ri_rho f r" using names unfolding ri_test_subject_def by (auto split: if_splits)
    have val: "ri_closed_eval (u r) = of_int (z (i r))" using h by simp
    show "subj (i r) = ri_rho f r \<and> ri_closed_eval (u r) = of_int (z (i r))" by (rule conjI[OF name val])
  qed
  show ?thesis unfolding sr[symmetric] by (rule exI[where x=i], rule conjI, rule inj, rule conjI, rule im, rule point)
qed

end
