theory RI_Regression_Test_Matching_Recovery
  imports RI_One_Shot_Test_Matching
    RI_Regression_Integer_Test_Payload
    DIM2_Grade_Instances
begin

text \<open>One resource consumes exactly one of two providers on the same
  subject. The remaining provider is retained in the actual two-step
  success path. The other provider's integer need not satisfy the test.\<close>
lemma ri_leaf_test_unused_provider:
  fixes G :: "int dim2_pure ri_nctx" and T :: "int dim2_pure ri_vctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and a: "G a = Some (RIValueKind D)"
    and s: "G s = Some (RIValueKind E)" and fr: "x \<notin> dom T"
    and fresh: "a \<noteq> s"
  shows "\<exists>M. ri_red Occurrence G T
      (ri_one_shot (\<lambda>_::nat. a) (\<lambda>j. if j = 0 then 5 else 9) [0,1] (RILeaf a) x 5 s) M \<and>
    ri_red Occurrence G T M
      (RIPPar (RIPPar (RIPVOut a (RI_C 9)) RIPZero) (RIPVOut s (RI_C 0)))"
proof -
  let ?e = "RILeaf a"
  let ?i = "\<lambda>_::ri_role set. 0::nat"
  let ?z = "\<lambda>j::nat. if j = 0 then 5::int else 9"
  have p: "([]::ri_role) \<in> ri_roles ?e" by simp
  have mu: "ri_mu Occurrence ?e [] = {[]}" by (rule ri_mu_occ[OF p])
  have image: "{{[]}} = ri_resources Occurrence ?e"
    by (fact ri_mu_image[of Occurrence ?e, unfolded ri_roles_Leaf image_insert image_empty mu])
  have res: "ri_resources Occurrence ?e = {{[]}}" by (fact image[symmetric])
  have rho: "ri_rho ?e {[]} = a"
    using ri_rho_mu[OF p, of Occurrence] by (simp only: mu ri_incidence_Leaf)
  have dim: "ri_input_dim G ?e D" by (rule ri_input_dim.Leaf, rule a)
  have dec: "\<forall>j\<in>{0::nat,1}. \<exists>F. G ((\<lambda>_::nat. a) j) = Some (RIValueKind F)"
  proof (rule ballI)
    fix j assume "j \<in> {0::nat,1}"
    show "\<exists>F. G ((\<lambda>_::nat. a) j) = Some (RIValueKind F)"
      by (rule exI[where x=D], rule a)
  qed
  have en: "distinct [0::nat,1]" "set [0::nat,1] = {0,1}" by simp_all
  have inj: "inj_on ?i (ri_resources Occurrence ?e)" unfolding res by simp
  have img: "?i ` ri_resources Occurrence ?e \<subseteq> {0,1}" unfolding res by simp
  have inc: "\<forall>r\<in>ri_resources Occurrence ?e. (\<lambda>_::nat. a) (?i r) = ri_rho ?e r"
    unfolding res using rho by simp
  have ev: "ri_eval (?z \<circ> ?i) (ri_res_expr Occurrence ?e) = 5"
    by (simp add: ri_res_expr_def mu)
  have rem: "[1::nat] = filter (\<lambda>j. j \<notin> ?i ` ri_resources Occurrence ?e) [0,1]"
    unfolding res by simp
  have path: "\<exists>M. ri_red Occurrence G T
      (ri_one_shot (\<lambda>_::nat. a) ?z [0,1] ?e x 5 s) M \<and>
    ri_red Occurrence G T M
      (RIPPar (ri_test_list (\<lambda>j. RIPVOut a (RI_C (of_int (?z j)))) [1]) (RIPVOut s (RI_C 0)))"
    by (rule ri_one_shot_selected_path[where i="?i" and D=D and E=E and Os="{0::nat,1}" and ys="[1::nat]"],
      rule fg, rule ft, rule dim, rule fr, rule s, rule dec, rule en(1), rule en(2),
      rule inj, rule img, rule inc, rule ev, rule rem)
  show ?thesis using path by (simp add: ri_test_list.simps)
qed

end
