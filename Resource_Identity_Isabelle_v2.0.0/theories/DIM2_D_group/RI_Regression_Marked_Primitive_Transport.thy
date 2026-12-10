theory RI_Regression_Marked_Primitive_Transport
  imports RI_Marked_Primitive_Transport
    RI_Regression_Fixed_Sync_Transport
begin

text \<open>A concrete aliasing test at the exact continuation interface.
The input expressions are distinct. A real typed name receive merges two
sharing classes, and the marked relation survives the two actual graphs.\<close>
lemma ri_marked_alias_receive_example:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and bn: "n \<notin> dom G" and db: "G b = Some (RIValueKind D)"
    and fr: "x \<notin> dom T"
  shows "ri_marked Sharing G T
          (RIPVIn (RIAdd (RILeaf b) (RILeaf b)) x RIPZero)
          (RIPVIn (RINeg (RINeg (RIAdd (RILeaf b) (RILeaf b)))) x RIPZero)"
    and "card (ri_resources Sharing (RIAdd (RILeaf b) (RILeaf n))) = 2"
    and "card (ri_resources Sharing (RIAdd (RILeaf b) (RILeaf b))) = 1"
proof -
  let ?K = "RIValueKind D"
  let ?H = "G(n := Some ?K)"
  let ?e = "RIAdd (RILeaf b) (RILeaf n)"
  let ?f = "RINeg (RINeg ?e)"
  let ?g = "id(n := b)"
  have bdom: "b \<in> dom G" using db unfolding dom_def by simp
  have ne: "b \<noteq> n" using bdom bn by auto
  have fh: "finite (dom ?H)" by (rule ri_ctx_update_finite, rule fg)
  have decb: "?H b = Some ?K" using ne db by simp
  have decn: "?H n = Some ?K" by (rule fun_upd_same)
  have d1: "ri_input_dim ?H (RILeaf b) D" by (rule ri_input_dim.Leaf, rule decb)
  have d2: "ri_input_dim ?H (RILeaf n) D" by (rule ri_input_dim.Leaf, rule decn)
  have de: "ri_input_dim ?H ?e D" by (rule ri_input_dim.Add, rule d1, rule d2)
  have df: "ri_input_dim ?H ?f D" by (rule ri_input_dim.Neg, rule ri_input_dim.Neg, rule de)
  have fx: "finite (dom (T(x := Some D)))" by (rule ri_ctx_update_finite, rule ft)
  have zero: "ri_proc_wf ?H (T(x := Some D)) RIPZero" by (rule ri_proc_wf.WFZero, rule fh, rule fx)
  have m: "ri_marked Sharing ?H T (RIPVIn ?e x RIPZero) (RIPVIn ?f x RIPZero)"
    by (rule ri_marked.MVIn, rule fh, rule ft, rule de, rule df, rule fr,
        rule ri_double_neg_input_iso, rule ri_marked.MBase, rule zero)
  have nm: "ri_typed_map ?H G ?g" by (rule ri_name_receive_map, rule fg, rule bn, rule db)
  have vm: "ri_typed_vsubst T T RI_X" by (rule ri_typed_vsubst_id, rule ft)
  have pair: "ri_subst_pair ?H T G T ?g RI_X" unfolding ri_subst_pair_def by (rule conjI, rule nm, rule vm)
  have lift: "ri_subst_pair ?H (T(x := Some D)) G (T(x := Some D)) ?g (RI_X(x := RI_X x))"
    by (rule ri_subst_pair_value_lift, rule pair, rule fr, rule fr)
  have rz: "ri_proc_subst ?H (T(x := Some D)) G (T(x := Some D)) ?g (RI_X(x := RI_X x)) RIPZero RIPZero"
    by (rule ri_proc_subst.PSZero, rule lift)
  have l: "ri_proc_subst ?H T G T ?g RI_X (RIPVIn ?e x RIPZero) (RIPVIn (ri_rename ?g ?e) x RIPZero)"
    by (rule ri_proc_subst.PSVIn, rule pair, rule de, rule fr, rule fr, rule rz)
  have r: "ri_proc_subst ?H T G T ?g RI_X (RIPVIn ?f x RIPZero) (RIPVIn (ri_rename ?g ?f) x RIPZero)"
    by (rule ri_proc_subst.PSVIn, rule pair, rule df, rule fr, rule fr, rule rz)
  have rel: "ri_marked Sharing G T (RIPVIn (ri_rename ?g ?e) x RIPZero) (RIPVIn (ri_rename ?g ?f) x RIPZero)"
    by (rule ri_marked_name_receive[where G=G and T=T and n=n and K="?K" and a=b and P="RIPVIn ?e x RIPZero" and Q="RIPVIn ?f x RIPZero"], rule m, rule l, rule r)
  have ge: "ri_rename ?g ?e = RIAdd (RILeaf b) (RILeaf b)" using ne by simp
  have gf: "ri_rename ?g ?f = RINeg (RINeg (RIAdd (RILeaf b) (RILeaf b)))" using ne by simp
  show "ri_marked Sharing G T
          (RIPVIn (RIAdd (RILeaf b) (RILeaf b)) x RIPZero)
          (RIPVIn (RINeg (RINeg (RIAdd (RILeaf b) (RILeaf b)))) x RIPZero)"
    by (fact rel[unfolded ge gf])
  have old: "ri_resources Sharing ?e = {{[False]}, {[True]}}" by (rule ri_two_sharing_distinct, rule ne)
  have new: "ri_resources Sharing (RIAdd (RILeaf b) (RILeaf b)) = {{[False], [True]}}" by (rule ri_two_sharing_merged)
  show "card (ri_resources Sharing ?e) = 2" unfolding old by simp
  show "card (ri_resources Sharing (RIAdd (RILeaf b) (RILeaf b))) = 1" unfolding new by simp
qed

lemma ri_marked_spawn_two_copies_example:
  assumes m: "ri_marked k G T P Q"
  shows "ri_marked k G T (RIPPar P (RIPRep P)) (RIPPar Q (RIPRep Q))"
  by (rule ri_marked_spawn_match(3), rule m)

end
