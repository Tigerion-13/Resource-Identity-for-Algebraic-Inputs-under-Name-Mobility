theory RI_RW6_D6_S2_Fresh
  imports "RI_RW6_D5_T2.RI_RW6_D5_T2"
begin

text \<open>Fresh copy of a finite declared name context. The existing
chart alignment lemma is used on names, with empty public base; it
already constructs a name-only permutation, including the empty case.\<close>
lemma d6s2_fresh_copy:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and fh: "finite (dom H)"
  shows "\<exists>p. ri_name_only_perm p \<and>
    dom (p \<bullet> G) \<inter> (dom G \<union> dom H) = {}"
proof -
  have fin: "finite (dom G \<union> dom H)" using fg fh by simp
  obtain z :: "ri_name \<Rightarrow> ri_name" where iz: "inj_on z (dom G)"
    and dis: "z ` dom G \<inter> (dom G \<union> dom H) = {}"
    using ri_finite_fresh_chart_names[where R="dom G" and F="dom G \<union> dom H", OF fg fin]
    by (elim exE conjE)
  have ex: "\<exists>p. ri_base_fixes p (Map.empty :: 'd ri_nctx) (Map.empty :: 'd ri_vctx) \<and>
      (\<forall>a\<in>dom G. p \<bullet> id a = z a) \<and> ri_name_only_perm p"
  proof (rule ri_chart_align_finite[where A="dom G" and c=id and d=z
      and G="Map.empty :: 'd ri_nctx" and T="Map.empty :: 'd ri_vctx"])
    show "finite (dom G)" by (fact fg)
    show "inj_on id (dom G)" by simp
    show "inj_on z (dom G)" by (fact iz)
    show "id ` dom G \<inter> dom (Map.empty :: 'd ri_nctx) = {}" by simp
    show "z ` dom G \<inter> dom (Map.empty :: 'd ri_nctx) = {}" by simp
  qed
  obtain p where at: "\<forall>a\<in>dom G. p \<bullet> id a = z a"
    and only_names: "ri_name_only_perm p" using ex by (elim exE conjE)
  have image_eq: "(\<lambda>a. p \<bullet> a) ` dom G = z ` dom G"
  proof (rule image_cong[OF refl])
    fix a assume mem: "a \<in> dom G"
    have "p \<bullet> id a = z a" by (rule bspec[OF at mem])
    then show "p \<bullet> a = z a" by (simp only: id_apply)
  qed
  have fresh: "dom (p \<bullet> G) \<inter> (dom G \<union> dom H) = {}"
    by (simp only: ri_ctx_perm_dom image_eq dis)
  show ?thesis by (rule exI[where x=p], rule conjI, fact only_names, fact fresh)
qed


lemma d6s2_fresh_copy_typed:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and fh: "finite (dom H)"
  shows "\<exists>p. ri_name_only_perm p \<and>
    dom (p \<bullet> G) \<inter> (dom G \<union> dom H) = {} \<and>
    bij_betw (\<lambda>a. p \<bullet> a) (dom G) (dom (p \<bullet> G)) \<and>
    ri_typed_map G (p \<bullet> G) (\<lambda>a. p \<bullet> a)"
proof -
  obtain p where names: "ri_name_only_perm p"
    and dis: "dom (p \<bullet> G) \<inter> (dom G \<union> dom H) = {}"
    using d6s2_fresh_copy[OF fg fh] by (elim exE conjE)
  have bij: "bij_betw (\<lambda>a. p \<bullet> a) (dom G) (dom (p \<bullet> G))"
    unfolding bij_betw_def by (rule conjI, rule ri_perm_name_inj_on, rule sym, rule ri_ctx_perm_dom)
  have typed: "ri_typed_map G (p \<bullet> G) (\<lambda>a. p \<bullet> a)"
    by (rule ri_typed_map_perm, fact fg)
  show ?thesis by (rule exI[where x=p], rule conjI, fact names,
      rule conjI, fact dis, rule conjI, fact bij, fact typed)
qed

lemma d6s2_name_pair:
  fixes G H :: "'d::ab_group_add ri_nctx"
  assumes typed: "ri_typed_map G H g" and ft: "finite (dom T)"
  shows "ri_subst_pair G T H T g RI_X"
  unfolding ri_subst_pair_def
  by (rule conjI, fact typed, rule ri_typed_vsubst_id, fact ft)

lemma d6s2_perm_graph:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T P" and names: "ri_name_only_perm p"
  shows "ri_proc_subst G T (p \<bullet> G) T (\<lambda>a. p \<bullet> a) RI_X P (p \<bullet> P)"
proof -
  have fin: "finite (dom G) \<and> finite (dom T)" by (rule ri_proc_wf_finite[OF wf])
  have tm: "ri_typed_map G (p \<bullet> G) (\<lambda>a. p \<bullet> a)"
    by (rule ri_typed_map_perm, fact fin[THEN conjunct1])
  have pair: "ri_subst_pair G T (p \<bullet> G) T (\<lambda>a. p \<bullet> a) RI_X"
    by (rule d6s2_name_pair, fact tm, fact fin[THEN conjunct2])
  obtain A where graph: "ri_proc_subst G T (p \<bullet> G) T (\<lambda>a. p \<bullet> a) RI_X P A"
    using ri_proc_subst_total[OF wf pair] by (elim exE)
  have agree: "ri_maps_agree G T (\<lambda>a. p \<bullet> a) RI_X
      (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x))"
    using names unfolding ri_maps_agree_def ri_name_only_perm_def by auto
  have eq: "A = p \<bullet> P"
    by (rule ri_proc_subst_perm_result[where p=p], fact graph, fact agree)
  show ?thesis by (fact graph[unfolded eq])
qed

lemma d6s2_name_comp:
  assumes first: "ri_proc_subst G T H T g RI_X P Q"
    and second: "ri_proc_subst H T J T h RI_X Q R"
  shows "ri_proc_subst G T J T (h \<circ> g) RI_X P R"
proof -
  have unit: "ri_vmap_comp RI_X RI_X = RI_X"
    by (rule ext) (simp add: ri_vmap_comp_def)
  have graph: "ri_proc_subst G T J T (h \<circ> g) (ri_vmap_comp RI_X RI_X) P R"
    by (rule ri_proc_subst_comp, fact first, fact second)
  show ?thesis by (fact graph[unfolded unit])
qed

end
