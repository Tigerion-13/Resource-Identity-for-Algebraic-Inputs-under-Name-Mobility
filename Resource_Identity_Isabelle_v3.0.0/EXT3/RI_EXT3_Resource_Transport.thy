theory RI_EXT3_Resource_Transport
  imports RI_EXT3_Finite_Matching "DIM2_D_group.RI_Reduction"
begin

lemma ext_enabled_quotient:
  assumes en: "ext_enabled R J rho s" and onto: "m ` R = S"
    and inc: "\<And>r. r \<in> R \<Longrightarrow> rho' (m r) = g (rho r)"
  shows "ext_enabled S J rho' (g \<circ> s)"
proof -
  obtain t where t: "ext_match R J rho s t" using en unfolding ext_enabled_def by blast
  obtain j where j: "j \<in> ext_sections R S m" using ext_section_exists[OF onto] by blast
  have compat: "(g \<circ> s) (t r) = rho' (m r)" if "r \<in> R" for r
    using t inc[OF that] that unfolding ext_match_def by auto
  have new: "ext_match S (t ` R) rho' (g \<circ> s) (t \<circ> j)"
  proof (rule ext_thin_match[where J=J and rho=rho and s=s and m=m])
    show "ext_match R J rho s t" by (fact t)
    show "j \<in> ext_sections R S m" by (fact j)
    fix r assume r: "r \<in> R"
    show "(g \<circ> s) (t r) = rho' (m r)" by (rule compat, fact r)
  qed
  have old_parts: "inj_on t R \<and> t ` R \<subseteq> J \<and> (\<forall>r\<in>R. s (t r) = rho r)"
    by (fact t[unfolded ext_match_def])
  have old_tail: "t ` R \<subseteq> J \<and> (\<forall>r\<in>R. s (t r) = rho r)"
    by (fact conjunct2[OF old_parts])
  have old_sub: "t ` R \<subseteq> J" by (fact conjunct1[OF old_tail])
  have new_parts: "inj_on (t \<circ> j) S \<and> (t \<circ> j) ` S \<subseteq> t ` R \<and>
      (\<forall>c\<in>S. (g \<circ> s) ((t \<circ> j) c) = rho' c)"
    by (fact new[unfolded ext_match_def])
  have new_inj: "inj_on (t \<circ> j) S" by (fact conjunct1[OF new_parts])
  have new_tail: "(t \<circ> j) ` S \<subseteq> t ` R \<and>
      (\<forall>c\<in>S. (g \<circ> s) ((t \<circ> j) c) = rho' c)"
    by (fact conjunct2[OF new_parts])
  have new_sub: "(t \<circ> j) ` S \<subseteq> t ` R" by (fact conjunct1[OF new_tail])
  have new_at: "\<forall>c\<in>S. (g \<circ> s) ((t \<circ> j) c) = rho' c"
    by (fact conjunct2[OF new_tail])
  have sub: "(t \<circ> j) ` S \<subseteq> J"
    by (rule subset_trans, fact new_sub, fact old_sub)
  have witness: "ext_match S J rho' (g \<circ> s) (t \<circ> j)"
    unfolding ext_match_def
    by (rule conjI, fact new_inj, rule conjI, fact sub, fact new_at)
  show ?thesis unfolding ext_enabled_def
    by (rule exI[where x="t \<circ> j"], fact witness)
qed

lemma ri_ext_acquisition_enabling:
  assumes "finite J"
  shows "ext_enabled (ri_resources k e) J (ri_rho e) s \<longleftrightarrow>
    (\<forall>a. card (ext_fibre (ri_resources k e) (ri_rho e) a) \<le> card (ext_fibre J s a))"
  by (rule ext_enabled_iff_fibre_card[OF ri_resources_finite assms])

lemma ri_ext_enabled_mobility:
  assumes "ext_enabled (ri_resources k e) J (ri_rho e) s"
  shows "ext_enabled (ri_resources k (ri_rename g e)) J (ri_rho (ri_rename g e)) (g \<circ> s)"
proof (rule ext_enabled_quotient[where R="ri_resources k e" and rho="ri_rho e"
      and m="ri_move k g e"])
  show "ext_enabled (ri_resources k e) J (ri_rho e) s" by (fact assms)
  show "ri_move k g e ` ri_resources k e = ri_resources k (ri_rename g e)"
    by (rule ri_move_onto)
  fix r assume r: "r \<in> ri_resources k e"
  show "ri_rho (ri_rename g e) (ri_move k g e r) = g (ri_rho e r)"
    by (rule ri_move_incidence, fact r)
qed

lemma ri_ext_occ_resources:
  "ri_resources Occurrence (ri_rename g e) = ri_resources Occurrence e"
proof -
  have lhs: "ri_mu Occurrence (ri_rename g e) ` ri_roles e =
      ri_resources Occurrence (ri_rename g e)"
    using ri_mu_image[of Occurrence "ri_rename g e"]
    by (simp only: ri_roles_mobility)
  have rhs: "ri_mu Occurrence e ` ri_roles e = ri_resources Occurrence e"
    by (rule ri_mu_image)
  have eq: "ri_mu Occurrence (ri_rename g e) ` ri_roles e = ri_mu Occurrence e ` ri_roles e"
    by (rule image_cong[OF refl]) (rule ri_mu_occ_mobility)
  have "ri_resources Occurrence (ri_rename g e) =
      ri_mu Occurrence (ri_rename g e) ` ri_roles e" by (rule sym, fact lhs)
  also have "... = ri_mu Occurrence e ` ri_roles e" by (fact eq)
  also have "... = ri_resources Occurrence e" by (fact rhs)
  finally show ?thesis .
qed

lemma ri_ext_occ_move:
  assumes "r \<in> ri_resources Occurrence e"
  shows "ri_move Occurrence g e r = r"
proof -
  obtain p where p: "p \<in> ri_roles e" and r: "r = ri_mu Occurrence e p"
    using assms ri_mu_image[of Occurrence e] by blast
  show ?thesis unfolding r ri_move_mu[OF p] by (rule ri_mu_occ_mobility[OF p])
qed

lemma ri_ext_occ_transport:
  assumes t: "ext_match (ri_resources Occurrence e) J (ri_rho e) s t"
  shows "ext_match (ri_resources Occurrence (ri_rename g e)) J (ri_rho (ri_rename g e)) (g \<circ> s) t"
proof -
  have at: "ri_rho (ri_rename g e) r = g (ri_rho e r)" if "r \<in> ri_resources Occurrence e" for r
    using ri_move_incidence[OF that, where g=g] ri_ext_occ_move[OF that, where g=g] by simp
  show ?thesis using t at unfolding ext_match_def ri_ext_occ_resources by auto
qed

lemma ri_ext_occ_aggregate:
  "ri_aggregate Occurrence (ri_rename g e) u = ri_aggregate Occurrence e u"
proof -
  have eq: "ri_res_expr Occurrence (ri_rename g e) = ri_res_expr Occurrence e"
  proof -
    have "ri_reindex (ri_move Occurrence g e) (ri_res_expr Occurrence e) = ri_reindex id (ri_res_expr Occurrence e)"
      by (rule ri_reindex_cong) (simp add: ri_res_vars ri_ext_occ_move)
    then show ?thesis by (simp add: ri_res_expr_mobility)
  qed
  show ?thesis unfolding ri_aggregate_polynomial eq by (rule refl)
qed

lemma ri_ext_sharing_demand:
  "card (ext_fibre (ri_resources Sharing e) (ri_rho e) a) = (if a \<in> ri_input_names e then 1 else 0)"
proof (cases "a \<in> ri_input_names e")
  case True
  have im: "ri_rho e ` ri_resources Sharing e = ri_input_names e"
    by (rule ri_rho_image)
  have mem: "a \<in> ri_rho e ` ri_resources Sharing e"
    using True by (simp only: im)
  from mem obtain r where ar: "a = ri_rho e r" and r: "r \<in> ri_resources Sharing e"
    by (elim imageE)
  have a: "ri_rho e r = a" by (rule sym, fact ar)
  have inj: "inj_on (ri_rho e) (ri_resources Sharing e)"
    using ri_sharing_bij[of e] unfolding bij_betw_def by (rule conjunct1)
  have eq: "ext_fibre (ri_resources Sharing e) (ri_rho e) a = {r}"
  proof (rule equalityI)
    show "ext_fibre (ri_resources Sharing e) (ri_rho e) a \<subseteq> {r}"
    proof (rule subsetI)
      fix x assume x: "x \<in> ext_fibre (ri_resources Sharing e) (ri_rho e) a"
      have h: "x \<in> ri_resources Sharing e \<and> ri_rho e x = a"
        using x unfolding ext_fibre_def by (rule CollectD)
      have xr: "x \<in> ri_resources Sharing e" using h by (rule conjunct1)
      have xa: "ri_rho e x = a" using h by (rule conjunct2)
      have same: "ri_rho e x = ri_rho e r" by (rule trans, fact xa, fact ar)
      have "x = r" by (rule inj_onD[OF inj same xr r])
      then show "x \<in> {r}" by (simp only: singleton_iff)
    qed
    show "{r} \<subseteq> ext_fibre (ri_resources Sharing e) (ri_rho e) a"
    proof (rule subsetI)
      fix x assume x: "x \<in> {r}"
      have xr: "x = r" using x by (simp only: singleton_iff)
      show "x \<in> ext_fibre (ri_resources Sharing e) (ri_rho e) a"
        unfolding xr ext_fibre_def by (rule CollectI, rule conjI, fact r, fact a)
    qed
  qed
  show ?thesis unfolding eq using True by simp
next
  case False
  have im: "ri_rho e ` ri_resources Sharing e = ri_input_names e"
    by (rule ri_rho_image)
  have eq: "ext_fibre (ri_resources Sharing e) (ri_rho e) a = {}"
  proof (rule equalityI)
    show "ext_fibre (ri_resources Sharing e) (ri_rho e) a \<subseteq> {}"
    proof (rule subsetI)
      fix x assume x: "x \<in> ext_fibre (ri_resources Sharing e) (ri_rho e) a"
      have h: "x \<in> ri_resources Sharing e \<and> ri_rho e x = a"
        using x unfolding ext_fibre_def by (rule CollectD)
      have xr: "x \<in> ri_resources Sharing e" using h by (rule conjunct1)
      have xa: "ri_rho e x = a" using h by (rule conjunct2)
      have "ri_rho e x \<in> ri_rho e ` ri_resources Sharing e" by (rule imageI, fact xr)
      then have "a \<in> ri_input_names e" by (simp only: xa im)
      then show "x \<in> {}" by (rule notE[OF False])
    qed
    show "{} \<subseteq> ext_fibre (ri_resources Sharing e) (ri_rho e) a"
      by (rule empty_subsetI)
  qed
  show ?thesis unfolding eq using False by simp
qed

lemma ri_ext_sharing_thinnings:
  assumes old: "ext_match (ri_resources Sharing e) J (ri_rho e) s t"
  shows "ext_match (ri_resources Sharing (ri_rename g e)) (t ` ri_resources Sharing e)
      (ri_rho (ri_rename g e)) (g \<circ> s) v \<longleftrightarrow>
    (\<exists>j\<in>ext_sections (ri_resources Sharing e) (ri_resources Sharing (ri_rename g e)) (ri_move Sharing g e).
      \<forall>c\<in>ri_resources Sharing (ri_rename g e). v c = t (j c))"
proof (rule ext_thin_characterization[where J=J and rho="ri_rho e" and s=s
      and m="ri_move Sharing g e"])
  show "ext_match (ri_resources Sharing e) J (ri_rho e) s t" by (fact old)
next
  fix r assume r: "r \<in> ri_resources Sharing e"
  have tail: "t ` ri_resources Sharing e \<subseteq> J \<and>
      (\<forall>r\<in>ri_resources Sharing e. s (t r) = ri_rho e r)"
    using old unfolding ext_match_def by (rule conjunct2)
  have all: "\<forall>r\<in>ri_resources Sharing e. s (t r) = ri_rho e r"
    using tail by (rule conjunct2)
  have sr: "s (t r) = ri_rho e r" by (rule bspec, fact all, fact r)
  have inc: "ri_rho (ri_rename g e) (ri_move Sharing g e r) = g (ri_rho e r)"
    by (rule ri_move_incidence, fact r)
  show "(g \<circ> s) (t r) = ri_rho (ri_rename g e) (ri_move Sharing g e r)"
    by (simp only: comp_apply sr inc)
next
  show "inj_on (ri_rho (ri_rename g e)) (ri_resources Sharing (ri_rename g e))"
    using ri_sharing_bij[of "ri_rename g e"] unfolding bij_betw_def by (rule conjunct1)
next
  show "ri_move Sharing g e ` ri_resources Sharing e = ri_resources Sharing (ri_rename g e)"
    by (rule ri_move_onto)
qed

lemma ri_ext_section_payload:
  assumes tm: "ri_typed_map G H g" and pay: "ri_payload_resources G T k e u"
    and j: "j \<in> ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e)"
  shows "ri_payload_resources H T k (ri_rename g e) (u \<circ> j)"
proof (unfold ri_payload_resources_def, intro ballI)
  fix c assume c: "c \<in> ri_resources k (ri_rename g e)"
  have jc: "j c \<in> ri_resources k e" and mc: "ri_move k g e (j c) = c"
    using ext_section_at[OF j c] by auto
  obtain D where d: "G (ri_rho e (j c)) = Some (RIValueKind D)"
    and adm: "ri_value_adm T (u (j c)) D"
    using pay jc unfolding ri_payload_resources_def by blast
  have "H (ri_rho (ri_rename g e) c) = Some (RIValueKind D)"
    using ri_ext_resource_grade[OF tm jc d] mc by simp
  then show "\<exists>E. H (ri_rho (ri_rename g e) c) = Some (RIValueKind E) \<and> ri_value_adm T ((u \<circ> j) c) E"
    using adm by auto
qed

section \<open>Actual indexed provider packets and V-Sync\<close>

definition ext_packet :: "('i \<Rightarrow> ri_name) \<Rightarrow> ('i \<Rightarrow> ri_value_expression) \<Rightarrow> 'i list \<Rightarrow> 'd::fs ri_proc" where
  "ext_packet s v is = foldr (\<lambda>i P. RIPPar (RIPVOut (s i) (v i)) P) is RIPZero"

lemma ext_packet_Nil [simp]: "ext_packet s v [] = (RIPZero :: 'd::fs ri_proc)"
  by (simp add: ext_packet_def)

lemma ext_packet_Cons [simp]:
  "ext_packet s v (i # is) = (RIPPar (RIPVOut (s i) (v i)) (ext_packet s v is) :: 'd::fs ri_proc)"
  by (simp add: ext_packet_def)

definition ext_packet_adm where
  "ext_packet_adm G T J s v \<longleftrightarrow>
    (\<forall>i\<in>J. \<exists>D. G (s i) = Some (RIValueKind D) \<and> ri_value_adm T (v i) D)"

lemma ext_packet_relabel_adm:
  assumes tm: "ri_typed_map G H g" and pay: "ext_packet_adm G T J s v"
  shows "ext_packet_adm H T J (g \<circ> s) v"
  using pay ri_typed_map_kind[OF tm] unfolding ext_packet_adm_def by auto

lemma ext_match_payload:
  assumes mat: "ext_match (ri_resources k e) J (ri_rho e) s t"
    and pay: "ext_packet_adm G T J s v"
  shows "ri_payload_resources G T k e (v \<circ> t)"
  using mat pay unfolding ext_match_def ext_packet_adm_def ri_payload_resources_def by force

lemma ext_packet_selected:
  fixes e :: ri_input
    and v :: "'i \<Rightarrow> ri_value_expression"
    and t :: "ri_role set \<Rightarrow> 'i"
  assumes at: "\<And>r. r \<in> set rs \<Longrightarrow> s (t r) = ri_rho e r"
  shows "(ext_packet s v (map t rs) :: 'd::fs ri_proc) = ri_provider_list e (v \<circ> t) rs"
  using at
proof (induction rs)
  case Nil
  show ?case by (simp only: list.map ext_packet_Nil ri_provider_list.simps)
next
  case (Cons r rs)
  have rmem: "r \<in> set (r # rs)" by simp
  have head: "s (t r) = ri_rho e r" by (rule Cons.prems, fact rmem)
  have tail_at: "s (t a) = ri_rho e a" if a: "a \<in> set rs" for a
  proof -
    have mem: "a \<in> set (r # rs)" using a by simp
    show ?thesis by (rule Cons.prems, fact mem)
  qed
  have tail: "(ext_packet s v (map t rs) :: 'd ri_proc) = ri_provider_list e (v \<circ> t) rs"
    by (rule Cons.IH, rule tail_at, assumption)
  have tail_expanded: "(ext_packet s v (map t rs) :: 'd ri_proc) =
      ri_provider_list e (\<lambda>a. v (t a)) rs"
    by (fact tail[unfolded comp_def])
  show ?case
    by (simp only: list.map ext_packet_Cons ri_provider_list.simps comp_def head tail_expanded)
qed

text \<open>Selected flat witness, not a converse for arbitrary reductions
under structural congruence. Indices distinguish identical messages.\<close>
lemma ri_ext_selected_vsync:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes en: "ri_provider_enum k e rs"
    and mat: "ext_match (ri_resources k e) J (ri_rho e) s t"
    and pay: "ext_packet_adm G T J s v" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and fresh: "x \<notin> dom T"
    and wf: "ri_proc_wf G (T(x := Some D)) P"
  shows "distinct (map t rs) \<and> set (map t rs) \<subseteq> J \<and>
    (\<exists>Q. ri_prim k G T (RIPPar (ext_packet s v (map t rs)) (RIPVIn e x P)) Q)"
proof -
  have setrs: "set rs = ri_resources k e" and ds: "distinct rs" using en unfolding ri_provider_enum_def by auto
  have it: "inj_on t (set rs)" using mat setrs unfolding ext_match_def by simp
  have dd: "distinct (map t rs)" using ds it by (simp add: distinct_map)
  have sub: "set (map t rs) \<subseteq> J" using mat setrs unfolding ext_match_def by simp
  have at: "s (t r) = ri_rho e r" if "r \<in> set rs" for r
    using mat setrs that unfolding ext_match_def by blast
  have eq: "(ext_packet s v (map t rs) :: 'd ri_proc) = ri_provider_list e (v \<circ> t) rs"
  proof (rule ext_packet_selected)
    fix r assume "r \<in> set rs"
    then show "s (t r) = ri_rho e r" by (rule at)
  qed
  have p: "ri_payload_resources G T k e (v \<circ> t)" by (rule ext_match_payload[OF mat pay])
  have red: "\<exists>Q. ri_prim k G T (RIPPar (ext_packet s v (map t rs)) (RIPVIn e x P)) Q"
    unfolding eq by (rule ri_prim_vsync_exists[OF ft en p dim fresh wf])
  show ?thesis using dd sub red by blast
qed

lemma ri_ext_flat_vsync_from_counts:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fin: "finite J" and counts: "\<forall>a. card (ext_fibre (ri_resources k e) (ri_rho e) a) \<le> card (ext_fibre J s a)"
    and pay: "ext_packet_adm G T J s v" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and fresh: "x \<notin> dom T"
    and wf: "ri_proc_wf G (T(x := Some D)) P"
  shows "\<exists>rs t Q. ri_provider_enum k e rs \<and> ext_match (ri_resources k e) J (ri_rho e) s t \<and>
    distinct (map t rs) \<and> set (map t rs) \<subseteq> J \<and>
    ri_prim k G T (RIPPar (ext_packet s v (map t rs)) (RIPVIn e x P)) Q"
proof -
  obtain t where mat: "ext_match (ri_resources k e) J (ri_rho e) s t"
    using ri_ext_acquisition_enabling[OF fin, where k=k and e=e and s=s] counts unfolding ext_enabled_def by blast
  obtain rs where en: "ri_provider_enum k e rs" using ri_provider_enum_exists[of k e] by blast
  show ?thesis using en mat ri_ext_selected_vsync[OF en mat pay ft dim fresh wf] by blast
qed

end
